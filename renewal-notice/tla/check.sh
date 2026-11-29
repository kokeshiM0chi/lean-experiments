#!/usr/bin/env bash
# TLA+ モデル（RenewalNotice.tla）を TLC で検査する。
#
#   ./check.sh                 設計ごと・安全制約ごとに検査し、結果を表で出す
#   ./check.sh naive SC1       1つだけ検査し、TLC の出力（反例の実行順を含む）をそのまま出す
#   ./check.sh atomic SC3 fault  利用ログの故障（シナリオD）も起こしてよいことにして検査する
#
# 前提：java と tools/tla2tools.jar（README.md の「準備」を参照）
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
JAR="$HERE/tools/tla2tools.jar"
if [ ! -f "$JAR" ]; then
  echo "tools/tla2tools.jar がありません。README.md の「準備」を見てください。" >&2
  exit 1
fi

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# 引数：設計、安全制約、故障の有無（fault / nofault）
run_tlc() {
  local design="$1" inv="$2" fault="$3"
  local allow="FALSE"
  [ "$fault" = "fault" ] && allow="TRUE"
  # TLC は設定ファイルを、モデルと同じフォルダから相対パスで探すので、
  # 検査ごとに作業フォルダを作り、モデルと設定ファイルを並べて置く
  local dir="$WORK/$design-$inv-$fault"
  mkdir -p "$dir"
  cp "$HERE/RenewalNotice.tla" "$dir/"
  cat > "$dir/MC.cfg" <<EOF
SPECIFICATION Spec
CONSTANTS
  Design = "$design"
  DInstances = {1, 2}
  AllowSourceFault = $allow
INVARIANT $inv
EOF
  (cd "$dir" && java -XX:+UseParallelGC -cp "$JAR" tlc2.TLC \
    -config MC.cfg -workers 1 -deadlock RenewalNotice.tla 2>&1) || true
}

# TLC の反例（State 1, State 2, …）を、1手順1行に要約する。
# 各行：手順の名前と、主な変数（会員の状態・tC・D の送信予定・送信記録）
summarize() {
  awk '
    /^State [0-9]+:/ {
      if (n) print line
      n++
      name = $3; sub(/^</, "", name); sub(/>$/, "", name)
      if (name == "Initial") name = "初期状態"
      line = sprintf("%2d. %-9s", n - 1, name)
      next
    }
    n && /^\/\\ (inactive|tC|dQueue|sent) = / {
      v = $0; sub(/^\/\\ /, "", v)
      line = line "  " v
    }
    END { if (n) print line }
  '
}

if [ $# -ge 2 ]; then
  out="$(run_tlc "$1" "$2" "${3:-nofault}")"
  echo "$out"
  if echo "$out" | grep -q "is violated"; then
    echo
    echo "=== 反例の要約（手順ごとの inactive・tC・dQueue・sent） ==="
    echo "$out" | summarize
  fi
  exit 0
fi

printf '%-10s %-8s %-5s %s\n' "設計" "故障" "制約" "結果"
for row in "naive nofault" "snapshot nofault" "atomic nofault" "atomic fault"; do
  set -- $row
  for inv in SC1 SC2 SC3; do
    out="$(run_tlc "$1" "$inv" "$2")"
    if echo "$out" | grep -q "is violated"; then
      steps="$(echo "$out" | grep -cE '^State [0-9]+:' || true)"
      result="違反あり（反例：初期状態から $((steps - 1)) 手順）"
    elif echo "$out" | grep -q "No error has been found"; then
      # 途中経過（Progress）の行にも状態数が出るので、検査を終えたときの最終行
      # （「… distinct states found, 0 states left on queue.」）から取る
      states="$(echo "$out" | grep -E 'distinct states found, 0 states left on queue' | tail -1 \
        | grep -oE '[0-9]+ distinct states found' | grep -oE '^[0-9]+')"
      result="違反なし（到達できる $states 状態をすべて調べた）"
    else
      result="検査できなかった（./check.sh $1 $inv $2 で出力を確認）"
    fi
    printf '%-10s %-8s %-5s %s\n' "$1" "$2" "$inv" "$result"
  done
done
