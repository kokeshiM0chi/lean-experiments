# TLA+ 版：バッチの非同期な絡み合いを調べる

Lean 版（`../lean/`）と同じ退会案内アプリを、バッチ C・D を細かい手順に分け、
D の同時実行も許した TLA+ のモデルとして書いたもの。
解説は [../docs/11-tla.md](../docs/11-tla.md)。

| ファイル | 内容 |
|---|---|
| `RenewalNotice.tla` | モデル本体。初期状態と安全制約 SC1〜SC3 は Lean 版と同じ |
| `check.sh` | 3つの設計 × 3つの安全制約を TLC で検査する |
| `tools/tla2tools.jar` | TLC の本体（TLA+ Tools、TLC2 Version 2.19 of 08 August 2024）。[tlaplus/tlaplus](https://github.com/tlaplus/tlaplus) の公式リリースをそのまま置いている。MIT ライセンスで、ライセンス文は jar 内の `License.txt` |

## 準備

Java（11 以上）だけが必要（`java -version` で確認できる）。TLC の本体は `tools/` に入っているので、ダウンロードは要らない。

新しい版の TLC を使いたいときは、公式リリースから取り直す。

```sh
curl -sSLfo tools/tla2tools.jar \
  https://github.com/tlaplus/tlaplus/releases/latest/download/tla2tools.jar
```

## 動かし方

```sh
./check.sh                    # 全部を検査し、結果を表で出す
./check.sh snapshot SC2       # 1つだけ検査し、反例の手順を見る
./check.sh atomic SC3 fault   # 利用ログの故障も起こしてよいことにして検査する
```

設計は `naive`（対策なし）、`snapshot`（Lean で証明した対策版と同じ確認を開始時に1回）、
`atomic`（1通送るたびに確認）の3つ。安全制約は `SC1`（対象外に送らない）、
`SC2`（重複して送らない）、`SC3`（全ジョブ正常なら対象者全員に送った）の3つ。
