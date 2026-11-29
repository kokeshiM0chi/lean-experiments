---
title: "【続編】Leanで証明した安全性が、非同期のバッチで崩れるのをTLA+で見つける"
emoji: "🔀"
type: "tech"
topics: ["tlaplus", "lean", "stpa", "sre", "formalmethods"]
published: false
---

## はじめに

この記事は、「[Leanで安全制約を書くと、ハザード候補がビルドエラーとして見つかる](https://zenn.dev/kokeshim0chi/articles/lean-safety-constraint-build-error)」の続編です。

前回は、退会案内のバッチ処理を Lean で書き、STAMP/STPA の安全制約を定理にしました。安全制約を満たさない箇所はビルドエラーとして見つかり、対策した設計は「どんな実行順でも安全」と証明できました。

今回は、その**証明した対策版**を、TLA+ という別の形式手法で調べ直します。バッチが少しずつ非同期に進み、途中に割り込みが入るモデルにすると、**証明したはずの対策版で、重複送信と対象外への送信が起きる**ことを TLA+ が見つけます。

そのうえで、Lean と TLA+ の特徴と、使い分けを整理します。

## この記事で伝えたいこと

- **Lean** は、満たすべき性質（安全制約）を正確に書き、**上限なしに証明する**のが得意です
- **TLA+** は、複数の処理が細かく絡み合う動きを、**モデルを書くだけで全部の状態を調べ、反例を自動で出す**のが得意です
- 証明は、モデルの前提の上でしか成り立ちません。前回の Lean のモデルには「バッチの1回の実行は、途中で割り込まれない」という前提がありました。TLA+ は、その前提を外したときに何が起きるかを、手軽に確かめられます

## Lean と TLA+ の違い

| | Lean | TLA+ |
|---|---|---|
| 書くもの | モデル、性質、**証明** | モデル、性質（証明は書かない） |
| 調べる方法 | 人が書いた証明を、Lean が検査する | 検査器 TLC が、到達できる状態をすべてたどる |
| 調べる範囲 | 上限なし（会員が何人でも、実行順がどれだけ長くても） | 決めた大きさの中だけ（今回は会員3人、同時実行2つ） |
| 不具合があったとき | 証明が通らずビルドエラー。残ったゴールから、反例を自分で組み立てる | 反例の手順を、最短でそのまま出す |
| 手間 | 証明を書く必要がある | モデルを書けば、あとは自動 |
| 得意なこと | 「どんな場合でも安全」と確定する | 非同期・並行の動きの中から、穴を素早く探す |

どちらが上ということではなく、得意なことが違います。

## 題材のおさらい

退会案内アプリは、4つのバッチでできています。

```mermaid
flowchart LR
  A["A：非アクティブ会員を抽出"] --> TA[/"表 tA"/]
  B["B：翌月更新の会員を抽出"] --> TB[/"表 tB"/]
  TA --> C["C：tA ∩ tB で対象を確定"]
  TB --> C
  C --> TC[/"表 tC"/] --> D["D：プッシュ通知を送る"]
```

安全制約は、前回と同じ3つです。

| 安全制約 | 内容 | 破れたときのハザード |
|---|---|---|
| SC1 | 送った通知は、すべて送った時点で本当の対象者宛て | H1：対象外の会員に送る |
| SC2 | 同じ会員に2回送っていない | H2：重複して送る |
| SC3 | 全ジョブが正常終了したなら、対象者全員に送った | H3：対象者に届かない |

前回、Lean で証明した対策版の D は、次のように動きます。

1. tC が今日の表でなければ、失敗する
2. 今日の表なら、「まだ送っていない」「今も対象者」の会員を一覧にして、送る

Lean では、これが1つの関数でした。一覧を作ることと送ることが、同じ状態に対して一度に行われ、途中に何も割り込みません。

## TLA+ でモデルを書く

TLA+ では、システムを「状態（変数）」と「状態を1つ変える手順」で書きます。モデルは [`RenewalNotice.tla`](https://github.com/kokeshiM0chi/lean-experiments/blob/v2-zenn/renewal-notice/tla/RenewalNotice.tla) の1ファイルです。初期状態と安全制約は、Lean 版と同じにしています。

### 手順の書き方

```tla
CReadA ==
    /\ cPc = "idle"
    /\ cA' = tA
    /\ cPc' = "readA"
    /\ UNCHANGED <<inactive, logOk, tA, tB, tC, cB, dPc, dQueue, sent, rA, rB, rC, rD>>
```

- `/\` は「かつ」です。箇条書きのように縦に並べます
- `'`（プライム）が付いた `cA'` は、手順の**後**の値です。付いていないものは手順の**前**の値です
- `'` のない1行目（`cPc = "idle"`）は、この手順を**起こせる条件**です
- `UNCHANGED` は、この手順で変わらない変数です

読み方は「C が待機中なら、C は今の tA を手元に写し、進み具合を『tA を読んだ』にする」です。

### Lean 版より細かく分ける

ここが今回の核心です。C と D を、途中に割り込みが入る細かい手順に分けました。

| バッチ | Lean 版 | TLA+ 版 |
|---|---|---|
| A、B | 1ステップ | 1ステップ（同じ） |
| C | 1ステップ | tA を読む → tB を読む → tC に書く |
| D | 1ステップ | 一覧を作る → 1通送る × 人数 → 終了（途中で異常終了もありうる） |
| D の同時実行 | 起きない | 2つまで（タイムアウトと判断して再実行したが、元の D もまだ送信中） |

### 全体の動き

```tla
Next ==
    \/ RunA \/ RunB
    \/ CReadA \/ CReadB \/ CWrite
    \/ \E i \in DInstances : DStart(i) \/ DFinish(i) \/ DCrash(i)
    \/ \E i \in DInstances, u \in Users : DSend(i, u)
    \/ \E u \in Users : Use(u)
    \/ BreakSource
```

`\/` は「または」です。「次に起きるのは、これらのどれか1つ」という意味で、順番の決まりは書いていません。`Use(u)` は会員 u の利用再開、`BreakSource` は利用ログの故障です。TLC は、あらゆる順番を試します。

### 安全制約

```tla
SC1 == \A i \in 1..Len(sent) : sent[i][2] = TRUE
SC2 == \A i, j \in 1..Len(sent) : i # j => sent[i][1] # sent[j][1]
SC3 == AllOk => \A u \in Users : IsTarget(u) => u \in SentUsers
```

`\A` は「すべての」、`=>` は「ならば」、`#` は「等しくない」です。TLC は、到達できる**すべての状態**で、これらが成り立つかを調べます。

### 3つの設計

D が「送ってよいか」を確かめるタイミングだけを変えた、3つの設計を比べます。

| 設計 | D の確認 |
|---|---|
| `naive` | 確認しない（前回の対策なし版） |
| `snapshot` | **開始時に1回だけ**確認して一覧を作る（前回 Lean で証明した対策版と同じ確認） |
| `atomic` | **1通送るたびに、その瞬間に**確認する（配信基盤の重複防止キーと、送信直前の確認にあたる） |

## 動かして確かめる

Java だけが必要です。TLC の本体（`tla2tools.jar`）はリポジトリに入れてあります。

```sh
git clone -b v2-zenn https://github.com/kokeshiM0chi/lean-experiments
cd lean-experiments/renewal-notice/tla
./check.sh
```

`check.sh` は、3つの設計 × 3つの安全制約を TLC で検査し、結果を表で出します。手元の Mac で20秒ほどでした。

```text
設計     故障   制約 結果
naive      nofault  SC1   違反あり（反例：初期状態から 2 手順）
naive      nofault  SC2   違反あり（反例：初期状態から 4 手順）
naive      nofault  SC3   違反あり（反例：初期状態から 7 手順）
snapshot   nofault  SC1   違反あり（反例：初期状態から 8 手順）
snapshot   nofault  SC2   違反あり（反例：初期状態から 9 手順）
snapshot   nofault  SC3   違反なし（到達できる 82368 状態をすべて調べた）
atomic     nofault  SC1   違反なし（到達できる 22198 状態をすべて調べた）
atomic     nofault  SC2   違反なし（到達できる 22198 状態をすべて調べた）
atomic     nofault  SC3   違反なし（到達できる 22198 状態をすべて調べた）
atomic     fault    SC1   違反なし（到達できる 53960 状態をすべて調べた）
atomic     fault    SC2   違反なし（到達できる 53960 状態をすべて調べた）
atomic     fault    SC3   違反あり（反例：初期状態から 8 手順）
```

注目してほしいのは `snapshot` の行です。**前回 Lean で安全と証明した対策版なのに、SC1 と SC2 が破れています。**

## 反例を読む

`./check.sh 設計 安全制約` で1つだけ検査すると、反例の手順が出ます。以下は、その要約です。

### 重複送信：再実行した D と、元の D が同じ会員に送る

```text
$ ./check.sh snapshot SC2
 1〜5. A・B・C が今日の表を作る        tC = {1, 2}
 6. DStart   D① が一覧を作る           D① の一覧 = {1, 2}
 7. DStart   D② も一覧を作る           D② の一覧 = {1, 2}   ← まだ誰にも送っていないので同じ一覧
 8. DSend    D① が会員1に送る          sent = <<1>>
 9. DSend    D② も会員1に送る          sent = <<1, 1>>       → 重複
```

D は「送信済みでない人」を確認しています。それでも、**確認してから送るまでの間に、もう1つの D が同じ確認をすると、どちらも「まだ送っていない」と判断します。**

### 対象外への送信：一覧を作った後に、会員が利用を再開する

```text
$ ./check.sh snapshot SC1
 1〜5. A・B・C が今日の表を作る        tC = {1, 2}
 6. DStart   D① が一覧を作る           D① の一覧 = {1, 2}（会員1も2も、この時点では対象者）
 7. Use      会員1が利用を再開する     会員1は対象外になる
 8. DSend    D① が会員1に送る          → 対象外への送信
```

確認した時点と、使った時点の間に状況が変わる、いわゆる TOCTOU（Time Of Check to Time Of Use）です。

### おまけ：C が読んだ後に、B が表を書き換える

対策なし版（`naive`）の SC3 の反例も、非同期ならではのものです。

```text
$ ./check.sh naive SC3
 1. RunA     A が今日の tA = {1, 2} を書く
 2. CReadA   C が tA を読む
 3. CReadB   C が tB を読む（B はまだ動いていないので、前回の tB = {0}）
 4. RunB     B が今日の tB を書く（C はもう読み終えている）
 5. CWrite   C が {1, 2} ∩ {0} = 空 を、今日の日付で tC に書く
 6〜7.       D は誰にも送らずに正常終了                  → 全ジョブ「正常」なのに、誰にも届かない
```

ジョブの終了時刻だけを見ると、「B が終わってから C が tC を書いた」ように見えます。C を「読む」と「書く」に分けたので、この食い違いが見えました。

## なぜ Lean では見つからなかったのか

前回の Lean の対策版は、こう書いていました。

```lean
def batchDSafe (k : Option Nat) (s : State) : State :=
  if s.tC.asOf = s.today then
    { s with sent := s.sent ++ record s (limit k (pending s)), rD := doneResult k }
  else
    { s with rD := .failed }
```

`pending s`（一覧を作る）と `s.sent ++ …`（送る）は、同じ状態 `s` に対して一度に行われます。途中に、もう1つの D や会員の利用再開が割り込むことはありません。

**Lean の証明は正しく、このモデルについては、どんな実行順でも H1 は起きません。** 起きないのは、モデルが割り込みを許していないからです。証明はモデルの前提の上でしか成り立たず、その前提が現実に合っているかは、別に確かめる必要があります。

Lean でも、D を細かい手順に分けたモデルを書けば、同じことは調べられます。ただ、その場合は反例を探すコードを自分で書く必要があり、実行順の数は長さとともに爆発します。TLA+ では、モデルを書くだけで TLC が全状態を調べます。同じ状態に別の順番でたどり着けば、1つにまとめて扱うので、組み合わせも爆発しにくくなっています。

## 使い分け

```mermaid
flowchart LR
  S["Lean：満たすべき性質を書く<br/>（安全制約、単体仕様）"] --> T["TLA+：同じ性質を不変条件にして<br/>非同期のモデルを検査"]
  T -- 反例あり --> F["設計を直す<br/>（例：snapshot → atomic）"] --> T
  T -- 反例なし --> P["Lean：直した設計を証明<br/>（会員数・実行順の上限なし）"]
```

| やりたいこと | 向いている道具 |
|---|---|
| 満たすべき性質を、正確に書く | Lean |
| 複数の処理が絡み合うところで、穴を素早く探す | TLA+ |
| 穴がないことを、大きさの上限なく確定する | Lean |

バッチ同士の相互作用のように、処理が細かく絡み合うところは、テストでも再現しにくく、バグの解析も難しい部分です。まず TLA+ で穴を探して設計を直し、穴が出なくなった設計を Lean で証明する、という順番がいちばん噛み合います。

## 気をつけること

- **TLA+ の「違反なし」は、決めた大きさの中だけの話です。** 今回は会員3人、D の同時実行2つで調べました。D が3つ同時に動く場合は調べていません（設定を1行変えれば調べられます）。会員が何人でも安全、という保証は、Lean の証明でしか得られません
- **2つのモデルが同じアプリを表しているかは、人が確かめます。** Lean の安全制約と TLA+ の安全制約は、同じ内容を別々に書いたものです
- **`atomic` の安全も、仮定の上にあります。** モデルでは「確認」と「送信」を1つの手順にしました。現実には、配信基盤が重複防止キーで受け付けを1回に限る、といった仕組みがあって初めて成り立ちます

## ソースコード

記事中のコードの抜粋と検査結果は、タグ [`v2-zenn`](https://github.com/kokeshiM0chi/lean-experiments/tree/v2-zenn) の時点のコードと一致しています。

| ファイル | 内容 |
|---|---|
| [`tla/RenewalNotice.tla`](https://github.com/kokeshiM0chi/lean-experiments/blob/v2-zenn/renewal-notice/tla/RenewalNotice.tla) | TLA+ のモデル本体 |
| [`tla/check.sh`](https://github.com/kokeshiM0chi/lean-experiments/blob/v2-zenn/renewal-notice/tla/check.sh) | 3つの設計 × 3つの安全制約を TLC で検査する |
| [`docs/11-tla.md`](https://github.com/kokeshiM0chi/lean-experiments/blob/v2-zenn/renewal-notice/docs/11-tla.md) | TLA+ のモデルと反例の詳しい解説 |
| [`lean/RenewalNotice/Model.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v2-zenn/renewal-notice/lean/RenewalNotice/Model.lean) | 前回の Lean のモデル（対策版の `batchDSafe` を含む） |
| [`lean/RenewalNotice/SafeDesign.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v2-zenn/renewal-notice/lean/RenewalNotice/SafeDesign.lean) | 前回の対策版の証明（`safe_no_H1` など） |

## まとめ

- 前回 Lean で「どんな実行順でも安全」と証明した対策版を、TLA+ で非同期に動かすと、重複送信と対象外への送信が起きた
- Lean の証明が間違っていたのではない。Lean のモデルでは、バッチが途中で割り込まれない前提だった
- TLA+ は、モデルを書くだけで全部の状態を調べ、反例を最短の手順として出す。処理が絡み合うところの穴探しに向いている
- Lean は、満たすべき性質を正確に書き、上限なしに証明する。TLA+ で穴が出なくなった設計を確定させるのに向いている

## 参考文献

- kokeshiM0chi, 「[Leanで安全制約を書くと、ハザード候補がビルドエラーとして見つかる](https://zenn.dev/kokeshim0chi/articles/lean-safety-constraint-build-error)」, Zenn. 本記事の前編です。
- maru, 「[Googleが実践するSTAMP/STPAとは何か？ 私たちのSREにも使えるのか](https://zenn.dev/maruloop/articles/7ff108e29741b5)」, Zenn, 2026年11月23日. 題材（退会案内バッチ）と STPA の分析は、この記事によるものです。
- Google SRE, 「[STPA (System Theoretic Process Analysis) -- Teaching a new way to prevent outages at Google](https://sre.google/stpa/teaching/)」.
- Leslie Lamport, 「[The TLA+ Home Page](https://lamport.azurewebsites.net/tla/tla.html)」.
- [tlaplus/tlaplus](https://github.com/tlaplus/tlaplus)（TLC を含む TLA+ Tools）.
