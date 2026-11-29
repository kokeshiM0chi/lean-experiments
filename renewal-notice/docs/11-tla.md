# 11. TLA+ で、バッチの非同期な絡み合いを調べる

この章では、同じ退会案内アプリを TLA+ でも書き、Lean では見つからなかった不具合を見つける。
Lean のコードは変えていない。追加したのは `renewal-notice/tla/` だけである。

## この章で言いたいこと

- **Lean で安全と証明した対策版でも、バッチを非同期に動かすと、重複送信（H2）と対象外への送信（H1）が起きる。** TLA+ の検査器 TLC は、それを数秒で、具体的な手順として見つけた
- Lean の証明が間違っていたのではない。Lean のモデルでは「バッチの1回の実行は、途中で割り込まれない」ことになっていて、証明はその前提の上で成り立っていた。**前提が現実に合っているかは、別に確かめる必要がある**
- そこで、Lean と TLA+ を次のように使い分ける
  - **Lean**：満たすべき性質（安全制約）を正確に書き、上限なしに証明する
  - **TLA+**：複数の処理が細かく絡み合うところを、モデルを書くだけで調べ、反例を自動で出す

## 1. TLA+ と TLC

**TLA+** は、システムを「状態」と「状態を1つ変える手順」で書く言語である。プログラムのように「どう動かすか」を書くのではなく、「どんな手順が起こりうるか」を書く。

**TLC** は TLA+ に付属する検査器である。初期状態から、起こせる手順をすべて試し、できた状態からまた全部試す。新しい状態が出なくなるまで続け、どこかの状態で安全制約が破れていれば、そこまでの手順を反例として出す。近い状態から順に調べるので、反例は最短の手順になる。

| | Lean | TLA+（TLC） |
|---|---|---|
| 書くもの | モデル、性質、**証明** | モデル、性質（証明は書かない） |
| 調べる範囲 | 上限なし（会員が何人でも、実行順がどれだけ長くても） | 決めた大きさの中のすべての状態（今回は会員3人、D の同時実行2つ） |
| 不具合があったとき | 証明が通らない。残ったゴールから反例を自分で組み立てる | 反例の手順をそのまま出す |
| 得意なこと | 「どんな場合でも安全」と確定する | 細かい割り込みや同時実行を含めて、穴を素早く探す |

## 2. 動かし方

### 準備

Java（11 以上）だけが必要である（`java -version` で確認できる）。TLC の本体は jar ファイル1つで動き、`renewal-notice/tla/tools/tla2tools.jar` としてリポジトリに入れてある（TLA+ 公式リリースの TLC2 Version 2.19、MIT ライセンス）。

### 検査する

```sh
cd renewal-notice/tla
./check.sh                    # 3つの設計 × 3つの安全制約を全部調べ、表で出す（20秒ほど）
                              # 反例が毎回同じになるよう、TLC は1並列で動かしている
./check.sh snapshot SC2       # 1つだけ調べ、反例の手順を見る
./check.sh atomic SC3 fault   # 利用ログの故障（記事のシナリオD）も起こしてよいことにして調べる
```

`check.sh` は、検査ごとに設定ファイル（`MC.cfg`）を作り、`java -cp tools/tla2tools.jar tlc2.TLC -config MC.cfg RenewalNotice.tla` を実行している。設定ファイルには、どの設計で、どの安全制約を調べるかを書く。

```text
SPECIFICATION Spec
CONSTANTS
  Design = "snapshot"
  DInstances = {1, 2}
  AllowSourceFault = FALSE
INVARIANT SC2
```

### 結果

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

3つの設計の違いは、D が「送ってよいか」を確かめるタイミングである。

| 設計 | D の確認 | 結果 |
|---|---|---|
| `naive` | 確認しない（Lean の naive と同じ） | H1・H2・H3 すべて起きる |
| `snapshot` | **開始時に1回だけ**、送信済みでないか・対象者かを確かめて一覧を作る（Lean の対策版 `batchDSafe` と同じ確認） | **H1・H2 が起きる** |
| `atomic` | **1通送るたびに、その瞬間に**確かめる | 起きない。ログ故障を許すと H3 だけ起きる（Lean の残留ハザード `safe_residual_scenarioD` と同じ） |

## 3. モデルの読み方

モデルは `renewal-notice/tla/RenewalNotice.tla` の1ファイルである。Lean 版と同じ初期状態、同じ安全制約を使っている。

### 変数と初期状態

```tla
VARIABLES
    inactive,   \* 現実：今も使っていない会員の集合（会員が利用を再開すると減る）
    logOk,      \* 現実：利用ログが正常か
    tA, tB, tC, \* 抽出結果の表。[asOf |-> 基準日, rows |-> 会員の集合]
    cPc,        \* C の進み具合："idle" → "readA" → "readB" → "idle"
    cA, cB,     \* C が読み込んだ tA・tB の写し
    dPc,        \* 各 D の進み具合："idle" → "sending" → "done"
    dQueue,     \* 各 D がこれから送る会員の集合
    sent,       \* 配信基盤が受け付けた通知の列。<<宛先, 送った時点で本当に対象者だったか>>
    rA, rB, rC, rD  \* 各ジョブの最後の結果："notRun" / "ok" / "failed"
```

`[asOf |-> 0, rows |-> {0, 1}]` は、フィールド `asOf` と `rows` を持つ値（Lean の構造体にあたる）。`{0, 1}` は集合、`<< >>` は列である。

初期状態 `Init` は、Lean 版の `init` と同じである。前回（基準日0）の表が残ったまま、今日（基準日1）のサイクルを始める。会員0は利用を再開したので対象外、会員1・2は対象である。

### 手順の書き方

```tla
CReadA ==
    /\ cPc = "idle"
    /\ cA' = tA
    /\ cPc' = "readA"
    /\ UNCHANGED <<inactive, logOk, tA, tB, tC, cB, dPc, dQueue, sent, rA, rB, rC, rD>>
```

| 記号 | 意味 |
|---|---|
| `==` | 定義。「`CReadA` とは、次のことである」 |
| `/\` | かつ。箇条書きのように縦に並べる |
| `\/` | または |
| `cA'` | 手順の**後**の `cA`。`'`（プライム）がないものは、手順の**前**の値 |
| `UNCHANGED <<…>>` | この手順で変わらない変数。TLA+ では、変わらないことも書く |
| `\*` | コメント |

読み方：「C が待機中（`cPc = "idle"`）なら、この手順を起こせる。起こすと、C は今の `tA` を手元に写し（`cA' = tA`）、進み具合が "readA" になる。ほかの変数は変わらない」。

`'` のない1行目は**起こせる条件**、`'` のある行は**起きた結果**である。Lean の `step` が「状態を受け取って、新しい状態を返す関数」だったのに対し、TLA+ の手順は「前の状態と後の状態の関係」を書く。

### Lean 版より細かく分けたところ

ここが TLA+ 版の核心である。

| バッチ | Lean 版 | TLA+ 版 |
|---|---|---|
| A、B | 1ステップ | 1ステップ（同じ） |
| C | 1ステップ | `CReadA`（tA を読む）→ `CReadB`（tB を読む）→ `CWrite`（tC に書く） |
| D | 1ステップ | `DStart`（一覧を作る）→ `DSend`（1通送る）× 人数 → `DFinish`（終了）。途中で `DCrash`（異常終了）もありうる |
| D の同時実行 | 起きない | `DInstances = {1, 2}`。2つ目は「タイムアウトと判断して再実行したが、1つ目もまだ送信中」 |

手順と手順の間には、ほかのどの手順も割り込める。たとえば `DStart` と `DSend` の間に、会員の利用再開（`Use`）や、もう1つの D の `DStart` が入りうる。

D の設計の違いは、`DStart` と `DSend` に書いている。

```tla
DStart(i) ==
    /\ dPc[i] = "idle"
    /\ IF Design = "naive"
         THEN … dQueue[i] を tC.rows にする（確認しない）
         ELSE IF tC.asOf = Today
                THEN … dQueue[i] を {u \in tC.rows : u \notin SentUsers /\ IsTarget(u)} にする
                ELSE … 失敗として終わる

DSend(i, u) ==
    /\ dPc[i] = "sending"
    /\ u \in dQueue[i]
    /\ dQueue' = [dQueue EXCEPT ![i] = @ \ {u}]
    /\ IF Design = "atomic" /\ (u \in SentUsers \/ ~IsTarget(u))
         THEN UNCHANGED sent                          \* 送信済みか対象外なら、送らずに飛ばす
         ELSE sent' = Append(sent, <<u, IsTarget(u)>>)
```

- `snapshot` の `DStart` の一覧は、Lean 版の `pending` と同じ条件である（送信済みでなく、今も対象者）
- `atomic` だけは、`DSend` でもう一度確かめる。配信基盤の重複防止キーと、送信直前の確認にあたる
- `[dQueue EXCEPT ![i] = @ \ {u}]` は「`dQueue` の i 番目だけを、今の値（`@`）から u を除いたものにする」
- `<<u, IsTarget(u)>>` の2つ目は、送った瞬間に本当に対象者だったか。Lean の `sent` の第2成分と同じで、観測者から見た真の値である

### 全体の動き

```tla
Next ==
    \/ RunA \/ RunB
    \/ CReadA \/ CReadB \/ CWrite
    \/ \E i \in DInstances : DStart(i) \/ DFinish(i) \/ DCrash(i)
    \/ \E i \in DInstances, u \in Users : DSend(i, u)
    \/ \E u \in Users : Use(u)
    \/ BreakSource

Spec == Init /\ [][Next]_vars
```

`Next` は「次に起きるのは、これらのどれか1つ」。`\E i \in DInstances` は「どれかの i について」。順番の決まりは書いていないので、TLC はあらゆる順番を試す。Lean 版の「任意の実行順 `t : List Action`」と同じ考え方である。

`Spec` は「`Init` から始まり、毎回 `Next` のどれかが起きる」という、システム全体の動きである。

### 安全制約

```tla
SC1 == \A i \in 1..Len(sent) : sent[i][2] = TRUE
SC2 == \A i, j \in 1..Len(sent) : i # j => sent[i][1] # sent[j][1]
AllOk == rA = "ok" /\ rB = "ok" /\ rC = "ok" /\ rD = "ok"
SC3 == AllOk => \A u \in Users : IsTarget(u) => u \in SentUsers
```

| TLA+ | Lean | 意味 |
|---|---|---|
| `SC1` | `sc1` | 送った通知は、すべて送った時点で本当の対象者宛て（H1 の否定） |
| `SC2` | `sc2` | 同じ会員に2回送っていない（H2 の否定） |
| `SC3` | `sc3` | 全ジョブが正常終了したなら、対象者全員に送った（H3 の否定） |

`\A` は「すべての」、`=>` は「ならば」、`#` は「等しくない」、`sent[i][2]` は送信記録の i 番目の2つ目の成分である。TLC は、到達できる**すべての状態**で、これらが成り立つかを調べる。

## 4. 反例を読む

`./check.sh 設計 制約` を実行すると、TLC の出力の最後に、反例の要約が出る。1行が1手順で、主な変数の値が並ぶ。

### snapshot の H2：再実行した D と、元の D が同じ会員に送る

```text
$ ./check.sh snapshot SC2
 0. 初期状態  inactive = {1, 2}  tC = [asOf |-> 0, rows |-> {0}]  dQueue = <<{}, {}>>  sent = <<>>
 1. RunA       …
 2. RunB       …
 3. CReadA     …
 4. CReadB     …
 5. CWrite     inactive = {1, 2}  tC = [asOf |-> 1, rows |-> {1, 2}]  dQueue = <<{}, {}>>  sent = <<>>
 6. DStart     inactive = {1, 2}  tC = [asOf |-> 1, rows |-> {1, 2}]  dQueue = <<{1, 2}, {}>>  sent = <<>>
 7. DStart     inactive = {1, 2}  tC = [asOf |-> 1, rows |-> {1, 2}]  dQueue = <<{1, 2}, {1, 2}>>  sent = <<>>
 8. DSend      inactive = {1, 2}  tC = [asOf |-> 1, rows |-> {1, 2}]  dQueue = <<{2}, {1, 2}>>  sent = <<<<1, TRUE>>>>
 9. DSend      inactive = {1, 2}  tC = [asOf |-> 1, rows |-> {1, 2}]  dQueue = <<{2}, {2}>>  sent = <<<<1, TRUE>>, <<1, TRUE>>>>
```

1〜5：A・B・C が今日の表を作り、tC = {1, 2} になる（ここまでは正常）。
6〜7：D① が開始し、続けて D② も開始する。まだ誰にも送っていないので、どちらも「送信済みでない対象者」として {1, 2} を一覧にする。
8〜9：D① が会員1に送り、D② も会員1に送る。**重複送信**。

`dQueue = <<{2}, {1, 2}>>` は、D① の残りの一覧が {2}、D② の残りの一覧が {1, 2} という意味である。

記事のシナリオC（タイムアウト後の再実行による重複）にあたる。Lean 版の対策版は、送信済みを確かめているので、このシナリオを防げた（`safe_prevents_scenarios_ABC`）。しかし、それは D が一瞬で終わる前提での話で、**確認してから送るまでの間に、もう1つの D が割り込むと防げない**。

### snapshot の H1：一覧を作った後に、会員が利用を再開する

```text
$ ./check.sh snapshot SC1
 5. CWrite     inactive = {1, 2}  tC = [asOf |-> 1, rows |-> {1, 2}]  dQueue = <<{}, {}>>  sent = <<>>
 6. DStart     inactive = {1, 2}  tC = [asOf |-> 1, rows |-> {1, 2}]  dQueue = <<{1, 2}, {}>>  sent = <<>>
 7. Use        inactive = {2}     tC = [asOf |-> 1, rows |-> {1, 2}]  dQueue = <<{1, 2}, {}>>  sent = <<>>
 8. DSend      inactive = {2}     tC = [asOf |-> 1, rows |-> {1, 2}]  dQueue = <<{2}, {}>>  sent = <<<<1, FALSE>>>>
```

6：D① が「今も対象者」の一覧 {1, 2} を作る。
7：会員1が利用を再開する（`inactive` が {2} になる）。会員1はもう対象外である。
8：D① は一覧のまま会員1に送る。`<<1, FALSE>>` は「会員1に送ったが、その時点で対象者ではなかった」。**対象外への送信**。

確認した時点（Time Of Check）と、使った時点（Time Of Use）の間に状況が変わる、いわゆる TOCTOU である。

### naive の H3：C が tB を読んだ後に、B が tB を書き換える

```text
$ ./check.sh naive SC3
 0. 初期状態  inactive = {1, 2}  tC = [asOf |-> 0, rows |-> {0}]  …
 1. RunA       …
 2. CReadA     …    （今日の tA = {1, 2} を読む）
 3. CReadB     …    （B はまだ動いていないので、前回の tB = {0} を読む）
 4. RunB       …    （ここで B が今日の tB = {0, 1, 2} を書く。C はもう読み終えている）
 5. CWrite     inactive = {1, 2}  tC = [asOf |-> 1, rows |-> {}]  …
 6. DStart     …
 7. DFinish    …    sent = <<>>
```

C は {1, 2} と古い {0} の共通部分（空）を、今日の日付を付けて tC に書く。D は誰にも送らずに正常終了し、全ジョブが「正常」になる。**対象者全員に届かないのに、監視からは正常に見える**。

この反例では、手順3と4の順番が大事である。C が tB を読んだ直後に B が終わるので、ジョブの終了時刻だけを見ると「B が終わってから C が tC を書いた」ように見える。C を3つの手順に分けたので、この食い違いが見えた。

### atomic の H3（ログ故障あり）

```text
$ ./check.sh atomic SC3 fault
 1. RunB
 2. BreakSource   （利用ログが壊れる）
 3. RunA          （A は 0 件の tA を、今日の日付で書く）
 …
 6. CWrite        tC = [asOf |-> 1, rows |-> {}]
 7. DStart
 8. DFinish       sent = <<>>
```

送信のたびに確かめる `atomic` でも、入力そのものが 0 件なら防げない。Lean 版の `safe_residual_scenarioD`（記事のシナリオD）と同じ残留ハザードである。対策には、記事が言うように、対象者集合の完全性（件数の急減の検知など）という別の安全要求が必要になる。

## 5. なぜ Lean では見つからなかったのか

Lean 版の `step` は、D の実行を1つの関数呼び出しとして書いていた。

```lean
def batchDSafe (k : Option Nat) (s : State) : State :=
  if s.tC.asOf = s.today then
    { s with sent := s.sent ++ record s (limit k (pending s)), rD := doneResult k }
  else
    { s with rD := .failed }
```

`pending s`（一覧を作る）と `s.sent ++ …`（送る）が、同じ状態 `s` に対して一度に行われる。途中に何も割り込まない。そのため、

- 一覧を作ってから送るまでに、会員が利用を再開することはない（H1 の反例が起きない）
- 一覧を作ってから送るまでに、もう1つの D が一覧を作ることはない（H2 の反例が起きない）

`safe_no_H1` の証明は正しく、**このモデルについては**、どんな実行順でも H1 は起きない。起きないのは、モデルが割り込みを許していないからである。

Lean でも、D を細かい手順に分けたモデルを書けば、同じことは調べられる。ただし、Lean では反例を探すコード（6章の `tracesUpTo`）を自分で書き、状態の数も実行順の長さで爆発する。TLA+ は、モデルを書くだけで TLC が全状態を調べ、同じ状態に別の順番でたどり着けば1つにまとめる。今回の検査は、すべて合わせて20秒ほどだった。

## 6. Lean と TLA+ の使い分け

```mermaid
flowchart LR
  S["Lean：満たすべき性質を書く<br/>（SC1〜SC3、UCA、単体仕様）"] --> T["TLA+：同じ性質を不変条件にして<br/>非同期のモデルを検査"]
  T -- 反例あり --> F["設計を直す<br/>（例：snapshot → atomic）"] --> T
  T -- 反例なし --> P["Lean：直した設計を証明<br/>（会員数・実行順の上限なし）"]
  T -. 反例 .-> G["Go のテストで再生"]
```

| 層 | 道具 | このプロジェクトでの中身 |
|---|---|---|
| 仕様（満たすべき性質） | Lean | `Safety.lean`（Loss・Hazard・安全制約）、`Uca.lean`、`Spec.lean` |
| 相互作用のバグ探し | TLA+ | `tla/RenewalNotice.tla`（C・D を細かく分け、D の同時実行を許す） |
| 安全の確定 | Lean | `SafeDesign.lean`（帰納法の証明） |
| 実装の確認 | Go のテスト | `go/batch/system_test.go` |

## 7. 気をつけること

- **TLA+ の「違反なし」は、決めた大きさの中だけの話である。** 今回は会員3人、D の同時実行2つで調べた。D が3つ同時に動く場合や、会員が4人以上の場合は調べていない。`DInstances = {1, 2, 3}` にすると、状態は増えるが調べられる
- **2つのモデルが同じアプリを表しているかは、人が確かめる。** Lean の `sc1` と TLA+ の `SC1` は、同じ内容を別々に書いたものである。この章の対応表で突き合わせている
- **`atomic` の安全も、仮定の上にある。** `DSend` の中では、「確認」と「送信」を1つの手順にしている。現実には、配信基盤が重複防止キーで受け付けを1回に限る、といった仕組みでしか実現できない。その仕組みがなければ、`DSend` をさらに「確認」と「送信」に分けて検査し直す必要がある
- **TLA+ では証明はしない。** `atomic` が、どんな大きさでも安全だと言うには、Lean で `atomic` に相当する設計をモデルにして証明する必要がある

## 8. 次の一歩

- `atomic` に相当する設計（D を細かい手順に分け、送信のたびに確認する）を Lean で書き、`safe_no_H1` と同じように帰納法で証明する。TLA+ で見つけた穴を塞いだ設計を、上限なしに確定させる
- TLC の反例を JSON にして、Go のテストで再生する（6章の Lean の反例と同じ扱い）
- CI に `./check.sh` を加え、違反が増えたら気づけるようにする
