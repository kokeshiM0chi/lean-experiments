---
title: "【第三回】TLA+が見つけた経路をLeanに取り込み、直した設計を証明する"
emoji: "🧱"
type: "tech"
topics: ["lean", "lean4", "tlaplus", "stpa", "formalmethods"]
published: true
---

:::message
この記事は、連載「形式手法でバッチ処理の安全性を高める」の第三回（最終回）です。

- 🛡️ 第一回：[Leanで安全制約を書くと、ハザード候補がビルドエラーとして見つかる](https://zenn.dev/kokeshim0chi/articles/lean-safety-constraint-build-error)
- 🔍 第二回：[Leanで証明した安全性が、非同期のバッチで崩れるのをTLA+で見つける](https://zenn.dev/kokeshim0chi/articles/lean-tla-async-batch-hazard)
- 🧱 **第三回：TLA+が見つけた経路をLeanに取り込み、直した設計を証明する** 👈 この記事
:::

## はじめに

連載で使っている題材は、退会案内のバッチ処理です（[STAMP/STPA を SRE の視点で解説した記事](https://zenn.dev/maruloop/articles/7ff108e29741b5)の例）。ここまでの2回で、次のことが分かりました。

- **第一回**：Lean で安全制約を定理として書くと、対策なしの設計では、ハザード候補がビルドエラーとして見つかる
- **第二回**：前回のビルドエラーの箇所を TLA+ で調べると、具体的な反例が自動で出た。さらに、リポジトリにある Lean の対策版（Lean のモデルの上では「対象外に送らない」ことを証明済み）を、TLA+ でバッチが少しずつ非同期に進むモデルにすると、送信の**最中**の割り込みで、重複送信と対象外への送信が起きた。Lean のモデルは「バッチの1回の実行は割り込まれない」という前提だったので、この経路を表せていなかった

今回は、**TLA+ が見つけた経路を表せるように Lean のモデルを細かくし、直した設計を Lean で証明します**。そのうえで、連載の最初からどこまで安全性が強くなったかをまとめます。

## この記事で伝えたいこと

- 安全制約（何を守るべきか）はそのままに、**モデル（システムがどう動くか）だけを TLA+ と同じ細かさにする**と、TLA+ が見つけた経路を Lean でも扱える
- 細かいモデルで対策版の安全制約を定理にすると、**第一回と同じように、ビルドエラーとしてハザード候補が出る**。TLA+ の反例も Lean で再現する
- 直した設計は、**実行順の長さ、バッチの同時実行の数、会員の数に上限なく**、対象外に送らないこと・重複して送らないことを証明できた。TLA+ が確かめたのは、会員3人・同時実行2つの範囲だけだった
- Lean → TLA+ → Lean と行き来することで、**「どこまで安全と言えるか」の範囲が、段階ごとに広がった**

## 連載の3つの段階

```mermaid
flowchart LR
  L1["第1段階：Lean<br/>粗いモデル<br/>（バッチは割り込まれない）"] -- "証明できた対策版を<br/>細かく調べる" --> T2["第2段階：TLA+<br/>細かいモデル<br/>（会員3人・同時実行2つ）"]
  T2 -- "見つけた経路を<br/>モデルに取り込む" --> L3["第3段階：Lean<br/>細かいモデル<br/>（上限なし）"]
```

| 段階 | ディレクトリ | バッチのモデル | 分かったこと |
|---|---|---|---|
| 1 | [`renewal-notice/lean/`](https://github.com/kokeshiM0chi/lean-experiments/tree/v3-zenn/renewal-notice/lean) | バッチ1回が1ステップ | 対策なし版のハザード候補が、ビルドエラーとして見つかる |
| 2 | [`renewal-notice/tla/`](https://github.com/kokeshiM0chi/lean-experiments/tree/v3-zenn/renewal-notice/tla) | C・D を細かい手順に分け、D の同時実行2つ | 対策版でも、D の最中の割り込みで安全制約が破れる |
| 3 | [`renewal-notice/lean-fine/`](https://github.com/kokeshiM0chi/lean-experiments/tree/v3-zenn/renewal-notice/lean-fine) | TLA+ と同じ細かさ。同時実行と会員の数に上限なし | 直した設計を、上限なしに証明する（この記事） |

第1段階の Lean のコードは変えず、第3段階は別のディレクトリに、独立した Lean プロジェクトとして置きました。2つを並べて読むと、何を変えたかが分かります。

```text
renewal-notice/
├── lean/          第1段階：粗いモデル（そのまま）
├── tla/           第2段階：TLA+ のモデル
└── lean-fine/     第3段階：細かいモデル（今回）
    ├── RenewalNoticeFine/
    │   ├── Model.lean            ① 細かいモデル
    │   ├── Safety.lean           安全制約（第1段階と同じ内容）
    │   ├── Steps.lean            共通の補題
    │   ├── Counterexamples.lean  ③ TLA+ の反例を Lean で確かめる
    │   └── AtomicSafe.lean       ④ 直した設計の証明
    └── Detect/
        └── Snapshot.lean         ② 対策版の安全制約（ビルドが失敗する）
```

## ① モデルを細かくする

### 変えたもの：モデルの細かさ

| | 第1段階 | 第3段階 |
|---|---|---|
| バッチ C | 1ステップ | tA を読む → tB を読む → tC に書く |
| バッチ D | 1ステップ | 開始して一覧を作る → 1通送る × 人数 → 終了（または異常終了） |
| D の同時実行 | 起きない | **いくつでも**（開始するたびに、D の実行が1つ増える） |

TLA+ では D の同時実行を2つに限りましたが、Lean では数を限りません。

### 変えていないもの：安全制約

| 安全制約 | 内容 | 破れたときのハザード |
|---|---|---|
| SC1 | 送った通知は、すべて送った時点で本当の対象者宛て | H1：対象外の会員に送る |
| SC2 | 同じ会員に2回送っていない | H2：重複して送る |
| SC3 | 全ジョブが正常終了したなら、対象者全員に送った | H3：対象者に届かない |

守るべきことは変えていません。変えたのは、システムがどう動くかのモデルだけです。

### 3つの設計

D が「送ってよいか」を確かめるタイミングだけが違う、3つの設計を書きました。

| 設計 | D の確認 | 連載での呼び名 |
|---|---|---|
| `naive` | 確かめない | 対策なし版 |
| `snapshot` | **開始時に1回だけ**、送信済みでないか・今も対象者かを確かめて一覧を作る | 対策版（第1段階の Lean の対策版と同じ確認） |
| `atomic` | **1通送るたびに、その瞬間に**確かめる | 直した設計（今回証明する） |

違いは、1通送る手順 `dSend` に出てきます。

```lean
/-- atomic だけは、送るその瞬間に「送信済みか」「今も対象者か」を確かめ、当てはまれば送らずに飛ばす。 -/
def skipNow (d : Design) (s : State) (u : User) : Bool :=
  d == .atomic && ((sentUsers s).contains u || !s.isTarget u)

def dSend (d : Design) (s : State) (i : Nat) (u : User) : State :=
  match s.ds[i]? with
  | some r =>
    if r.pc = .sending ∧ u ∈ r.queue then
      let s' := { s with ds := s.ds.set i { r with queue := r.queue.erase u } }
      if skipNow d s u then s' else { s' with sent := s.sent ++ [(u, s.isTarget u)] }
    else s
  | none => s
```

読み方：「i 番目の D が送信中で、u がその一覧にいれば、一覧から u を除いて u に送る。ただし `atomic` だけは、送る**その瞬間の状態 `s`** で確かめ、送信済みか対象外なら送らない」。

### 第一回と第三回で、想定がどう違うか

どちらのモデルでも、安全性の定理は「どんな実行順 `t` でも成り立つ」という形です。違うのは、`t` に並べる手順の細かさです。手順が細かいほど、`t` に含まれる実行順が増え、想定できる状況が広がります。

**第一回：D は1つの手順なので、途中に何も割り込めない**

```mermaid
sequenceDiagram
  participant S as スケジューラー
  participant D as バッチD
  participant U as 会員1
  participant P as 配信基盤
  Note over U: 会員1のログインを置けるのは<br/>runD の前か後だけ
  S->>D: runD
  rect rgb(235, 235, 235)
    Note over D,P: runD は1つの手順。この中には割り込めない
    D->>D: 一覧を作る（会員1は対象者）
    D->>P: 会員1に送る
    D->>P: 会員2に送る
  end
  D-->>S: 終了
```

ログインが `runD` の前なら、D は一覧を作るときに会員1を外します。後なら、もう送り終えています。どちらでも対象外への送信は起きないので、第一回のモデルでは安全と証明できました。

**第三回：D を手順に分けたので、一覧を作った後・送る前に割り込める**

```mermaid
sequenceDiagram
  participant S as スケジューラー
  participant D as バッチD
  participant U as 会員1
  participant P as 配信基盤
  S->>D: dStart
  D->>D: 一覧を作る（会員1は対象者）
  U->>U: use 1：ログインする（対象外になる）
  Note over S,P: dStart と dSend の間に、ログインが割り込める
  S->>D: dSend 0 1
  alt 対策版（開始時に1回だけ確認）
    D->>P: 一覧どおり会員1に送る（対象外への送信）
  else 直した設計（送る瞬間に確認）
    D->>D: 会員1は今は対象外と分かる
    Note over D: 送らない
  end
```

**第三回：D の途中に、もう1つの D が重なる**

```mermaid
sequenceDiagram
  participant S as スケジューラー
  participant D1 as D①
  participant D2 as D②（再実行）
  participant P as 配信基盤
  S->>D1: dStart
  D1->>D1: 一覧を作る（会員1・2）
  Note over S: D① が遅いのでタイムアウトと判断し、D② を起動
  S->>D2: dStart
  D2->>D2: 一覧を作る（会員1・2。まだ誰にも送っていない）
  S->>D1: dSend 0 1
  D1->>P: 会員1に送る
  S->>D2: dSend 1 1
  alt 対策版（開始時に1回だけ確認）
    D2->>P: 会員1にまた送る（二重送信）
  else 直した設計（送る瞬間に確認）
    D2->>D2: 会員1は送信済みと分かる
    Note over D2: 送らない
  end
```

| | 第一回の想定 | 第三回の想定 |
|---|---|---|
| D の手順 | `runD` の1つ | `dStart` → `dSend`（1通ずつ）→ `dFinish` |
| 会員のログインを置ける位置 | D の前か後 | D の途中（一覧を作った後、送る前）にも置ける |
| ジョブの重なり | 置けない | D① の途中に D② を置ける。重なる数に上限なし |
| 「どんな実行順 `t` でも」に含まれるもの | バッチとバッチの**間**の割り込みだけ | バッチの**途中**の割り込みと、ジョブの重なりも含む |

第一回の証明が正しかったのに、第二回で穴が見つかったのは、第一回の「どんな実行順でも」に、バッチの途中への割り込みが含まれていなかったからです。

## ② 対策版の安全制約を定理にすると、ビルドが失敗する

第一回と同じ手法を、細かいモデルの対策版に使います。「対策版のどの手順も、安全制約を壊さない」という定理を書き、証明を試みます（[`Detect/Snapshot.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/lean-fine/Detect/Snapshot.lean)）。

```sh
cd renewal-notice/lean-fine
lake build DetectSnapshot
```

```text
error: Detect/Snapshot.lean:27:4: unsolved goals
...
hu : u ∈ r.queue
hskip : skipNow Design.snapshot s u = false
hs : (step Design.snapshot s a).sent = s.sent ++ [(u, s.isTarget u)]
⊢ (u, s.isTarget u).snd = true
error: Detect/Snapshot.lean:36:2: unsolved goals
...
ha : a ∈ List.map (fun x => x.fst) s.sent
hu : a ∈ r.queue
hskip : skipNow Design.snapshot s a = false
...
⊢ False
Some required targets logged failures:
- Detect.Snapshot
error: build failed
```

| エラー | 使える仮定 | 示せなかったこと | ハザード候補 |
|---|---|---|---|
| 27行目（SC1） | u は D の一覧にいる | u は**今**も対象者である | 一覧を作った後に、u が対象外になったかもしれない |
| 36行目（SC2） | a はすでに送信済みで、D の一覧にもいる | そんなことは起きない（矛盾） | 一覧を作った後に、別の D が a に送ったかもしれない |

第一回のビルドエラーと比べると、ハザード候補が細かくなっています。

| | 第一回（粗いモデル、対策なし版） | 今回（細かいモデル、対策版） |
|---|---|---|
| SC1 | D は、tC の会員が対象者か**確かめていない** | D は**開始時に**確かめたが、**送る時点では**確かめていない |
| SC2 | D は、送信済みの会員に**また送らない保証がない** | D は**開始時に**送信済みを除いたが、**その後に別の D が送った**かもしれない |

第1段階の粗いモデルでは、対策版の SC1 のこの定理は証明できていました（`safe_no_H1` の1ステップの補題）。モデルを細かくしたことで、第二回で TLA+ が見つけた穴が、Lean のビルドエラーとしても見えるようになりました。

## ③ TLA+ の反例を、Lean で確かめる

第二回で TLC が出した反例を、このモデルの制御動作の列に直して、`decide` で確かめます（[`Counterexamples.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/lean-fine/RenewalNoticeFine/Counterexamples.lean)）。

```lean
/-- A・B・C が今日の表を作る（ここまでは正常）。tC = [1, 2] になる。 -/
def setupToday : List Action := [.runA, .runB, .cReadA, .cReadB, .cWrite]

/-- 送信中の D に、もう1つの D が重なる。 -/
def traceOverlap : List Action := setupToday ++ [.dStart, .dStart, .dSend 0 1, .dSend 1 1]
theorem snapshot_H2_overlap : sc2 (run .snapshot init traceOverlap) = false := by decide

/-- D が一覧を作った後、送る前に会員1が利用を再開する。 -/
def traceUseDuringSend : List Action := setupToday ++ [.dStart, .use 1, .dSend 0 1]
theorem snapshot_H1_useDuringSend : sc1 (run .snapshot init traceUseDuringSend) = false := by decide
```

`.dSend 0 1` は「0番目の D（D①）が会員1に送る」です。第二回の5つの反例は、どれも Lean で再現しました。

| 第二回の TLC の反例 | Lean の定理 |
|---|---|
| 対策なし版：D が前回の tC に残っていた会員0に送る（第一回の `[.runD]` にあたる） | `naive_H1_staleTC` |
| 対策なし版：D① と D② が会員0に送る（第一回の `[.runD, .runD]` にあたる） | `naive_H2_rerun` |
| 対策なし版：C が tB を読んだ後に B が書き換え、誰にも届かない | `naive_H3_readBeforeB` |
| 対策版：送信中の D に、もう1つの D が重なる | `snapshot_H2_overlap` |
| 対策版：一覧を作った後に、会員1が利用を再開する | `snapshot_H1_useDuringSend` |

TLA+ と Lean のモデルは、別々に書いたものです。同じ反例が両方で同じ結果になることで、2つのモデルが同じ状況を表していると確かめられます。

同じ実行順を直した設計（`atomic`）で動かすと、安全制約は破れません（`atomic_survives_counterexamples`）。

## ④ 直した設計を証明する

いよいよ、直した設計の証明です（[`AtomicSafe.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/lean-fine/RenewalNoticeFine/AtomicSafe.lean)）。

鍵になるのは、どの設計にも共通する次の補題です（[`Steps.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/lean-fine/RenewalNoticeFine/Steps.lean)）。

```lean
theorem step_sent (d : Design) (s : State) (a : Action) :
    (step d s a).sent = s.sent ∨
    ∃ (i : Nat) (r : DRun) (u : User), s.ds[i]? = some r ∧ r.pc = .sending ∧ u ∈ r.queue ∧
      skipNow d s u = false ∧ (step d s a).sent = s.sent ++ [(u, s.isTarget u)]
```

「どの手順でも、送信記録は変わらないか、1通だけ末尾に足される」という意味です。安全制約は送信記録だけで決まるので、足される1通についてだけ考えれば済みます。

`atomic` では、足される1通は `skipNow` の確認をすり抜けたものです。つまり、送るその瞬間に「送信済みでない」「今も対象者」でした。②で証明が止まった箇所が、ここからそのまま言えます。

```lean
/-- atomic が飛ばさずに送るのは、送信済みでなく、今も対象者の会員だけ。 -/
theorem atomic_sends_only_fresh_targets (s : State) (u : User)
    (h : skipNow .atomic s u = false) :
    u ∉ sentUsers s ∧ s.isTarget u = true

theorem atomic_step_sentOk (s : State) (a : Action) (h : SentOk s) :
    SentOk (step .atomic s a) := by
  rcases step_sent .atomic s a with hs | ⟨i, r, u, -, -, -, hskip, hs⟩
  · rw [SentOk, hs]; exact h
  · intro p hp
    rw [hs, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact h p hp
    · exact (atomic_sends_only_fresh_targets s u hskip).2
```

これを帰納法でつなぐと、どんな実行順でも成り立つことが言えます。

```lean
/-- どんな実行順でも、SC1 が成り立つ。 -/
theorem atomic_sc1 (t : List Action) : sc1 (run .atomic init t) = true

/-- どんな実行順でも、SC2 が成り立つ。 -/
theorem atomic_sc2 (t : List Action) : sc2 (run .atomic init t) = true
```

「どんな実行順でも」には、次のすべてが含まれます。

- 実行順の長さに上限がない
- **D の同時実行の数に上限がない**（何回でも D を開始できる）
- **会員の数に上限がない**（証明は初期状態に限らず、条件を満たす任意の状態から成り立つ）
- D の送信の最中に、会員の利用再開・他の D・他のバッチが、いつ割り込んでもよい

第二回の TLA+ では、会員3人・D 2つの範囲で「違反なし」でした。会員4人・D 3つで1,800万状態を超え、それ以上は調べきれませんでした。Lean の証明では、その上限がなくなります。

証明は `sorry` にも `native_decide` にも依存していません（`#print axioms atomic_sc1` の結果は `[propext, Classical.choice, Quot.sound]`）。

## 動かして確かめる

```sh
git clone -b v3-zenn https://github.com/kokeshiM0chi/lean-experiments
cd lean-experiments/renewal-notice/lean-fine
lake build                  # 証明と反例の再生：成功する
lake build DetectSnapshot   # 対策版の安全制約：失敗し、ハザード候補が出る
```

```text
$ lake build
✔ [10/14] Built RenewalNoticeFine.AtomicSafe
✔ [12/14] Built RenewalNoticeFine
Build completed successfully (14 jobs).
```

Lean のインストールは [elan](https://github.com/leanprover/elan) で行います。このプロジェクトは Lean 本体以外に依存がないので、数十秒でビルドできます。

CI（GitHub Actions）では、第1段階の Lean、第2段階の TLA+、第3段階の Lean を、それぞれ別のジョブで検査しています。TLA+ の結果は、記録しておいた表と突き合わせ、変わっていれば失敗します。

## どこまでの安全性が担保できたか

### モデルが保証している範囲

第三回の証明（直した設計の SC1・SC2）が保証しているのは、次の範囲です。

```mermaid
sequenceDiagram
  participant X as ほかのバッチ・別のD・会員
  participant D as バッチD
  participant P as 配信基盤
  Note over X,P: 手順と手順の間：何が、いくつ割り込んでもよい（証明済み）
  X->>D: 例：会員のログイン、別の D の送信、tC の書き換え
  rect rgb(255, 243, 205)
    Note over D,P: dSend（1つの手順）：この中には割り込めない（前提）
    D->>D: 送信済みでないか・今も対象者かを確かめる
    D->>P: 送る
  end
  Note over X,P: 次の手順との間にも、何が割り込んでもよい（証明済み）
```

| | 内容 |
|---|---|
| **保証できていること** | 手順と手順の間に、会員のログイン、別の D の送信、ほかのバッチの処理が、どんな順番で、いくつ割り込んでも、対象外に送らない（SC1）・重複して送らない（SC2）。会員の数、D の同時実行の数、実行順の長さに上限はない |
| **前提にしていること** | 1通送る手順 `dSend` の中の「確かめる」と「送る」の間には、何も割り込まない。現実には、配信基盤の重複防止キーや、確認と送信を1回で行う API があって初めて成り立つ |
| **保証していないこと** | SC3（対象者全員に届く）。モデルと Go の実装が一致していること |

連載の3段階で、何が分かったかをまとめます。

| ハザード | 状況 | 第1段階（Lean、粗いモデル） | 第2段階（TLA+） | 第3段階（Lean、細かいモデル） |
|---|---|---|---|---|
| H1 対象外への送信 | バッチの**間**の割り込み（古い表を使う、C と D の間に会員が使い始める） | 対策版で**証明済み** | 直した設計で違反なし（会員3人・D 2つ） | 直した設計で**証明済み** |
| H1 対象外への送信 | D の送信の**最中**に会員が使い始める | 表せない | 対策版で**反例**。直した設計で違反なし（小） | 対策版の反例を再生。直した設計で**証明済み（上限なし）** |
| H2 重複送信 | D が終わった**後**の再実行 | 対策版で長さ5以下は反例なし。上限なしは未証明 | 直した設計で違反なし（小） | 直した設計で**証明済み** |
| H2 重複送信 | 送信中の D に、もう1つの D が**重なる** | 表せない | 対策版で**反例**。直した設計で違反なし（小） | 対策版の反例を再生。直した設計で**証明済み（上限なし）** |
| H3 届かない | ログ故障（元記事のシナリオD） | 対策版でも残る | 直した設計でも**反例**（残る） | 扱っていない |
| H3 届かない | ログ故障なし | 長さ5以下は反例なし。上限なしは未証明 | 直した設計で違反なし（小） | **未証明** |

### 安全性がどう強くなったか

| 段階 | H1（対象外に送らない）について言えること | H2（重複しない）について言えること |
|---|---|---|
| 第1段階 | バッチが割り込まれなければ、どんな実行順でも起きない | バッチが割り込まれず、実行順が長さ5以下なら起きない |
| 第2段階 | 対策版は、割り込みがあると**起きる**。直した設計は、会員3人・同時実行2つの範囲では起きない | 対策版は、割り込みがあると**起きる**。直した設計は、会員3人・同時実行2つの範囲では起きない |
| 第3段階 | 直した設計は、**割り込みがあっても、会員・同時実行・実行順の長さに関係なく**起きない | 直した設計は、**割り込みがあっても、会員・同時実行・実行順の長さに関係なく**起きない |

第1段階の「証明済み」は、「割り込まれない」という前提付きでした。第2段階で、その前提が崩れると穴があることが分かりました。第3段階で、前提を外したうえで、直した設計の安全性を確定できました。

### まだ残っていること

- **H3（対象者に届かない）は未証明です。** TLA+ では、直した設計でログ故障がなければ違反なし（会員3人・D 2つ）でした。上限なしの証明は、これからの課題です
- **ログ故障による H3 は、設計を直しても残ります。** 元記事のとおり、対象者集合の完全性（件数の急減の検知など）という別の安全要求が必要です
- **直した設計の安全は、「確かめることと送ることが1つの手順」という仮定の上にあります。** 現実には、配信基盤が重複防止キーで受け付けを1回に限る、といった仕組みがあって初めて成り立ちます。その仕組みがなければ、1通送る手順をさらに「確かめる」と「送る」に分けて、調べ直す必要があります
- **モデルと Go の実装は、別のものです。** Go の実装を直した設計に合わせ、反例をテストで再生する作業は、まだしていません

## 連載を通して

この連載では、Lean と TLA+ を行き来しながら、同じバッチ処理の安全性を少しずつ強くしてきました。

```mermaid
flowchart TB
  A["Lean：安全制約を定理として書く"] --> B{"lake build"}
  B -- 失敗 --> C["TLA+：その安全制約で反例を探す<br/>（第二回）"]
  C --> D["設計を直す"] --> A
  B -- 成功 --> E["TLA+：もっと細かいモデルで確かめる<br/>（第二回）"]
  E -- 反例あり --> F["Lean のモデルを細かくして、経路を取り込む<br/>（第三回）"] --> A
  E -- 反例なし --> G["その範囲で安全（確定）"]
```

- **Lean** は、守るべきことを正確に書き、「どこが危ないか」をビルドエラーとして教え、直した設計を上限なしに確定させる
- **TLA+** は、処理が細かく絡み合う動きの中から、「実際にどう壊れるか」を具体的な手順として素早く見つける
- 一方で見つけたことを、もう一方のモデルに取り込むと、**安全と言える範囲が広がる**。今回は、第1段階の「割り込まれなければ安全」から、第3段階の「割り込まれても、規模に関係なく安全」になった

バッチ同士の相互作用のように、テストで再現しにくく、障害の解析も難しい部分ほど、この行き来が効いてきます。

## ソースコード

記事中のコードの抜粋とビルドログ（行番号を含む）は、タグ [`v3-zenn`](https://github.com/kokeshiM0chi/lean-experiments/tree/v3-zenn) の時点のコードと一致しています。

| ファイル | 内容 |
|---|---|
| [`lean-fine/RenewalNoticeFine/Model.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/lean-fine/RenewalNoticeFine/Model.lean) | ① 細かいモデル |
| [`lean-fine/RenewalNoticeFine/Safety.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/lean-fine/RenewalNoticeFine/Safety.lean) | 安全制約（第1段階と同じ内容） |
| [`lean-fine/Detect/Snapshot.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/lean-fine/Detect/Snapshot.lean) | ② 対策版の安全制約（ビルドが失敗する） |
| [`lean-fine/RenewalNoticeFine/Counterexamples.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/lean-fine/RenewalNoticeFine/Counterexamples.lean) | ③ TLA+ の反例を Lean で確かめる |
| [`lean-fine/RenewalNoticeFine/Steps.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/lean-fine/RenewalNoticeFine/Steps.lean)、[`AtomicSafe.lean`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/lean-fine/RenewalNoticeFine/AtomicSafe.lean) | ④ 直した設計の証明 |
| [`docs/12-lean-fine.md`](https://github.com/kokeshiM0chi/lean-experiments/blob/v3-zenn/renewal-notice/docs/12-lean-fine.md) | この記事の内容の詳しい解説 |
| [`lean/`](https://github.com/kokeshiM0chi/lean-experiments/tree/v3-zenn/renewal-notice/lean)、[`tla/`](https://github.com/kokeshiM0chi/lean-experiments/tree/v3-zenn/renewal-notice/tla) | 第1段階・第2段階のコード（変えていない） |

## まとめ

- TLA+ が見つけた経路（送信の最中の割り込み）を表せるように、Lean のモデルを TLA+ と同じ細かさにした。安全制約は変えていない
- 細かいモデルでは、対策版の安全制約がビルドエラーになり、TLA+ の反例も Lean で再現した
- 送信のたびに確かめる設計に直すと、対象外に送らないこと・重複して送らないことを、規模に上限なく証明できた
- 第1段階の「割り込まれなければ安全」が、第3段階で「割り込まれても、規模に関係なく安全」になった。残る課題は、H3 の証明、確認と送信を1つにする仕組み、Go の実装との対応

## 参考文献

- kokeshiM0chi, 「[Leanで安全制約を書くと、ハザード候補がビルドエラーとして見つかる](https://zenn.dev/kokeshim0chi/articles/lean-safety-constraint-build-error)」, Zenn. 連載第一回。
- kokeshiM0chi, 「[Leanで証明した安全性が、非同期のバッチで崩れるのをTLA+で見つける](https://zenn.dev/kokeshim0chi/articles/lean-tla-async-batch-hazard)」, Zenn. 連載第二回。
- maru, 「[Googleが実践するSTAMP/STPAとは何か？ 私たちのSREにも使えるのか](https://zenn.dev/maruloop/articles/7ff108e29741b5)」, Zenn, 2026年11月23日. 題材（退会案内バッチ）と STPA の分析は、この記事によるものです。
- Google SRE, 「[STPA (System Theoretic Process Analysis) -- Teaching a new way to prevent outages at Google](https://sre.google/stpa/teaching/)」.
