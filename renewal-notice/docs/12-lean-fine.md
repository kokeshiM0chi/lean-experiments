# 12. TLA+ が見つけた経路を Lean のモデルに取り込み、直した設計を証明する

この章は、第1段階（Lean、1〜10章）と第2段階（TLA+、11章）に続く第3段階である。
ソースは `renewal-notice/lean-fine/` にある。第1段階の `renewal-notice/lean/` は変えていない。

## この章で言いたいこと

- TLA+ が見つけた問題の経路（D の送信の最中の割り込み）は、第1段階の Lean のモデルでは表せなかった。**安全制約はそのままに、モデルを TLA+ と同じ細かさにする**と、Lean でも扱えるようになる
- 細かいモデルで対策版の安全制約を定理として書くと、**第1段階と同じように、ビルドエラーとしてハザード候補が出る**。残ったゴールは、TLA+ の反例と同じ状況を指す
- TLA+ の反例は、Lean でも `decide` で再現する。2つのモデルが同じ状況を表していることを確かめられる
- 直した設計（送信のたびに確認する `atomic`）は、**実行順の長さ、D の同時実行の数、会員の数に上限なく**、SC1・SC2 を満たすと証明できた。TLA+ は会員3人・D 2つの範囲でしか確かめていなかった

## 1. 何を変えたか

### 変えたもの：モデルの細かさ

| | 第1段階（`lean/`） | 第3段階（`lean-fine/`） |
|---|---|---|
| C | 1ステップ（`runC`） | `cReadA`（tA を読む）→ `cReadB`（tB を読む）→ `cWrite`（tC に書く） |
| D | 1ステップ（`runD`、`crashD k`） | `dStart`（一覧を作る）→ `dSend i u`（i 番目の D が u に1通送る）→ `dFinish i` / `dCrash i` |
| D の同時実行 | 起きない | **いくつでも**。`dStart` のたびに `State.ds` に D の実行が1つ増える |
| 設計 | `naive` / `safe` | `naive` / `snapshot`（第1段階の `safe` と同じ確認）/ `atomic`（送信のたびに確認） |

TLA+ では D の同時実行を2つに限ったが、Lean では数を限らない。

### 変えていないもの：安全制約

`RenewalNoticeFine/Safety.lean` の `sc1`・`sc2`・`sc3` は、第1段階の `RenewalNotice/Safety.lean` と同じ内容である。守るべきことは変わらず、システムがどう動くかのモデルだけを変えた。

## 2. モデルの中身

D の3つの設計の違いは、`dStart` で作る一覧と、`dSend` で送る前の確認だけである。

```lean
/-- 開始時に作る一覧。snapshot・atomic は「送信済みでない」「今も対象者」の会員だけにする
    （第1段階の `pending` と同じ条件。確かめるのは、この時点の1回）。 -/
def initialQueue (d : Design) (s : State) : List User :=
  match d with
  | .naive => s.tC.rows
  | _      => s.tC.rows.filter (fun u => !(sentUsers s).contains u && s.isTarget u)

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

- `s.ds[i]?` は、i 番目の D の実行（なければ `none`）
- i 番目の D が送信中で、u がその一覧にいれば、一覧から u を除き、u に送る
- `atomic` だけは、`skipNow` が真なら送らない。`skipNow` は、送る**その瞬間の状態 `s`** で確かめている

## 3. 共通の補題：送信記録が変わるのは、1通送るときだけ

```lean
theorem step_sent (d : Design) (s : State) (a : Action) :
    (step d s a).sent = s.sent ∨
    ∃ (i : Nat) (r : DRun) (u : User), s.ds[i]? = some r ∧ r.pc = .sending ∧ u ∈ r.queue ∧
      skipNow d s u = false ∧ (step d s a).sent = s.sent ++ [(u, s.isTarget u)]
```

読み方：「どの設計でも、どの手順でも、送信記録は変わらないか、1通だけ末尾に足される。足されるのは、送信中の D の一覧にいる会員 u で、その設計が送信時に飛ばさなかった場合」。

安全制約 SC1・SC2 は送信記録だけで決まるので、この補題があれば、足される1通についてだけ考えればよい。

## 4. 対策版の安全制約を定理にすると、ビルドが失敗する

第1段階では、対策版の SC1 は証明できた（`safe_no_H1`）。同じ確認をする `snapshot` について、細かいモデルで同じ形の定理を書く（`Detect/Snapshot.lean`）。

```sh
cd renewal-notice/lean-fine
lake build DetectSnapshot
```

```text
error: Detect/Snapshot.lean:27:4: unsolved goals
case inr.inr
...
hr : s.ds[i]? = some r
hpc : r.pc = DPc.sending
hu : u ∈ r.queue
hskip : skipNow Design.snapshot s u = false
hs : (step Design.snapshot s a).sent = s.sent ++ [(u, s.isTarget u)]
⊢ (u, s.isTarget u).snd = true
error: Detect/Snapshot.lean:36:2: unsolved goals
case inr
...
ha : a ∈ List.map (fun x => x.fst) s.sent
hu : a ∈ r.queue
hskip : skipNow Design.snapshot s a = false
...
⊢ False
```

| エラー | 使える仮定 | 示せなかったこと | ハザード候補 |
|---|---|---|---|
| 27行目（SC1） | `hu`：u は D の一覧にいる | u は**今**も対象者である | 一覧を作った後に、u が対象外になったかもしれない（TOCTOU） |
| 36行目（SC2） | `ha`：a はすでに送信済み、`hu`：a は D の一覧にいる | 矛盾（そんなことは起きない） | 一覧を作った後に、別の D が a に送ったかもしれない（D の重なり） |

第1段階のビルドエラーは「D は tC の会員が対象者か確かめていない」だった。今回は「D は**開始時に**確かめたが、**送る時点では**確かめていない」になっている。モデルを細かくしたことで、ハザード候補も細かくなった。

## 5. TLA+ の反例を、Lean で確かめる

`RenewalNoticeFine/Counterexamples.lean` で、TLC が出した反例を、このモデルの制御動作の列に直して `decide` で確かめている。

```lean
def setupToday : List Action := [.runA, .runB, .cReadA, .cReadB, .cWrite]

def traceOverlap : List Action := setupToday ++ [.dStart, .dStart, .dSend 0 1, .dSend 1 1]
theorem snapshot_H2_overlap : sc2 (run .snapshot init traceOverlap) = false := by decide

def traceUseDuringSend : List Action := setupToday ++ [.dStart, .use 1, .dSend 0 1]
theorem snapshot_H1_useDuringSend : sc1 (run .snapshot init traceUseDuringSend) = false := by decide
```

| TLC の反例（11章） | Lean の実行順 | 定理 |
|---|---|---|
| `naive` SC1：D① が古い tC の会員0に送る | `[.dStart, .dSend 0 0]` | `naive_H1_staleTC` |
| `naive` SC2：D① と D② が会員0に送る | `[.dStart, .dStart, .dSend 0 0, .dSend 1 0]` | `naive_H2_rerun` |
| `naive` SC3：C が tB を読んだ後に B が書き換える | `[.runA, .cReadA, .cReadB, .runB, .cWrite, .dStart, .dFinish 0]` | `naive_H3_readBeforeB` |
| `snapshot` SC2：送信中の D にもう1つの D が重なる | `traceOverlap` | `snapshot_H2_overlap` |
| `snapshot` SC1：一覧を作った後に会員1が利用を再開する | `traceUseDuringSend` | `snapshot_H1_useDuringSend` |

どれも `lake build` で通る。TLA+ と Lean の2つのモデルが、同じ状況を同じ結果で表していることが確かめられた。

同じ実行順を `atomic` で動かすと、安全制約は破れない（`atomic_survives_counterexamples`）。

## 6. 直した設計を証明する

`RenewalNoticeFine/AtomicSafe.lean`。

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

theorem atomic_sc1 (t : List Action) : sc1 (run .atomic init t) = true
theorem atomic_sc2 (t : List Action) : sc2 (run .atomic init t) = true
```

4章で証明が止まった箇所（足される1通の u が今も対象者か、送信済みでないか）が、`atomic` では `skipNow` の確認から直接言える。確認を「送るその瞬間」に移したので、確認と送信の間に何かが割り込む余地がなくなった。

`#print axioms atomic_sc1` の結果は `[propext, Classical.choice, Quot.sound]` で、`sorry` にも `native_decide` にも依存していない。

### 「どんな実行順でも」に含まれるもの

- 実行順の長さに上限がない
- **D の同時実行の数に上限がない**（`dStart` は何回でも起こせる）
- **会員の数に上限がない**（`atomic_no_H1` は `init` に限らず、`SentOk` を満たす任意の状態から成り立つ）
- D の送信の最中に、会員の利用再開・他の D・他のバッチが、いつ割り込んでもよい

## 7. どこまでの安全性が担保できたか

段階ごとに、何が分かったかをまとめる。

| ハザード | 状況 | 第1段階（Lean、粗いモデル） | 第2段階（TLA+） | 第3段階（Lean、細かいモデル） |
|---|---|---|---|---|
| H1 対象外への送信 | バッチの**間**の割り込み（古い tA を使う、C と D の間に会員が使い始める） | 対策版で**証明済み** | `atomic` で違反なし（会員3人・D 2つ） | `atomic` で**証明済み** |
| H1 対象外への送信 | D の送信の**最中**に会員が使い始める | 表せない | 対策版で**反例**。`atomic` で違反なし（小） | 対策版の反例を再生。`atomic` で**証明済み**（上限なし） |
| H2 重複送信 | D が終わった**後**の再実行（シナリオB・C） | 対策版で長さ5以下は反例なし。上限なしは未証明 | `atomic` で違反なし（小） | `atomic` で**証明済み** |
| H2 重複送信 | 送信中の D に、もう1つの D が**重なる** | 表せない | 対策版で**反例**。`atomic` で違反なし（小） | 対策版の反例を再生。`atomic` で**証明済み**（上限なし） |
| H3 届かない | ログ故障（シナリオD） | 対策版でも**残留ハザード** | `atomic` でも**反例**（残留） | 扱っていない（別の安全要求が必要） |
| H3 届かない | ログ故障なし | 長さ5以下は反例なし。上限なしは未証明 | `atomic` で違反なし（小） | **未証明** |
| H3 届かない | C が tB を読んだ後に B が書き換える | 表せない | 対策なし版で**反例** | 対策なし版の反例を再生 |

### 強くなったところ

- **H1・H2 は、D の最中の割り込みを含めて、上限なしに証明できた。** 第1段階では、H1 は「割り込みがない前提」で証明、H2 は長さ5以下の確認だけだった。第3段階では、割り込みも、D の同時実行の数も、会員の数も、実行順の長さも限らずに証明できている
- **対策版の穴が、Lean のビルドエラーとしても見えるようになった。** TLA+ で見つけた経路を取り込んだモデルなので、同じ穴を Lean の手法でも検出できる

### まだ残っているところ

- **H3 は未証明。** TLA+ では、`atomic` でログ故障がなければ違反なし（会員3人・D 2つの範囲）だった。上限なしの証明は、これからの課題である
- **ログ故障による H3 は、設計を直しても残る。** 元記事のとおり、対象者集合の完全性（件数の急減の検知など）という別の安全要求が必要
- **`atomic` の安全は、「確認と送信が1つの手順」という仮定の上にある。** 現実には、配信基盤が重複防止キーで受け付けを1回に限る、送信 API が対象者の確認と送信を同時に行う、といった仕組みがあって初めて成り立つ。その仕組みがなければ、`dSend` をさらに「確認」と「送信」に分けて調べ直す必要がある
- **モデルと Go の実装は、別のものである。** Go の実装を `atomic` の設計に合わせて直し、反例をテストで再生する作業は、まだしていない
