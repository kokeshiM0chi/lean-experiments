/-!
# 退会案内アプリの細かいモデル（第3段階）

第1段階のモデル（`../lean/RenewalNotice/Model.lean`）では、バッチ1回の実行が1ステップだった。
途中に何も割り込まないので、バッチの「最中」に起きる問題は表せなかった。

第2段階では、TLA+（`../tla/RenewalNotice.tla`）でバッチを細かい手順に分け、
対策版でも重複送信と対象外への送信が起きることを見つけた。

このモデルは、TLA+ のモデルと同じ細かさで書き直したものである。

| | 第1段階（Lean） | このモデル（第3段階） |
|---|---|---|
| C | 1ステップ | `cReadA` → `cReadB` → `cWrite` |
| D | 1ステップ | `dStart`（一覧を作る）→ `dSend`（1通送る）× 人数 → `dFinish` / `dCrash` |
| D の同時実行 | 起きない | **いくつでも**（`dStart` のたびに、新しい D の実行が増える） |

TLA+ では D の同時実行を2つに限ったが、ここでは数を限らない。
会員の数も限らない（`State.users` は任意のリスト）。
-/
namespace RenewalNoticeFine

abbrev User := Nat

/-- 抽出結果の表。`asOf` は基準日。 -/
structure Table where
  asOf : Nat
  rows : List User
deriving Repr, DecidableEq

inductive JobResult where
  | notRun | ok | failed
deriving Repr, DecidableEq

/-- C の進み具合。 -/
inductive CPc where
  | idle | readA | readB
deriving Repr, DecidableEq

/-- D の1回の実行の進み具合。 -/
inductive DPc where
  | sending | done
deriving Repr, DecidableEq

/-- D の1回の実行。`queue` はこれから送る会員。 -/
structure DRun where
  pc    : DPc
  queue : List User
deriving Repr, DecidableEq

/-- 設計。D が「送ってよいか」を確かめるタイミングだけが違う。

* `naive`   ：確かめない（第1段階の対策なし版）
* `snapshot`：開始時に1回だけ確かめて一覧を作る（第1段階の対策版 `batchDSafe` と同じ確認）
* `atomic`  ：1通送るたびに、その瞬間に確かめる（第2段階の TLA+ で見つけた穴を塞いだ設計） -/
inductive Design where
  | naive | snapshot | atomic
deriving Repr, DecidableEq

structure State where
  today    : Nat
  users    : List User
  renewing : List User
  /-- 現実：今も使っていない会員（会員が利用を再開すると減る）。 -/
  inactive : List User
  /-- 現実：利用ログが正常か。 -/
  logOk    : Bool
  tA : Table
  tB : Table
  tC : Table
  cPc : CPc
  /-- C が読み込んだ tA・tB の写し。 -/
  cA : Table
  cB : Table
  /-- これまでに開始した D の実行（いくつでも）。 -/
  ds : List DRun
  /-- 配信基盤が受け付けた通知。`(宛先, 送った時点で本当に対象者だったか)`。 -/
  sent : List (User × Bool)
  rA : JobResult
  rB : JobResult
  rC : JobResult
  rD : JobResult
deriving Repr

/-- 本当の通知対象：使っていない、かつ、翌月更新を迎える。 -/
def State.isTarget (s : State) (u : User) : Bool :=
  s.inactive.contains u && s.renewing.contains u

def sentUsers (s : State) : List User := s.sent.map (·.1)

inductive Action where
  | runA | runB
  | cReadA | cReadB | cWrite
  /-- D の実行を1つ開始する（すでに動いている D があっても開始できる）。 -/
  | dStart
  /-- i 番目の D の実行が、会員 u に1通送る。 -/
  | dSend (i : Nat) (u : User)
  | dFinish (i : Nat)
  | dCrash (i : Nat)
  /-- 外乱：会員 u が利用を再開する。 -/
  | use (u : User)
  /-- 外乱：利用ログが壊れる。 -/
  | breakSource
deriving Repr, DecidableEq

/-! ## A・B（第1段階と同じく1ステップ） -/

def runA (s : State) : State :=
  { s with tA := { asOf := s.today, rows := s.users.filter (fun u => s.logOk && s.inactive.contains u) },
           rA := .ok }

def runB (s : State) : State :=
  { s with tB := { asOf := s.today, rows := s.users.filter (fun u => s.renewing.contains u) },
           rB := .ok }

/-! ## C（tA を読む → tB を読む → tC に書く） -/

def cReadA (s : State) : State :=
  if s.cPc = .idle then { s with cA := s.tA, cPc := .readA } else s

def cReadB (s : State) : State :=
  if s.cPc = .readA then { s with cB := s.tB, cPc := .readB } else s

/-- naive は読んだ表の日付を確かめない。snapshot・atomic は、どちらも今日の表でなければ失敗する。 -/
def cWrite (d : Design) (s : State) : State :=
  if s.cPc = .readB then
    if d = .naive ∨ (s.cA.asOf = s.today ∧ s.cB.asOf = s.today) then
      { s with tC := { asOf := s.today, rows := s.cA.rows.filter (fun u => s.cB.rows.contains u) },
               rC := .ok, cPc := .idle }
    else
      { s with rC := .failed, cPc := .idle }
  else s

/-! ## D（開始 → 1通ずつ送る → 終了） -/

/-- 開始時に作る一覧。snapshot・atomic は「送信済みでない」「今も対象者」の会員だけにする
    （第1段階の `pending` と同じ条件。確かめるのは、この時点の1回）。 -/
def initialQueue (d : Design) (s : State) : List User :=
  match d with
  | .naive => s.tC.rows
  | _      => s.tC.rows.filter (fun u => !(sentUsers s).contains u && s.isTarget u)

def dStart (d : Design) (s : State) : State :=
  if d = .naive ∨ s.tC.asOf = s.today then
    { s with ds := s.ds ++ [{ pc := .sending, queue := initialQueue d s }] }
  else
    { s with rD := .failed }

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

def dFinish (s : State) (i : Nat) : State :=
  match s.ds[i]? with
  | some r =>
    if r.pc = .sending ∧ r.queue = [] then
      { s with ds := s.ds.set i { r with pc := .done }, rD := .ok }
    else s
  | none => s

def dCrash (s : State) (i : Nat) : State :=
  match s.ds[i]? with
  | some r =>
    if r.pc = .sending then
      { s with ds := s.ds.set i { r with pc := .done }, rD := .failed }
    else s
  | none => s

/-! ## スケジューラー（順序を保証しない） -/

def step (d : Design) (s : State) : Action → State
  | .runA        => runA s
  | .runB        => runB s
  | .cReadA      => cReadA s
  | .cReadB      => cReadB s
  | .cWrite      => cWrite d s
  | .dStart      => dStart d s
  | .dSend i u   => dSend d s i u
  | .dFinish i   => dFinish s i
  | .dCrash i    => dCrash s i
  | .use u       => { s with inactive := s.inactive.filter (· != u) }
  | .breakSource => { s with logOk := false }

def run (d : Design) : State → List Action → State
  | s, []     => s
  | s, a :: t => run d (step d s a) t

/-- 初期状態。第1段階・TLA+ と同じ。前回（基準日0）の表が残ったまま、今日（基準日1）のサイクルを始める。
    会員0は利用を再開したので対象外、会員1・2は対象。 -/
def init : State :=
  { today := 1, users := [0, 1, 2], renewing := [0, 1, 2], inactive := [1, 2], logOk := true
    tA := { asOf := 0, rows := [0, 1] }
    tB := { asOf := 0, rows := [0] }
    tC := { asOf := 0, rows := [0] }
    cPc := .idle, cA := { asOf := 0, rows := [] }, cB := { asOf := 0, rows := [] }
    ds := [], sent := []
    rA := .notRun, rB := .notRun, rC := .notRun, rD := .notRun }

end RenewalNoticeFine
