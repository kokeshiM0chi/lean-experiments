import RenewalNoticeFine.Safety
/-!
# TLA+ が見つけた反例を、Lean で確かめる

第2段階で TLC が出した反例を、このモデルの制御動作の列に直し、`decide` で確かめる。
TLA+ のモデルと Lean のモデルは別々に書いたものなので、
同じ反例が Lean でも再現することで、2つのモデルが同じ状況を表していることを確かめる。

D の実行には番号が付く。最初に `dStart` した D が 0 番、次が 1 番である。
TLA+ の D① が 0 番、D② が 1 番にあたる。
-/
namespace RenewalNoticeFine

/-- A・B・C が今日の表を作る（ここまでは正常）。tC = [1, 2] になる。 -/
def setupToday : List Action := [.runA, .runB, .cReadA, .cReadB, .cWrite]

/-! ## 第1段階のビルドエラーにあたる反例（対策なし版） -/

/-- 第1段階の `[.runD]`：前回の tC に残っていた会員0に送る。TLA+ の `naive` SC1 の反例と同じ。 -/
def traceStaleTC : List Action := [.dStart, .dSend 0 0]

theorem naive_H1_staleTC : sc1 (run .naive init traceStaleTC) = false := by decide

/-- 第1段階の `[.runD, .runD]`：D が2つ動き、会員0に2回送る。TLA+ の `naive` SC2 の反例と同じ。 -/
def traceRerun : List Action := [.dStart, .dStart, .dSend 0 0, .dSend 1 0]

theorem naive_H2_rerun : sc2 (run .naive init traceRerun) = false := by decide

/-- C が tB を読んだ後に B が tB を書き換え、誰にも送らないまま全ジョブが正常になる。
    TLA+ の `naive` SC3 の反例と同じ。第1段階のモデルでは C が1ステップなので表せなかった。 -/
def traceReadBeforeB : List Action := [.runA, .cReadA, .cReadB, .runB, .cWrite, .dStart, .dFinish 0]

theorem naive_H3_readBeforeB : sc3 (run .naive init traceReadBeforeB) = false := by decide

/-! ## 対策版（開始時に1回だけ確認）の反例：第1段階のモデルでは表せなかったもの -/

/-- 送信中の D に、もう1つの D が重なる。どちらも開始時には誰にも送っていないので、同じ一覧を作る。
    TLA+ の `snapshot` SC2 の反例と同じ。 -/
def traceOverlap : List Action := setupToday ++ [.dStart, .dStart, .dSend 0 1, .dSend 1 1]

theorem snapshot_H2_overlap : sc2 (run .snapshot init traceOverlap) = false := by decide

/-- D が一覧を作った後、送る前に会員1が利用を再開する。D は一覧どおり会員1に送る。
    TLA+ の `snapshot` SC1 の反例と同じ。 -/
def traceUseDuringSend : List Action := setupToday ++ [.dStart, .use 1, .dSend 0 1]

theorem snapshot_H1_useDuringSend : sc1 (run .snapshot init traceUseDuringSend) = false := by decide

/-- 対策版は、細かいモデルでは安全ではない。 -/
theorem snapshot_unsafe :
    ¬ (∀ t : List Action, sc1 (run .snapshot init t) = true) ∧
    ¬ (∀ t : List Action, sc2 (run .snapshot init t) = true) := by
  constructor
  · intro h; exact absurd (h traceUseDuringSend) (by decide)
  · intro h; exact absurd (h traceOverlap) (by decide)

/-! ## 直した設計（送信のたびに確認）では、同じ実行順でも破れない -/

theorem atomic_survives_counterexamples :
    sc2 (run .atomic init traceOverlap) = true ∧
    sc1 (run .atomic init traceUseDuringSend) = true := by decide

end RenewalNoticeFine
