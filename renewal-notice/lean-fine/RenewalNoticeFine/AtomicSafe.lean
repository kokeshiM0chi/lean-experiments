import RenewalNoticeFine.Steps
/-!
# 直した設計（送信のたびに確認）の安全性

送信のたびに、その瞬間に「送信済みでないか」「今も対象者か」を確かめる設計（`atomic`）は、
細かいモデルの上で、次の2つを満たす。

* SC1（H1 が起きない）：どんな実行順でも、対象外の会員に送らない
* SC2（H2 が起きない）：どんな実行順でも、同じ会員に2回送らない

「どんな実行順でも」には、次のすべてが含まれる。

* 実行順の長さに上限がない
* D の同時実行の数に上限がない（`dStart` は何回でも起こせる）
* 会員の数に上限がない（証明は `init` に限らず、条件を満たす任意の状態から成り立つ）
* D の送信の最中に、会員の利用再開・他の D・他のバッチが、いつ割り込んでもよい

TLA+（TLC）は、会員3人・D の同時実行2つの範囲でしか確かめていなかった。ここで、その上限がなくなる。
-/
namespace RenewalNoticeFine

/-- atomic が飛ばさずに送るのは、送信済みでなく、今も対象者の会員だけ。 -/
theorem atomic_sends_only_fresh_targets (s : State) (u : User)
    (h : skipNow .atomic s u = false) :
    u ∉ sentUsers s ∧ s.isTarget u = true := by
  simp [skipNow] at h
  exact ⟨by simpa using h.1, h.2⟩

/-! ## SC1：対象外の会員に送らない -/

theorem atomic_step_sentOk (s : State) (a : Action) (h : SentOk s) :
    SentOk (step .atomic s a) := by
  rcases step_sent .atomic s a with hs | ⟨i, r, u, -, -, -, hskip, hs⟩
  · rw [SentOk, hs]; exact h
  · intro p hp
    rw [hs, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact h p hp
    · exact (atomic_sends_only_fresh_targets s u hskip).2

theorem atomic_no_H1 (t : List Action) (s : State) (h : SentOk s) :
    SentOk (run .atomic s t) := by
  induction t generalizing s with
  | nil => exact h
  | cons a t ih => exact ih _ (atomic_step_sentOk s a h)

/-- どんな実行順でも、SC1 が成り立つ。 -/
theorem atomic_sc1 (t : List Action) : sc1 (run .atomic init t) = true :=
  (sc1_iff _).2 (atomic_no_H1 t init (by simp [SentOk, init]))

/-! ## SC2：同じ会員に2回送らない -/

theorem atomic_step_sentNodup (s : State) (a : Action) (h : SentNodup s) :
    SentNodup (step .atomic s a) := by
  rcases step_sent .atomic s a with hs | ⟨i, r, u, -, -, -, hskip, hs⟩
  · unfold SentNodup sentUsers; rw [hs]; exact h
  · have hu := (atomic_sends_only_fresh_targets s u hskip).1
    unfold SentNodup sentUsers at *
    rw [hs, List.map_append]
    refine List.nodup_append.2 ⟨h, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb; subst hab
    exact hu ha

theorem atomic_no_H2 (t : List Action) (s : State) (h : SentNodup s) :
    SentNodup (run .atomic s t) := by
  induction t generalizing s with
  | nil => exact h
  | cons a t ih => exact ih _ (atomic_step_sentNodup s a h)

/-- どんな実行順でも、SC2 が成り立つ。 -/
theorem atomic_sc2 (t : List Action) : sc2 (run .atomic init t) = true :=
  (sc2_iff _).2 (atomic_no_H2 t init (by simp [SentNodup, sentUsers, init]))

end RenewalNoticeFine
