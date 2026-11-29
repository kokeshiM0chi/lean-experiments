import RenewalNoticeFine.Safety
/-!
# 送信記録が変わるのは、`dSend` で1通送るときだけ

どの設計でも、送信記録 `sent` を変える手順は `dSend` だけで、変えるときは1通を末尾に足す。
安全制約 SC1・SC2 は送信記録だけで決まるので、この補題があれば、
`dSend` の1通についてだけ考えれば済む。
-/
namespace RenewalNoticeFine

/-- どの設計でも、1ステップで送信記録は「変わらない」か「1通だけ末尾に足される」。
    足されるのは、実行中の D の一覧にいる会員 u で、その設計が送信時に飛ばさなかった場合。 -/
theorem step_sent (d : Design) (s : State) (a : Action) :
    (step d s a).sent = s.sent ∨
    ∃ (i : Nat) (r : DRun) (u : User), s.ds[i]? = some r ∧ r.pc = .sending ∧ u ∈ r.queue ∧ skipNow d s u = false ∧
      (step d s a).sent = s.sent ++ [(u, s.isTarget u)] := by
  cases a with
  | runA => left; rfl
  | runB => left; rfl
  | cReadA => left; simp only [step, cReadA]; split <;> rfl
  | cReadB => left; simp only [step, cReadB]; split <;> rfl
  | cWrite => left; simp only [step, cWrite]; split <;> (try split) <;> rfl
  | dStart => left; simp only [step, dStart]; split <;> rfl
  | dSend i u =>
    simp only [step, dSend]
    split
    · rename_i r hr
      split
      · rename_i hc
        split
        · left; rfl
        · rename_i hskip
          right
          exact ⟨i, r, u, hr, hc.1, hc.2, by simpa using hskip, rfl⟩
      · left; rfl
    · left; rfl
  | dFinish i => left; simp only [step, dFinish]; split <;> (try split) <;> rfl
  | dCrash i => left; simp only [step, dCrash]; split <;> (try split) <;> rfl
  | use _ => left; rfl
  | breakSource => left; rfl

end RenewalNoticeFine
