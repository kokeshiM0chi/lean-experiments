import RenewalNoticeFine.Steps
/-!
# 細かいモデルで、対策版の安全制約を定理として書く → ビルドが失敗する

    lake build DetectSnapshot

第1段階では、対策版（`batchDSafe`）の SC1 は証明できた（`../../lean/RenewalNotice/SafeDesign.lean` の `safe_no_H1`）。
同じ確認を、細かいモデルの `snapshot` として書き、同じ形の定理を書く。
証明は `dSend` の箇所で止まり、ビルドは失敗する。
残ったゴールは、第2段階で TLA+ が見つけた反例と同じ状況を指している。
-/
namespace RenewalNoticeFine.Detect

open RenewalNoticeFine

/-- SC1：対策版のどの手順も、「送信記録が対象者宛てだけ」という性質を壊さない（と主張する）。
    送信が起きる場合に分かっているのは「u は D の一覧にいる（`hu`）」ことだけで、
    「u は今も対象者である」ことは言えないので、証明が止まる。 -/
theorem snapshot_step_preserves_sc1 (s : State) (a : Action) (h : SentOk s) :
    SentOk (step .snapshot s a) := by
  rcases step_sent .snapshot s a with hs | ⟨i, r, u, hr, hpc, hu, hskip, hs⟩
  · rw [SentOk, hs]; exact h
  · intro p hp
    rw [hs, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact h p hp
    · skip

/-- SC2：対策版のどの手順も、「同じ会員に2回送っていない」という性質を壊さない（と主張する）。
    送信が起きる場合に分かっているのは「u は D の一覧にいる」ことだけで、
    「u にはまだ送っていない」ことは言えないので、証明が止まる。 -/
theorem snapshot_step_preserves_sc2 (s : State) (a : Action) (h : SentNodup s) :
    SentNodup (step .snapshot s a) := by
  rcases step_sent .snapshot s a with hs | ⟨i, r, u, hr, hpc, hu, hskip, hs⟩
  · unfold SentNodup sentUsers; rw [hs]; exact h
  · unfold SentNodup sentUsers at *
    rw [hs, List.map_append]
    refine List.nodup_append.2 ⟨h, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb; subst hab
    skip

end RenewalNoticeFine.Detect
