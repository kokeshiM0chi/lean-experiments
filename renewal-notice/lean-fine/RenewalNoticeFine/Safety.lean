import RenewalNoticeFine.Model
/-!
# 安全制約（第1段階と同じ）

守るべきこと（安全制約）は、第1段階（`../lean/RenewalNotice/Safety.lean`）から変えていない。
変えたのは、システムがどう動くか（モデル）だけである。

| 安全制約 | 内容 | 破れたときのハザード |
|---|---|---|
| `sc1` | 送った通知は、すべて送った時点で本当の対象者宛て | H1：対象外の会員に送る |
| `sc2` | 同じ会員に2回送っていない | H2：重複して送る |
| `sc3` | 全ジョブが正常終了したなら、対象者全員に送った | H3：対象者に届かない |
-/
namespace RenewalNoticeFine

def nodupB : List User → Bool
  | []      => true
  | x :: xs => !xs.contains x && nodupB xs

def sc1 (s : State) : Bool := s.sent.all (fun p => p.2)

def sc2 (s : State) : Bool := nodupB (sentUsers s)

def allOk (s : State) : Bool :=
  s.rA == .ok && s.rB == .ok && s.rC == .ok && s.rD == .ok

def sc3 (s : State) : Bool :=
  !allOk s || s.users.all (fun u => !s.isTarget u || (sentUsers s).contains u)

/-! ## 証明で使う形（Prop） -/

/-- SC1 の命題版：送信記録はすべて、送った時点で本当の対象者宛て。 -/
def SentOk (s : State) : Prop := ∀ p ∈ s.sent, p.2 = true

/-- SC2 の命題版：送った会員に重複がない。 -/
def SentNodup (s : State) : Prop := (sentUsers s).Nodup

theorem nodupB_iff (l : List User) : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons x xs ih => simp [nodupB, ih]

theorem sc1_iff (s : State) : sc1 s = true ↔ SentOk s := by
  simp [sc1, SentOk]

theorem sc2_iff (s : State) : sc2 s = true ↔ SentNodup s := by
  simp [sc2, SentNodup, nodupB_iff]

end RenewalNoticeFine
