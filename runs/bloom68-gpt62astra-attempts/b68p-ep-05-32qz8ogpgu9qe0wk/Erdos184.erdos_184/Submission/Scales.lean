import Submission.Stages

/-! Integer scales chosen sufficiently far up a fixed power sequence. -/
namespace EG184

theorem stageExists : StageExists := by
  intro b d hb
  let p (i : Fin (d+1)) : ℕ := b^(1000^(d-i.val))
  have hf : ∀ i, b ≤ p i := fun i => Nat.le_self_pow (pow_ne_zero _ (by decide)) b
  let s : Scales (d+1) b := {
    p := p, low := hf
    next := by
      intro i j h
      have hi := i.isLt; have hj := j.isLt
      have hd : d-i.val = (d-j.val)+1 := by omega
      dsimp [p]; rw [hd,pow_succ,pow_mul]
    last := by
      intro i h
      have : d-i.val = 0 := by omega
      simp [p,this] }
  refine ⟨d+1,s,by omega,?_⟩
  intro i hi
  have hx : d ≤ 1000^d := (Nat.lt_pow_self (a := 1000) (by decide)).le
  have hy : 1000^d ≤ b^(1000^d) := (Nat.lt_pow_self (a := b) (by omega)).le
  change d ≤ (p i)^1000000
  apply le_trans _ (Nat.le_self_pow (by decide) _)
  simpa [p,hi] using hx.trans hy

private lemma large_power_gap {x : ℕ} (hx : 2 ≤ x) : 2*x^20 ≤ x^1000 := calc
  _ ≤ x^20 * x := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hx
  _ = x^21 := (pow_succ x 20).symm
  _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem scaleSep : ScaleSep := by
  intro l b s hb i j hij
  have anti : Antitone s.p := by
    cases l with
    | zero => exact fun {i} => Fin.elim0 i
    | succ l =>
      apply Fin.antitone_iff_succ_le.mpr
      intro k
      rw [s.next k.castSucc k.succ rfl]
      exact Nat.le_self_pow (by decide) _
  let k : Fin l := ⟨j.val-1, by have := j.isLt; omega⟩
  have hij' : i.val < j.val := hij
  have hk : k.val + 1 = j.val := by dsimp [k]; omega
  have hik : i ≤ k := by change i.val ≤ j.val-1; omega
  exact (large_power_gap ((by omega : 2 ≤ b).trans (s.low j))).trans ((s.next k j hk) ▸ (anti hik))

end EG184
