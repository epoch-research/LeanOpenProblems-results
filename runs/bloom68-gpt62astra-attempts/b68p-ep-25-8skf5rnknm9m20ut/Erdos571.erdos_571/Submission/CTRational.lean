import Submission.CTBase
import Submission.CTRoute

/-! Negative continued fraction induction on the numerator of the excess.
Maintain the ratio of the two counts rather than prescribing a reduced
presentation. Thus the descent works without any coprimality hypothesis. -/
namespace E571.CT
open SimpleGraph
noncomputable section

def Realized (β : ℝ) : Prop := ∃ T : Template,
  0 < Fintype.card T.I ∧ 0 < Fintype.card T.E ∧
  (Fintype.card T.I : ℝ) = (1-β)*Fintype.card T.E ∧ T.Bounds β

private theorem zero_realized : Realized 0 := by
  refine ⟨seed, Fintype.card_pos_iff.mpr ⟨()⟩, Fintype.card_pos_iff.mpr ⟨()⟩, ?_, seed_bounds⟩
  rw [sub_zero,one_mul]; exact_mod_cast (Fintype.card_congr (show seed.I ≃ seed.E from Equiv.refl _))

private theorem next (ht : Transfer) (m : ℕ) {β : ℝ} (hb : 0 ≤ β) (hb' : β < 1) (h : Realized β) :
    Realized (1/((m:ℝ)+2-β)) := by
  obtain ⟨T,ha,he,hr,hu⟩ := h
  refine ⟨T.child m, ?_, ?_, ?_, T.child_bounds m ht hb hb' he hu⟩
  · rw [Template.card_child_I]; omega
  · rw [Template.card_child_E]; omega
  · rw [Template.card_child_I,Template.card_child_E]
    push_cast
    rw [hr]
    have hd : (m:ℝ)+2-β ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    field_simp; ring

theorem fraction (ht : Transfer) (p : ℕ) : ∀ q : ℕ, p < q → Realized ((p:ℝ)/q) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro q hpq
    by_cases hp : p = 0
    · subst p; simpa using zero_realized
    have hp' : 0 < p := Nat.pos_of_ne_zero hp
    let w := q-p-1
    let m := w/p
    let r := w%p+1
    have hr₀ : 0 < r := Nat.succ_pos _
    have hr : r ≤ p := Nat.succ_le_of_lt (Nat.mod_lt _ hp')
    have hq : q = (m+1)*p + r := by
      have hw : m*p+w%p = w := by simpa [m,Nat.mul_comm] using Nat.div_add_mod w p
      have hw' : w+p+1 = q := by dsimp [w]; omega
      dsimp only [r]; rw [Nat.add_mul,Nat.one_mul]; omega
    have hsmall : p-r < p := by omega
    have hβ : (0:ℝ) ≤ (↑(p-r):ℝ)/p := by positivity
    have hpR : (0:ℝ) < p := by exact_mod_cast hp'
    have hβ' : (↑(p-r):ℝ)/p < 1 := (div_lt_one hpR).mpr (by exact_mod_cast hsmall)
    have hchild := next ht m hβ hβ' (ih (p-r) hsmall p hsmall)
    have hq' : (q:ℝ) = ((m:ℝ)+1)*p+r := by exact_mod_cast hq
    have hd : (m:ℝ)+2-(↑(p-r):ℝ)/p = (q:ℝ)/p := by
      rw [Nat.cast_sub hr,hq']; field_simp; ring
    rwa [hd,one_div_div] at hchild

theorem rational (ht : Transfer) (x : ℚ) (h₀ : 0 ≤ x) (h₁ : x < 1) : Realized (x:ℝ) := by
  have hnum : (x.num.toNat:ℚ) = (x.num:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h₀)
  have hx : (x.num.toNat:ℚ)/x.den = x := by rw [hnum,Rat.num_div_den]
  have hd : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have hpq := (div_lt_one hd).mp (hx.trans_lt h₁)
  have hx' : (x:ℝ) = (x.num.toNat:ℝ)/x.den := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun y : ℚ ↦ (y:ℝ)) hx.symm
  rw [hx']; exact fraction ht _ _ (by exact_mod_cast hpq)

end
end E571.CT
