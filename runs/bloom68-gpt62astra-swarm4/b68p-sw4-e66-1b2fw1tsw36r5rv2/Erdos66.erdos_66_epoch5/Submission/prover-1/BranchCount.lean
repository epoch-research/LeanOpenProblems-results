import FormalConjecturesUtil

/-! # Counting collisions along a common pencil -/

namespace Erdos66.Branch

/-- A uniform collision bound along nonzero directions through `C` bounds the size of any
family of colliding pairs centered at `C` whose differences are proportional to their
distinct nonzero scalar labels. -/
theorem count_colliding_pencils {r d E : ℕ} [Fact r.Prime] {ι : Type*} (hr : 2 < r)
    (J : Finset ι) (c : ι → ZMod r) (C : Fin d → ZMod r)
    (A B : ι → Fin d → ZMod r) (g : (Fin d → ZMod r) → ZMod r)
    (hc : Set.InjOn c ↑J)
    (hpairs : ∀ i ∈ J, c i ≠ 0 ∧ A i ≠ B i ∧ A i + B i = (2 : ZMod r) • C ∧
      g (A i) = g (B i))
    (hprop : ∀ i ∈ J, ∀ j ∈ J, c j • (A i - B i) = c i • (A j - B j))
    (hbound : ∀ W : Fin d → ZMod r, W ≠ 0 →
      (Finset.univ.filter fun s : ZMod r ↦ g (C + s • W) = g (C - s • W)).card ≤ E) :
    J.card ≤ E := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have h2 : (2 : ZMod r) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 2 r).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hr)
  obtain ⟨hc₀, hne₀, _, _⟩ := hpairs i₀ hi₀
  have hden : 2 * c i₀ ≠ 0 := mul_ne_zero h2 hc₀
  let W := (2 * c i₀)⁻¹ • (A i₀ - B i₀)
  have hW : W ≠ 0 := smul_ne_zero (inv_ne_zero hden) (sub_ne_zero.mpr hne₀)
  have hbase : (2 * c i₀) • W = A i₀ - B i₀ := smul_inv_smul₀ hden _
  have endpoints (i : ι) (hi : i ∈ J) : A i = C + c i • W ∧ B i = C - c i • W := by
    have hsum := (hpairs i hi).2.2.1
    have hdiff : A i - B i = (2 : ZMod r) • (c i • W) := by
      apply (smul_right_inj hc₀).mp
      rw [hprop i hi i₀ hi₀, ← hbase]
      simp only [← mul_smul, mul_left_comm, mul_comm]
    constructor <;> apply (smul_right_inj h2).mp
    · rw [smul_add, ← hsum, ← hdiff, two_smul]
      abel
    · rw [smul_sub, ← hsum, ← hdiff, two_smul]
      abel
  refine (Finset.card_le_card_of_injOn c ?_ hc).trans (hbound W hW)
  intro i hi
  obtain ⟨ha, hb⟩ := endpoints i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa only [← ha, ← hb] using (hpairs i hi).2.2.2⟩

end Erdos66.Branch
