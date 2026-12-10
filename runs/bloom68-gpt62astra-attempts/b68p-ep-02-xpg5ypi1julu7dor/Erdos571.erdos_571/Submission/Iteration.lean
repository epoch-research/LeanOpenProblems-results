import Submission.Transfer

/-! # Generating all rational excesses over one

The graph for a given exponent will be selected *after* the number of strands is
chosen for its lower bound. The upper construction works for every such choice.
-/

namespace E571

/-- Parameters common to the whole family of single-graph candidates at excess `x`. -/
def Generated (x : ℝ) : Prop :=
  ∃ r a b : ℕ, 0 < a ∧ a ≤ b ∧ x = 1 - (a : ℝ) / b ∧
    ∀ t : ℕ, 0 < t → ∃ F : Pattern,
      Nonempty (Strands F t r a b) ∧ Upper F x ∧ Rigid F ∧ Nonempty F.E

theorem generated_zero : Generated 0 := by
  refine ⟨1,1,1,by decide,le_rfl,by norm_num,fun t ht ↦ ?_⟩
  exact ⟨starPat t, ⟨star_strands t⟩, star_upper t ht, star_rigid t ht, star_edge t ht⟩

/-- A two-hub lift with paths of `k` edges realizes the reciprocal step. -/
theorem Generated.step {x : ℝ} (h : Generated x) (k : ℕ) (hk : 0 < k) :
    Generated (1 / ((k : ℝ) + 1 - x)) := by
  obtain ⟨r,a,b,ha,hab,hx,h⟩ := h
  have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (ha.trans_le hab)
  have haR : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hx₁ : 0 ≤ x := by rw [hx]; exact sub_nonneg.mpr ((div_le_one hb).mpr (Nat.cast_le.mpr hab))
  have hx₂ : x < 1 := by rw [hx]; linarith [div_pos haR hb]
  let A := a + (k-1)*b
  let B := a + k*b
  have hAB : A+b = B := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [A,B,Nat.succ_mul,Nat.add_assoc]
  have hABR : (A : ℝ) + b = B := by exact_mod_cast hAB
  have hBR : (B : ℝ) = a + (k : ℝ)*b := by simp [B]
  have hB : 0 < (B : ℝ) := by rw [hBR]; positivity
  have hden : 0 < (k : ℝ)+1-x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨r+2,A,B,(by dsimp [A]; omega),(by omega),?_,?_⟩
  · calc
      1 / ((k : ℝ)+1-x) = (b : ℝ) / B := by
        apply (div_eq_div_iff hden.ne' hB.ne').mpr
        rw [hx, hBR]
        field_simp
        ring
      _ = 1 - (A : ℝ) / B := by
        field_simp
        linarith
  · intro t ht
    obtain ⟨F,⟨S⟩,hu,hr,he⟩ := h t ht
    exact ⟨liftPat F k hk, ⟨lift_strands S k hk⟩, upper_lift F k hk x hx₁ hx₂ hu hr,
      lift_rigid F k hk hr he, lift_edge F k hk he⟩

/-- Reverse the reciprocal step by Euclidean division of `q-1` by `p`.
The predecessor's numerator `u` is strictly smaller than `p`. -/
theorem generated_fraction (p q : ℕ) (hpq : p < q) : Generated ((p : ℝ) / q) := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases hp : p = 0
    · simpa [hp] using generated_zero
    have hp' := Nat.pos_of_ne_zero hp
    let k := (q-1) / p
    let m := (q-1) % p
    let u := p-1-m
    have hk : 0 < k := Nat.div_pos (by omega) hp'
    have hm : m < p := Nat.mod_lt _ hp'
    have hu : u < p := by dsimp only [u]; omega
    have hdecomp : p*k + m = q-1 := Nat.div_add_mod _ _
    have hsum : (k+1)*p = q+u := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k p]
      dsimp only [u]; omega
    have hsR : ((k : ℝ)+1)*p = q+u := by exact_mod_cast hsum
    have hy := (ih u hu p hu).step k hk
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hden : (k : ℝ)+1-(u : ℝ)/p = (q : ℝ)/p := by
      field_simp
      linarith
    simpa only [hden,one_div_div] using hy

/-- In particular this arithmetic construction applies to the exact rational
input, without rounding or selecting the graph as a function of the host size. -/
theorem generated_rat (x : ℚ) (hx : 0 ≤ x) (hx' : x < 1) : Generated (x : ℝ) := by
  have hnum := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have hnumR : (x.num.toNat : ℝ) = (x.num : ℝ) := by exact_mod_cast hnum
  have hd : (0 : ℝ) < x.den := Nat.cast_pos.mpr x.den_pos
  have h : (x : ℝ) = (x.num.toNat : ℝ) / x.den := by rw [hnumR, Rat.cast_def]
  have hxR : (x : ℝ) < 1 := by exact_mod_cast hx'
  rw [h, div_lt_one hd] at hxR
  rw [h]
  exact generated_fraction _ _ (by exact_mod_cast hxR)

end E571
