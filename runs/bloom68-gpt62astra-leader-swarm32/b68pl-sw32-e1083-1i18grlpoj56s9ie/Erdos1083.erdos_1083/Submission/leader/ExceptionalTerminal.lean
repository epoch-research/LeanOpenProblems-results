import Submission.KummerDegreeLower

/-!
# A finite-scale bound on an exceptional terminal component

A family of `j - 1` independent light parameters gives a simplex of that dimension
in weighted degree `D`. Lifting the *whole* off-branch locus multiplies this simplex
by the Kummer index, at the explicit cost `∑ i, (w i - 1)`. Test the upstairs Hilbert
upper bound at that single degree. No finiteness over the light parameter field, or
extra parameter of heavy weight, is needed.
-/

namespace Erdos1083.ExceptionalTerminal

noncomputable section

open MvPolynomial Module KummerPieces

/-- Constant in the exceptional terminal charge, independent of the scale and the prime. -/
def coeff (j hiddenN : ℕ) : ℕ := (j - 1).factorial * (hiddenN + 2) ^ j

/-- A single ambient constant works for every smaller component dimension and hidden count. -/
theorem coeff_mono {j d h H : ℕ} (hj : j ≤ d) (hh : h ≤ H) : coeff j h ≤ coeff d H :=
  Nat.mul_le_mul (Nat.factorial_le (Nat.sub_le_sub_right hj 1))
    ((Nat.pow_le_pow_left (Nat.add_le_add_right hh 2) j).trans
      (Nat.pow_le_pow_right (by omega : 0 < H + 2) hj))

private theorem pow_le_factorial_mul_simplex (t r : ℕ) :
    t ^ r ≤ r.factorial * (t + r).choose r := calc
  t ^ r ≤ (t + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ t) r
  _ ≤ (t + 1).ascFactorial r := Nat.pow_succ_le_ascFactorial _ _
  _ = _ := Nat.ascFactorial_eq_factorial_mul_choose _ _

section Prime

variable {k σ τ L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Fintype σ] [Fintype τ]
variable [Field L] [Algebra k L] (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
variable [Algebra (MvPolynomial σ k ⧸ I) L] [IsScalarTower k (MvPolynomial σ k ⧸ I) L]
variable (w : σ → ℕ) (hIw : ∀ i, w i ≠ 1 → X i ∉ I)
variable (b : τ → MvPolynomial σ k) (hb : ∀ a, (lift w (b a)).totalDegree ≤ 1)
variable (hu : AlgebraicIndependent k (fun a => genericEval (L := L) I (b a)))

include hIw hb hu

/-- A simplex of independent light parameters in the full power preimage, with the
exact residual degree offset. The singleton generic vector is the constant `1`. -/
theorem lift_simplex_lower (t : ℕ) :
    (∏ i, w i) * (t + Fintype.card τ).choose (Fintype.card τ) ≤
      finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom))
        (t + ∑ i, (w i - 1))) := by
  classical
  by_cases hzero : ∏ i, w i = 0
  · simp [hzero]
  have hw (i : σ) : 0 < w i :=
    Nat.pos_of_ne_zero fun hi => hzero (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let ψ := genericEval (L := L) I
  let Y := zeroLocus k I ∩ {y | offBranch w y}
  have hker : RingHom.ker (evalSet Y).toRingHom ≤ RingHom.ker ψ.toRingHom := by
    rw [show RingHom.ker (evalSet Y).toRingHom = I from ker_offBranch_locus I w hIw]
    intro p hp
    change algebraMap (MvPolynomial σ k ⧸ I) L (Ideal.Quotient.mk I p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have hs := choose_weighted_slice_lower (F := L) ψ Y hker w hw b hb (fun a => ψ (b a)) hu
    (fun _ => rfl) (fun _ : Unit => (1 : MvPolynomial σ k)) 0 t (fun _ => by simp)
    (linearIndependent_unique_iff.mpr (by simp))
  rw [Nat.zero_add, Fintype.card_unit, one_mul] at hs
  have hs' : (t + Fintype.card τ).choose (Fintype.card τ) ≤
      finrank k (weightedValues Y w 0 t) := by
    simpa only [Nat.add_comm t (Fintype.card τ),
      Nat.choose_symm_add (a := Fintype.card τ) (b := t)] using hs
  rw [zeroLocus_map_lift]
  exact (Nat.mul_le_mul_left _ hs').trans
    ((mul_finrank_weighted_le_lift_offBranch Y w hw (fun _ hy => hy.2) t).trans
      (finrank_ordinaryValues_mono (Set.preimage_mono (Set.inter_subset_left (s := zeroLocus k I))) _))

variable {j D hiddenN dκ : ℕ}
variable (hcard : Fintype.card τ = j - 1) (hD : 1 ≤ D)
variable (hoff : ∑ i, (w i - 1) ≤ hiddenN * D)

include hcard hD hoff

/-- Single-degree form of the exceptional estimate. The only Hilbert upper needed is
at the explicitly displayed scale, not a leading-coefficient or eventual bound. -/
theorem finite_scale_at
    (hκD : finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom))
      (D + ∑ i, (w i - 1))) ≤ dκ * ((D + ∑ i, (w i - 1)) + j).choose j) :
    (∏ i, w i) * D ^ (j - 1) ≤ coeff j hiddenN * dκ * D ^ j := by
  let s := ∑ i, (w i - 1)
  have hchoose : (∏ i, w i) * (D + (j - 1)).choose (j - 1) ≤ dκ * (D + s + j).choose j := by
    rw [← hcard]
    exact (lift_simplex_lower I w hIw b hb hu D).trans hκD
  have hscale : D + s + 1 ≤ (hiddenN + 2) * D := by
    change s ≤ hiddenN * D at hoff
    rw [Nat.add_mul, Nat.two_mul]
    omega
  have hupp := (Nat.choose_add_le_add_one_pow (D + s) j).trans (Nat.pow_le_pow_left hscale j)
  calc
    _ ≤ (∏ i, w i) * ((j - 1).factorial * (D + (j - 1)).choose (j - 1)) :=
      Nat.mul_le_mul_left _ (pow_le_factorial_mul_simplex _ _)
    _ = (j - 1).factorial * ((∏ i, w i) * (D + (j - 1)).choose (j - 1)) := mul_left_comm ..
    _ ≤ (j - 1).factorial * (dκ * ((hiddenN + 2) * D) ^ j) :=
      Nat.mul_le_mul_left _ (hchoose.trans (Nat.mul_le_mul_left dκ hupp))
    _ = coeff j hiddenN * dκ * D ^ j := by unfold coeff; rw [mul_pow]; ac_rfl

variable (hκup : ∀ t : ℕ, finrank k (ordinaryValues (zeroLocus k (I.map (lift w).toRingHom)) t) ≤
  dκ * (t + j).choose j)
include hκup

/-- The full Kummer index times `D ^ (j - 1)` is affordable at scale `D` on an
exceptional prime with the usual all-degrees upstairs Hilbert bound. -/
theorem finite_scale :
    (∏ i, w i) * D ^ (j - 1) ≤ coeff j hiddenN * dκ * D ^ j :=
  finite_scale_at I w hIw b hb hu hcard hD hoff (hκup _)

/-- Terminal budget with an arbitrary per-label charge `toll`: typically `1` for
points or `D` for rays. `bag` may be any owned sub-bag, not just the full sample. -/
theorem occupancy {bag mult toll : ℕ} (hbag : bag * toll ≤ mult * D ^ (j - 1)) :
    (∏ i, w i) * toll * bag ≤ mult * coeff j hiddenN * dκ * D ^ j := calc
  _ = (∏ i, w i) * (bag * toll) := by ac_rfl
  _ ≤ (∏ i, w i) * (mult * D ^ (j - 1)) := Nat.mul_le_mul_left _ hbag
  _ = mult * ((∏ i, w i) * D ^ (j - 1)) := mul_left_comm ..
  _ ≤ mult * (coeff j hiddenN * dκ * D ^ j) :=
    Nat.mul_le_mul_left _ (finite_scale I w hIw b hb hu hcard hD hoff hκup)
  _ = _ := by ac_rfl

/-- Exceptional point charge, with no `D` per label. -/
theorem point_occupancy {bag mult : ℕ} (hbag : bag ≤ mult * D ^ (j - 1)) :
    (∏ i, w i) * bag ≤ mult * coeff j hiddenN * dκ * D ^ j := by
  simpa only [mul_one] using occupancy I w hIw b hb hu hcard hD hoff hκup
    (toll := 1) (bag := bag) (mult := mult) (by simpa only [mul_one] using hbag)

/-- Exceptional ray charge, reserving `D` per label. -/
theorem ray_occupancy {bag mult : ℕ} (hbag : bag * D ≤ mult * D ^ (j - 1)) :
    (∏ i, w i) * D * bag ≤ mult * coeff j hiddenN * dκ * D ^ j :=
  occupancy I w hIw b hb hu hcard hD hoff hκup hbag

end Prime

end

end Erdos1083.ExceptionalTerminal
