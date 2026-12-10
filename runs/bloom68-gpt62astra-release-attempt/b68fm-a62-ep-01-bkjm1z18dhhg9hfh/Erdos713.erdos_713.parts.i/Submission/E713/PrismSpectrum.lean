import Submission.E713.PrismTraceDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos713Partial.Prism
open Matrix

private theorem ps_hermitian {X E : Type} (g : SymArcs X E) : g.mat.IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  apply IsSymm.ext
  intro x y
  let flip (u v : X) (a : {e // g.src e = u ∧ g.dst e = v}) :
      {e // g.src e = v ∧ g.dst e = u} :=
    ⟨g.rev a.1, (g.src_rev _).trans a.2.2, (g.dst_rev _).trans a.2.1⟩
  exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr
    (Equiv.mk (flip y x) (flip x y) (fun a ↦ Subtype.ext (g.rev_rev a.1))
      (fun a ↦ Subtype.ext (g.rev_rev a.1))))

/-- Summing the multiplicities counts each indexed arc once. -/
private theorem ps_sum_mat {X E : Type} [Fintype X] [Fintype E] (g : SymArcs X E) :
    (∑ x, ∑ y, g.mat x y) = (Nat.card E : ℝ) := by
  classical
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv fun e : E ↦ (g.src e, g.dst e))
  rw [Nat.card_sigma, Fintype.sum_prod_type] at h
  simpa only [SymArcs.mat, num, Prod.mk.injEq, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) h

section Spectral
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}

private theorem ps_trace_pow (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, hA.eigenvalues i ^ k := by
  conv_lhs =>
    rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  rfl

/-- Hölder on the eigenvalue list, with conjugate exponents 32 and 32/31. -/
private theorem ps_interpolate (hA : A.IsHermitian) :
    (A ^ 62).trace ≤ (Nat.card X : ℝ) ^ (1/32 : ℝ) * (A ^ 64).trace ^ (31/32 : ℝ) := by
  have hpq : Real.HolderConjugate 32 (32/31) := Real.holderConjugate_iff.mpr (by norm_num)
  have hp (t : ℝ) : (t ^ 62) ^ (32/31 : ℝ) = t ^ 64 := by
    rw [show t ^ 62 = (t ^ 2) ^ 31 by ring, ← Real.rpow_natCast_mul (sq_nonneg t)]
    norm_num
    ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := fun _ : X ↦ (1 : ℝ))
    (g := fun i ↦ hA.eigenvalues i ^ 62) hpq (fun _ _ ↦ zero_le_one) (fun i _ ↦ by positivity)
  rw [ps_trace_pow hA 62, ps_trace_pow hA 64]
  simpa [hp, Nat.card_eq_fintype_card, show (1 : ℝ) / (32/31) = 31/32 by norm_num] using h

/-- Rayleigh bound on the all-ones vector: if all eigenvalues are at most `t`,
then the sum of all entries is at most `t` times the number of vertices. -/
private theorem ps_sum_le (hA : A.IsHermitian) {t : ℝ} (ht : ∀ i, hA.eigenvalues i ≤ t) :
    (∑ x, ∑ y, A x y) ≤ t * (Nat.card X : ℝ) := by
  let e := Unitary.conjStarAlgAut ℝ (Matrix X X ℝ) hA.eigenvectorUnitary
  have heig : A = e (diagonal hA.eigenvalues) := hA.spectral_theorem
  have hdiag : (t • (1 : Matrix X X ℝ) - diagonal hA.eigenvalues).PosSemidef := by
    have hscalar : t • (1 : Matrix X X ℝ) = diagonal (fun _ ↦ t) := by
      change t • diagonal (1 : X → ℝ) = _
      rw [← diagonal_smul]; congr 1; ext; simp
    rw [hscalar, diagonal_sub, posSemidef_diagonal_iff]
    exact fun i ↦ sub_nonneg.mpr (ht i)
  have hshift : (t • (1 : Matrix X X ℝ) - A).PosSemidef := by
    have he : e (t • 1 - diagonal hA.eigenvalues) = t • 1 - A := by
      rw [map_sub, map_smul, map_one, ← heig]
    rw [← he]
    exact hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix X X ℝ)
  have h := hshift.dotProduct_mulVec_nonneg (1 : X → ℝ)
  rw [star_one, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul] at h
  simpa [dotProduct, mulVec, Nat.card_eq_fintype_card] using sub_nonneg.mp h

end Spectral

/-- Each eigenvalue is at most the 64th root of the even trace moment.
The all-ones Rayleigh bound therefore controls the average degree. -/
private theorem ps_degree_moment {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
    (g : SymArcs X E) (hN : 0 < (Nat.card X : ℝ)) :
    ((Nat.card E : ℝ) / (Nat.card X : ℝ)) ^ 64 ≤ (g.mat ^ 64).trace := by
  let hA := ps_hermitian g
  let H := (g.mat ^ 64).trace
  have hsum : H = ∑ i, hA.eigenvalues i ^ 64 := ps_trace_pow hA 64
  have hH : 0 ≤ H := hsum ▸ Finset.sum_nonneg (fun i _ ↦ by positivity)
  let t := H ^ (1/64 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hH _
  have hroot : t ^ 64 = H := by
    dsimp only [t]; rw [← Real.rpow_mul_natCast hH]; norm_num
  have hEig (i : X) : hA.eigenvalues i ≤ t := by
    apply le_of_pow_le_pow_left₀ (n := 64) (by decide) ht
    rw [hroot, hsum]
    exact Finset.single_le_sum (f := fun j ↦ hA.eigenvalues j ^ 64)
      (fun j _ ↦ (by decide : Even 64).pow_nonneg (hA.eigenvalues j)) (Finset.mem_univ i)
  have hs := ps_sum_le hA hEig
  rw [ps_sum_mat] at hs
  exact (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hN).mpr hs) 64).trans hroot.le

/-- The trace-failure constant `C` gives the average-degree bound with constant `4 C`. -/
theorem walkBound_of_traceFail (h : TraceFail) : WalkBound := by
  classical
  obtain ⟨C, hC, hfail⟩ := h
  refine ⟨4 * C, by positivity, ?_⟩
  intro X E _ _ g b D c hb hX hdeg hreg hn
  let N : ℝ := Nat.card X
  have hN : 0 < N := Nat.cast_pos.mpr hX
  by_cases he : Nat.card E = 0
  · rw [he, Nat.cast_zero]; positivity
  let d := (Nat.card E : ℝ) / N
  have hd : 0 < d := div_pos (by exact_mod_cast Nat.pos_of_ne_zero he) hN
  have hD : (D : ℝ) ≤ 4 * d := by
    dsimp only [d]; rw [← mul_div_assoc]; exact (le_div_iff₀ hN).mpr hreg
  let H := (g.mat ^ 64).trace
  have hlo : d ^ 64 ≤ H := ps_degree_moment g hN
  have hH : 0 < H := (pow_pos hd 64).trans_le hlo
  have hF : H ≤ C * b * D * (g.mat ^ 62).trace := hfail g c hdeg hn
  have hI : (g.mat ^ 62).trace ≤ N ^ (1/32 : ℝ) * H ^ (31/32 : ℝ) :=
    ps_interpolate (ps_hermitian g)
  have hu : H ^ (1/32 : ℝ) ≤ C * b * D * N ^ (1/32 : ℝ) := by
    apply le_of_mul_le_mul_right (a := H ^ (31/32 : ℝ)) _ (Real.rpow_pos_of_pos hH _)
    calc
      _ = H := by rw [← Real.rpow_add hH]; norm_num
      _ ≤ _ := hF
      _ ≤ C * b * D * (N ^ (1/32 : ℝ) * H ^ (31/32 : ℝ)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _ = _ := by ring
  have hdBound : d ≤ 4 * C * b * N ^ (1/32 : ℝ) := by
    apply le_of_mul_le_mul_right _ hd
    calc
      d * d = (d ^ 64) ^ (1/32 : ℝ) := by rw [← Real.rpow_natCast_mul hd.le]; norm_num [pow_two]
      _ ≤ H ^ (1/32 : ℝ) := Real.rpow_le_rpow (by positivity) hlo (by norm_num)
      _ ≤ _ := hu
      _ ≤ C * b * (4 * d) * N ^ (1/32 : ℝ) := by gcongr
      _ = _ := by ring
  change (Nat.card E : ℝ) ≤ 4 * C * b * N ^ (1 + 1/32 : ℝ)
  rw [add_comm (1 : ℝ) (1/32), Real.rpow_add_one hN.ne', ← mul_assoc]
  exact (div_le_iff₀ hN).mp hdBound

end Erdos713Partial.Prism
