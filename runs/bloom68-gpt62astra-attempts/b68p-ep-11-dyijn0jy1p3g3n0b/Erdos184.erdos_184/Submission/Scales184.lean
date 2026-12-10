import Submission.EngineDefs
import Submission.Global184Graph
import Submission.Pools184
import Submission.Pack184
import Submission.Router184
import Submission.Labels184

/-!
# From integer scales to the uniform dense bound

Use the largest `s` with `s^1000 ≤ U.card`. At sufficiently large order this
single scale meets all the routing cutoffs. Below that order the same linear
budget suffices for single edges, regardless of the ambient vertex type.
-/

namespace EG184.Routing

universe u

set_option exponentiation.threshold 1001

/-- A coarse absolute cutoff suffices to absorb rounding up the base. -/
private theorem succ_pow_le {s : ℕ} (hs : 2^1000 ≤ s) : (s+1)^1000 ≤ s^1001 := by
  have h₁ : 1 ≤ s := (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))).trans hs
  calc
    (s+1)^1000 ≤ (s*2)^1000 := Nat.pow_le_pow_left
      (by simpa only [Nat.mul_two] using Nat.add_le_add_left h₁ s) _
    _ = s^1000 * 2^1000 := mul_pow ..
    _ ≤ s^1000 * s := Nat.mul_le_mul_left _ hs
    _ = s^1001 := (pow_succ s 1000).symm

/-- Since the core count is integral, it is already at most the rounded-down root. -/
private theorem count_le_scale {N t : ℕ} (ht : (t : ℝ) ≤ (N : ℝ)^(1/1000 : ℝ)) :
    t ≤ Nat.nthRoot 1000 N := by
  apply (Nat.le_nthRoot_iff (by decide)).2
  rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg t) (Nat.cast_nonneg N)
    (by norm_num : (0 : ℝ) < 1000), Real.rpow_ofNat] at ht
  rwa [← Nat.cast_pow, Nat.cast_le] at ht

private theorem scale_le_core_size {N s m : ℕ} (hN : s^1000 ≤ N)
    (hm : (N : ℝ)^(999/1000 : ℝ) ≤ (m : ℝ)) : s^999 ≤ m := by
  have hpow : (s : ℝ)^1000 ≤ (N : ℝ) := by exact_mod_cast hN
  have h := (Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 999/1000)).trans hm
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg s),
    show (↑(1000 : ℕ) : ℝ) * (999/1000) = 999 by norm_num, Real.rpow_ofNat] at h
  rwa [← Nat.cast_pow, Nat.cast_le] at h

/-- Single edges give the required linear cost when the support order is bounded. -/
private theorem singles_of_bounded_order {V : Type u} {E : Finset (Sym2 V)} {U : Finset V}
    (S : Finset V) {k : ℝ} (hEU : supported E U) (hU : (U.card : ℝ) ≤ k) :
    bound (incident E S) (k * U.card) := by
  classical
  let W := incident E S
  have hW : supported W U := Global.supported_sub hEU (Finset.filter_subset ..)
  have hc : W.card ≤ U.card * U.card := calc
    _ ≤ U.sym2.card := Finset.card_le_card fun e he ↦ Finset.mem_sym2_iff.mpr (hW e he)
    _ ≤ (U ×ˢ U).card := by rw [Finset.sym2_eq_image]; exact Finset.card_image_le
    _ = U.card * U.card := Finset.card_product ..
  apply Global.bound_mono (Global.bound_singles W)
  exact (show (W.card : ℝ) ≤ (U.card : ℝ) * U.card by exact_mod_cast hc).trans
    (mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _))

/-- A uniform prepared-case theorem at all sufficiently large integer scales
implies a uniform dense bound on every finite vertex type. The cutoff and
linear cost are chosen before the vertex type or the family of cores. -/
theorem dense_bound_of_prepared
    (prepared : ∃ K : ℝ, 0 ≤ K ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ∀ {V I : Type u} [Fintype V] [Fintype I], PreparedCase V I K s) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (V : Type u) [Fintype V], DenseBound V k := by
  classical
  obtain ⟨K, hK, s₀, prep⟩ := prepared
  obtain ⟨r₀, tests⟩ := exists_router_tests.{u,u}
  obtain ⟨l₀, labels⟩ := exists_labels.{u,u}
  let a : ℕ := max (2^1000) (max s₀ (max 10000 (max r₀ l₀)))
  let M := a^1000
  refine ⟨max K (M : ℝ), hK.trans (le_max_left ..), ?_⟩
  intro V _ E U A hp hEU hpair hgood hcount
  let C : A → Finset V := Subtype.val
  have hscope : scope C = A.biUnion id := by
    ext v
    simp [scope, C]
  rw [← hscope]
  by_cases hlarge : M ≤ U.card
  · let s := Nat.nthRoot 1000 U.card
    have ha : a ≤ s := (Nat.le_nthRoot_iff (by decide)).2 hlarge
    simp only [a, max_le_iff] at ha
    obtain ⟨hround, hs₀, hpool, hr, hl⟩ := ha
    have hlo : s^1000 ≤ U.card := Nat.pow_nthRoot_le (.inl (by decide))
    have hnext : U.card < (s+1)^1000 := Nat.lt_pow_nthRoot_add_one (by decide) _
    have hhi : U.card ≤ s^1001 := hnext.le.trans (succ_pow_le hround)
    have hI : Fintype.card A ≤ s^2 := by
      rw [Fintype.card_coe]
      exact (count_le_scale hcount).trans (Nat.le_pow (by decide))
    have hd : Pairwise fun i j ↦ Disjoint (C i) (C j) := Set.Pairwise.subtype _ _ hpair
    have hCU (i : A) : C i ⊆ U := (hgood i.val i.property).1
    have hsize (i : A) : s^999 ≤ (C i).card :=
      scale_le_core_size hlo (hgood i.val i.property).2.1
    obtain ⟨H, hH⟩ := exists_pools_of_large hpool U E C hhi hI hd hCU hsize hEU
      (fun i ↦ (hgood i.val i.property).2.2)
    obtain ⟨B, bad, hB⟩ := exists_packed ((by decide : 1 ≤ 10000).trans hpool) U E C hd hCU hp hEU
    obtain ⟨T, ht, hT, route⟩ := tests s hr U E C H hlo hhi hI hd hCU hsize hp hEU hH
    obtain ⟨lab, hports, hcolors⟩ := labels s hl U E C B bad T hlo hhi hI hCU hp hEU hB ht hT
    apply Global.bound_mono (prep s hs₀ U E C H B bad lab hlo hhi hI hd hCU hsize hp hEU
      hH hB hports (route lab hcolors))
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)
  · apply singles_of_bounded_order (scope C) hEU
    exact (Nat.cast_le.mpr (le_of_not_ge hlarge)).trans (le_max_right ..)

end EG184.Routing
