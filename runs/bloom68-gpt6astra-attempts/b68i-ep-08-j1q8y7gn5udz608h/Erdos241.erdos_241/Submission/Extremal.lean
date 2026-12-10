import FormalConjecturesUtil
import Submission.BoseChowla

/-!
# Elementary extremal bounds for strong B₃ sets

The maximum used here is definitionally the specialization `Erdos241.f N 3`
in `Submission.Spec`.  This module is independent of both conjecture placeholders.
The finite-field construction gives the lower bound at every prime power; the
counting bound and the frequent lower estimate do not settle the asymptotic.
-/

open Filter Finset
open scoped Asymptotics

namespace Erdos241.Extremal

open BoseChowla

/-- The maximum size of a strong B₃ subset of `{1, …, N}`. -/
noncomputable def maxCard (N : ℕ) : ℕ :=
  open scoped Classical in
  ((Icc 1 N).powerset.filter StrongB3).sup card

lemma card_le_maxCard {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 N) (hB : StrongB3 A) : A.card ≤ maxCard N := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hB⟩)

lemma maxCard_attained (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ StrongB3 A ∧ maxCard N = A.card := by
  classical
  let candidates := (Icc 1 N).powerset.filter StrongB3
  have hempty : StrongB3 ∅ := by
    intro m₁ m₂ _ _ h₁ h₂ _
    have hzero (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ (∅ : Finset ℕ)) : m = 0 := by
      apply Multiset.eq_zero_iff_forall_notMem.mpr
      intro x hx
      simpa using hm x hx
    exact (hzero m₁ h₁).trans (hzero m₂ h₂).symm
  have hnonempty : candidates.Nonempty := by
    exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (empty_subset _), hempty⟩⟩
  obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup candidates hnonempty Finset.card
  have hmem := Finset.mem_filter.mp hA
  exact ⟨A, Finset.mem_powerset.mp hmem.1, hmem.2, hcard⟩

lemma maxCard_mono : Monotone maxCard := by
  intro N M hNM
  obtain ⟨A, hsub, hB, hcard⟩ := maxCard_attained N
  rw [hcard]
  apply card_le_maxCard (hsub.trans ?_) hB
  intro x hx
  exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans hNM⟩

lemma maxCard_le (N : ℕ) : maxCard N ≤ N := by
  classical
  apply Finset.sup_le
  intro A hA
  have hsub : A ⊆ Icc 1 N := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  simpa using Finset.card_le_card hsub

/-- The exact finite Bose–Chowla lower bound. -/
theorem prime_pow_le_maxCard (q : ℕ) (hq : IsPrimePow q) :
    q ≤ maxCard (q ^ 3 - 2) := by
  obtain ⟨A, hsub, hcard, hB⟩ := exists_strongB3_of_isPrimePow q hq
  simpa only [hcard] using card_le_maxCard hsub hB

lemma prime_pow_le_maxCard_cube (q : ℕ) (hq : IsPrimePow q) :
    q ≤ maxCard (q ^ 3) :=
  (prime_pow_le_maxCard q hq).trans (maxCard_mono (Nat.sub_le _ _))

/-- The extremal size is unbounded, using infinitely many primes. -/
theorem tendsto_maxCard_atTop : Tendsto maxCard atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro M
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes M
  exact ⟨p ^ 3, fun N hN =>
    hMp.trans ((prime_pow_le_maxCard_cube p hp.isPrimePow).trans (maxCard_mono hN))⟩

/-- The conjectured lower coefficient is attained at unbounded indices.
This is a frequent estimate, not an eventual estimate. -/
theorem frequently_root_le_maxCard :
    ∃ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (maxCard N : ℝ) := by
  apply frequently_atTop.mpr
  intro M
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes M
  refine ⟨p ^ 3, hMp.trans (Nat.le_self_pow (by decide) p), ?_⟩
  have hroot : ((p ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = (p : ℝ) := by
    rw [Nat.cast_pow, one_div]
    exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg p) (by decide)
  rw [hroot]
  exact_mod_cast prime_pow_le_maxCard_cube p hp.isPrimePow

/-- The elementary injection of unordered triples into their possible sums. -/
lemma triple_count_bound {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 N) (hB : StrongB3 A) :
    (A.card + 2).choose 3 ≤ 3 * N - 2 := by
  classical
  let sm : Sym A 3 → Multiset ℕ := fun m ↦ m.val.map Subtype.val
  have smcard (m : Sym A 3) : (sm m).card = 3 := by simp [sm]
  have smmem (m : Sym A 3) (x : ℕ) (hx : x ∈ sm m) : x ∈ A := by
    obtain ⟨a, _, hax⟩ := Multiset.mem_map.mp hx
    exact hax ▸ a.property
  let g : Sym A 3 → ↥(Icc 3 (3 * N)) := fun m ↦
    ⟨(sm m).sum, by
      apply mem_Icc.mpr
      have hlo := Multiset.card_nsmul_le_sum
        (s := sm m) (a := 1) (fun x hx ↦ (mem_Icc.mp (hsub (smmem m x hx))).1)
      have hhi := Multiset.sum_le_card_nsmul (sm m) N
        (fun x hx ↦ (mem_Icc.mp (hsub (smmem m x hx))).2)
      constructor
      · simpa [smcard, nsmul_eq_mul] using hlo
      · simpa [smcard, nsmul_eq_mul] using hhi⟩
  have hinj : Function.Injective g := by
    intro m₁ m₂ heq
    apply Sym.ext
    apply Multiset.map_injective Subtype.val_injective
    apply hB (sm m₁) (sm m₂) (smcard m₁) (smcard m₂) (smmem m₁) (smmem m₂)
    exact congrArg Subtype.val heq
  have h := Fintype.card_le_of_injective g hinj
  simpa only [Sym.card_sym_eq_choose, Fintype.card_coe, Nat.card_Icc,
    show A.card + 3 - 1 = A.card + 2 by omega,
    show 3 * N + 1 - 3 = 3 * N - 2 by omega] using h

lemma maxCard_triple_count_bound (N : ℕ) :
    (maxCard N + 2).choose 3 ≤ 3 * N - 2 := by
  obtain ⟨A, hsub, hB, hcard⟩ := maxCard_attained N
  rw [hcard]
  exact triple_count_bound hsub hB

lemma target_iff_ratio_limit :
    ((fun N ↦ (maxCard N : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    Tendsto (fun N ↦ (maxCard N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop (nhds 1) := by
  apply Asymptotics.isEquivalent_iff_tendsto_one
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact (Real.rpow_pos_of_pos hpos _).ne'

end Erdos241.Extremal
