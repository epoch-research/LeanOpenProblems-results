import FormalConjecturesUtil

/-!
# Asymptotic Reduction for Erdős Problem 39
-/

namespace Erdos39

open Filter Set Asymptotics

/-- Let `Nmax : ℕ → ℕ` be strictly increasing. For any `N ≥ Nmax K`, there exists `k ≥ K` such that
`Nmax k ≤ N < Nmax (k + 1)`. -/
lemma exists_interval_of_strictMono {Nmax : ℕ → ℕ} (hMono : StrictMono Nmax)
    {K N : ℕ} (hN : Nmax K ≤ N) :
    ∃ k ≥ K, Nmax k ≤ N ∧ N < Nmax (k + 1) := by
  have hex : ∃ m, N < Nmax (K + m + 1) := by
    refine ⟨N + 1, ?_⟩
    have h1 : K + (N + 1) + 1 ≤ Nmax (K + (N + 1) + 1) := hMono.id_le _
    omega
  let m := Nat.find hex
  have hm : N < Nmax (K + m + 1) := Nat.find_spec hex
  refine ⟨K + m, by omega, ?_, hm⟩
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [hm0, Nat.add_zero]
    exact hN
  · have hprev : ¬ N < Nmax (K + (m - 1) + 1) := Nat.find_min hex (by omega)
    have heq : K + (m - 1) + 1 = K + m := by omega
    rw [heq] at hprev
    omega

/-- General asymptotic reduction for Erdős Problem 39:
If we have finite sets `U k : Finset ℕ` and strictly increasing upper bounds `Nmax k : ℕ` such that:
1. For all `k`, every `a ∈ U k` satisfies `1 ≤ a ∧ a ≤ Nmax k`,
2. For all `k`, `k < (U k).card`,
3. `A := ⋃ k, (U k : Set ℕ)` is a Sidon set,
4. For every `ε > 0` with `ε < 1 / 2`, eventually `(Nmax (k + 1) : ℝ) ^ (1 / 2 - ε) ≤ (U k).card`,
then `A` satisfies `A.Infinite`, `IsSidon A`, and the `=O[atTop]` bound in `erdos_39`. -/
theorem asymptotic_reduction
    (U : ℕ → Finset ℕ) (Nmax : ℕ → ℕ)
    (hMono : StrictMono Nmax)
    (hBounds : ∀ k a, a ∈ U k → 1 ≤ a ∧ a ≤ Nmax k)
    (hCard : ∀ k, k < (U k).card)
    (hSidon : IsSidon (⋃ k, (U k : Set ℕ)))
    (hGrowth : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ K : ℕ, ∀ k ≥ K,
      (Nmax (k + 1) : ℝ) ^ (1 / 2 - ε) ≤ ((U k).card : ℝ)) :
    ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ᵉ (ε > (0 : ℝ)),
      (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
  let A : Set ℕ := ⋃ k, (U k : Set ℕ)
  refine ⟨A, ?_, hSidon, ?_⟩
  · -- Prove `A.Infinite`
    intro hFin
    have hsub : (U (A.ncard) : Set ℕ) ⊆ A := Set.subset_iUnion (fun k => (U k : Set ℕ)) (A.ncard)
    have hle : (U (A.ncard)).card ≤ A.ncard := by
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub hFin
    have hlt : A.ncard < (U (A.ncard)).card := hCard A.ncard
    omega
  · intro ε hε
    by_cases hε_half : ε < 1 / 2
    · obtain ⟨K, hK⟩ := hGrowth ε hε hε_half
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.eventually_atTop.mpr ⟨max (Nmax K) 1, fun N hN => ?_⟩⟩
      have hNK : Nmax K ≤ N := le_of_max_le_left hN
      obtain ⟨k, hkK, hk_lo, hk_hi⟩ := exists_interval_of_strictMono hMono hNK
      have hUk_sub : (U k : Set ℕ) ⊆ Set.Icc 1 N ∩ A := by
        intro a ha
        have ha' : a ∈ U k := by simpa using ha
        obtain ⟨ha1, ha2⟩ := hBounds k a ha'
        refine ⟨⟨ha1, le_trans ha2 hk_lo⟩, Set.mem_iUnion.mpr ⟨k, ha⟩⟩
      have hFinIcc : (Set.Icc 1 N ∩ A).Finite := (Set.finite_Icc 1 N).inter_of_left A
      have hncard_le : (U k).card ≤ (Set.Icc 1 N ∩ A).ncard := by
        simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hUk_sub hFinIcc
      have hncard_real : ((U k).card : ℝ) ≤ (((Set.Icc 1 N ∩ A).ncard : ℝ)) := by
        exact_mod_cast hncard_le
      have hexp_pos : 0 ≤ 1 / 2 - ε := by linarith
      have hrpow_le : (N : ℝ) ^ (1 / 2 - ε) ≤ (Nmax (k + 1) : ℝ) ^ (1 / 2 - ε) := by
        apply Real.rpow_le_rpow (by positivity)
        · exact_mod_cast le_of_lt hk_hi
        · exact hexp_pos
      have hrpow_nonneg : 0 ≤ (N : ℝ) ^ (1 / 2 - ε) := Real.rpow_nonneg (by positivity) _
      have hncard_nonneg : 0 ≤ (((Set.Icc 1 N ∩ A).ncard : ℝ)) := by positivity
      rw [Real.norm_of_nonneg hrpow_nonneg, Real.norm_of_nonneg hncard_nonneg, one_mul]
      exact le_trans hrpow_le (le_trans (hK k hkK) hncard_real)
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.eventually_atTop.mpr ⟨max (Nmax 0) 1, fun N hN => ?_⟩⟩
      have hN0 : Nmax 0 ≤ N := le_of_max_le_left hN
      have hN1 : 1 ≤ N := le_of_max_le_right hN
      have hU0_nonempty : (U 0).Nonempty := Finset.card_pos.mp (by have := hCard 0; omega)
      obtain ⟨a₀, ha₀⟩ := hU0_nonempty
      obtain ⟨ha₀1, ha₀2⟩ := hBounds 0 a₀ ha₀
      have ha₀_mem : a₀ ∈ Set.Icc 1 N ∩ A :=
        ⟨⟨ha₀1, le_trans ha₀2 hN0⟩, Set.mem_iUnion.mpr ⟨0, by simpa using ha₀⟩⟩
      have hFinIcc : (Set.Icc 1 N ∩ A).Finite := (Set.finite_Icc 1 N).inter_of_left A
      have hncard_pos : 1 ≤ (Set.Icc 1 N ∩ A).ncard :=
        Nat.succ_le_of_lt ((Set.ncard_pos hFinIcc).mpr ⟨a₀, ha₀_mem⟩)
      have hncard_real : (1 : ℝ) ≤ (((Set.Icc 1 N ∩ A).ncard : ℝ)) := by
        exact_mod_cast hncard_pos
      have hrpow_le_one : (N : ℝ) ^ (1 / 2 - ε) ≤ 1 := by
        have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        exact Real.rpow_le_one_of_one_le_of_nonpos hN_real (by linarith)
      have hrpow_nonneg : 0 ≤ (N : ℝ) ^ (1 / 2 - ε) := Real.rpow_nonneg (by positivity) _
      have hncard_nonneg : 0 ≤ (((Set.Icc 1 N ∩ A).ncard : ℝ)) := by positivity
      rw [Real.norm_of_nonneg hrpow_nonneg, Real.norm_of_nonneg hncard_nonneg, one_mul]
      exact le_trans hrpow_le_one hncard_real

end Erdos39
