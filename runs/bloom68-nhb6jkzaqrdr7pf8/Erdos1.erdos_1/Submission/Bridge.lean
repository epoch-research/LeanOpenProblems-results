import FormalConjecturesUtil

/-!
# Bridge Avoidance Reduction from Sum-Distinct Sets

This file defines `IsValidGap` (the bridge avoidance condition on gap sequences) and proves that
any nonempty sum-distinct set $A \subseteq \{1, \dots, N\}$ of cardinality $n$ yields a valid gap
sequence $g$ of length $n$ with $\sum_{z < n} g(z) \le N$.
-/

namespace Erdos1

open scoped BigOperators

/--
A gap sequence `g : ℕ → ℕ` is valid at horizon `k` if `1 ≤ g z` for all `z ≤ k` and no non-zero
bridge weight function `W` (with `W (k + 1) = 0` and unit step bounds `|W z - W (z + 1)| ≤ 1`)
can be orthogonal to `g` on `0, ..., k`.
-/
def IsValidGap (k : ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ z ≤ k, 1 ≤ g z) ∧
  ∀ W : ℕ → ℤ, W (k + 1) = 0 → (∀ z ≤ k, |W z - W (z + 1)| ≤ 1) →
    (∑ z ∈ Finset.range (k + 1), W z * (g z : ℤ) = 0) → ∀ z ≤ k, W z = 0

/--
Downward monotonicity of `IsValidGap`: if `g` is valid at horizon `k`, it is valid at any
smaller horizon `m ≤ k`.
-/
lemma IsValidGap.mono {m k : ℕ} {g : ℕ → ℕ} (hmk : m ≤ k) (hg : IsValidGap k g) :
    IsValidGap m g := by
  refine ⟨fun z hz => hg.1 z (le_trans hz hmk), fun W hWm hW_step hW_sum z hz => ?_⟩
  let W' : ℕ → ℤ := fun x => if x ≤ m then W x else 0
  have hW'_end : W' (k + 1) = 0 := by
    simp only [W']
    split_ifs with h
    · omega
    · rfl
  have hW'_step : ∀ x ≤ k, |W' x - W' (x + 1)| ≤ 1 := by
    intro x hx
    simp only [W']
    by_cases hx1 : x + 1 ≤ m
    · have hx0 : x ≤ m := by omega
      rw [if_pos hx0, if_pos hx1]
      exact hW_step x hx0
    · by_cases hx0 : x ≤ m
      · have hxm : x = m := by omega
        rw [if_pos hx0, if_neg hx1, hxm, ← hWm]
        exact hW_step m le_rfl
      · rw [if_neg hx0, if_neg hx1, sub_self, abs_zero]
        omega
  have hW'_sum : ∑ x ∈ Finset.range (k + 1), W' x * (g x : ℤ) = 0 := by
    have hsub : Finset.range (m + 1) ⊆ Finset.range (k + 1) := by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine (Finset.sum_congr rfl (fun x hx => ?_)).trans hW_sum
      have hx' : x ≤ m := by
        simp only [Finset.mem_range] at hx
        omega
      simp only [W', if_pos hx']
    · intro x _ hx
      have hx' : ¬ x ≤ m := by
        simp only [Finset.mem_range] at hx
        omega
      simp only [W', if_neg hx', zero_mul]
  have hW'_zero := hg.2 W' hW'_end hW'_step hW'_sum z (le_trans hz hmk)
  simpa only [W', if_pos hz] using hW'_zero

/--
Summation by parts identity for partial differences.
-/
lemma sum_mul_sub_eq (a : ℕ → ℕ) (ha0 : a 0 = 0) (W : ℕ → ℤ) (m : ℕ) :
    (∑ z ∈ Finset.range m, W z * ((a (z + 1) : ℤ) - (a z : ℤ))) =
      (∑ z ∈ Finset.range m, (W z - W (z + 1)) * (a (z + 1) : ℤ)) + W m * (a m : ℤ) := by
  induction m with
  | zero =>
    simp [ha0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/--
Telescoping sum in `ℕ` for a sequence starting at `0` that is non-decreasing up to `m`.
-/
lemma sum_range_sub_of_mono {a : ℕ → ℕ} {m : ℕ} (ha0 : a 0 = 0)
    (hmono : ∀ z < m, a z ≤ a (z + 1)) :
    ∑ z ∈ Finset.range m, (a (z + 1) - a z) = a m := by
  induction m with
  | zero =>
    simp [ha0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun z hz => hmono z (by omega))]
    have hm : a m ≤ a (m + 1) := hmono m (by omega)
    omega

/--
Decomposes a weighted sum with `{-1, 0, 1}` step differences into the difference of sums over the
`+1` and `-1` filter sets.
-/
lemma sum_diff_mul_eq_sub_filter (n : ℕ) (W : ℕ → ℤ) (b : ℕ → ℕ)
    (hW : ∀ z < n, |W z - W (z + 1)| ≤ 1) :
    (∑ z ∈ Finset.range n, (W z - W (z + 1)) * (b z : ℤ)) =
      (∑ z ∈ (Finset.range n).filter (fun z => W z - W (z + 1) = 1), (b z : ℤ)) -
      (∑ z ∈ (Finset.range n).filter (fun z => W z - W (z + 1) = -1), (b z : ℤ)) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  have hz' : z < n := Finset.mem_range.mp hz
  have h1 := abs_le.mp (hW z hz')
  have hcases : W z - W (z + 1) = 1 ∨ W z - W (z + 1) = -1 ∨ W z - W (z + 1) = 0 := by omega
  rcases hcases with h | h | h <;> simp [h]

/--
If `W n = 0` and `W z - W (z + 1) = 0` for all `z < n`, then `W z = 0` for all `z ≤ n`.
-/
lemma eq_zero_of_diff_eq_zero {n : ℕ} {W : ℕ → ℤ} (hWn : W n = 0)
    (hdiff : ∀ z < n, W z - W (z + 1) = 0) :
    ∀ z ≤ n, W z = 0 := by
  intro z hz
  obtain ⟨d, rfl⟩ : ∃ d, z = n - d := ⟨n - z, by omega⟩
  clear hz
  induction d with
  | zero =>
    simpa using hWn
  | succ d ih =>
    by_cases hlt : d < n
    · have hstep := hdiff (n - (d + 1)) (by omega)
      have hsucc : n - (d + 1) + 1 = n - d := by omega
      rw [hsucc, ih] at hstep
      omega
    · have heq : n - (d + 1) = n - d := by omega
      rw [heq, ih]

/--
Any nonempty sum-distinct set `A ⊆ {1, ..., N}` yields a valid gap sequence `g` at horizon
`A.card - 1` whose first `A.card` gaps sum to at most `N`.
-/
theorem exists_validGap_of_sumDistinct (A : Finset ℕ) (N : ℕ)
    (hA_sub : A ⊆ Finset.Icc 1 N)
    (hA_inj : Function.Injective (fun (S : A.powerset) => S.1.sum id))
    (hA_nonempty : A.Nonempty) :
    ∃ g : ℕ → ℕ, IsValidGap (A.card - 1) g ∧ ∑ z ∈ Finset.range A.card, g z ≤ N := by
  set n := A.card
  have hn_pos : 1 ≤ n := Finset.Nonempty.card_pos hA_nonempty
  let emb : Fin n ↪o ℕ := A.orderEmbOfFin rfl
  let a : ℕ → ℕ := fun z =>
    if z = 0 then 0
    else if h : z - 1 < n then emb ⟨z - 1, h⟩
    else 0
  have ha0 : a 0 = 0 := by simp [a]
  have ha_succ : ∀ z (h : z < n), a (z + 1) = emb ⟨z, h⟩ := by
    intro z h
    simp [a, h]
  have ha_mem : ∀ z < n, a (z + 1) ∈ A := by
    intro z hz
    rw [ha_succ z hz]
    exact Finset.orderEmbOfFin_mem A rfl ⟨z, hz⟩
  have ha_Icc : ∀ z < n, 1 ≤ a (z + 1) ∧ a (z + 1) ≤ N := by
    intro z hz
    exact Finset.mem_Icc.mp (hA_sub (ha_mem z hz))
  have ha_lt : ∀ z < n, a z < a (z + 1) := by
    intro z hz
    rcases z with _ | z
    · rw [ha0]
      exact (ha_Icc 0 hz).1
    · rw [ha_succ z (by omega), ha_succ (z + 1) hz]
      exact emb.strictMono (by simp)
  let g : ℕ → ℕ := fun z => a (z + 1) - a z
  refine ⟨g, ?_, ?_⟩
  · have hkn : A.card - 1 + 1 = n := by omega
    refine ⟨fun z hz => ?_, fun W hWn hW_step hW_sum => ?_⟩
    · have hz_lt : z < n := by omega
      have hlt := ha_lt z hz_lt
      dsimp [g]
      omega
    · rw [hkn] at hWn hW_sum
      have hg_cast : ∀ z ∈ Finset.range n,
          W z * (g z : ℤ) = W z * ((a (z + 1) : ℤ) - (a z : ℤ)) := by
        intro z hz
        have hz_lt : z < n := Finset.mem_range.mp hz
        have hle : a z ≤ a (z + 1) := le_of_lt (ha_lt z hz_lt)
        simp [g, Int.ofNat_sub hle]
      rw [Finset.sum_congr rfl hg_cast, sum_mul_sub_eq a ha0 W n, hWn, zero_mul, add_zero] at hW_sum
      have hW_step' : ∀ z < n, |W z - W (z + 1)| ≤ 1 := fun z hz => hW_step z (by omega)
      rw [sum_diff_mul_eq_sub_filter n W (fun z => a (z + 1)) hW_step'] at hW_sum
      set P := (Finset.range n).filter (fun z => W z - W (z + 1) = 1)
      set M := (Finset.range n).filter (fun z => W z - W (z + 1) = -1)
      let f : ℕ → ℕ := fun z => a (z + 1)
      have hPM_Z : (∑ z ∈ P, (f z : ℤ)) = ∑ z ∈ M, (f z : ℤ) := sub_eq_zero.mp hW_sum
      have hPM_N : ∑ z ∈ P, f z = ∑ z ∈ M, f z := by
        exact_mod_cast hPM_Z
      have hf_inj : Set.InjOn f (Finset.range n) := by
        intro x hx y hy hxy
        have hx' : x < n := Finset.mem_range.mp hx
        have hy' : y < n := Finset.mem_range.mp hy
        dsimp [f] at hxy
        rw [ha_succ x hx', ha_succ y hy'] at hxy
        exact Fin.mk.inj_iff.mp (emb.injective hxy)
      have hP_sub : P ⊆ Finset.range n := Finset.filter_subset _ _
      have hM_sub : M ⊆ Finset.range n := Finset.filter_subset _ _
      have hP_pow : P.image f ∈ A.powerset := by
        rw [Finset.mem_powerset]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        exact ha_mem z (Finset.mem_range.mp (hP_sub hz))
      have hM_pow : M.image f ∈ A.powerset := by
        rw [Finset.mem_powerset]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        exact ha_mem z (Finset.mem_range.mp (hM_sub hz))
      have hP_sum : (P.image f).sum id = ∑ z ∈ P, f z :=
        Finset.sum_image (hf_inj.mono ( Finset.coe_subset.mpr hP_sub ))
      have hM_sum : (M.image f).sum id = ∑ z ∈ M, f z :=
        Finset.sum_image (hf_inj.mono ( Finset.coe_subset.mpr hM_sub ))
      have hPM_eq : (⟨P.image f, hP_pow⟩ : A.powerset) = ⟨M.image f, hM_pow⟩ := by
        apply hA_inj
        dsimp
        rw [hP_sum, hM_sum, hPM_N]
      have hPM_img : P.image f = M.image f := Subtype.ext_iff.mp hPM_eq
      have hdiff_zero : ∀ z < n, W z - W (z + 1) = 0 := by
        intro z hz
        have h1 := abs_le.mp (hW_step' z hz)
        have hcases : W z - W (z + 1) = 1 ∨ W z - W (z + 1) = -1 ∨ W z - W (z + 1) = 0 := by
          omega
        rcases hcases with h | h | h
        · exfalso
          have hzP : z ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, h⟩
          have hfzM : f z ∈ M.image f := hPM_img ▸ Finset.mem_image_of_mem f hzP
          rcases Finset.mem_image.mp hfzM with ⟨w, hwM, hfw⟩
          have hwz : w = z := hf_inj (hM_sub hwM) (Finset.mem_range.mpr hz) hfw
          have hzM : z ∈ M := hwz ▸ hwM
          have h' : W z - W (z + 1) = -1 := (Finset.mem_filter.mp hzM).2
          omega
        · exfalso
          have hzM : z ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, h⟩
          have hfzP : f z ∈ P.image f := hPM_img.symm ▸ Finset.mem_image_of_mem f hzM
          rcases Finset.mem_image.mp hfzP with ⟨w, hwP, hfw⟩
          have hwz : w = z := hf_inj (hP_sub hwP) (Finset.mem_range.mpr hz) hfw
          have hzP : z ∈ P := hwz ▸ hwP
          have h' : W z - W (z + 1) = 1 := (Finset.mem_filter.mp hzP).2
          omega
        · exact h
      intro z hz
      exact eq_zero_of_diff_eq_zero hWn hdiff_zero z (by omega)
  · rw [sum_range_sub_of_mono ha0 (fun z hz => le_of_lt (ha_lt z hz))]
    have hpred : n - 1 + 1 = n := by omega
    rw [← hpred]
    exact (ha_Icc (n - 1) (by omega)).2
end Erdos1
