import Submission.Erdos3.Progressions

/-!
# Dyadic shells and extremal densities

A summable majorant for shell densities implies summability of reciprocal
terms on the whole set.  For a `k`-progression-free set the majorant is given
by the finite extremal function `r_k`.
-/

open Filter
open scoped BigOperators

namespace Erdos3Reduction.Harmonic

open Classical in
/-- The members of `A` in `[2^j, 2^(j+1))`. -/
noncomputable def shell (A : Set ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico (2^j) (2^(j+1))).filter (· ∈ A)

open Classical in
/-- The members of `A` in `[1, 2^j)`. -/
noncomputable def dyadicPrefix (A : Set ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (2^j)).filter (· ∈ A)

/-- Dyadic shells exactly partition an initial interval. -/
theorem dyadic_partition (A : Set ℕ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑ n ∈ shell A j, 1 / (n : ℝ)) =
      ∑ n ∈ dyadicPrefix A N, 1 / (n : ℝ) := by
  induction N with
  | zero => simp [dyadicPrefix]
  | succ N ih =>
    have hdis : Disjoint (dyadicPrefix A N) (shell A N) := by
      apply Finset.disjoint_left.mpr
      intro n hn hn'
      simp only [dyadicPrefix, shell, Finset.mem_filter, Finset.mem_Ico] at hn hn'
      omega
    have hunion : dyadicPrefix A N ∪ shell A N = dyadicPrefix A (N+1) := by
      ext n
      simp only [dyadicPrefix, shell, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      have hp : (2:ℕ)^N ≤ 2^(N+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ (2:ℕ)^N := Nat.one_le_pow N 2 (by decide)
      constructor
      · rintro (⟨⟨h1, h2⟩, ha⟩ | ⟨⟨h1, h2⟩, ha⟩)
        · exact ⟨⟨h1, lt_of_lt_of_le h2 hp⟩, ha⟩
        · exact ⟨⟨by omega, h2⟩, ha⟩
      · rintro ⟨⟨hlo, hhi⟩, ha⟩
        by_cases hn : n < 2^N
        · exact Or.inl ⟨⟨hlo, hn⟩, ha⟩
        · exact Or.inr ⟨⟨by omega, hhi⟩, ha⟩
    rw [Finset.sum_range_succ, ih, ← Finset.sum_union hdis, hunion]

/-- Every reciprocal on a dyadic shell is at most the reciprocal of its
    lower endpoint. -/
theorem shell_harmonic_bound (A : Set ℕ) (j : ℕ) :
    (∑ n ∈ shell A j, 1 / (n : ℝ)) ≤
      ((shell A j).card : ℝ) / ((2^j : ℕ) : ℝ) := by
  classical
  calc
    _ ≤ ∑ _n ∈ shell A j, 1 / (((2^j : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hlo : (2:ℕ)^j ≤ n := by
        have hn' := (Finset.mem_filter.mp hn).1
        exact (Finset.mem_Ico.mp hn').1
      have hpos : (0:ℝ) < ((2^j : ℕ) : ℝ) := by positivity
      have hlo' : (((2^j : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hlo
      exact one_div_le_one_div_of_le hpos hlo'
    _ = _ := by simp [div_eq_mul_inv]

/-- An arbitrary summable majorant for dyadic shell densities forces
    convergence of the reciprocal sum. -/
theorem summable_of_shell_majorant (A : Set ℕ) (δ : ℕ → ℝ)
    (hδ : Summable δ)
    (hbound : ∀ j, ((shell A j).card : ℝ) / ((2^j : ℕ) : ℝ) ≤ δ j) :
    Summable (fun a : A => 1 / (a : ℝ)) := by
  classical
  have hδnonneg : ∀ j, 0 ≤ δ j := by
    intro j
    exact (div_nonneg (by positivity) (by positivity)).trans (hbound j)
  have hpart (N : ℕ) :
      (∑ n ∈ Finset.range N, A.indicator (fun n => 1 / (n : ℝ)) n)
        ≤ ∑ j ∈ Finset.range N, δ j := by
    let F := (Finset.range N).filter (fun n => n ∈ A ∧ 0 < n)
    have heq : (∑ n ∈ Finset.range N, A.indicator (fun n => 1 / (n : ℝ)) n) =
        ∑ n ∈ F, 1 / (n : ℝ) := by
      dsimp only [F]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hz : n = 0
      · subst n
        simp
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hz
        simp [Set.indicator_apply, hnpos]
    have hsub : F ⊆ dyadicPrefix A N := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnN : n < N := Finset.mem_range.mp hn'.1
      have hpow : N < 2^N := Nat.lt_two_pow_self
      have hn2 : n < 2^N := lt_trans hnN hpow
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn'.2.2, hn2⟩, hn'.2.1⟩
    calc
      _ = ∑ n ∈ F, 1 / (n : ℝ) := heq
      _ ≤ ∑ n ∈ dyadicPrefix A N, 1 / (n : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro n _ _
        positivity
      _ = ∑ j ∈ Finset.range N, ∑ n ∈ shell A j, 1 / (n : ℝ) :=
        (dyadic_partition A N).symm
      _ ≤ ∑ j ∈ Finset.range N, δ j := by
        apply Finset.sum_le_sum
        intro j hj
        exact (shell_harmonic_bound A j).trans (hbound j)
  have hind : Summable (A.indicator (fun n : ℕ => 1 / (n : ℝ))) := by
    apply summable_of_sum_range_le (c := ∑' j, δ j)
    · intro n
      by_cases hn : n ∈ A <;> simp [hn]
    · intro N
      exact (hpart N).trans (hδ.sum_le_tsum (Finset.range N) (by
        intro j hj; exact hδnonneg j))
  exact (summable_subtype_iff_indicator (s := A) (f := fun n : ℕ => 1 / (n : ℝ))).mpr hind

open Classical in
/-- The finite extremal function `r_k(N)` for positive-step progressions. -/
noncomputable def extremal (k N : ℕ) : ℕ :=
  (((Finset.Icc 1 N).powerset).filter
    (fun (E : Finset ℕ) => ¬ standardAP (E : Set ℕ) k)).sup Finset.card

/-- Every free subset of `[1,N]` is bounded by the extremal function. -/
theorem card_le_extremal (E : Finset ℕ) (k N : ℕ)
    (hsub : E ⊆ Finset.Icc 1 N)
    (hfree : ¬ standardAP (E : Set ℕ) k) :
    E.card ≤ extremal k N := by
  classical
  unfold extremal
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hfree⟩

/-- The finite extremal cardinality is attained. -/
theorem extremal_achieved (k N : ℕ) (hk : 0 < k) :
    ∃ E : Finset ℕ, E ⊆ Finset.Icc 1 N ∧
      ¬ standardAP (E : Set ℕ) k ∧ E.card = extremal k N := by
  classical
  let pool : Finset (Finset ℕ) := (Finset.Icc 1 N).powerset.filter
    (fun (E : Finset ℕ) => ¬ standardAP (E : Set ℕ) k)
  have hempty : ¬ standardAP ((∅ : Finset ℕ) : Set ℕ) k := by
    rintro ⟨a, d, hd, hm⟩
    have hh := hm 0 hk
    simp at hh
  have hpool : (∅ : Finset ℕ) ∈ pool := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), hempty⟩
  obtain ⟨E, hE, hmax⟩ := Finset.exists_mem_eq_sup pool ⟨∅, hpool⟩ Finset.card
  have hm := Finset.mem_filter.mp hE
  have hcard : E.card = extremal k N := by
    simpa [extremal, pool] using hmax.symm
  exact ⟨E, Finset.mem_powerset.mp hm.1, hm.2, hcard⟩

/-- For nontrivial lengths, our positive-step extremal function is the
    project's standard AP-free extremal cardinality. -/
theorem extremal_eq_project_maxCard (k N : ℕ) (hk : 2 ≤ k) :
    extremal k N = Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨E, hsub, hfree, hcard⟩ := extremal_achieved k N (by omega)
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_antisymm
  · rw [← hcard]
    apply le_csSup
    · refine ⟨N, ?_⟩
      rintro n ⟨S, hS, hSF, rfl⟩
      have hc := Finset.card_le_card hS
      simpa [Nat.card_Icc] using hc
    · exact ⟨E, hsub, (set_free_iff_no_standard (E : Set ℕ) k hk).mpr hfree, rfl⟩
  · apply csSup_le'
    rintro n ⟨S, hS, hSF, rfl⟩
    exact card_le_extremal S k N hS
      ((set_free_iff_no_standard (S : Set ℕ) k hk).mp hSF)

/-- Translate a dyadic shell to `[1,2^j]`, preserving its cardinality and
    progression-freeness, to bound its size by `r_k(2^j)`. -/
theorem shell_card_le_extremal (A : Set ℕ) (k j : ℕ)
    (hfree : ¬ standardAP A k) :
    (shell A j).card ≤ extremal k (2^j) := by
  classical
  let L : ℕ := 2^j
  let F : Finset ℕ := (shell A j).image (fun n => n-L+1)
  have hL : 1 ≤ L := Nat.one_le_pow j 2 (by decide)
  have hloc (n : ℕ) (hn : n ∈ shell A j) : L ≤ n ∧ n < 2*L ∧ n ∈ A := by
    have ht := Finset.mem_filter.mp hn
    have hi := Finset.mem_Ico.mp ht.1
    have hup : n < 2*L := by
      dsimp [L]
      simpa [pow_succ, Nat.mul_comm] using hi.2
    exact ⟨hi.1, hup, ht.2⟩
  have hinj : Set.InjOn (fun n : ℕ => n-L+1) (shell A j : Set ℕ) := by
    intro x hx y hy hxy
    have hxlo := (hloc x hx).1
    have hylo := (hloc y hy).1
    change x-L+1 = y-L+1 at hxy
    omega
  have hcard : F.card = (shell A j).card := Finset.card_image_of_injOn hinj
  have hsub : F ⊆ Finset.Icc 1 (2^j) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hlo := (hloc n hn).1
    have hhi := (hloc n hn).2.1
    apply Finset.mem_Icc.mpr
    dsimp [L] at *
    omega
  have hfreeF : ¬ standardAP (F : Set ℕ) k := by
    rintro ⟨a, d, hd, hm⟩
    apply hfree
    refine ⟨a+(L-1), d, hd, ?_⟩
    intro i hi
    have hmem : a+i*d ∈ F := hm i hi
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp hmem
    have hlo := (hloc n hn).1
    have heq : a+(L-1)+i*d = n := by omega
    rw [heq]
    exact (hloc n hn).2.2
  calc
    (shell A j).card = F.card := hcard.symm
    _ ≤ extremal k (2^j) := card_le_extremal F k (2^j) hsub hfreeF

/-- The dyadic extremal density `r_k(2^j)/2^j`. -/
noncomputable def extremalDensity (k j : ℕ) : ℝ :=
  (extremal k (2^j) : ℝ) / ((2^j : ℕ) : ℝ)

/-- The normalized density can also be stated using the project's extremal
    cardinality. -/
theorem extremalDensity_eq_maxCard (k : ℕ) (hk : 2 ≤ k) :
    extremalDensity k =
      fun j => (Set.IsAPOfLengthFree.maxCard k (2^j) : ℝ) / ((2^j : ℕ) : ℝ) := by
  funext j
  unfold extremalDensity
  rw [extremal_eq_project_maxCard k (2^j) hk]

/-- A summable dyadic-density bound for all k-AP-free sets would prove the
    specification, with the same cofinal AP-length conclusion. -/
theorem target_of_summable_density_majorants (δ : ℕ → ℕ → ℝ)
    (hsum : ∀ k, 3 ≤ k → Summable (δ k))
    (hbound : ∀ (A : Set ℕ) k, 3 ≤ k → ¬ standardAP A k →
      ∀ j, ((shell A j).card : ℝ) / ((2^j : ℕ) : ℝ) ≤ δ k j) :
    Target := by
  intro A hns
  apply frequently_atTop.mpr
  intro K
  let k := max K 3
  refine ⟨k, le_max_left K 3, ?_⟩
  apply to_set_ap
  by_contra hfree
  have hk : 3 ≤ k := le_max_right K 3
  exact hns (summable_of_shell_majorant A (δ k) (hsum k hk) (hbound A k hk hfree))

/-- The explicit finite extremal inequality sufficient for the exact
    specification: `∑_j r_k(2^j)/2^j` must converge for every `k ≥ 3`. -/
theorem target_of_extremal_density_summable
    (hsum : ∀ k, 3 ≤ k → Summable (extremalDensity k)) : Target := by
  apply target_of_summable_density_majorants extremalDensity hsum
  intro A k hk hfree j
  unfold extremalDensity
  apply div_le_div_of_nonneg_right
  · exact_mod_cast shell_card_le_extremal A k j hfree
  · positivity

end Erdos3Reduction.Harmonic
