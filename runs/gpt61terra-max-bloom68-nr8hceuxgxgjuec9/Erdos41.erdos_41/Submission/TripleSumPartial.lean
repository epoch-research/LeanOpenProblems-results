import Submission.Partial

/-!
# Erdős 41: a triple-sumset reduction

The results in this file are partial reductions, not a proof of Erdős 41.
Unordered triples are multisets, so repetitions (including zero) are retained.
All intervals used in the finite comparison start at zero.
-/

open Filter Set
open scoped Topology

namespace Erdos41.TripleSumPartial

/-- The three-fold sumset of `A`, with repetitions allowed. -/
def tripleSumset (A : Set ℕ) : Set ℕ :=
  {n | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, n = a + b + c}

/-- The initial segment of a set, including zero. -/
def initialSegment (A : Set ℕ) (N : ℕ) : Set ℕ := A ∩ Icc 0 N

theorem prefix_finite (A : Set ℕ) (N : ℕ) : (initialSegment A N).Finite :=
  (finite_Icc 0 N).subset inter_subset_right

theorem tripleSumset_mono {A B : Set ℕ} (h : A ⊆ B) : tripleSumset A ⊆ tripleSumset B := by
  rintro n ⟨a, ha, b, hb, c, hc, rfl⟩
  exact ⟨a, h ha, b, h hb, c, h hc, rfl⟩

/-- The sum of an unordered triple in a set. -/
def symTripleSum {S : Set ℕ} (s : Sym S 3) : ℕ :=
  ((s.map Subtype.val : Sym ℕ 3) : Multiset ℕ).sum

theorem symTripleSum_mem {S : Set ℕ} (s : Sym S 3) : symTripleSum s ∈ tripleSumset S := by
  obtain ⟨a, b, c, hs⟩ := Multiset.card_eq_three.mp (Sym.card_coe (s := s))
  have hsum : symTripleSum s = a.val + b.val + c.val := by
    unfold symTripleSum
    rw [Sym.coe_map, hs]
    simp [Multiset.insert_eq_cons, add_assoc]
  exact ⟨a.val, a.property, b.val, b.property, c.val, c.property, hsum⟩

/-- A B₃ set makes the sum map injective on unordered triples from any subset. -/
theorem symTripleSum_injective (A S : Set ℕ) (hSA : S ⊆ A)
    (hA : NtupleCondition A 3) : Function.Injective (symTripleSum : Sym S 3 → ℕ) := by
  intro s t hst
  let g : Sym S 3 → Multiset ℕ := fun u => (u.map Subtype.val : Sym ℕ 3)
  have hc (u : Sym S 3) : (g u).card = 3 := by
    change ((u.map Subtype.val : Sym ℕ 3) : Multiset ℕ).card = 3
    exact Sym.card_coe
  have hm (u : Sym S 3) (z : ℕ) (hz : z ∈ g u) : z ∈ A := by
    change z ∈ ((u.map Subtype.val : Sym ℕ 3) : Multiset ℕ) at hz
    rw [Sym.coe_map, Multiset.mem_map] at hz
    obtain ⟨x, _, rfl⟩ := hz
    exact hSA x.property
  have heq : g s = g t := hA (g s) (g t) (hm s) (hm t) (hc s) (hc t) hst
  apply Sym.map_injective Subtype.val_injective 3
  apply Sym.coe_injective
  exact heq

/-- Unordered triples enumerate precisely the three-fold sumset, for every set. -/
theorem tripleSumset_eq_range_symTripleSum (S : Set ℕ) :
    tripleSumset S = Set.range (symTripleSum : Sym S 3 → ℕ) := by
  ext n
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    let x : S := ⟨a, ha⟩
    let y : S := ⟨b, hb⟩
    let z : S := ⟨c, hc⟩
    let s : Sym S 3 := Sym.mk ({x, y, z} : Multiset S) (by simp)
    refine ⟨s, ?_⟩
    simp [s, symTripleSum, Multiset.insert_eq_cons, x, y, z, add_assoc, hsum]
  · rintro ⟨s, rfl⟩
    exact symTripleSum_mem s

/-- Exactly `choose (m+2) 3` sums are produced by triples from a finite
initial segment of cardinality `m`, including repeated summands. -/
theorem tripleSumset_initialSegment_card_exact (A : Set ℕ)
    (hA : NtupleCondition A 3) (N : ℕ) :
    (tripleSumset (initialSegment A N)).ncard =
      Nat.choose ((initialSegment A N).ncard + 2) 3 := by
  rw [tripleSumset_eq_range_symTripleSum,
    Set.ncard_range_of_injective (symTripleSum_injective A (initialSegment A N)
      inter_subset_left hA), Sym.natCard_sym_eq_choose, Nat.card_coe_set_eq]
  simp

/-- Every unordered triple from the `N`-prefix has sum in the `3N`-prefix. -/
theorem symTripleSum_mem_prefix (A : Set ℕ) (N : ℕ) (s : Sym (initialSegment A N) 3) :
    symTripleSum s ∈ initialSegment (tripleSumset A) (3 * N) := by
  have hle : symTripleSum s ≤ 3 * N := by
    let g : Multiset ℕ := (s.map Subtype.val : Sym ℕ 3)
    have hc : g.card = 3 := Sym.card_coe
    have hm (z : ℕ) (hz : z ∈ g) : z ≤ N := by
      change z ∈ ((s.map Subtype.val : Sym ℕ 3) : Multiset ℕ) at hz
      rw [Sym.coe_map, Multiset.mem_map] at hz
      obtain ⟨x, _, rfl⟩ := hz
      exact x.property.2.2
    have hb := Multiset.sum_le_card_nsmul g N hm
    simpa [symTripleSum, g, hc, nsmul_eq_mul] using hb
  exact ⟨tripleSumset_mono (show initialSegment A N ⊆ A from inter_subset_left)
    (symTripleSum_mem s), Nat.zero_le _, hle⟩

/-- Every sum at most `N` has all three summands at most `N`. -/
theorem prefix_subset_range_symTripleSum (A : Set ℕ) (N : ℕ) :
    initialSegment (tripleSumset A) N ⊆
      Set.range (symTripleSum : Sym (initialSegment A N) 3 → ℕ) := by
  rintro n ⟨⟨a, ha, b, hb, c, hc, hsum⟩, _, hn⟩
  have haN : a ≤ N := by omega
  have hbN : b ≤ N := by omega
  have hcN : c ≤ N := by omega
  let x : initialSegment A N := ⟨a, ha, Nat.zero_le _, haN⟩
  let y : initialSegment A N := ⟨b, hb, Nat.zero_le _, hbN⟩
  let z : initialSegment A N := ⟨c, hc, Nat.zero_le _, hcN⟩
  let s : Sym (initialSegment A N) 3 := Sym.mk ({x, y, z} : Multiset (initialSegment A N)) (by simp)
  refine ⟨s, ?_⟩
  simp [s, symTripleSum, Multiset.insert_eq_cons, x, y, z, add_assoc, hsum]

/-- Exact description: the `N`-prefix of the sumset is the range of the sum map
on unordered triples from the `N`-prefix whose sum is at most `N`. -/
theorem prefix_eq_range_bounded_triples (A : Set ℕ) (N : ℕ) :
    initialSegment (tripleSumset A) N =
      Set.range (fun s : {s : Sym (initialSegment A N) 3 // symTripleSum s ≤ N} =>
        symTripleSum s.1) := by
  ext n
  constructor
  · intro hn
    obtain ⟨s, hs⟩ := prefix_subset_range_symTripleSum A N hn
    have hle : symTripleSum s ≤ N := by rw [hs]; exact hn.2.2
    exact ⟨⟨s, hle⟩, hs⟩
  · rintro ⟨⟨s, hs⟩, rfl⟩
    exact ⟨tripleSumset_mono (show initialSegment A N ⊆ A from inter_subset_left)
      (symTripleSum_mem s), Nat.zero_le _, hs⟩

/-- Under B₃ uniqueness the preceding range description is an exact cardinality. -/
theorem sum_prefix_eq_card_bounded_triples (A : Set ℕ) (hA : NtupleCondition A 3)
    (N : ℕ) :
    (initialSegment (tripleSumset A) N).ncard =
      Nat.card {s : Sym (initialSegment A N) 3 // symTripleSum s ≤ N} := by
  rw [prefix_eq_range_bounded_triples]
  apply Set.ncard_range_of_injective
  intro s t h
  apply Subtype.ext
  exact symTripleSum_injective A (initialSegment A N) inter_subset_left hA h

/-- At least all multisets from the `N`-prefix produce distinct sums by `3N`. -/
theorem choose_le_sum_prefix_three_mul (A : Set ℕ) (hA : NtupleCondition A 3) (N : ℕ) :
    Nat.choose ((initialSegment A N).ncard + 2) 3 ≤
      (initialSegment (tripleSumset A) (3 * N)).ncard := by
  let S := initialSegment A N
  let T := initialSegment (tripleSumset A) (3 * N)
  let : Finite S := (prefix_finite A N).to_subtype
  let : Finite T := (prefix_finite (tripleSumset A) (3 * N)).to_subtype
  let f : Sym S 3 → T := fun s => ⟨symTripleSum s, symTripleSum_mem_prefix A N s⟩
  have hf : Function.Injective f := by
    intro s t h
    apply symTripleSum_injective A S inter_subset_left hA
    exact congrArg Subtype.val h
  have h := Nat.card_le_card_of_injective f hf
  rw [Sym.natCard_sym_eq_choose] at h
  change Nat.choose (Nat.card S + 3 - 1) 3 ≤ Nat.card T at h
  simp only [Nat.card_coe_set_eq] at h
  simpa [S, T] using h

/-- The same binomial coefficient is an upper bound at `N`, even without B₃. -/
theorem sum_prefix_le_choose (A : Set ℕ) (N : ℕ) :
    (initialSegment (tripleSumset A) N).ncard ≤ Nat.choose ((initialSegment A N).ncard + 2) 3 := by
  let S := initialSegment A N
  let : Finite S := (prefix_finite A N).to_subtype
  let f : Sym S 3 → ℕ := symTripleSum
  have hfin : (Set.range f).Finite := Set.finite_range f
  have hsub : initialSegment (tripleSumset A) N ⊆ Set.range f :=
    prefix_subset_range_symTripleSum A N
  have hr : (Set.range f).ncard ≤ Nat.card (Sym S 3) := by
    rw [← Set.image_univ]
    simpa only [Set.ncard_univ] using
      (Set.ncard_image_le (s := Set.univ) (f := f) Set.finite_univ)
  have h := (Set.ncard_le_ncard hsub hfin).trans hr
  rw [Sym.natCard_sym_eq_choose] at h
  change (initialSegment (tripleSumset A) N).ncard ≤ Nat.choose (Nat.card S + 3 - 1) 3 at h
  simp only [Nat.card_coe_set_eq] at h
  simpa [S] using h

/-- The requested cubic upper bound, valid for arbitrary `A`. -/
theorem sum_prefix_le_cube (A : Set ℕ) (N : ℕ) :
    (initialSegment (tripleSumset A) N).ncard ≤ (initialSegment A N).ncard ^ 3 := by
  refine (sum_prefix_le_choose A N).trans ?_
  have h := Nat.choose_le_sub_pow ((initialSegment A N).ncard + 2) 3
  simpa using h

/-- The finite comparison in the notation of the problem. In particular the
upper bound is stronger than the requested cube bound. -/
theorem finite_comparison (A : Set ℕ) (hA : NtupleCondition A 3) (N : ℕ) :
    let m := (A ∩ Icc 0 N).ncard
    (tripleSumset A ∩ Icc 0 N).ncard ≤ Nat.choose (m + 2) 3 ∧
      Nat.choose (m + 2) 3 ≤ (tripleSumset A ∩ Icc 0 (3 * N)).ncard ∧
      (tripleSumset A ∩ Icc 0 N).ncard ≤ m ^ 3 :=
  ⟨sum_prefix_le_choose A N, choose_le_sum_prefix_three_mul A hA N, sum_prefix_le_cube A N⟩

/-- The cubic lower comparison, in a form convenient for density arguments. -/
theorem cube_le_six_sum_prefix_three_mul (A : Set ℕ) (hA : NtupleCondition A 3)
    (N : ℕ) :
    (initialSegment A N).ncard ^ 3 ≤ 6 * (initialSegment (tripleSumset A) (3 * N)).ncard := by
  have h := Nat.pow_succ_le_ascFactorial (initialSegment A N).ncard 3
  rw [Nat.ascFactorial_eq_factorial_mul_choose'] at h
  norm_num at h
  exact h.trans (Nat.mul_le_mul_left 6 (choose_le_sum_prefix_three_mul A hA N))

/- ## Lower natural density

We use the conventional inclusive normalization `|B ∩ [0,N]| / (N+1)`.
In particular, the denominator is positive even at `N = 0`.
-/

/-- The usual natural-density sequence of an inclusive initial segment. -/
noncomputable def naturalDensity (B : Set ℕ) (N : ℕ) : ℝ :=
  ((initialSegment B N).ncard : ℝ) / ((N : ℝ) + 1)

/-- The lower natural density of a set of natural numbers. -/
noncomputable def lowerNaturalDensity (B : Set ℕ) : ℝ :=
  Filter.atTop.liminf (naturalDensity B)

theorem initialSegment_ncard_le_succ (B : Set ℕ) (N : ℕ) :
    (initialSegment B N).ncard ≤ N + 1 := by
  have h := Set.ncard_le_ncard (show initialSegment B N ⊆ Icc 0 N from inter_subset_right)
    (finite_Icc 0 N)
  simpa using h

theorem naturalDensity_nonneg (B : Set ℕ) (N : ℕ) : 0 ≤ naturalDensity B N := by
  unfold naturalDensity
  positivity

theorem naturalDensity_le_one (B : Set ℕ) (N : ℕ) : naturalDensity B N ≤ 1 := by
  unfold naturalDensity
  apply (div_le_iff₀ (by positivity)).2
  have h : ((initialSegment B N).ncard : ℝ) ≤ (N : ℝ) + 1 := by
    exact_mod_cast initialSegment_ncard_le_succ B N
  simpa using h

/-- Zero lower density means that the normalized counts are arbitrarily small
at arbitrarily large indices. -/
theorem lowerNaturalDensity_eq_zero_iff (B : Set ℕ) :
    lowerNaturalDensity B = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∃ N ≥ k, naturalDensity B N < ε := by
  have hb : Filter.atTop.IsBoundedUnder (· ≤ ·) (naturalDensity B) := by
    refine ⟨1, Filter.eventually_atTop.2 ⟨0, ?_⟩⟩
    intro N _
    exact naturalDensity_le_one B N
  have hcb := hb.isCoboundedUnder_ge
  have hl : Filter.atTop.IsBoundedUnder (· ≥ ·) (naturalDensity B) :=
    Filter.isBoundedUnder_of ⟨0, naturalDensity_nonneg B⟩
  have hzero : 0 ≤ lowerNaturalDensity B :=
    Filter.le_liminf_of_le hcb (Filter.Eventually.of_forall (naturalDensity_nonneg B))
  constructor
  · intro he ε hε
    exact Filter.frequently_atTop.mp ((Filter.liminf_le_iff hcb hl).mp he.le ε hε)
  · intro h
    apply le_antisymm _ hzero
    apply (Filter.liminf_le_iff hcb hl).2
    intro ε hε
    exact Filter.frequently_atTop.mpr (h ε hε)

theorem lowerNaturalDensity_nonneg (B : Set ℕ) : 0 ≤ lowerNaturalDensity B := by
  have hb : Filter.atTop.IsBoundedUnder (· ≤ ·) (naturalDensity B) := by
    refine ⟨1, Filter.eventually_atTop.2 ⟨0, ?_⟩⟩
    intro N _
    exact naturalDensity_le_one B N
  exact Filter.le_liminf_of_le hb.isCoboundedUnder_ge
    (Filter.Eventually.of_forall (naturalDensity_nonneg B))

/-- Positive lower natural density is exactly an eventual positive linear
lower bound for inclusive prefix counts. -/
theorem lowerNaturalDensity_ne_zero_iff (B : Set ℕ) :
    lowerNaturalDensity B ≠ 0 ↔
      ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ N ≥ k,
        c * ((N : ℝ) + 1) ≤ ((initialSegment B N).ncard : ℝ) := by
  have haux : lowerNaturalDensity B ≠ 0 ↔
      ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ N ≥ k, c ≤ naturalDensity B N := by
    constructor
    · intro hn
      have hh : ¬ (∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∃ N ≥ k, naturalDensity B N < ε) := by
        intro hf
        exact hn ((lowerNaturalDensity_eq_zero_iff B).2 hf)
      push Not at hh
      exact hh
    · rintro ⟨c, hc, k, hk⟩ he
      obtain ⟨N, hN, hlt⟩ := (lowerNaturalDensity_eq_zero_iff B).1 he c hc k
      exact (not_lt_of_ge (hk N hN)) hlt
  rw [haux]
  constructor <;> rintro ⟨c, hc, k, hk⟩ <;> refine ⟨c, hc, k, ?_⟩
  · intro N hN
    exact (le_div_iff₀ (by positivity)).mp (hk N hN)
  · intro N hN
    exact (le_div_iff₀ (by positivity)).mpr (hk N hN)

/-- Positive and zero-inclusive prefix counts differ by at most one. -/
theorem positive_prefix_le_initialSegment (A : Set ℕ) (N : ℕ) :
    (A ∩ Icc 1 N).ncard ≤ (initialSegment A N).ncard := by
  apply Set.ncard_le_ncard _ (prefix_finite A N)
  intro x hx
  exact ⟨hx.1, Nat.zero_le _, hx.2.2⟩

theorem initialSegment_le_positive_prefix_add_one (A : Set ℕ) (N : ℕ) :
    (initialSegment A N).ncard ≤ (A ∩ Icc 1 N).ncard + 1 := by
  have hs : initialSegment A N ⊆ insert 0 (A ∩ Icc 1 N) := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · right
      exact ⟨hx.1, by omega, hx.2.2⟩
  have hf : (insert 0 (A ∩ Icc 1 N)).Finite :=
    ((finite_Icc 1 N).subset inter_subset_right).insert 0
  exact (Set.ncard_le_ncard hs hf).trans (Set.ncard_insert_le 0 _)

theorem initialSegment_ncard_mono (B : Set ℕ) {N M : ℕ} (h : N ≤ M) :
    (initialSegment B N).ncard ≤ (initialSegment B M).ncard := by
  apply Set.ncard_le_ncard _ (prefix_finite B M)
  intro x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.trans h⟩

/-- The eventual cubic count condition is the pointwise version of the
counterexample condition proved globally in `Partial`. -/
def EventuallyPositiveCubicCount (A : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ N ≥ k,
    c * (N : ℝ) ≤ ((A ∩ Icc 1 N).ncard : ℝ) ^ (3 : ℕ)

/-- For a B₃ set, nonzero liminf in the target is equivalent to an eventual
positive cubic counting density. No infinitude hypothesis is required. -/
theorem density_liminf_ne_zero_iff_cubic_count (A : Set ℕ) (hA : NtupleCondition A 3) :
    Filter.atTop.liminf (Partial.density A) ≠ 0 ↔ EventuallyPositiveCubicCount A := by
  have hroot (x : ℝ) (hx : 0 ≤ x) : (x ^ (1/3 : ℝ)) ^ (3 : ℕ) = x := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (x := x) (n := 3) hx (by norm_num)
  rw [Partial.density_liminf_ne_zero_iff A hA]
  constructor
  · rintro ⟨c, hc, k, hk⟩
    refine ⟨c ^ (3 : ℕ), by positivity, max k 1, ?_⟩
    intro N hN
    have hNpos : 1 ≤ N := (le_max_right k 1).trans hN
    have hp : 0 < (N : ℝ) ^ (1/3 : ℝ) := by positivity
    have hh : c * (N : ℝ) ^ (1/3 : ℝ) ≤ ((A ∩ Icc 1 N).ncard : ℝ) := by
      apply (le_div_iff₀ hp).mp
      exact hk N ((le_max_left k 1).trans hN)
    have hc0 : 0 ≤ c * (N : ℝ) ^ (1/3 : ℝ) := by positivity
    have hh3 := pow_le_pow_left₀ hc0 hh 3
    rw [mul_pow, hroot (N : ℝ) (by positivity)] at hh3
    exact hh3
  · rintro ⟨c, hc, k, hk⟩
    let d : ℝ := c ^ (1/3 : ℝ)
    have hd : 0 < d := by dsimp [d]; positivity
    refine ⟨d, hd, max k 1, ?_⟩
    intro N hN
    have hNpos : 1 ≤ N := (le_max_right k 1).trans hN
    have hp : 0 < (N : ℝ) ^ (1/3 : ℝ) := by positivity
    have hbound : d * (N : ℝ) ^ (1/3 : ℝ) ≤ ((A ∩ Icc 1 N).ncard : ℝ) := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
        (by norm_num : (3 : ℕ) ≠ 0)).mp
      rw [mul_pow, hroot (N : ℝ) (by positivity)]
      have hd3 : d ^ (3 : ℕ) = c := hroot c (le_of_lt hc)
      rw [hd3]
      exact hk N ((le_max_left k 1).trans hN)
    exact (le_div_iff₀ hp).mpr hbound

/-- An eventually positive cubic count forces positive lower natural density
of the triple sumset under B₃ uniqueness. -/
theorem cubic_count_implies_sumset_positive_density (A : Set ℕ)
    (hA : NtupleCondition A 3) (hCubic : EventuallyPositiveCubicCount A) :
    lowerNaturalDensity (tripleSumset A) ≠ 0 := by
  obtain ⟨c, hc, k, hk⟩ := hCubic
  apply (lowerNaturalDensity_ne_zero_iff _).2
  refine ⟨c / 36, by positivity, 3 * max k 1, ?_⟩
  intro M hM
  let N := M / 3
  have hMk : 3 * k ≤ M := (Nat.mul_le_mul_left 3 (le_max_left k 1)).trans hM
  have hM1 : 3 ≤ M := by
    have h := (Nat.mul_le_mul_left 3 (le_max_right k 1)).trans hM
    omega
  have hkN : k ≤ N := by dsimp [N]; omega
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have h3N : 3 * N ≤ M := by dsimp [N]; omega
  have hMN : M + 1 ≤ 6 * N := by dsimp [N] at *; omega
  have hcount : (A ∩ Icc 1 N).ncard ^ 3 ≤
      6 * (initialSegment (tripleSumset A) M).ncard := by
    have hpow := Nat.pow_le_pow_left (positive_prefix_le_initialSegment A N) 3
    have hmon := initialSegment_ncard_mono (tripleSumset A) h3N
    exact hpow.trans ((cube_le_six_sum_prefix_three_mul A hA N).trans
      (Nat.mul_le_mul_left 6 hmon))
  have hcountR : ((A ∩ Icc 1 N).ncard : ℝ) ^ (3 : ℕ) ≤
      6 * ((initialSegment (tripleSumset A) M).ncard : ℝ) := by
    exact_mod_cast hcount
  have hMNR : (M : ℝ) + 1 ≤ 6 * (N : ℝ) := by exact_mod_cast hMN
  have hmul : c * ((M : ℝ) + 1) ≤ 6 * (c * (N : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hMNR (le_of_lt hc)
    nlinarith
  have hcub := hk N hkN
  nlinarith

/-- Conversely, a positive lower natural density of the triple sumset implies
an eventually positive cubic count for `A`. This direction does not need B₃. -/
theorem sumset_positive_density_implies_cubic_count (A : Set ℕ)
    (hC : lowerNaturalDensity (tripleSumset A) ≠ 0) : EventuallyPositiveCubicCount A := by
  obtain ⟨c, hc, k, hk⟩ := (lowerNaturalDensity_ne_zero_iff _).1 hC
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
  refine ⟨c / 8, by positivity, max k K, ?_⟩
  intro N hN
  have hkN : k ≤ N := (le_max_left k K).trans hN
  have hKN : K ≤ N := (le_max_right k K).trans hN
  have hKNR : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
  have hcN : 1 < c * (N : ℝ) := by
    have hh : 1 / c < (N : ℝ) := lt_of_lt_of_le hK hKNR
    have hh' := (div_lt_iff₀ hc).mp hh
    nlinarith
  have hcountR : (1 : ℝ) < ((initialSegment (tripleSumset A) N).ncard : ℝ) := by
    have hh := hk N hkN
    nlinarith
  have hcount : 1 < (initialSegment (tripleSumset A) N).ncard := by exact_mod_cast hcountR
  have hA0 : 2 ≤ (initialSegment A N).ncard := by
    by_contra h
    have hsmall : (initialSegment A N).ncard ≤ 1 := by omega
    have hpow : (initialSegment A N).ncard ^ 3 ≤ 1 := by
      calc
        _ ≤ 1 ^ 3 := Nat.pow_le_pow_left hsmall 3
        _ = 1 := by norm_num
    have hbound := sum_prefix_le_cube A N
    omega
  have hplus := initialSegment_le_positive_prefix_add_one A N
  have hA1 : 1 ≤ (A ∩ Icc 1 N).ncard := by omega
  have hm : (initialSegment A N).ncard ≤ 2 * (A ∩ Icc 1 N).ncard := by omega
  have hpow := Nat.pow_le_pow_left hm 3
  have hpow' : (initialSegment A N).ncard ^ 3 ≤ 8 * (A ∩ Icc 1 N).ncard ^ 3 := by
    simpa [mul_pow] using hpow
  have hCnat : (initialSegment (tripleSumset A) N).ncard ≤
      8 * (A ∩ Icc 1 N).ncard ^ 3 := (sum_prefix_le_cube A N).trans hpow'
  have hCR : ((initialSegment (tripleSumset A) N).ncard : ℝ) ≤
      8 * ((A ∩ Icc 1 N).ncard : ℝ) ^ (3 : ℕ) := by exact_mod_cast hCnat
  have hh := hk N hkN
  nlinarith

/-- Exact equivalence of the two zero-liminf properties, for every B₃ set,
including finite sets and sets containing zero. -/
theorem sumset_lowerNaturalDensity_eq_zero_iff (A : Set ℕ) (hA : NtupleCondition A 3) :
    lowerNaturalDensity (tripleSumset A) = 0 ↔
      Filter.atTop.liminf (Partial.density A) = 0 := by
  have hne : lowerNaturalDensity (tripleSumset A) ≠ 0 ↔
      Filter.atTop.liminf (Partial.density A) ≠ 0 := by
    rw [density_liminf_ne_zero_iff_cubic_count A hA]
    exact ⟨sumset_positive_density_implies_cubic_count A,
      cubic_count_implies_sumset_positive_density A hA⟩
  constructor
  · intro h
    by_contra hh
    exact (hne.mpr hh) h
  · intro h
    by_contra hh
    exact (hne.mp hh) h

/-- The same equivalence displayed with the exact density expression in the
Erdős 41 specification. -/
theorem sumset_lowerNaturalDensity_eq_zero_iff_spec (A : Set ℕ)
    (hA : NtupleCondition A 3) :
    lowerNaturalDensity (tripleSumset A) = 0 ↔
      Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ) ^ (1/3 : ℝ)) = 0 :=
  sumset_lowerNaturalDensity_eq_zero_iff A hA

/-- Erdős 41 can be reformulated as vanishing lower natural density of the
three-fold sumset. This equivalence does not prove either side. -/
theorem erdos_41_iff_sumset_lowerNaturalDensity_eq_zero :
    (type_of% @Erdos41.erdos_41) ↔
      ∀ A : Set ℕ, NtupleCondition A 3 → A.Infinite →
        lowerNaturalDensity (tripleSumset A) = 0 := by
  change (∀ A : Set ℕ, NtupleCondition A 3 → A.Infinite →
    Filter.atTop.liminf (Partial.density A) = 0) ↔ _
  constructor
  · intro h A hA hInf
    exact (sumset_lowerNaturalDensity_eq_zero_iff A hA).2 (h A hA hInf)
  · intro h A hA hInf
    exact (sumset_lowerNaturalDensity_eq_zero_iff A hA).1 (h A hA hInf)

/-- A hypothetical counterexample exists exactly when some infinite B₃
set has triple sumset of positive lower natural density. This is a logical
reformulation, not a construction of such a set. -/
theorem refutation_iff_sumset_positive_density :
    (¬ (type_of% @Erdos41.erdos_41)) ↔
      ∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite ∧
        0 < lowerNaturalDensity (tripleSumset A) := by
  rw [erdos_41_iff_sumset_lowerNaturalDensity_eq_zero]
  push Not
  constructor
  · rintro ⟨A, hA, hInf, hne⟩
    exact ⟨A, hA, hInf, lt_of_le_of_ne (lowerNaturalDensity_nonneg _) (Ne.symm hne)⟩
  · rintro ⟨A, hA, hInf, hpos⟩
    exact ⟨A, hA, hInf, ne_of_gt hpos⟩

/-- The presence of zero in the sumset is exactly the presence of zero in `A`;
three occurrences of zero are allowed. -/
theorem zero_mem_tripleSumset_iff (A : Set ℕ) : 0 ∈ tripleSumset A ↔ 0 ∈ A := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    have ha0 : a = 0 := by omega
    simpa [ha0] using ha
  · intro h
    exact ⟨0, h, 0, h, 0, h, by simp⟩

/-- At `N = 0` the two inclusive prefixes agree, whether or not `A` contains zero. -/
theorem zero_prefix_sumset_eq (A : Set ℕ) :
    initialSegment (tripleSumset A) 0 = initialSegment A 0 := by
  ext n
  constructor
  · rintro ⟨hn, _, hnle⟩
    have hn0 : n = 0 := by omega
    subst n
    exact ⟨(zero_mem_tripleSumset_iff A).1 hn, Nat.zero_le _, le_rfl⟩
  · rintro ⟨hn, _, hnle⟩
    have hn0 : n = 0 := by omega
    subst n
    exact ⟨(zero_mem_tripleSumset_iff A).2 hn, Nat.zero_le _, le_rfl⟩

/-- A nonvacuous infinite B₃ example: the triple sumset of the powers of four
has zero lower natural density. -/
theorem powers4_tripleSumset_lowerNaturalDensity_eq_zero :
    lowerNaturalDensity (tripleSumset Partial.powers4) = 0 :=
  (sumset_lowerNaturalDensity_eq_zero_iff _ Partial.powers4_B3).2 Partial.powers4_liminf_zero

#print axioms tripleSumset_initialSegment_card_exact
#print axioms prefix_eq_range_bounded_triples
#print axioms sum_prefix_eq_card_bounded_triples
#print axioms finite_comparison
#print axioms choose_le_sum_prefix_three_mul
#print axioms sum_prefix_le_choose
#print axioms sum_prefix_le_cube
#print axioms cube_le_six_sum_prefix_three_mul
#print axioms zero_mem_tripleSumset_iff
#print axioms zero_prefix_sumset_eq
#print axioms powers4_tripleSumset_lowerNaturalDensity_eq_zero
#print axioms lowerNaturalDensity_ne_zero_iff
#print axioms density_liminf_ne_zero_iff_cubic_count
#print axioms cubic_count_implies_sumset_positive_density
#print axioms sumset_positive_density_implies_cubic_count
#print axioms sumset_lowerNaturalDensity_eq_zero_iff
#print axioms sumset_lowerNaturalDensity_eq_zero_iff_spec
#print axioms erdos_41_iff_sumset_lowerNaturalDensity_eq_zero
#print axioms refutation_iff_sumset_positive_density

end Erdos41.TripleSumPartial
