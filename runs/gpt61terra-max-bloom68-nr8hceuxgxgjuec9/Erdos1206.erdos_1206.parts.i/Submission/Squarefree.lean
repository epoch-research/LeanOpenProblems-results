import FormalConjecturesUtil

/-!
# Squarefree reduction for Erdős problem 1206

For cube-Sidon root sets in `[1, N]`, `M N` is the largest cardinality, and
`M_sf N` is the corresponding maximum when the roots are squarefree. We prove

* `M_sf N ≤ M N ≤ K * M_sf N + N / K` for every positive natural `K`;
  the division is **natural floor division**;
* the original positive-density assertion is equivalent to the same assertion
  restricted to squarefree roots (both root-set and cube-set versions).

The tail is covered by multiples of `k²` for `k > K`. Its natural cardinality
is at most `N / K`, using the telescoping estimate
`1 / (j + 1)² ≤ 1 / j - 1 / (j + 1)`. The proof does not assume the original
Erdős assertion and uses no unproved density lemma. The equivalence alone
neither proves nor disproves the original density assertion.
-/

open Filter Finset

namespace Erdos1206.SquarefreeReduction

def CubeSidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)

lemma cubeSidon_iff_image (A : Finset ℕ) :
    CubeSidon A ↔ IsSidon (A.image (fun n => n ^ 3) : Set ℕ) := by
  constructor
  · intro hr i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi₂
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj₂
    rcases hr a ha b hb c hc d hd heq with h | h
    · exact Or.inl ⟨congrArg (fun n : ℕ => n ^ 3) h.1, congrArg (fun n : ℕ => n ^ 3) h.2⟩
    · exact Or.inr ⟨congrArg (fun n : ℕ => n ^ 3) h.1, congrArg (fun n : ℕ => n ^ 3) h.2⟩
  · intro hs a ha b hb c hc d hd heq
    have ha' : a ^ 3 ∈ (A.image (fun n => n ^ 3) : Set ℕ) := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have hb' : b ^ 3 ∈ (A.image (fun n => n ^ 3) : Set ℕ) := Finset.mem_image.mpr ⟨b, hb, rfl⟩
    have hc' : c ^ 3 ∈ (A.image (fun n => n ^ 3) : Set ℕ) := Finset.mem_image.mpr ⟨c, hc, rfl⟩
    have hd' : d ^ 3 ∈ (A.image (fun n => n ^ 3) : Set ℕ) := Finset.mem_image.mpr ⟨d, hd, rfl⟩
    rcases hs (a^3) ha' (c^3) hc' (b^3) hb' (d^3) hd' heq with h | h
    · exact Or.inl ⟨Nat.pow_left_injective (by decide : 3 ≠ 0) h.1,
        Nat.pow_left_injective (by decide : 3 ≠ 0) h.2⟩
    · exact Or.inr ⟨Nat.pow_left_injective (by decide : 3 ≠ 0) h.1,
        Nat.pow_left_injective (by decide : 3 ≠ 0) h.2⟩

/-- The roots of S which belong to the finite ambient set U. -/
def cubeRoots (U S : Finset ℕ) : Finset ℕ := U.filter (fun n => n ^ 3 ∈ S)

lemma cubeRoots_subset (U S : Finset ℕ) : cubeRoots U S ⊆ U :=
  Finset.filter_subset _ _

lemma cubeRoots_image_eq {U S : Finset ℕ}
    (hsub : S ⊆ U.image (fun n => n ^ 3)) :
    (cubeRoots U S).image (fun n => n ^ 3) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ha).2
  · intro hx
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp (hsub hx)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, heq ▸ hx⟩, heq⟩

lemma cubeRoots_card_eq {U S : Finset ℕ} (hsub : S ⊆ U.image (fun n => n ^ 3)) :
    (cubeRoots U S).card = S.card := by
  calc
    _ = ((cubeRoots U S).image (fun n => n ^ 3)).card := by
      rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by decide : 3 ≠ 0))]
    _ = S.card := congrArg Finset.card (cubeRoots_image_eq hsub)

lemma cubeRoots_sidon {U S : Finset ℕ} (hsub : S ⊆ U.image (fun n => n ^ 3))
    (hs : IsSidon (S : Set ℕ)) : CubeSidon (cubeRoots U S) := by
  apply (cubeSidon_iff_image _).2
  rw [cubeRoots_image_eq hsub]
  exact hs

/-- All cubic-Sidon sets of positive roots up to N. -/
noncomputable def rootCandidates (N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Icc 1 N).powerset.filter CubeSidon

/-- All cubic-Sidon sets of squarefree positive roots up to N. -/
noncomputable def sfCandidates (N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Icc 1 N).powerset.filter (fun A => CubeSidon A ∧ ∀ n ∈ A, Squarefree n)

lemma mem_rootCandidates {N : ℕ} {A : Finset ℕ} :
    A ∈ rootCandidates N ↔ A ⊆ Icc 1 N ∧ CubeSidon A := by
  classical
  simp [rootCandidates]

lemma mem_sfCandidates {N : ℕ} {A : Finset ℕ} :
    A ∈ sfCandidates N ↔ A ⊆ Icc 1 N ∧ CubeSidon A ∧ ∀ n ∈ A, Squarefree n := by
  classical
  simp [sfCandidates]

/-- Maximum cardinality of a cubic-Sidon set of roots in [1,N]. -/
noncomputable def M (N : ℕ) : ℕ := (rootCandidates N).sup Finset.card

/-- Maximum cardinality of a cubic-Sidon set of squarefree roots in [1,N]. -/
noncomputable def M_sf (N : ℕ) : ℕ := (sfCandidates N).sup Finset.card

lemma card_le_M {N : ℕ} {A : Finset ℕ} (hsub : A ⊆ Icc 1 N) (hA : CubeSidon A) :
    A.card ≤ M N := by
  exact Finset.le_sup (mem_rootCandidates.mpr ⟨hsub, hA⟩)

lemma card_le_M_sf {N : ℕ} {A : Finset ℕ} (hsub : A ⊆ Icc 1 N) (hA : CubeSidon A)
    (hsf : ∀ n ∈ A, Squarefree n) : A.card ≤ M_sf N := by
  exact Finset.le_sup (mem_sfCandidates.mpr ⟨hsub, hA, hsf⟩)

lemma M_attained (N : ℕ) : ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ CubeSidon A ∧ A.card = M N := by
  classical
  have hnon : (rootCandidates N).Nonempty := by
    refine ⟨∅, mem_rootCandidates.mpr ⟨empty_subset _, ?_⟩⟩
    simp [CubeSidon]
  obtain ⟨A, hA, hcard⟩ := (rootCandidates N).exists_mem_eq_sup hnon Finset.card
  exact ⟨A, (mem_rootCandidates.mp hA).1, (mem_rootCandidates.mp hA).2, hcard.symm⟩

lemma M_sf_attained (N : ℕ) : ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ CubeSidon A ∧
    (∀ n ∈ A, Squarefree n) ∧ A.card = M_sf N := by
  classical
  have hnon : (sfCandidates N).Nonempty := by
    refine ⟨∅, mem_sfCandidates.mpr ⟨empty_subset _, ?_, ?_⟩⟩ <;> simp [CubeSidon]
  obtain ⟨A, hA, hcard⟩ := (sfCandidates N).exists_mem_eq_sup hnon Finset.card
  exact ⟨A, (mem_sfCandidates.mp hA).1, (mem_sfCandidates.mp hA).2.1,
    (mem_sfCandidates.mp hA).2.2, hcard.symm⟩

lemma M_sf_le_M (N : ℕ) : M_sf N ≤ M N := by
  obtain ⟨A, hsub, hs, hsf, hc⟩ := M_sf_attained N
  rw [← hc]
  exact card_le_M hsub hs

/-- Squarefree parts whose common square multiplier k² sends them into A. -/
noncomputable def sfFiber (N : ℕ) (A : Finset ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun t => Squarefree t ∧ k ^ 2 * t ∈ A)

lemma sfFiber_subset (N : ℕ) (A : Finset ℕ) (k : ℕ) : sfFiber N A k ⊆ Icc 1 N := by
  classical
  exact Finset.filter_subset _ _

lemma sfFiber_squarefree {N k : ℕ} {A : Finset ℕ} {t : ℕ} (ht : t ∈ sfFiber N A k) :
    Squarefree t := by
  classical
  exact (Finset.mem_filter.mp ht).2.1

lemma sfFiber_mem_A {N k : ℕ} {A : Finset ℕ} {t : ℕ} (ht : t ∈ sfFiber N A k) :
    k^2 * t ∈ A := by
  classical
  exact (Finset.mem_filter.mp ht).2.2

/-- Dividing a fixed fiber by its common nonzero square preserves the cubic-Sidon property. -/
lemma cubeSidon_sfFiber {N k : ℕ} {A : Finset ℕ} (hk : 0 < k) (hs : CubeSidon A) :
    CubeSidon (sfFiber N A k) := by
  intro a ha b hb c hc d hd habcd
  have hscaled : (k^2*a)^3 + (k^2*b)^3 = (k^2*c)^3 + (k^2*d)^3 := by
    calc
      _ = (k^2)^3 * (a^3+b^3) := by ring
      _ = (k^2)^3 * (c^3+d^3) := by rw [habcd]
      _ = _ := by ring
  rcases hs (k^2*a) (sfFiber_mem_A ha) (k^2*b) (sfFiber_mem_A hb)
      (k^2*c) (sfFiber_mem_A hc) (k^2*d) (sfFiber_mem_A hd) hscaled with h | h
  · exact Or.inl ⟨Nat.eq_of_mul_eq_mul_left (pow_pos hk 2) h.1,
      Nat.eq_of_mul_eq_mul_left (pow_pos hk 2) h.2⟩
  · exact Or.inr ⟨Nat.eq_of_mul_eq_mul_left (pow_pos hk 2) h.1,
      Nat.eq_of_mul_eq_mul_left (pow_pos hk 2) h.2⟩

lemma sfFiber_card_le {N k : ℕ} {A : Finset ℕ} (hk : 0 < k) (hs : CubeSidon A) :
    (sfFiber N A k).card ≤ M_sf N :=
  card_le_M_sf (sfFiber_subset N A k) (cubeSidon_sfFiber hk hs)
    (fun _ ht => sfFiber_squarefree ht)


/-- Uniqueness is not needed for the covering argument below, but records the
usual squarefree decomposition precisely. -/
theorem squarefree_decomposition_unique {k l t u : ℕ}
    (hk : 0 < k) (hl : 0 < l) (ht : Squarefree t) (hu : Squarefree u)
    (heq : k ^ 2 * t = l ^ 2 * u) : k = l ∧ t = u := by
  have hfac (p : ℕ) : 2 * k.factorization p + t.factorization p =
      2 * l.factorization p + u.factorization p := by
    have hf := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [Nat.factorization_mul (pow_ne_zero 2 (Nat.ne_of_gt hk)) ht.ne_zero,
      Nat.factorization_mul (pow_ne_zero 2 (Nat.ne_of_gt hl)) hu.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul] at hf
    exact hf
  have htu : t = u := by
    apply Nat.eq_of_factorization_eq ht.ne_zero hu.ne_zero
    intro p
    have htp := ht.natFactorization_le_one p
    have hup := hu.natFactorization_le_one p
    have hp := hfac p
    omega
  subst u
  have htpos : 0 < t := Nat.pos_of_ne_zero ht.ne_zero
  have hsq : k ^ 2 = l ^ 2 := Nat.eq_of_mul_eq_mul_right htpos heq
  exact ⟨Nat.pow_left_injective (by decide : 2 ≠ 0) hsq, rfl⟩

theorem exists_unique_squarefree_decomposition {n : ℕ} (hn : 0 < n) :
    ∃ k t : ℕ, 0 < k ∧ Squarefree t ∧ n = k ^ 2 * t ∧
      ∀ k' t' : ℕ, 0 < k' → Squarefree t' → n = k' ^ 2 * t' → k' = k ∧ t' = t := by
  obtain ⟨t, k, ht, hk, heq, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  refine ⟨k, t, hk, hsf, heq.symm, ?_⟩
  intro k' t' hk' ht' heq'
  exact squarefree_decomposition_unique hk' hk ht' hsf (heq'.symm.trans heq.symm)

/-- Positive integers at most N covered by squares k² with K < k ≤ N. -/
noncomputable def squareTail (N K : ℕ) : Finset ℕ :=
  (Ico K N).biUnion (fun j => (Ioc 0 N).filter (fun n => (j + 1) ^ 2 ∣ n))

lemma mem_squareTail_of_dvd {N K n k : ℕ}
    (hn : n ∈ Icc 1 N) (hk : K < k) (hdiv : k ^ 2 ∣ n) :
    n ∈ squareTail N K := by
  classical
  have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
  have hkn : k ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans (Nat.le_of_dvd hn0 hdiv)
  have hkn' : k ≤ N := hkn.trans (mem_Icc.mp hn).2
  refine mem_biUnion.mpr ⟨k - 1, ?_, ?_⟩
  · apply mem_Ico.mpr
    omega
  · apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨hn0, (mem_Icc.mp hn).2⟩, ?_⟩
    have : k - 1 + 1 = k := by omega
    simpa [this] using hdiv

/-- The tail is exactly the set of positive integers ≤ N divisible by a square
whose root is larger than K (with no further bound needed on that root). -/
lemma mem_squareTail_iff {N K n : ℕ} :
    n ∈ squareTail N K ↔ n ∈ Icc 1 N ∧ ∃ k : ℕ, K < k ∧ k ^ 2 ∣ n := by
  classical
  constructor
  · intro hn
    obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hnI, hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hnI
    refine ⟨Finset.mem_Icc.mpr ⟨hn0, hnN⟩, j + 1, ?_, hdiv⟩
    have hjK := (Finset.mem_Ico.mp hj).1
    omega
  · rintro ⟨hn, k, hk, hdiv⟩
    exact mem_squareTail_of_dvd hn hk hdiv

lemma inv_succ_sq_le_sub (j : ℕ) (hj : 0 < j) :
    (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
  have h0 : 0 < (j : ℝ) := by exact_mod_cast hj
  have h1 : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  calc
    _ ≤ 1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
      apply one_div_le_one_div_of_le (mul_pos h0 h1)
      push_cast
      nlinarith
    _ = _ := by
      push_cast
      field_simp; ring

lemma inv_succ_sq_sum_le (K N : ℕ) (hK : 0 < K) :
    (∑ j ∈ Ico K N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  by_cases hKN : K ≤ N
  · have htel : (∑ j ∈ Ico K N,
        ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))) =
        1 / (K : ℝ) - 1 / (N : ℝ) := by
      have heq : (∑ j ∈ Ico K N,
          ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))) =
          - ∑ j ∈ Ico K N, (1 / ((j + 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [heq, Finset.sum_Ico_sub (fun j : ℕ => (1 : ℝ) / (j : ℝ)) hKN]
      ring
    calc
      _ ≤ ∑ j ∈ Ico K N, ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact inv_succ_sq_le_sub j (lt_of_lt_of_le hK (mem_Ico.mp hj).1)
      _ = _ := htel
      _ ≤ _ := sub_le_self _ (by positivity)
  · have h : Ico K N = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge hKN)
    simp only [h, Finset.sum_empty]
    positivity

/-- For every K > 0, at most N/K positive integers ≤ N are divisible by
some square k² with k > K. The quotient in the conclusion is a real quotient. -/
theorem squareTail_card_le (N K : ℕ) (hK : 0 < K) :
    (squareTail N K).card ≤ (N : ℝ) / (K : ℝ) := by
  classical
  have hcard : (squareTail N K).card ≤ ∑ j ∈ Ico K N, N / (j + 1)^2 := by
    unfold squareTail
    refine Finset.card_biUnion_le.trans ?_
    apply Finset.sum_le_sum
    intro j hj
    exact (Nat.Ioc_filter_dvd_card_eq_div N ((j + 1) ^ 2)).le
  calc
    ((squareTail N K).card : ℝ) ≤ ∑ j ∈ Ico K N, ((N / (j + 1)^2 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ j ∈ Ico K N, (N : ℝ) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        ((N / (j + 1)^2 : ℕ) : ℝ) ≤ (N : ℝ) / (((j + 1)^2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; ring
    _ = (N : ℝ) * ∑ j ∈ Ico K N, ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)^2) := by
      rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 / (K : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (inv_succ_sq_sum_le K N hK) (by positivity)
    _ = _ := by ring


/-- The same tail estimate with natural-number floor division. -/
theorem squareTail_card_le_nat (N K : ℕ) (hK : 0 < K) :
    (squareTail N K).card ≤ N / K := by
  apply (Nat.le_div_iff_mul_le hK).2
  have hkr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hmul : ((squareTail N K).card : ℝ) * (K : ℝ) ≤ (N : ℝ) :=
    (le_div_iff₀ hkr).mp (squareTail_card_le N K hK)
  exact_mod_cast hmul

/-- The large-square-divisor tail, presented directly as a filter. -/
noncomputable def largeSquareDivisors (N K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun n => ∃ k : ℕ, K < k ∧ k ^ 2 ∣ n)

lemma squareTail_eq_largeSquareDivisors (N K : ℕ) :
    squareTail N K = largeSquareDivisors N K := by
  classical
  ext n
  simp only [mem_squareTail_iff, largeSquareDivisors, Finset.mem_filter]

/-- The number of positive n ≤ N with some square divisor k², k > K, is at
most `N / K`, where `/` is natural floor division. -/
theorem largeSquareDivisors_card_le (N K : ℕ) (hK : 0 < K) :
    (largeSquareDivisors N K).card ≤ N / K := by
  rw [← squareTail_eq_largeSquareDivisors]
  exact squareTail_card_le_nat N K hK

/-- The part of A covered by squarefree fibers with square root k ≤ K. -/
noncomputable def lowCover (N K : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Icc 1 K).biUnion (fun k => (sfFiber N A k).image (fun t => k ^ 2 * t))

lemma card_lowCover_le {N K : ℕ} {A : Finset ℕ} (hs : CubeSidon A) :
    (lowCover N K A).card ≤ K * M_sf N := by
  classical
  calc
    _ ≤ (Icc 1 K).card * M_sf N := by
      unfold lowCover
      apply Finset.card_biUnion_le_card_mul
      intro k hk
      apply Finset.card_image_le.trans
      exact sfFiber_card_le (by have := (Finset.mem_Icc.mp hk).1; omega) hs
    _ = _ := by simp

/-- Every positive element is either covered by one of the first K fibers or
has a square divisor with root larger than K. -/
lemma subset_lowCover_union_squareTail {N K : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 N) : A ⊆ lowCover N K A ∪ squareTail N K := by
  classical
  intro n hn
  have hnI := hsub hn
  have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hnI).1; omega
  obtain ⟨t, k, ht0, hk0, hdecomp, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn0
  have htN : t ≤ N := by
    have ht_le : t ≤ k ^ 2 * t := Nat.le_mul_of_pos_left t (pow_pos hk0 2)
    rw [hdecomp] at ht_le
    exact ht_le.trans (Finset.mem_Icc.mp hnI).2
  by_cases hkK : k ≤ K
  · apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk0, hkK⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨t, ?_, hdecomp⟩
    change t ∈ (Icc 1 N).filter (fun t => Squarefree t ∧ k ^ 2 * t ∈ A)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht0, htN⟩, hsf, hdecomp ▸ hn⟩
  · apply Finset.mem_union_right
    apply mem_squareTail_of_dvd hnI (by omega : K < k)
    exact ⟨t, hdecomp.symm⟩

/-- The finite squarefree reduction: the division is natural floor division. -/
theorem card_le_squarefree_reduction {N K : ℕ} {A : Finset ℕ}
    (hK : 0 < K) (hsub : A ⊆ Icc 1 N) (hs : CubeSidon A) :
    A.card ≤ K * M_sf N + N / K := by
  calc
    A.card ≤ (lowCover N K A).card + (squareTail N K).card :=
      (Finset.card_le_card (subset_lowCover_union_squareTail hsub)).trans (Finset.card_union_le _ _)
    _ ≤ _ := Nat.add_le_add (card_lowCover_le hs) (squareTail_card_le_nat N K hK)

/-- Uniform finite inequality comparing the two maxima, for all N and all K ≥ 1. -/
theorem M_le_squarefree_reduction (N K : ℕ) (hK : 0 < K) :
    M N ≤ K * M_sf N + N / K := by
  obtain ⟨A, hsub, hs, hcard⟩ := M_attained N
  rw [← hcard]
  exact card_le_squarefree_reduction hK hsub hs

/-- Both bounds between the two genuine finite maxima, in natural arithmetic. -/
theorem maxima_squarefree_bounds (N K : ℕ) (hK : 0 < K) :
    M_sf N ≤ M N ∧ M N ≤ K * M_sf N + N / K :=
  ⟨M_sf_le_M N, M_le_squarefree_reduction N K hK⟩

/-- The finite inequality directly for a Sidon set of cubes from the specification. -/
theorem cube_sidon_card_le_squarefree_reduction {N K : ℕ} {S : Finset ℕ}
    (hK : 0 < K) (hsub : S ⊆ (Icc 1 N).image (fun n => n ^ 3))
    (hs : IsSidon (S : Set ℕ)) : S.card ≤ K * M_sf N + N / K := by
  have h := card_le_squarefree_reduction (A := cubeRoots (Icc 1 N) S)
    hK (cubeRoots_subset _ _) (cubeRoots_sidon hsub hs)
  simpa only [cubeRoots_card_eq hsub] using h

/-- The squarefree integers among the possible positive roots. -/
noncomputable def squarefreeInterval (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter Squarefree

lemma subset_squarefreeInterval_iff {N : ℕ} {A : Finset ℕ} :
    A ⊆ squarefreeInterval N ↔ A ⊆ Icc 1 N ∧ ∀ n ∈ A, Squarefree n := by
  classical
  simp only [squarefreeInterval, Finset.subset_iff, Finset.mem_filter]
  constructor
  · intro h
    exact ⟨fun n hn => (h hn).1, fun n hn => (h hn).2⟩
  · rintro ⟨h1, h2⟩ n hn
    exact ⟨h1 hn, h2 n hn⟩

/-- Positive density of cubic-Sidon root sets inside the finite ambient sets U(N). -/
def RootDensityIn (U : ℕ → Finset ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ A : Finset ℕ,
    A ⊆ U N ∧ CubeSidon A ∧ c * (N : ℝ) ≤ (A.card : ℝ)

def RootDensity : Prop := RootDensityIn (fun N => Icc 1 N)
def SquarefreeRootDensity : Prop := RootDensityIn squarefreeInterval


/-- A quantitative, one-scale witness extraction. K is fixed independently of N. -/
theorem squarefree_witness_from_dense {N K : ℕ} {A : Finset ℕ} {c : ℝ}
    (hK : 0 < K) (hinv : 1 / (K : ℝ) ≤ c / 2)
    (hsub : A ⊆ Icc 1 N) (hs : CubeSidon A) (hcard : c * (N : ℝ) ≤ A.card) :
    ∃ B : Finset ℕ, B ⊆ squarefreeInterval N ∧ CubeSidon B ∧
      (c / 2 / (K : ℝ)) * (N : ℝ) ≤ (B.card : ℝ) := by
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hfin := card_le_squarefree_reduction hK hsub hs
  have hfinr : (A.card : ℝ) ≤ (K : ℝ) * (M_sf N : ℝ) + (N : ℝ) / (K : ℝ) := by
    calc
      _ ≤ ((K * M_sf N + N / K : ℕ) : ℝ) := by exact_mod_cast hfin
      _ ≤ _ := by
        push_cast
        exact add_le_add le_rfl (Nat.cast_div_le (α := ℝ) (m := N) (n := K))
  have htail : (N : ℝ) / (K : ℝ) ≤ (c / 2) * (N : ℝ) := by
    calc
      _ = (1 / (K : ℝ)) * (N : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv (by positivity)
  have hmain : (c / 2) * (N : ℝ) ≤ (K : ℝ) * (M_sf N : ℝ) := by
    nlinarith [hcard, hfinr, htail]
  obtain ⟨B, hsubB, hsB, hsfB, hB⟩ := M_sf_attained N
  refine ⟨B, (subset_squarefreeInterval_iff).2 ⟨hsubB, hsfB⟩, hsB, ?_⟩
  rw [hB]
  have hdiv : ((c / 2) * (N : ℝ)) / (K : ℝ) ≤ (M_sf N : ℝ) :=
    (div_le_iff₀ hKr).2 (by nlinarith [hmain])
  convert hdiv using 1; ring

/-- A single density c > 0 yields squarefree density c/(2K), for a fixed K. -/
theorem rootDensity_implies_squarefree (h : RootDensity) : SquarefreeRootDensity := by
  obtain ⟨c, hc, hN⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hc)
  let K := k + 1
  have hK : 0 < K := by dsimp [K]; omega
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hinv : 1 / (K : ℝ) ≤ c / 2 := le_of_lt (by simpa [K] using hk)
  refine ⟨c / 2 / (K : ℝ), by positivity, ?_⟩
  filter_upwards [hN] with N hA
  obtain ⟨A, hsub, hs, hcard⟩ := hA
  exact squarefree_witness_from_dense hK hinv hsub hs hcard

theorem squarefree_implies_rootDensity (h : SquarefreeRootDensity) : RootDensity := by
  obtain ⟨c, hc, hN⟩ := h
  refine ⟨c, hc, ?_⟩
  filter_upwards [hN] with N hA
  obtain ⟨A, hsub, hs, hcard⟩ := hA
  exact ⟨A, (subset_squarefreeInterval_iff.mp hsub).1, hs, hcard⟩

theorem rootDensity_iff_squarefree : RootDensity ↔ SquarefreeRootDensity :=
  ⟨rootDensity_implies_squarefree, squarefree_implies_rootDensity⟩

/-- The corresponding density claim for Sidon sets of cubes. -/
def CubeDensityIn (U : ℕ → Finset ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ S : Finset ℕ,
    S ⊆ (U N).image (fun n => n ^ 3) ∧ IsSidon (S : Set ℕ) ∧
      c * (N : ℝ) ≤ (S.card : ℝ)

/-- Passing from cubes to roots and back is lossless for any finite ambient sets. -/
theorem rootDensityIn_iff_cubeDensityIn (U : ℕ → Finset ℕ) :
    RootDensityIn U ↔ CubeDensityIn U := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h] with N hN
    obtain ⟨A, hsub, hs, hcard⟩ := hN
    refine ⟨A.image (fun n => n ^ 3), Finset.image_subset_image hsub,
      (cubeSidon_iff_image A).1 hs, ?_⟩
    rw [Finset.card_image_of_injective A (Nat.pow_left_injective (by decide : 3 ≠ 0))]
    exact hcard
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h] with N hN
    obtain ⟨S, hsub, hs, hcard⟩ := hN
    refine ⟨cubeRoots (U N) S, cubeRoots_subset _ _, cubeRoots_sidon hsub hs, ?_⟩
    simpa only [cubeRoots_card_eq hsub] using hcard

/-- Exactly the positive-density claim from the Erdős 1206 specification. -/
def CubicTarget : Prop := CubeDensityIn (fun N => Icc 1 N)

/-- The same claim, restricting the roots to squarefree natural numbers. -/
def SquarefreeCubicTarget : Prop := CubeDensityIn squarefreeInterval

lemma cubicTarget_iff_rootDensity : CubicTarget ↔ RootDensity :=
  (rootDensityIn_iff_cubeDensityIn _).symm

lemma squarefreeCubicTarget_iff_squarefreeRootDensity :
    SquarefreeCubicTarget ↔ SquarefreeRootDensity :=
  (rootDensityIn_iff_cubeDensityIn _).symm

/-- The original positive-density claim holds iff it holds for squarefree roots. -/
theorem cubicTarget_iff_squarefreeCubicTarget : CubicTarget ↔ SquarefreeCubicTarget :=
  cubicTarget_iff_rootDensity.trans
    (rootDensity_iff_squarefree.trans squarefreeCubicTarget_iff_squarefreeRootDensity.symm)

/-- Explicit cube-set version: the left side is the type of
`Erdos1206.erdos_1206.parts.i` in `Submission/Spec.lean`. -/
theorem erdos1206_iff_squarefree_cubes :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Icc 1 N).image (fun n => n ^ 3) ∧ IsSidon (S : Set ℕ) ∧
      c * (N : ℝ) ≤ (S.card : ℝ)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (squarefreeInterval N).image (fun n => n ^ 3) ∧ IsSidon (S : Set ℕ) ∧
      c * (N : ℝ) ≤ (S.card : ℝ)) :=
  cubicTarget_iff_squarefreeCubicTarget

/-- Explicit root-set version, with the squarefree condition on every root. -/
theorem erdos1206_iff_squarefree_roots :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Icc 1 N).image (fun n => n ^ 3) ∧ IsSidon (S : Set ℕ) ∧
      c * (N : ℝ) ≤ (S.card : ℝ)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ CubeSidon A ∧ (∀ n ∈ A, Squarefree n) ∧
      c * (N : ℝ) ≤ (A.card : ℝ)) := by
  constructor
  · intro h
    have hsf : SquarefreeRootDensity :=
      (cubicTarget_iff_rootDensity.trans rootDensity_iff_squarefree).mp h
    obtain ⟨c, hc, hN⟩ := hsf
    refine ⟨c, hc, ?_⟩
    filter_upwards [hN] with N hA
    obtain ⟨A, hsub, hs, hcard⟩ := hA
    exact ⟨A, (subset_squarefreeInterval_iff.mp hsub).1, hs,
      (subset_squarefreeInterval_iff.mp hsub).2, hcard⟩
  · rintro ⟨c, hc, hN⟩
    apply (cubicTarget_iff_rootDensity.trans rootDensity_iff_squarefree).mpr
    refine ⟨c, hc, ?_⟩
    filter_upwards [hN] with N hA
    obtain ⟨A, hsub, hs, hsf, hcard⟩ := hA
    exact ⟨A, subset_squarefreeInterval_iff.mpr ⟨hsub, hsf⟩, hs, hcard⟩

#print axioms cubeSidon_iff_image
#print axioms exists_unique_squarefree_decomposition
#print axioms squareTail_card_le_nat
#print axioms largeSquareDivisors_card_le
#print axioms card_le_squarefree_reduction
#print axioms maxima_squarefree_bounds
#print axioms cube_sidon_card_le_squarefree_reduction
#print axioms squarefree_witness_from_dense
#print axioms rootDensityIn_iff_cubeDensityIn
#print axioms erdos1206_iff_squarefree_cubes
#print axioms erdos1206_iff_squarefree_roots

end Erdos1206.SquarefreeReduction
