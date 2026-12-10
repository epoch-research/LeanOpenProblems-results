import FormalConjecturesUtil

/-!
# Preparatory counting and separation lemmas for Erdős 41

These lemmas use a multiset formulation of triple-sum uniqueness. They provide
finite counting estimates, signed-sum injectivity, prefix/tail separation, and
an exact reduction of the liminf statement. No resolution of the conjecture is
assumed in this module.
-/

open Filter Set

namespace Erdos41Tools
variable {α : Type} [AddCommMonoid α]

def NtupleCondition (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

noncomputable def ratio (A : Set ℕ) (N : ℕ) : ℝ :=
  (A ∩ Icc 1 N).ncard / (N : ℝ) ^ (1/3 : ℝ)

theorem truncation_finite (A : Set ℕ) (N : ℕ) : (A ∩ Icc 1 N).Finite :=
  (Set.finite_Icc 1 N).subset Set.inter_subset_right

theorem truncation_count (A : Set ℕ) (N : ℕ) :
    (A ∩ Icc 1 N).ncard = (truncation_finite A N).toFinset.card :=
  Set.ncard_eq_toFinset_card _ _

theorem exponent_pos : (0 : ℝ) < 1 / 3 := by norm_num

theorem denominator_pos (N : ℕ) (hN : 0 < N) :
    0 < (N : ℝ) ^ (1/3 : ℝ) := by positivity

theorem denominator_cube (N : ℕ) : ((N : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ) = N := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

theorem ratio_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ ratio A N := by
  unfold ratio
  positivity

theorem ratio_zero (A : Set ℕ) : ratio A 0 = 0 := by
  simp [ratio]

theorem nat_atTop_nontrivial : (Filter.atTop : Filter ℕ).NeBot := inferInstance

theorem liminf_one : (Filter.atTop : Filter ℕ).liminf (fun _ => (1 : ℝ)) = 1 :=
  Filter.liminf_const 1

theorem finite_initial_value_irrelevant (u : ℕ → ℝ) (c : ℝ) :
    atTop.liminf (fun N => if N = 0 then c else u N) = atTop.liminf u := by
  apply Filter.liminf_congr
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp [show n ≠ 0 by omega]

theorem positive_counts_eventually (A : Set ℕ) (hA : A.Infinite) :
    ∀ᶠ N in atTop, 0 < (A ∩ Icc 1 N).ncard := by
  obtain ⟨a, ha, hpos⟩ := hA.exists_gt 0
  filter_upwards [Filter.eventually_ge_atTop a] with N hN
  exact (Set.ncard_pos (truncation_finite A N)).2 ⟨a, ha, by omega, hN⟩

theorem triple_count_bound (A : Set ℕ) (hA : NtupleCondition A 3) (N : ℕ) :
    ((A ∩ Icc 1 N).ncard + 2).choose 3 ≤ 3 * N + 1 := by
  classical
  let S := A ∩ Icc 1 N
  let : Fintype S := (truncation_finite A N).fintype
  let f : Sym S 3 → Fin (3 * N + 1) := fun s =>
    ⟨((s : Multiset S).map Subtype.val).sum, by
      apply Nat.lt_succ_of_le
      calc
        ((s : Multiset S).map Subtype.val).sum ≤
            ((s : Multiset S).map Subtype.val).card • N :=
          Multiset.sum_le_card_nsmul _ _ (by
            intro x hx
            obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
            exact a.property.2.2)
        _ = 3 * N := by simp⟩
  have hf : Function.Injective f := by
    intro s t hst
    apply Sym.ext
    apply Multiset.map_injective Subtype.val_injective
    apply hA ((s : Multiset S).map Subtype.val) ((t : Multiset S).map Subtype.val)
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      exact a.property.1
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      exact a.property.1
    · simp
    · simp
    · exact congrArg Fin.val hst
  have h := Fintype.card_le_of_injective f hf
  simpa [Sym.card_sym_eq_choose, Set.fintypeCard_eq_ncard, S] using h

theorem cubic_count_bound (A : Set ℕ) (hA : NtupleCondition A 3) (N : ℕ) :
    (A ∩ Icc 1 N).ncard ^ 3 ≤ 18 * N + 6 := by
  let m := (A ∩ Icc 1 N).ncard
  have hcount : (m+2).choose 3 ≤ 3*N+1 := triple_count_bound A hA N
  have hpoly : m*(m+1)*(m+2) = 6*((m+2).choose 3) := by
    have h := Nat.ascFactorial_eq_factorial_mul_choose' m 3
    norm_num [Nat.ascFactorial] at h
    nlinarith [h]
  nlinarith [hpoly]

theorem ratio_le_three (A : Set ℕ) (hA : NtupleCondition A 3) (N : ℕ) :
    ratio A N ≤ 3 := by
  by_cases hN : N = 0
  · simp [hN, ratio_zero]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hden := denominator_pos N hNpos
  apply (div_le_iff₀ hden).2
  have hcube := denominator_cube N
  have hc : ((A ∩ Icc 1 N).ncard : ℝ)^3 ≤ 18 * (N : ℝ) + 6 := by
    exact_mod_cast cubic_count_bound A hA N
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  by_contra! h
  have h' := pow_lt_pow_left₀ h (by positivity) (by decide : (3 : ℕ) ≠ 0)
  nlinarith [h']

theorem liminf_default_excluded (A : Set ℕ) (hA : NtupleCondition A 3) :
    {b : ℝ | ∀ᶠ N in atTop, b ≤ ratio A N}.Nonempty ∧
    BddAbove {b : ℝ | ∀ᶠ N in atTop, b ≤ ratio A N} := by
  constructor
  · exact ⟨0, Filter.Eventually.of_forall (ratio_nonneg A)⟩
  · refine ⟨3, ?_⟩
    intro b hb
    obtain ⟨N, hN⟩ := hb.exists
    exact hN.trans (ratio_le_three A hA N)

theorem liminf_nonneg (A : Set ℕ) (hA : NtupleCondition A 3) :
    0 ≤ atTop.liminf (ratio A) := by
  apply Filter.le_liminf_of_le
    (Filter.isBoundedUnder_of ⟨3, ratio_le_three A hA⟩).isCoboundedUnder_ge
  exact Filter.Eventually.of_forall (ratio_nonneg A)

theorem liminf_zero_iff_arbitrarily_small (A : Set ℕ) (hA : NtupleCondition A 3) :
    atTop.liminf (ratio A) = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ratio A N < ε := by
  have hlow : atTop.IsBoundedUnder (· ≥ ·) (ratio A) :=
    Filter.isBoundedUnder_of ⟨0, ratio_nonneg A⟩
  have hupp : atTop.IsBoundedUnder (· ≤ ·) (ratio A) :=
    Filter.isBoundedUnder_of ⟨3, ratio_le_three A hA⟩
  have hcob := hupp.isCoboundedUnder_ge
  constructor
  · intro h ε hε
    exact Filter.frequently_atTop.1 ((Filter.liminf_le_iff hcob hlow).1 h.le ε hε)
  · intro h
    apply le_antisymm ?_ (liminf_nonneg A hA)
    exact (Filter.liminf_le_iff hcob hlow).2 fun ε hε =>
      Filter.frequently_atTop.2 (h ε hε)

theorem liminf_ne_zero_iff_eventually_positive (A : Set ℕ) (hA : NtupleCondition A 3) :
    atTop.liminf (ratio A) ≠ 0 ↔
      ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ N ≥ M, c ≤ ratio A N := by
  rw [ne_eq, liminf_zero_iff_arbitrarily_small A hA]
  push Not
  rfl

theorem condition_is_full_B3 (A : Set ℕ) :
    NtupleCondition A 3 ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      ∀ d ∈ A, ∀ e ∈ A, ∀ f ∈ A,
        a + b + c = d + e + f →
        ({a, b, c} : Multiset ℕ) = {d, e, f} := by
  constructor
  · intro h a ha b hb c hc d hd e he f hf heq
    apply h {a, b, c} {d, e, f}
    · simp [ha, hb, hc]
    · simp [hd, he, hf]
    · simp
    · simp
    · simpa [add_assoc] using heq
  · intro h I J hI hJ hIc hJc hsum
    obtain ⟨a,b,c,rfl⟩ := Multiset.card_eq_three.mp hIc
    obtain ⟨d,e,f,rfl⟩ := Multiset.card_eq_three.mp hJc
    apply h a (hI a (by simp)) b (hI b (by simp)) c (hI c (by simp))
      d (hJ d (by simp)) e (hJ e (by simp)) f (hJ f (by simp))
    simpa [add_assoc] using hsum

theorem exact_negation_characterization :
    (¬ (∀ A : Set ℕ, NtupleCondition A 3 → A.Infinite →
      atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0)) ↔
    ∃ A : Set ℕ, NtupleCondition A 3 ∧ A.Infinite ∧
      ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ N ≥ M, c ≤ ratio A N := by
  change (¬ (∀ A : Set ℕ, NtupleCondition A 3 → A.Infinite →
    atTop.liminf (ratio A) = 0)) ↔ _
  push Not
  constructor
  · rintro ⟨A, hA, hInf, hne⟩
    exact ⟨A, hA, hInf, (liminf_ne_zero_iff_eventually_positive A hA).1 hne⟩
  · rintro ⟨A, hA, hInf, hpos⟩
    exact ⟨A, hA, hInf, (liminf_ne_zero_iff_eventually_positive A hA).2 hpos⟩


section Monoid
variable {α : Type} [AddCommMonoid α] {A P Q : Set α}

/-- Padding both multisets by the same element lowers the tuple length. -/
theorem ntupleCondition_of_succ {n : ℕ}
    (hA : NtupleCondition A (n + 1)) (hne : A.Nonempty) :
    NtupleCondition A n := by
  obtain ⟨a, ha⟩ := hne
  intro I J hI hJ hIc hJc hsum
  apply (Multiset.cons_inj_right a).mp
  apply hA (a ::ₘ I) (a ::ₘ J)
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hI x hx
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hJ x hx
  · simp [hIc]
  · simp [hJc]
  · simpa only [Multiset.sum_cons] using congrArg (a + ·) hsum

/-- In particular, the actual full B3 condition implies B2 for a nonempty set. -/
theorem B3_implies_B2 (hA : NtupleCondition A 3) (hne : A.Nonempty) :
    NtupleCondition A 2 :=
  ntupleCondition_of_succ hA hne

/-- The signed-pair uniqueness argument in its multiset form.

Only `c ∉ I` is needed: the corresponding absence on the other side follows
from the conclusion. The positive pair may have two equal entries.
-/
theorem signed_pair_unique (hA : NtupleCondition A 3)
    {I J : Multiset α} {c c' : α}
    (hI : ∀ x ∈ I, x ∈ A) (hJ : ∀ x ∈ J, x ∈ A)
    (hIc : I.card = 2) (hJc : J.card = 2)
    (hc : c ∈ A) (hc' : c' ∈ A) (habsent : c ∉ I)
    (hsum : I.sum + c' = J.sum + c) :
    I = J ∧ c = c' := by
  have ht : c' ::ₘ I = c ::ₘ J := by
    apply hA (c' ::ₘ I) (c ::ₘ J)
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hc'
      · exact hI x hx
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact hJ x hx
    · simp [hIc]
    · simp [hJc]
    · simpa [add_comm] using hsum
  have hmem : c ∈ c' ::ₘ I := by
    rw [ht]
    exact Multiset.mem_cons_self _ _
  have hcc' : c = c' := (Multiset.mem_cons.mp hmem).resolve_right habsent
  subst c'
  exact ⟨(Multiset.cons_inj_right c).mp ht, rfl⟩

/-- A summand from `P` and an unordered pair from disjoint `Q` are uniquely
recoverable from their sum. No ordering, finiteness, or positivity is required. -/
theorem mixed_pair_unique (hA : NtupleCondition A 3)
    (hP : P ⊆ A) (hQ : Q ⊆ A) (hPQ : Disjoint P Q)
    {p p' : α} (hp : p ∈ P) (hp' : p' ∈ P)
    {I J : Multiset α}
    (hI : ∀ x ∈ I, x ∈ Q) (hJ : ∀ x ∈ J, x ∈ Q)
    (hIc : I.card = 2) (hJc : J.card = 2)
    (hsum : p + I.sum = p' + J.sum) :
    p = p' ∧ I = J := by
  have habsent : p' ∉ I := fun hx => Set.disjoint_left.mp hPQ hp' (hI p' hx)
  obtain ⟨hIJ, hpp'⟩ := signed_pair_unique hA
    (fun x hx => hQ (hI x hx)) (fun x hx => hQ (hJ x hx))
    hIc hJc (hP hp') (hP hp) habsent (by simpa [add_comm] using hsum)
  exact ⟨hpp'.symm, hIJ⟩

end Monoid

section Pairs
variable {α : Type} {S : Set α}

/-- Forget the set-membership proofs in an unordered pair. -/
def pairMultiset (s : Sym S 2) : Multiset α :=
  (s : Multiset S).map Subtype.val

@[simp]
theorem pairMultiset_card (s : Sym S 2) : (pairMultiset s).card = 2 := by
  simp [pairMultiset]

theorem pairMultiset_subset (s : Sym S 2) : ∀ x ∈ pairMultiset s, x ∈ S := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
  exact a.property

theorem pairMultiset_injective : Function.Injective (pairMultiset (S := S)) := by
  intro s t h
  apply Sym.ext
  exact Multiset.map_injective Subtype.val_injective h

end Pairs

section Signed
variable {A : Set ℕ}

/-- Natural-number equation version of signed-sum uniqueness.
There is deliberately no subtraction in `ℕ`. -/
theorem signed_sum_unique (hA : NtupleCondition A 3)
    {a b c a' b' c' : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ha' : a' ∈ A) (hb' : b' ∈ A) (hc' : c' ∈ A)
    (hca : c ≠ a) (hcb : c ≠ b)
    (heq : a + b + c' = a' + b' + c) :
    ({a, b} : Multiset ℕ) = {a', b'} ∧ c = c' := by
  apply signed_pair_unique hA (I := {a, b}) (J := {a', b'})
  · simp [ha, hb]
  · simp [ha', hb']
  · simp
  · simp
  · exact hc
  · exact hc'
  · simp [hca, hcb]
  · simpa [add_assoc] using heq

/-- The equivalent integer-valued `a + b - c` version. -/
theorem signed_sum_int_unique (hA : NtupleCondition A 3)
    {a b c a' b' c' : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ha' : a' ∈ A) (hb' : b' ∈ A) (hc' : c' ∈ A)
    (hca : c ≠ a) (hcb : c ≠ b)
    (heq : (a : ℤ) + b - c = (a' : ℤ) + b' - c') :
    ({a, b} : Multiset ℕ) = {a', b'} ∧ c = c' := by
  have hn : a + b + c' = a' + b' + c := by omega
  exact signed_sum_unique hA ha hb hc ha' hb' hc' hca hcb hn

/-- An unordered positive pair and a negative summand absent from that pair.
"Positive" refers to the signs, not strict positivity of the natural values. -/
def SignedPair (A : Set ℕ) :=
  {x : Sym A 2 × A // x.2 ∉ (x.1 : Multiset A)}

/-- The signed sum is evaluated in `ℤ`, not using truncated natural subtraction. -/
def signedPairValue (x : SignedPair A) : ℤ :=
  ((pairMultiset x.1.1).sum : ℤ) - (x.1.2.val : ℤ)

/-- Genuine injectivity on unordered pairs, with the negative summand absent. -/
theorem signedPairValue_injective (hA : NtupleCondition A 3) :
    Function.Injective (signedPairValue (A := A)) := by
  intro x y hxy
  have heq : (pairMultiset x.1.1).sum + y.1.2.val =
      (pairMultiset y.1.1).sum + x.1.2.val := by
    unfold signedPairValue at hxy
    omega
  have habsent : x.1.2.val ∉ pairMultiset x.1.1 := by
    intro hx
    obtain ⟨a, ha, heq⟩ := Multiset.mem_map.mp hx
    have hac : a = x.1.2 := Subtype.ext heq
    exact x.2 (hac ▸ ha)
  obtain ⟨hs, hc⟩ := signed_pair_unique hA
    (pairMultiset_subset x.1.1) (pairMultiset_subset y.1.1)
    (pairMultiset_card x.1.1) (pairMultiset_card y.1.1)
    x.1.2.property y.1.2.property habsent heq
  apply Subtype.ext
  exact Prod.ext (pairMultiset_injective hs) (Subtype.ext hc)

end Signed

section Mixed
variable {α : Type} [AddCommMonoid α] {A P Q : Set α}

/-- Sum of one element of `P` and an unordered pair of elements of `Q`. -/
def mixedSum (x : P × Sym Q 2) : α := x.1.val + (pairMultiset x.2).sum

theorem mixedSum_injective (hA : NtupleCondition A 3)
    (hP : P ⊆ A) (hQ : Q ⊆ A) (hPQ : Disjoint P Q) :
    Function.Injective (mixedSum (P := P) (Q := Q)) := by
  intro x y hxy
  obtain ⟨hp, hs⟩ := mixed_pair_unique hA hP hQ hPQ
    x.1.property y.1.property
    (pairMultiset_subset x.2) (pairMultiset_subset y.2)
    (pairMultiset_card x.2) (pairMultiset_card y.2) hxy
  exact Prod.ext (Subtype.ext hp) (pairMultiset_injective hs)

end Mixed

section Differences
variable {A P Q : Set ℕ}

/-- Integer differences of two natural elements of `S`. -/
def differenceSet (S : Set ℕ) : Set ℤ :=
  {d | ∃ p ∈ S, ∃ p' ∈ S, d = (p : ℤ) - (p' : ℤ)}

/-- `(S + S) - (S + S)` in `ℤ`. Here `2S` is a two-fold sumset, not
pointwise doubling; all four entries may repeat. -/
def doubleDifferenceSet (S : Set ℕ) : Set ℤ :=
  {d | ∃ q₁ ∈ S, ∃ q₂ ∈ S, ∃ q₃ ∈ S, ∃ q₄ ∈ S,
    d = ((q₁ : ℤ) + (q₂ : ℤ)) - ((q₃ : ℤ) + (q₄ : ℤ))}

/-- Any collision between a `P - P` difference and a `2Q - 2Q` difference
is trivial when `P` and `Q` are disjoint subsets of a full B3 set. -/
theorem difference_collision_trivial (hA : NtupleCondition A 3)
    (hP : P ⊆ A) (hQ : Q ⊆ A) (hPQ : Disjoint P Q)
    {p p' q₁ q₂ q₃ q₄ : ℕ}
    (hp : p ∈ P) (hp' : p' ∈ P)
    (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hq₃ : q₃ ∈ Q) (hq₄ : q₄ ∈ Q)
    (heq : (p : ℤ) - (p' : ℤ) =
      ((q₁ : ℤ) + (q₂ : ℤ)) - ((q₃ : ℤ) + (q₄ : ℤ))) :
    p = p' ∧ ({q₁, q₂} : Multiset ℕ) = {q₃, q₄} := by
  have hn : p + (q₃ + q₄) = p' + (q₁ + q₂) := by omega
  have h := mixed_pair_unique hA hP hQ hPQ hp hp'
    (I := {q₃, q₄}) (J := {q₁, q₂})
    (by simp [hq₃, hq₄]) (by simp [hq₁, hq₂])
    (by simp) (by simp) (by simpa using hn)
  exact ⟨h.1, h.2.symm⟩

/-- The requested nonzero difference-set disjointness, with no finiteness or
order separation assumption beyond disjointness of `P` and `Q`. -/
theorem nonzero_differences_disjoint (hA : NtupleCondition A 3)
    (hP : P ⊆ A) (hQ : Q ⊆ A) (hPQ : Disjoint P Q) :
    Disjoint (differenceSet P \ {0}) (doubleDifferenceSet Q) := by
  apply Set.disjoint_left.mpr
  intro d hd hq
  obtain ⟨p, hp, p', hp', hdiff⟩ := hd.1
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, q₄, hq₄, hdouble⟩ := hq
  have hpp' := (difference_collision_trivial hA hP hQ hPQ
    hp hp' hq₁ hq₂ hq₃ hq₄ (hdiff.symm.trans hdouble)).1
  have hd0 : d = 0 := by simp [hdiff, hpp']
  exact hd.2 (Set.mem_singleton_iff.mpr hd0)

/-- Specialization to a positive prefix and the entire tail of `A`. -/
theorem prefix_tail_differences_disjoint (hA : NtupleCondition A 3) (M : ℕ) :
    Disjoint (differenceSet (A ∩ Set.Icc 1 M) \ {0})
      (doubleDifferenceSet (A ∩ Set.Ioi M)) := by
  apply nonzero_differences_disjoint hA Set.inter_subset_left Set.inter_subset_left
  apply Set.disjoint_left.mpr
  intro x hx hx'
  exact (not_lt_of_ge hx.2.2) hx'.2

end Differences

section FiniteCounting
variable {α : Type} [AddCommMonoid α] {A : Set α}

/-- Exact finite pigeonhole bound. `Sym Q 2` is the collection of unordered
pairs WITH repetition, hence its cardinality is `(Q.card + 1).choose 2`. -/
theorem mixed_sum_count_le (hA : NtupleCondition A 3) (P Q R : Finset α)
    (hP : (P : Set α) ⊆ A) (hQ : (Q : Set α) ⊆ A)
    (hPQ : Disjoint (P : Set α) (Q : Set α))
    (hR : ∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ Q, p + q + r ∈ R) :
    P.card * (Q.card + 1).choose 2 ≤ R.card := by
  classical
  let f : P × Sym Q 2 → R := fun x =>
    ⟨mixedSum (P := (P : Set α)) (Q := (Q : Set α)) x, by
      obtain ⟨q, r, hqr⟩ := Multiset.card_eq_two.mp
        (show (x.2 : Multiset Q).card = 2 by simp)
      simpa [mixedSum, pairMultiset, hqr, add_assoc] using
        hR x.1.val x.1.property q.val q.property r.val r.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply mixedSum_injective hA hP hQ hPQ
    exact congrArg Subtype.val hxy
  have h := Fintype.card_le_of_injective f hf
  simpa [Sym.card_sym_eq_choose, Nat.add_assoc] using h

end FiniteCounting

section IntervalCounting
variable {A P Q : Set ℕ}

/-- If all mixed sums lie in the inclusive integer interval `[L,U]`, their
number is at most the exact interval length `U + 1 - L` (natural subtraction).
The statement also handles empty domains and reversed intervals. -/
theorem mixed_sum_interval_bound (hA : NtupleCondition A 3) (P Q : Finset ℕ)
    (hP : (P : Set ℕ) ⊆ A) (hQ : (Q : Set ℕ) ⊆ A)
    (hPQ : Disjoint (P : Set ℕ) (Q : Set ℕ)) (L U : ℕ)
    (hrange : ∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ Q, p + q + r ∈ Set.Icc L U) :
    P.card * (Q.card + 1).choose 2 ≤ U + 1 - L := by
  have h := mixed_sum_count_le hA P Q (Finset.Icc L U) hP hQ hPQ
    (fun p hp q hq r hr => Finset.mem_Icc.mpr (hrange p hp q hq r hr))
  simpa using h

/-- Convenient interval-input form of the exact mixed-sum range bound. -/
theorem mixed_sum_bound_of_intervals (hA : NtupleCondition A 3) (P Q : Finset ℕ)
    (hP : (P : Set ℕ) ⊆ A) (hQ : (Q : Set ℕ) ⊆ A)
    (hPQ : Disjoint (P : Set ℕ) (Q : Set ℕ)) (lP uP lQ uQ : ℕ)
    (hPrange : ∀ p ∈ P, p ∈ Set.Icc lP uP)
    (hQrange : ∀ q ∈ Q, q ∈ Set.Icc lQ uQ) :
    P.card * (Q.card + 1).choose 2 ≤ uP + 2 * uQ + 1 - (lP + 2 * lQ) := by
  apply mixed_sum_interval_bound hA P Q hP hQ hPQ (lP + 2 * lQ) (uP + 2 * uQ)
  intro p hp q hq r hr
  obtain ⟨hpL, hpU⟩ := hPrange p hp
  obtain ⟨hqL, hqU⟩ := hQrange q hq
  obtain ⟨hrL, hrU⟩ := hQrange r hr
  constructor <;> omega

/-- Set/ncard version for finite `P` and `Q`. -/
theorem mixed_sum_interval_bound_ncard (hA : NtupleCondition A 3)
    (hP : P ⊆ A) (hQ : Q ⊆ A) (hPQ : Disjoint P Q)
    (hPfinite : P.Finite) (hQfinite : Q.Finite) (L U : ℕ)
    (hrange : ∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ Q, p + q + r ∈ Set.Icc L U) :
    P.ncard * (Q.ncard + 1).choose 2 ≤ U + 1 - L := by
  classical
  rw [Set.ncard_eq_toFinset_card P hPfinite, Set.ncard_eq_toFinset_card Q hQfinite]
  apply mixed_sum_interval_bound hA hPfinite.toFinset hQfinite.toFinset
    (by simpa only [Set.Finite.coe_toFinset] using hP)
    (by simpa only [Set.Finite.coe_toFinset] using hQ)
    (by simpa only [Set.Finite.coe_toFinset] using hPQ) L U
  intro p hp q hq r hr
  exact hrange p (hPfinite.mem_toFinset.mp hp) q (hQfinite.mem_toFinset.mp hq)
    r (hQfinite.mem_toFinset.mp hr)

/-- An exact finite prefix/tail bound in the original truncation notation.
The enclosing mixed-sum interval is `[1 + 2*(M+1), M + 2*N]`.
No condition such as `M < N` or nonemptiness is needed. -/
theorem prefix_tail_count_bound (hA : NtupleCondition A 3) (M N : ℕ) :
    (A ∩ Set.Icc 1 M).ncard * ((A ∩ Set.Icc (M + 1) N).ncard + 1).choose 2 ≤
      2 * N - M - 2 := by
  have h := mixed_sum_interval_bound_ncard hA
    (P := A ∩ Set.Icc 1 M) (Q := A ∩ Set.Icc (M + 1) N)
    Set.inter_subset_left Set.inter_subset_left
    (Set.disjoint_left.mpr (by
      rintro x ⟨_, hxL, hxU⟩ ⟨_, hx'L, hx'U⟩
      omega))
    ((Set.finite_Icc 1 M).subset Set.inter_subset_right)
    ((Set.finite_Icc (M + 1) N).subset Set.inter_subset_right)
    (1 + 2 * (M + 1)) (M + 2 * N)
    (by
      rintro p ⟨_, hpL, hpU⟩ q ⟨_, hqL, hqU⟩ r ⟨_, hrL, hrU⟩
      constructor <;> omega)
  omega

end IntervalCounting


end Erdos41Tools
