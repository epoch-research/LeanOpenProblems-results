import FormalConjecturesUtil

/-!
# Support for the strong multiset B₃ problem

`IsBh A r` is exactly the multiset condition in the candidate definition of
Erdős problem 241; repetitions are allowed. `maxSize` is the same finite
supremum, defined independently so that this module does not depend on the
problem's conjecture. The asymptotic results below are conditional obstructions,
not a construction of witnesses or a resolution of the conjecture.
-/

open Filter Finset
open scoped Asymptotics Topology

namespace B3

/-- All size-`r` multisets supported in `A` have distinct sums. -/
def IsBh (A : Finset ℕ) (r : ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = r → m₂.card = r →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- Strong B₃, including sums with repeated summands. -/
abbrev IsB3 (A : Finset ℕ) : Prop := IsBh A 3

/-- The multiset property is hereditary. -/
theorem IsBh.mono {A B : Finset ℕ} {r : ℕ}
    (hB : IsBh B r) (hAB : A ⊆ B) : IsBh A r := by
  intro m₁ m₂ h₁ h₂ hm₁ hm₂ hsum
  exact hB m₁ m₂ h₁ h₂ (fun x hx ↦ hAB (hm₁ x hx))
    (fun x hx ↦ hAB (hm₂ x hx)) hsum

/-- Padding both multisets by an element of `A` lowers the order by one. -/
theorem IsBh.of_succ {A : Finset ℕ} {r : ℕ}
    (h : IsBh A (r + 1)) (hA : A.Nonempty) : IsBh A r := by
  obtain ⟨a, ha⟩ := hA
  intro m₁ m₂ h₁ h₂ hm₁ hm₂ hsum
  apply (Multiset.cons_inj_right a).mp
  apply h (a ::ₘ m₁) (a ::ₘ m₂)
  · simp [h₁]
  · simp [h₂]
  · simpa using And.intro ha hm₁
  · simpa using And.intro ha hm₂
  · simpa using congrArg (a + ·) hsum

/-- In particular, subsets of strong B₃ sets are strong B₃. -/
theorem IsB3.hereditary {A B : Finset ℕ}
    (hB : IsB3 B) (hAB : A ⊆ B) : IsB3 A := hB.mono hAB

/-- A nonempty strong B₃ set is a B₂ set. -/
theorem IsB3.isB2 {A : Finset ℕ} (h : IsB3 A) (hA : A.Nonempty) : IsBh A 2 :=
  h.of_succ hA

/-- Pair sums in a strong B₃ set agree exactly up to exchanging the summands. -/
theorem IsB3.pair_sum_eq_iff {A : Finset ℕ} (h : IsB3 A)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    a + b = c + d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro hsum
    have heq := h.isB2 ⟨a, ha⟩ (a ::ₘ b ::ₘ 0) (c ::ₘ d ::ₘ 0)
      (by simp) (by simp) (by simpa using And.intro ha hb)
      (by simpa using And.intro hc hd) (by simpa using hsum)
    have hmem : a = c ∨ a = d := by
      have : a ∈ c ::ₘ d ::ₘ (0 : Multiset ℕ) := by rw [← heq]; simp
      simpa using this
    rcases hmem with rfl | rfl
    · exact Or.inl ⟨rfl, by simpa using heq⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [Multiset.cons_swap c a] at heq
      simpa using heq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

/-- An exact test for a supported solution to `a + b = c + d`.
This is the `a + b - c` membership test interpreted in `ℤ`, not with truncated
subtraction in `ℕ`; all three given summands must belong to `A`. -/
theorem IsB3.exists_add_eq_iff {A : Finset ℕ} (h : IsB3 A)
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    (∃ d ∈ A, a + b = c + d) ↔ c = a ∨ c = b := by
  constructor
  · rintro ⟨d, hd, hsum⟩
    rcases (h.pair_sum_eq_iff ha hb hc hd).mp hsum with heq | heq
    · exact Or.inl heq.1.symm
    · exact Or.inr heq.2.symm
  · rintro (rfl | rfl)
    · exact ⟨b, hb, rfl⟩
    · exact ⟨a, ha, Nat.add_comm _ _⟩

/-- Nontrivial mixed sums have unique representations: if `c` is not in the
numerator pair `p`, equality of the integer differences `p.sum - c` and
`q.sum - d` forces both parts to agree. The statement uses only addition
and needs just one exclusion. -/
theorem IsB3.mixed_sum_eq_iff {A : Finset ℕ} (h : IsB3 A)
    {p q : Multiset ℕ} {c d : ℕ} (hp : p.card = 2) (hq : q.card = 2)
    (hpA : ∀ x ∈ p, x ∈ A) (hqA : ∀ x ∈ q, x ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hcp : c ∉ p) :
    p.sum + d = q.sum + c ↔ c = d ∧ p = q := by
  constructor
  · intro hsum
    have heq : d ::ₘ p = c ::ₘ q := h _ _
      (by simp [hp]) (by simp [hq])
      (by simpa using And.intro hd hpA) (by simpa using And.intro hc hqA)
      (by simpa [Nat.add_comm] using hsum)
    have hmem : c ∈ d ::ₘ p := by rw [heq]; simp
    have hcd : c = d := (Multiset.mem_cons.mp hmem).resolve_right hcp
    refine ⟨hcd, ?_⟩
    subst d
    exact (Multiset.cons_inj_right c).mp heq
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Candidates in the interval `{1, …, N}`, using the exact multiset predicate. -/
noncomputable def candidates (N r : ℕ) : Finset (Finset ℕ) :=
  open scoped Classical in
  (Icc 1 N).powerset.filter (fun A ↦ IsBh A r)

/-- An independent name for the finite supremum defining the problem's `f`. -/
noncomputable def maxSize (N r : ℕ) : ℕ := (candidates N r).sup card

/-- Membership bridge from the finite search space to interval support and Bᵣ. -/
@[simp] theorem mem_candidates {A : Finset ℕ} {N r : ℕ} :
    A ∈ candidates N r ↔ A ⊆ Icc 1 N ∧ IsBh A r := by
  classical
  simp [candidates]

/-- Pointwise interval bounds are often more convenient for explicit constructions. -/
theorem mem_candidates_iff_bounds {A : Finset ℕ} {N r : ℕ} :
    A ∈ candidates N r ↔ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsBh A r := by
  simp only [mem_candidates, Finset.subset_iff, Finset.mem_Icc]

/-- Any supported Bᵣ construction supplies a lower bound for the finite maximum. -/
theorem card_le_maxSize {A : Finset ℕ} {N r : ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh A r) : A.card ≤ maxSize N r := by
  exact Finset.le_sup (f := card) (mem_candidates.mpr ⟨hAN, hA⟩)

/-- The finite maximum is attained, including at `N = 0`. -/
theorem maxSize_attained (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ IsBh A r ∧ maxSize N r = A.card := by
  have hempty : IsBh ∅ r := by
    intro m₁ m₂ _ _ h₁ h₂ _
    have hz₁ : m₁ = 0 := Multiset.eq_zero_of_forall_notMem (by simpa using h₁)
    have hz₂ : m₂ = 0 := Multiset.eq_zero_of_forall_notMem (by simpa using h₂)
    rw [hz₁, hz₂]
  have hne : (candidates N r).Nonempty :=
    ⟨∅, mem_candidates.mpr ⟨empty_subset _, hempty⟩⟩
  obtain ⟨A, hA, hcard⟩ := (candidates N r).exists_mem_eq_sup hne card
  exact ⟨A, (mem_candidates.mp hA).1, (mem_candidates.mp hA).2, hcard⟩

/-- Count unordered `r`-tuples by injecting their sums into `{1, …, r N}`.
The domain is `Sym A r`, i.e. size-`r` multisets over the subtype `A`. -/
theorem IsBh.choose_card_le {A : Finset ℕ} {N r : ℕ}
    (h : IsBh A r) (hAN : A ⊆ Icc 1 N) (hr : 0 < r) :
    (A.card + r - 1).choose r ≤ r * N := by
  let g : Sym A r → Multiset ℕ := fun m ↦ (m : Multiset A).map Subtype.val
  have hgcard (m : Sym A r) : (g m).card = r := by
    simp only [g, Multiset.card_map, Sym.card_coe]
  have hgsupp (m : Sym A r) : ∀ x ∈ g m, x ∈ A := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    exact y.property
  have hgmem (m : Sym A r) : (g m).sum ∈ Icc 1 (r * N) := by
    have hlo := Multiset.card_nsmul_le_sum
      (fun x hx ↦ (mem_Icc.mp (hAN (hgsupp m x hx))).1)
    have hhi := Multiset.sum_le_card_nsmul (g m) N
      (fun x hx ↦ (mem_Icc.mp (hAN (hgsupp m x hx))).2)
    rw [hgcard m] at hlo hhi
    simp only [smul_eq_mul, mul_one] at hlo hhi
    exact mem_Icc.mpr ⟨by omega, hhi⟩
  let f : Sym A r → ↥(Icc 1 (r * N)) := fun m ↦ ⟨(g m).sum, hgmem m⟩
  have hfinj : Function.Injective f := by
    intro m₁ m₂ hsum
    apply Sym.ext
    apply Multiset.map_injective Subtype.val_injective
    exact h _ _ (hgcard _) (hgcard _) (hgsupp _) (hgsupp _)
      (congrArg Subtype.val hsum)
  simpa only [Sym.card_sym_eq_choose, Fintype.card_coe, Nat.card_Icc,
    Nat.add_sub_cancel] using Fintype.card_le_of_injective f hfinj

/-- The elementary B₃ counting bound. It is not the sharp asymptotic constant. -/
theorem IsB3.card_cube_le {A : Finset ℕ} {N : ℕ}
    (h : IsB3 A) (hAN : A ⊆ Icc 1 N) : A.card ^ 3 ≤ 18 * N := by
  have hchoose : (A.card + 2).choose 3 ≤ 3 * N := by
    simpa only [show A.card + 3 - 1 = A.card + 2 by omega] using
      h.choose_card_le hAN (by decide : 0 < 3)
  calc
    A.card ^ 3 ≤ 6 * (A.card + 2).choose 3 := by
      have hp := Nat.pow_sub_le_descFactorial (A.card + 2) 3
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hp
      simpa only [Nat.add_assoc, Nat.add_sub_cancel, show Nat.factorial 3 = 6 by decide]
        using hp
    _ ≤ 6 * (3 * N) := Nat.mul_le_mul_left 6 hchoose
    _ = 18 * N := by ring

/-- The same bound for the maximum in the exact finite candidate problem. -/
theorem maxSize_cube_le (N : ℕ) : maxSize N 3 ^ 3 ≤ 18 * N := by
  obtain ⟨A, hAN, hA, hcard⟩ := maxSize_attained N 3
  rw [hcard]
  exact IsB3.card_cube_le hA hAN

/-- A fixed multiplicative gain above `1`, occurring frequently, obstructs
asymptotic equivalence to any eventually positive real-valued function. -/
theorem not_equiv_of_frequently_uniform_gain {F G : ℕ → ℝ} {c : ℝ}
    (hc : 1 < c) (hG : ∀ᶠ N in atTop, 0 < G N)
    (hgain : ∃ᶠ N in atTop, c * G N ≤ F N) : ¬ (F ~[atTop] G) := by
  intro heq
  have hratio : Tendsto (F / G) atTop (𝓝 (1 : ℝ)) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (hG.mono fun _ hN ↦ ne_of_gt hN)).mp heq
  have hlt : ∀ᶠ N in atTop, (F / G) N < c := hratio.eventually_lt_const hc
  have hlt' : ∀ᶠ N in atTop, F N < c * G N := by
    filter_upwards [hG, hlt] with N hpos hsmall
    exact (div_lt_iff₀ hpos).mp hsmall
  obtain ⟨N, hge, hless⟩ := (hgain.and_eventually hlt').exists
  exact (not_le_of_gt hless) hge

/-- The obstruction for the exact real-power expression in the B₃ problem. -/
theorem not_equiv_cuberoot_of_frequently_uniform_gain {F : ℕ → ℝ} {c : ℝ}
    (hc : 1 < c)
    (hgain : ∃ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ F N) :
    ¬ (F ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) := by
  apply not_equiv_of_frequently_uniform_gain hc _ hgain
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact Real.rpow_pos_of_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)) _

/-- Convert a cubic bound on an integer witness to a real cube-root gain.
This also holds at `N = 0`; no division by `N` is used. -/
theorem cuberoot_gain_of_cube_bound {N k : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : C * (N : ℝ) ≤ (k : ℝ) ^ 3) :
    C ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) := by
  calc
    C ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) =
        (C * (N : ℝ)) ^ ((1 : ℝ) / 3) :=
      (Real.mul_rpow hC (Nat.cast_nonneg N)).symm
    _ ≤ ((k : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (mul_nonneg hC (Nat.cast_nonneg N)) hbound (by norm_num)
    _ = (k : ℝ) := by
      simpa [one_div] using
        (Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (by decide : (3 : ℕ) ≠ 0))

/-- Arbitrarily large inputs with integer cubic witnesses give frequent uniform
gain. The constant `C` is real, so rational gains strictly between `1` and `2`
are not lost by rounding. -/
theorem frequently_gain_of_arbitrarily_large_cube_witnesses {F : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hw : ∀ M : ℕ, ∃ N ≥ M, ∃ k : ℕ,
      (k : ℝ) ≤ F N ∧ C * (N : ℝ) ≤ (k : ℝ) ^ 3) :
    ∃ᶠ N : ℕ in atTop, C ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ F N := by
  refine Filter.frequently_atTop.mpr fun M ↦ ?_
  obtain ⟨N, hNM, k, hkF, hcube⟩ := hw M
  exact ⟨N, hNM, (cuberoot_gain_of_cube_bound hC hcube).trans hkF⟩

/-- Conditional contradiction from arbitrarily large integer witnesses with
`k³ ≥ C N` for one fixed real constant `C > 1`. -/
theorem not_equiv_cuberoot_of_arbitrarily_large_cube_witnesses {F : ℕ → ℝ} {C : ℝ}
    (hC : 1 < C)
    (hw : ∀ M : ℕ, ∃ N ≥ M, ∃ k : ℕ,
      (k : ℝ) ≤ F N ∧ C * (N : ℝ) ≤ (k : ℝ) ^ 3) :
    ¬ (F ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) := by
  exact not_equiv_cuberoot_of_frequently_uniform_gain
    (Real.one_lt_rpow hC (by norm_num))
    (frequently_gain_of_arbitrarily_large_cube_witnesses (by linarith) hw)

/-- The same obstruction with a cubic inequality entirely in natural numbers. -/
theorem not_equiv_cuberoot_of_nat_cube_witnesses {F : ℕ → ℝ} {C : ℕ}
    (hC : 1 < C)
    (hw : ∀ M : ℕ, ∃ N ≥ M, ∃ k : ℕ, (k : ℝ) ≤ F N ∧ C * N ≤ k ^ 3) :
    ¬ (F ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) := by
  apply not_equiv_cuberoot_of_arbitrarily_large_cube_witnesses
    (C := (C : ℝ)) (by exact_mod_cast hC)
  intro M
  obtain ⟨N, hNM, k, hkF, hcube⟩ := hw M
  exact ⟨N, hNM, k, hkF, by exact_mod_cast hcube⟩

/-- A construction-level interface: sufficiently large B₃ sets on arbitrarily
large intervals would obstruct the claimed asymptotic for the finite maximum.
This theorem does not assert the existence of such a construction. -/
theorem not_maxSize_equiv_cuberoot_of_cube_witnesses {C : ℝ} (hC : 1 < C)
    (hw : ∀ M : ℕ, ∃ N ≥ M, ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ IsB3 A ∧ C * (N : ℝ) ≤ (A.card : ℝ) ^ 3) :
    ¬ ((fun N ↦ (maxSize N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) := by
  apply not_equiv_cuberoot_of_arbitrarily_large_cube_witnesses hC
  intro M
  obtain ⟨N, hNM, A, hAN, hA, hcube⟩ := hw M
  exact ⟨N, hNM, A.card, by exact_mod_cast card_le_maxSize hAN hA, hcube⟩

end B3

