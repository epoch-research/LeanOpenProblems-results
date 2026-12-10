import Mathlib

/-!
# The Bose–Chowla construction

A reusable finite-field construction of sets with unique unordered sums, including
repeated summands.  The final specialization gives a strong B₃ set of size `p` in
`[1, p ^ 3 - 2]` for every prime `p`.
-/

namespace Erdos241.BoseChowla

open Polynomial

/-- Strong B_r: equality of sums of two multisets of `r` elements of `A` implies
that the multisets themselves are equal. Repetitions are allowed. -/
def IsB (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ, m₁.card = r → m₂.card = r →
    (∀ a ∈ m₁, a ∈ A) → (∀ a ∈ m₂, a ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- The polynomial kernel: products of `r` linear factors at an element of
minimal-polynomial degree at least `r` uniquely determine their root multisets. -/
lemma product_injective_of_degree
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (θ : L) (r : ℕ) (hdeg : r ≤ (minpoly K θ).natDegree)
    {m₁ m₂ : Multiset K} (h₁ : m₁.card = r) (h₂ : m₂.card = r)
    (heq : (m₁.map (fun a ↦ θ - algebraMap K L a)).prod =
      (m₂.map (fun a ↦ θ - algebraMap K L a)).prod) : m₁ = m₂ := by
  by_cases hr : r = 0
  · exact (Multiset.card_eq_zero.mp (h₁.trans hr)).trans
      (Multiset.card_eq_zero.mp (h₂.trans hr)).symm
  let P : K[X] := (m₁.map (fun a ↦ X - C a)).prod
  let Q : K[X] := (m₂.map (fun a ↦ X - C a)).prod
  have hP : IsMonicOfDegree P r :=
    ⟨(natDegree_multiset_prod_X_sub_C_eq_card m₁).trans h₁,
      monic_multisetProd_X_sub_C m₁⟩
  have hQ : IsMonicOfDegree Q r :=
    ⟨(natDegree_multiset_prod_X_sub_C_eq_card m₂).trans h₂,
      monic_multisetProd_X_sub_C m₂⟩
  have heval : aeval θ (P - Q) = 0 := by
    simpa [P, Q, map_multiset_prod, Multiset.map_map, Function.comp_def] using sub_eq_zero.mpr heq
  have hPQ : P = Q := by
    by_contra hn
    have hmin := Polynomial.natDegree_le_of_dvd (minpoly.dvd K θ heval) (sub_ne_zero.mpr hn)
    have hlt := hP.natDegree_sub_lt hr hQ
    omega
  have hroots := congrArg Polynomial.roots hPQ
  simpa [P, Q, roots_multiset_prod_X_sub_C] using hroots

/-- A generator of the multiplicative group also generates the field extension. -/
lemma adjoin_eq_top_of_generator
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (θ : Lˣ) (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ) :
    IntermediateField.adjoin K ({(θ : L)} : Set L) = ⊤ := by
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨n, hn⟩ := hθ (Units.mk0 x hx)
    have hn' : (θ : L) ^ n = x := by
      simpa using congrArg (fun u : Lˣ ↦ (u : L)) hn
    rw [← hn']
    exact (IntermediateField.adjoin K ({(θ : L)} : Set L)).pow_mem
      (IntermediateField.mem_adjoin_simple_self K (θ : L)) n

/-- The minimal polynomial of a multiplicative generator has full extension degree. -/
lemma natDegree_minpoly_of_generator
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (θ : Lˣ) (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ) :
    (minpoly K (θ : L)).natDegree = Module.finrank K L :=
  (Field.primitive_element_iff_minpoly_natDegree_eq K (θ : L)).mp
    (adjoin_eq_top_of_generator θ hθ)

/-- Every `θ - a` has a strictly positive logarithm below the order of the
multiplicative group, provided `θ` has degree at least two. -/
lemma exists_positive_log
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite L]
    (θ : Lˣ) (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ)
    (hdeg : 2 ≤ (minpoly K (θ : L)).natDegree) (a : K) :
    ∃ n : ℕ, 0 < n ∧ n < Nat.card L - 1 ∧
      (θ : L) ^ n = (θ : L) - algebraMap K L a := by
  classical
  have hnot (b : K) : (θ : L) ≠ algebraMap K L b := by
    intro hb
    have h1 : (minpoly K (θ : L)).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨b, hb.symm⟩
    omega
  have hne : (θ : L) - algebraMap K L a ≠ 0 := sub_ne_zero.mpr (hnot a)
  obtain ⟨n, hn, hpow⟩ := Finset.mem_image.mp
    (mem_zpowers_iff_mem_range_orderOf.mp (hθ (Units.mk0 _ hne)))
  have hpow' : (θ : L) ^ n = (θ : L) - algebraMap K L a := by
    simpa using congrArg (fun u : Lˣ ↦ (u : L)) hpow
  have hn0 : n ≠ 0 := by
    intro hzero
    have heq : (θ : L) - algebraMap K L a = 1 := by simpa [hzero] using hpow'.symm
    apply hnot (a + 1)
    rw [map_add, map_one]
    exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)
  have hlt : n < Nat.card L - 1 := by
    have hord := orderOf_eq_card_of_forall_mem_zpowers hθ
    rw [Nat.card_units] at hord
    simpa [hord] using Finset.mem_range.mp hn
  exact ⟨n, Nat.pos_of_ne_zero hn0, hlt, hpow'⟩

/-- Products of powers indexed by a multiset combine by adding the exponents. -/
lemma multiset_prod_pow {M : Type*} [CommMonoid M] (θ : M) (m : Multiset ℕ) :
    (m.map (fun n ↦ θ ^ n)).prod = θ ^ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons n m ih => simp [ih, pow_add]

/-- Lift a multiset along a function whose range contains its support. -/
lemma exists_multiset_map {α β : Type*} (f : α → β) (m : Multiset β)
    (hm : ∀ b ∈ m, ∃ a, f a = b) : ∃ s : Multiset α, s.map f = m := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons b m ih =>
    obtain ⟨a, ha⟩ := hm b (Multiset.mem_cons_self _ _)
    obtain ⟨s, hs⟩ := ih (fun c hc ↦ hm c (Multiset.mem_cons_of_mem hc))
    exact ⟨a ::ₘ s, by simp [ha, hs]⟩

/-- Any choice of logarithms of the distinct field elements `θ - a` is injective. -/
lemma logs_injective
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (θ : L) (e : K → ℕ) (he : ∀ a, θ ^ e a = θ - algebraMap K L a) :
    Function.Injective e := by
  intro a b hab
  apply (algebraMap K L).injective
  have h : θ - algebraMap K L a = θ - algebraMap K L b := by
    rw [← he a, ← he b, hab]
  exact sub_right_inj.mp h

/-- Logarithms of `θ - a` form a strong B_r set whenever `θ` has degree at least `r`. -/
lemma isB_image_of_logs
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K]
    (θ : L) (r : ℕ) (hdeg : r ≤ (minpoly K θ).natDegree)
    (e : K → ℕ) (he : ∀ a, θ ^ e a = θ - algebraMap K L a) :
    IsB r (Finset.univ.image e) := by
  intro m₁ m₂ h₁ h₂ hm₁ hm₂ hsum
  have lift (m : Multiset ℕ) (hm : ∀ b ∈ m, b ∈ Finset.univ.image e) :
      ∃ s : Multiset K, s.map e = m := by
    apply exists_multiset_map
    intro b hb
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hm b hb)
    exact ⟨a, ha⟩
  obtain ⟨s, rfl⟩ := lift m₁ hm₁
  obtain ⟨t, rfl⟩ := lift m₂ hm₂
  apply congrArg (Multiset.map e)
  apply product_injective_of_degree θ r hdeg
    (by simpa using h₁) (by simpa using h₂)
  have hprod (m : Multiset K) :
      (m.map (fun a ↦ θ - algebraMap K L a)).prod = θ ^ (m.map e).sum := by
    simpa only [Multiset.map_map, Function.comp_def, he] using
      multiset_prod_pow θ (m.map e)
  rw [hprod, hprod, hsum]

/-- Bose–Chowla over an arbitrary finite extension: if the extension degree is
at least `r ≥ 2`, there is a strong B_r set of size `#K` in `[1, #L - 2]`. -/
theorem exists_isB_of_finite_field
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Finite K] [Finite L] [FiniteDimensional K L]
    (r : ℕ) (hr : 2 ≤ r) (hdegree : r ≤ Module.finrank K L) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Nat.card L - 2) ∧
      A.card = Nat.card K ∧ IsB r A := by
  classical
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hdeg : r ≤ (minpoly K (θ : L)).natDegree := by
    rw [natDegree_minpoly_of_generator θ hθ]
    exact hdegree
  choose e hpos hlt he using exists_positive_log θ hθ (hr.trans hdeg)
  refine ⟨Finset.univ.image e, ?_, ?_, isB_image_of_logs (θ : L) r hdeg e he⟩
  · intro n hn
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_Icc.mpr
    have := hpos a
    have := hlt a
    omega
  · rw [Finset.card_image_of_injective _ (logs_injective (θ : L) e he),
      Finset.card_univ, Nat.card_eq_fintype_card]

/-- The prime, degree-three Bose–Chowla construction, with the slightly sharper
upper bound `p ^ 3 - 2`.  The multiset formulation includes repeated summands. -/
theorem exists_b3_sharp (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 3 - 2) ∧ A.card = p ∧
      ∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
        (∀ a ∈ m₁, a ∈ A) → (∀ a ∈ m₂, a ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  let : Fact p.Prime := ⟨hp⟩
  have hcardL : Nat.card (GaloisField p 3) = p ^ 3 :=
    GaloisField.card p 3 (by decide)
  have hcardK : Nat.card (ZMod p) = p := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hdegree : 3 ≤ Module.finrank (ZMod p) (GaloisField p 3) := by
    rw [GaloisField.finrank p (by decide)]
  simpa only [hcardL, hcardK, IsB] using
    exists_isB_of_finite_field (ZMod p) (GaloisField p 3) 3 (by decide) hdegree

/-- For every prime `p`, a strong B₃ set with `p` elements in `[1, p ^ 3 - 1]`.
This is the lower-bound construction in a form requiring no ambient extremal function. -/
theorem exists_b3 (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 3 - 1) ∧ A.card = p ∧
      ∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
        (∀ a ∈ m₁, a ∈ A) → (∀ a ∈ m₂, a ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  obtain ⟨A, hA, hcard, hB⟩ := exists_b3_sharp p hp
  refine ⟨A, ?_, hcard, hB⟩
  intro a ha
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA ha)
  exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩


end Erdos241.BoseChowla
