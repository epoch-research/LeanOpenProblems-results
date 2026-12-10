import Submission.FiniteLLL

/-!
# Lopsided dependency for canonical events of a uniform permutation

A canonical event prescribes an injective partial assignment. Two such events
are nonneighbors when both their domains and their assigned ranges are disjoint.
We prove the negative-dependency inequality by successively unfixing assignments:
a swap of two values gives an injection from the next avoiding pool, times the
available values, into the previous avoiding pool.
-/

open scoped Classical

namespace PermutationLLL

/-- An injective assignment on a finite domain. Values outside the domain are
irrelevant. -/
structure CanonicalEvent (V : Type*) where
  domain : Finset V
  value : V → V
  injective : Set.InjOn value (↑domain : Set V)

variable {V ι : Type*}

/-- The prescribed range of a canonical event. -/
noncomputable def CanonicalEvent.range (A : CanonicalEvent V) : Finset V :=
  A.domain.image A.value

@[simp] lemma CanonicalEvent.card_range (A : CanonicalEvent V) :
    A.range.card = A.domain.card :=
  Finset.card_image_of_injOn A.injective

/-- Nonneighbors have disjoint prescribed domains and disjoint prescribed ranges. -/
def CanonicalEvent.Nonneighbor (A B : CanonicalEvent V) : Prop :=
  Disjoint A.domain B.domain ∧ Disjoint A.range B.range

lemma CanonicalEvent.Nonneighbor.symm {A B : CanonicalEvent V}
    (h : A.Nonneighbor B) : B.Nonneighbor A :=
  ⟨h.1.symm, h.2.symm⟩

/-- Swap the value `y` with the available value `a`. -/
noncomputable def unfix (y a : V) (σ : Equiv.Perm V) : Equiv.Perm V :=
  σ.trans (Equiv.swap y a)

@[simp] lemma unfix_apply (y a : V) (σ : Equiv.Perm V) (v : V) :
    unfix y a σ v = Equiv.swap y a (σ v) := rfl

lemma unfix_apply_fixed {x y a : V} {σ : Equiv.Perm V} (hσ : σ x = y) :
    unfix y a σ x = a := by
  simp [hσ]

/-- Force `x ↦ y` by swapping `y` with the present value at `x`. -/
noncomputable def normalize (x y : V) (π : Equiv.Perm V) : Equiv.Perm V :=
  unfix y (π x) π

@[simp] lemma normalize_apply_self (x y : V) (π : Equiv.Perm V) :
    normalize x y π x = y := by
  simp [normalize]

/-- Normalization preserves any existing assignment away from the new domain
point and new range value. -/
lemma normalize_preserves {x y v z : V} (π : Equiv.Perm V)
    (hv : v ≠ x) (hz : z ≠ y) (hπ : π v = z) :
    normalize x y π v = z := by
  have hz' : z ≠ π x := by
    intro heq
    exact hv (π.injective (hπ.trans heq))
  simp only [normalize, unfix_apply, hπ]
  exact Equiv.swap_apply_of_ne_of_ne hz hz'

@[simp] lemma normalize_unfix {x y a : V} (σ : Equiv.Perm V) (hσ : σ x = y) :
    normalize x y (unfix y a σ) = σ := by
  ext v
  simp [normalize, hσ]

/-- An unfixing is uniquely determined by its resulting permutation, provided
that the input permutation fixes the prescribed assignment. -/
lemma unfix_injective {x y a b : V} {σ τ : Equiv.Perm V}
    (hσ : σ x = y) (hτ : τ x = y)
    (h : unfix y a σ = unfix y b τ) : σ = τ ∧ a = b := by
  have hab : a = b := by
    have hx := congrArg (fun π : Equiv.Perm V => π x) h
    simpa only [unfix_apply, hσ, hτ, Equiv.swap_apply_left] using hx
  subst b
  refine ⟨?_, rfl⟩
  ext v
  apply (Equiv.swap y a).injective
  exact congrArg (fun π : Equiv.Perm V => π v) h

variable [Fintype V]

-- Use the same decision procedure for intersections as the generic finite LLL.
noncomputable local instance : DecidableEq (Equiv.Perm V) := Classical.decEq _

/-- The permutations extending an assignment on `D`. -/
noncomputable def extensions (D : Finset V) (f : V → V) : Finset (Equiv.Perm V) :=
  Finset.univ.filter (fun π => ∀ v ∈ D, π v = f v)

@[simp] lemma mem_extensions (D : Finset V) (f : V → V) (π : Equiv.Perm V) :
    π ∈ extensions D f ↔ ∀ v ∈ D, π v = f v := by
  simp [extensions]

@[simp] lemma extensions_empty (f : V → V) :
    extensions ∅ f = Finset.univ := by
  ext π
  simp

/-- The finite set of outcomes of a canonical event. -/
noncomputable def CanonicalEvent.event (A : CanonicalEvent V) : Finset (Equiv.Perm V) :=
  extensions A.domain A.value

@[simp] lemma CanonicalEvent.mem_event (A : CanonicalEvent V) (π : Equiv.Perm V) :
    π ∈ A.event ↔ ∀ v ∈ A.domain, π v = A.value v :=
  mem_extensions _ _ _

lemma CanonicalEvent.mem_event_normalize (A : CanonicalEvent V)
    {x y : V} {π : Equiv.Perm V} (hx : x ∉ A.domain) (hy : y ∉ A.range)
    (hπ : π ∈ A.event) : normalize x y π ∈ A.event := by
  apply (A.mem_event _).mpr
  intro v hv
  apply normalize_preserves π
  · intro h
    exact hx (h ▸ hv)
  · intro h
    apply hy
    rw [← h]
    exact Finset.mem_image_of_mem A.value hv
  · exact (A.mem_event _).mp hπ v hv

/-- Unfixing cannot introduce a forbidden event which avoids the newly unfixed
domain point and range value. -/
lemma unfix_mem_avoid (A : ι → CanonicalEvent V) (S : Finset ι)
    {x y a : V} {σ : Equiv.Perm V} (hσ : σ x = y)
    (hdom : ∀ j ∈ S, x ∉ (A j).domain)
    (hran : ∀ j ∈ S, y ∉ (A j).range)
    (havoid : σ ∈ FiniteLopsidedLLL.avoid (fun j => (A j).event) S) :
    unfix y a σ ∈ FiniteLopsidedLLL.avoid (fun j => (A j).event) S := by
  apply (FiniteLopsidedLLL.mem_avoid _ _ _).mpr
  intro j hj hbad
  have hn := (A j).mem_event_normalize (hdom j hj) (hran j hj) hbad
  rw [normalize_unfix σ hσ] at hn
  exact (FiniteLopsidedLLL.mem_avoid _ _ _).mp havoid j hj hn

/-- One step of the counting argument. There are `|V| - |D|` ways to unfix the
new assignment while retaining all previous assignments and all avoidances. -/
theorem card_fix_one_le (D : Finset V) (f : V → V) (x : V) (hx : x ∉ D)
    (hf : Set.InjOn f (↑(insert x D) : Set V))
    (A : ι → CanonicalEvent V) (S : Finset ι)
    (hdom : ∀ j ∈ S, x ∉ (A j).domain)
    (hran : ∀ j ∈ S, f x ∉ (A j).range) :
    (Fintype.card V - D.card) *
        (extensions (insert x D) f ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card ≤
      (extensions D f ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card := by
  classical
  let B := extensions (insert x D) f ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S
  let C := (D.image f)ᶜ
  let g : Equiv.Perm V × V → Equiv.Perm V := fun q => unfix (f x) q.2 q.1
  have hfixed {σ : Equiv.Perm V} (hσ : σ ∈ B) : ∀ v ∈ insert x D, σ v = f v :=
    (mem_extensions _ _ _).mp (Finset.mem_inter.mp hσ).1
  have hmap : Set.MapsTo g (↑(B ×ˢ C) : Set (Equiv.Perm V × V))
      (↑(extensions D f ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S) :
        Set (Equiv.Perm V)) := by
    intro q hq
    obtain ⟨hσ, ha⟩ := Finset.mem_product.mp hq
    have ha' : q.2 ∉ D.image f := Finset.mem_compl.mp ha
    apply Finset.mem_inter.mpr
    constructor
    · apply (mem_extensions _ _ _).mpr
      intro v hv
      change Equiv.swap (f x) q.2 (q.1 v) = f v
      rw [hfixed hσ v (Finset.mem_insert_of_mem hv)]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        have hvx := hf (Finset.mem_insert_of_mem hv) (Finset.mem_insert_self x D) h
        exact hx (hvx ▸ hv)
      · intro h
        exact ha' (h ▸ Finset.mem_image_of_mem f hv)
    · exact unfix_mem_avoid A S (hfixed hσ x (Finset.mem_insert_self x D))
        hdom hran (Finset.mem_inter.mp hσ).2
  have hginj : Set.InjOn g (↑(B ×ˢ C) : Set (Equiv.Perm V × V)) := by
    intro q hq r hr heq
    have hq' := hfixed (Finset.mem_product.mp hq).1 x (Finset.mem_insert_self x D)
    have hr' := hfixed (Finset.mem_product.mp hr).1 x (Finset.mem_insert_self x D)
    obtain ⟨hστ, hab⟩ := unfix_injective hq' hr' heq
    exact Prod.ext hστ hab
  have hfD : Set.InjOn f (↑D : Set V) := by
    intro v hv w hw h
    exact hf (Finset.mem_insert_of_mem hv) (Finset.mem_insert_of_mem hw) h
  have hc := Finset.card_le_card_of_injOn g hmap hginj
  simpa [B, C, Finset.card_compl, Finset.card_image_of_injOn hfD, Nat.mul_comm] using hc

/-- The full negative-dependency bound, without division by the cardinality of
the conditioning event (which is allowed to be zero). -/
theorem descFactorial_mul_card_extensions_inter_avoid_le
    (D : Finset V) (f : V → V) (hf : Set.InjOn f (↑D : Set V))
    (A : ι → CanonicalEvent V) (S : Finset ι)
    (hdisj : ∀ j ∈ S, Disjoint D (A j).domain ∧ Disjoint (D.image f) (A j).range) :
    (Fintype.card V).descFactorial D.card *
        (extensions D f ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card ≤
      (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
      have hfD : Set.InjOn f (↑D : Set V) := by
        intro v hv w hw h
        exact hf (Finset.mem_insert_of_mem hv) (Finset.mem_insert_of_mem hw) h
      have hdisjD : ∀ j ∈ S,
          Disjoint D (A j).domain ∧ Disjoint (D.image f) (A j).range := by
        intro j hj
        exact ⟨Finset.disjoint_of_subset_left (Finset.subset_insert _ _) (hdisj j hj).1,
          Finset.disjoint_of_subset_left
            (Finset.image_subset_image (Finset.subset_insert _ _)) (hdisj j hj).2⟩
      have hstep := card_fix_one_le D f x hx hf A S
        (fun j hj => Finset.disjoint_left.mp (hdisj j hj).1 (Finset.mem_insert_self x D))
        (fun j hj => Finset.disjoint_left.mp (hdisj j hj).2
          (Finset.mem_image_of_mem f (Finset.mem_insert_self x D)))
      rw [Finset.card_insert_of_notMem hx, Nat.descFactorial_succ]
      calc
        (Fintype.card V - D.card) * (Fintype.card V).descFactorial D.card *
            (extensions (insert x D) f ∩
              FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card =
            (Fintype.card V).descFactorial D.card *
              ((Fintype.card V - D.card) *
                (extensions (insert x D) f ∩
                  FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card) := by ac_rfl
        _ ≤ (Fintype.card V).descFactorial D.card *
            (extensions D f ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card :=
          Nat.mul_le_mul_left _ hstep
        _ ≤ (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card := ih hfD hdisjD

/-- Canonical events of a uniform permutation are negatively dependent on
avoidance of any family of nonneighbors. -/
theorem CanonicalEvent.lopsided_card (B : CanonicalEvent V)
    (A : ι → CanonicalEvent V) (S : Finset ι)
    (hnon : ∀ j ∈ S, B.Nonneighbor (A j)) :
    (Fintype.card V).descFactorial B.domain.card *
        (B.event ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card ≤
      (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card :=
  descFactorial_mul_card_extensions_inter_avoid_le B.domain B.value B.injective A S hnon

/-- An equivalent bound using ordinary factorials. -/
theorem CanonicalEvent.lopsided_factorial_card (B : CanonicalEvent V)
    (A : ι → CanonicalEvent V) (S : Finset ι)
    (hnon : ∀ j ∈ S, B.Nonneighbor (A j)) :
    (B.event ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card *
        (Fintype.card V).factorial ≤
      (Fintype.card V - B.domain.card).factorial *
        (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card := by
  calc
    _ = (Fintype.card V - B.domain.card).factorial *
        ((Fintype.card V).descFactorial B.domain.card *
          (B.event ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card) := by
      rw [← Nat.factorial_mul_descFactorial (Finset.card_le_univ B.domain)]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (B.lopsided_card A S hnon)

/-- The real-valued version of the negative-dependency estimate. This is valid
even when the avoiding set is empty. -/
theorem CanonicalEvent.lopsided_bound (B : CanonicalEvent V)
    (A : ι → CanonicalEvent V) (S : Finset ι)
    (hnon : ∀ j ∈ S, B.Nonneighbor (A j)) :
    ((B.event ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card : ℝ) ≤
      (1 / ((Fintype.card V).descFactorial B.domain.card : ℝ)) *
        (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card := by
  have hpos : (0 : ℝ) < (Fintype.card V).descFactorial B.domain.card := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Finset.card_le_univ B.domain)
  have hc : ((Fintype.card V).descFactorial B.domain.card : ℝ) *
        (B.event ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card ≤
      (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card := by
    exact_mod_cast B.lopsided_card A S hnon
  calc
    _ ≤ (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card /
        ((Fintype.card V).descFactorial B.domain.card : ℝ) :=
      (le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hc)
    _ = _ := by rw [div_eq_mul_inv, one_div, mul_comm]

section Dependency

variable [Fintype ι]

/-- The (loopless) dependency neighborhood: distinct events are neighbors when
their prescribed domains or their prescribed ranges overlap. -/
noncomputable def dependency (A : ι → CanonicalEvent V) (i : ι) : Finset ι :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ (A i).Nonneighbor (A j))

omit [Fintype V] in
@[simp] lemma mem_dependency (A : ι → CanonicalEvent V) (i j : ι) :
    j ∈ dependency A i ↔ j ≠ i ∧ ¬ (A i).Nonneighbor (A j) := by
  simp [dependency]

omit [Fintype V] in
@[simp] lemma not_mem_dependency_self (A : ι → CanonicalEvent V) (i : ι) :
    i ∉ dependency A i := by
  simp

omit [Fintype V] in
lemma mem_dependency_comm (A : ι → CanonicalEvent V) (i j : ι) :
    j ∈ dependency A i ↔ i ∈ dependency A j := by
  simp only [mem_dependency]
  constructor <;> rintro ⟨hne, hnon⟩
  · exact ⟨hne.symm, fun h => hnon h.symm⟩
  · exact ⟨hne.symm, fun h => hnon h.symm⟩

omit [Fintype V] in
lemma nonneighbors_of_disjoint_dependency (A : ι → CanonicalEvent V)
    (i : ι) (S : Finset ι) (hi : i ∉ S) (hS : Disjoint S (dependency A i)) :
    ∀ j ∈ S, (A i).Nonneighbor (A j) := by
  intro j hj
  by_contra hnon
  apply Finset.disjoint_left.mp hS hj
  exact (mem_dependency _ _ _).mpr ⟨fun h => hi (h ▸ hj), hnon⟩

/-- The natural-number negative-dependency bound for the explicit dependency
neighborhood. -/
theorem lopsided_dependency_card (A : ι → CanonicalEvent V)
    (i : ι) (S : Finset ι) (hi : i ∉ S) (hS : Disjoint S (dependency A i)) :
    (Fintype.card V).descFactorial (A i).domain.card *
        ((A i).event ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card ≤
      (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card :=
  (A i).lopsided_card A S (nonneighbors_of_disjoint_dependency A i S hi hS)

/-- This is exactly the `hlop` hypothesis of the finite lopsided local lemma,
with the canonical-event probability bound. -/
theorem lopsided_dependency_bound (A : ι → CanonicalEvent V)
    (i : ι) (S : Finset ι) (hi : i ∉ S) (hS : Disjoint S (dependency A i)) :
    (((A i).event ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card : ℝ) ≤
      (1 / ((Fintype.card V).descFactorial (A i).domain.card : ℝ)) *
        (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card :=
  (A i).lopsided_bound A S (nonneighbors_of_disjoint_dependency A i S hi hS)

/-- A common upper bound on the canonical-event probabilities supplies `hlop`
verbatim, without any positivity assumption on the conditioning event. -/
theorem hlop_of_probability_le (A : ι → CanonicalEvent V) (p : ℝ)
    (hp : ∀ i, 1 / ((Fintype.card V).descFactorial (A i).domain.card : ℝ) ≤ p) :
    ∀ i (S : Finset ι), i ∉ S → Disjoint S (dependency A i) →
      (((A i).event ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card : ℝ) ≤
        p * (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card := by
  intro i S hi hS
  exact (lopsided_dependency_bound A i S hi hS).trans
    (mul_le_mul_of_nonneg_right (hp i) (Nat.cast_nonneg _))

/-- In particular, events prescribing `k` assignments all use `p = 1 / (|V|)_k`. -/
theorem hlop_of_card_eq (A : ι → CanonicalEvent V) (k : ℕ)
    (hk : ∀ i, (A i).domain.card = k) :
    ∀ i (S : Finset ι), i ∉ S → Disjoint S (dependency A i) →
      (((A i).event ∩ FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card : ℝ) ≤
        (1 / ((Fintype.card V).descFactorial k : ℝ)) *
          (FiniteLopsidedLLL.avoid (fun j => (A j).event) S).card := by
  apply hlop_of_probability_le
  intro i
  rw [hk i]

/-- The symmetric finite LLL applied to canonical events of permutations. -/
theorem exists_avoiding (A : ι → CanonicalEvent V) (D : ℕ) (p x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hp : p ≤ x * (1 - x) ^ D)
    (hprob : ∀ i, 1 / ((Fintype.card V).descFactorial (A i).domain.card : ℝ) ≤ p)
    (hdep : ∀ i, (dependency A i).card ≤ D) :
    ∃ π : Equiv.Perm V, ∀ i, π ∉ (A i).event := by
  apply FiniteLopsidedLLL.exists_avoiding (fun i => (A i).event) (dependency A)
    D p x hx0 hx1 hp hdep
  intro i S hi hS
  exact hlop_of_probability_le A p hprob i S hi hS

/-- The elementary `4 p (D + 1) ≤ 1` criterion for avoiding canonical events. -/
theorem exists_avoiding_of_four_mul (A : ι → CanonicalEvent V) (D : ℕ) (p : ℝ)
    (hp : 4 * p * ((D : ℝ) + 1) ≤ 1)
    (hprob : ∀ i, 1 / ((Fintype.card V).descFactorial (A i).domain.card : ℝ) ≤ p)
    (hdep : ∀ i, (dependency A i).card ≤ D) :
    ∃ π : Equiv.Perm V, ∀ i, π ∉ (A i).event := by
  apply FiniteLopsidedLLL.exists_avoiding_of_four_mul (fun i => (A i).event) (dependency A)
    D p hp hdep
  intro i S hi hS
  exact hlop_of_probability_le A p hprob i S hi hS

/-- The uniform-domain-size version, convenient for events fixing four positions
in a rainbow Hamilton-cycle application. -/
theorem exists_avoiding_of_card_eq_of_four_mul
    (A : ι → CanonicalEvent V) (k D : ℕ) (hk : ∀ i, (A i).domain.card = k)
    (hp : 4 * (1 / ((Fintype.card V).descFactorial k : ℝ)) * ((D : ℝ) + 1) ≤ 1)
    (hdep : ∀ i, (dependency A i).card ≤ D) :
    ∃ π : Equiv.Perm V, ∀ i, π ∉ (A i).event := by
  apply exists_avoiding_of_four_mul A D _ hp _ hdep
  intro i
  rw [hk i]

end Dependency

end PermutationLLL
