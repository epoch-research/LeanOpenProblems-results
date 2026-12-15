import Submission.AlgebraicGraph

/-!
# A field of generic parameters

All the finite fields embed into a single field, the algebraic closure of
the prime field. Use its ultrapower to do a dimension count as their sizes
grow. We only need that a fixed finite list of equations holds on passage
to the limit and that distinct binary sequences have eventually different
prefixes.
-/

namespace Erdos571.Generic
open Filter Function Finset
open scoped Classical
noncomputable section

abbrev FF (n : ℕ) := GaloisField 2 n
abbrev base := ZMod 2
abbrev ambient := AlgebraicClosure base
abbrev limF : Filter ℕ := (hyperfilter ℕ : Filter ℕ)
abbrev Big := Germ limF ambient

/-- The prefix of length `i`, viewed as one of `2^i` indices. -/
def slot (l : Labels) (i : ℕ) : Fin (2^i) :=
  (Fintype.equivFinOfCardEq (α := Set (Fin i)) (by simp)) {j | j.val ∈ l}

lemma slot_separates {u v : Labels} (h : u ≠ v) : ∀ᶠ i in limF, slot u i ≠ slot v i := by
  obtain ⟨a,ha⟩ := not_forall.mp (mt Set.ext h)
  filter_upwards [(eventually_gt_atTop a).filter_mono Nat.hyperfilter_le_atTop] with i hi
  unfold slot
  intro e
  exact ha (Set.ext_iff.mp ((Fintype.equivFinOfCardEq _).injective e) ⟨a,hi⟩)

/-- Map a sequence to its germ after embedding in the ambient field. -/
def takeLim (n : ℕ → ℕ) : (∀ i : ℕ, FF (n i)) →+* Big :=
  (Germ.coeRingHom limF).comp (RingHom.pi fun i =>
    (IsAlgClosed.lift (R := base) : FF (n i) →ₐ[base] ambient).toRingHom.comp
      (Pi.evalRingHom (fun j => FF (n j)) i))

def baseMap : base →+* Big :=
  (Germ.coeRingHom limF).comp (RingHom.pi (fun _ : ℕ => algebraMap base ambient))

lemma takeLim_eq (n : ℕ → ℕ) (x y : ∀ i, FF (n i)) :
    takeLim n x = takeLim n y ↔ ∀ᶠ i in limF, x i = y i := by
  let f (i : ℕ) : FF (n i) →ₐ[base] ambient := IsAlgClosed.lift
  change (↑(fun i => f i (x i)) : Big) = ↑(fun i => f i (y i)) ↔ _
  rw [Germ.coe_eq]
  exact eventually_congr (Eventually.of_forall fun i => (f i).injective.eq_iff)

section
variable {F : ℕ → Type} [∀ i, Field (F i)] {K : Type} [Field K]
    {φ : (∀ i, F i) →+* K}

/-- The only feature of the limit homomorphism we will need. -/
def Stable (φ : (∀ i, F i) →+* K) : Prop :=
  ∀ x y, φ x = φ y ↔ ∀ᶠ i in limF, x i = y i

/-- There are uncountably many available values for the coefficients. -/
lemma Stable.sequences (hφ : Stable φ) (hF : ∀ i : ℕ, 2^i ≤ Nat.card (F i))
    [∀ i, Finite (F i)] :
    ∃ f : Labels → ∀ i, F i, Injective (fun l => φ (f l)) := by
  let (i : ℕ) : Fintype (F i) := Fintype.ofFinite _
  have he (i : ℕ) : Nonempty (Fin (2^i) ↪ F i) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact hF i
  let e (i : ℕ) := Classical.choice (he i)
  refine ⟨fun l i => e i (slot l i),?_⟩
  intro u v eq
  by_contra h
  have hg := (hφ _ _).mp eq
  obtain ⟨i,h1,h2⟩ := (hg.and (slot_separates h)).exists
  exact h2 ((e i).injective h1)

def liftVec (φ : (∀ i, F i) →+* K) {D : Type} (x : ∀ i, D → F i) : D → K :=
  fun d => φ (fun i => x i d)

lemma Stable.vector {D : Type} [Finite D] (hφ : Stable φ) (x y : ∀ i, D → F i) :
    liftVec φ x = liftVec φ y ↔ ∀ᶠ i in limF, x i = y i := by
  rw [funext_iff]
  unfold Stable at hφ
  simp only [liftVec, hφ]
  rw [← eventually_all]
  exact eventually_congr (Eventually.of_forall fun _ => funext_iff.symm)

lemma Stable.different {D : Type} [Finite D] (hφ : Stable φ) (x y : ∀ i, D → F i)
    (h : ∀ᶠ i in limF, x i ≠ y i) : liftVec φ x ≠ liftVec φ y := by
  intro he
  obtain ⟨_,e,ne⟩ := (((hφ.vector x y).mp he).and h).exists
  exact ne e

/-- Polynomial evaluation is compatible with this limit. -/
theorem value_limit (P : Tile) (φ : (∀ i, F i) →+* K) (c : ∀ i, P.Params → F i)
    (x y : ∀ i, P.Point (F i)) :
    P.value (liftVec φ c) (liftVec φ x) (liftVec φ y) =
      liftVec φ (fun i => P.value (c i) (x i) (y i)) := by
  let z : P.Input → ∀ i, F i := Sum.elim (fun a i => x i a) (fun a i => y i a)
  let C (a : P.Coeff) (i : ℕ) := c i (.inl a)
  have hz : Sum.elim (liftVec φ x) (liftVec φ y) = φ ∘ z := by
    funext t; cases t <;> rfl
  have hv (i) : Sum.elim (x i) (y i) = Pi.evalRingHom F i ∘ z := by
    funext t; cases t <;> rfl
  funext h
  have hl : evaluate C z h = fun i => P.value (c i) (x i) (y i) h := by
    funext i
    unfold Tile.value
    rw [hv i]
    exact evaluate_map (Pi.evalRingHom F i) C z h
  change _ = φ (fun i => P.value (c i) (x i) (y i) h)
  rw [← hl,evaluate_map]
  unfold Tile.value
  rw [hz]
  rfl

lemma Stable.level (hφ : Stable φ) (P : Tile) (c : ∀ i, P.Params → F i) (d : ∀ i, P.F → F i)
    (x y : ∀ i, P.Point (F i)) (h : ∀ i, (P.level (c i) (d i)).Adj (x i) (y i)) :
    (P.level (liftVec φ c) (liftVec φ d)).Adj (liftVec φ x) (liftVec φ y) := by
  refine ⟨hφ.different _ _ (Eventually.of_forall fun i => (h i).1),?_⟩
  rw [value_limit,value_limit,hφ.vector,hφ.vector]
  exact Ultrafilter.eventually_or.mp (Eventually.of_forall fun i => (h i).2)

end
end
end Erdos571.Generic
