import Submission.HTPatchLinksPrune713

/-! Ordered four-label counts. In the endpoint ordering a,b,v,w, the middle flag is w→v.
All reorderings below are bijections of the whole summation domain, not symmetries of R. -/
open Finset
open scoped Classical
namespace HTTrain713.Links
variable {V : Type*} [Fintype V]

lemma mem_rel {P : V → V → Prop} {p : V × V} : p ∈ relset P ↔ P p.1 p.2 := by
  simp [relset]

lemma sum_rel {A : Type*} [AddCommMonoid A] (P : V → V → Prop) (f : V → V → A) :
    ∑ p ∈ relset P, f p.1 p.2 = ∑ x, ∑ y, if P x y then f x y else 0 := by
  simp only [relset, sum_filter, Fintype.sum_prod_type]

lemma rel_rect (P : V → V → Prop) (U W : Finset V)
    (h : ∀ x y, P x y → x ∈ U ∧ y ∈ W) : (relset P).card ≤ U.card * W.card := by
  rw [← card_product]
  exact card_le_card fun p hp => mem_product.mpr (h p.1 p.2 (mem_rel.mp hp))

lemma rel_cover (P Q T : V → V → Prop) (h : ∀ x y, P x y → Q x y ∨ T x y) :
    (relset P).card ≤ (relset Q).card + (relset T).card := by
  refine (card_le_card (t := relset Q ∪ relset T) ?_).trans (card_union_le _ _)
  intro p hp
  exact mem_union.mpr ((h _ _ (mem_rel.mp hp)).imp mem_rel.mpr mem_rel.mpr)

abbrev Quad (V : Type*) := (V × V) × (V × V)
abbrev unpack (P : V → V → V → V → Prop) (q : Quad V) := P q.1.1 q.1.2 q.2.1 q.2.2
noncomputable def mass (P : V → V → V → V → Prop) : ℕ :=
  ∑ q : Quad V, if unpack P q then 1 else 0

/-- Count the same records in any ordering, fixing two coordinates and counting the fiber. -/
lemma regroup (P : V → V → V → V → Prop) (e : Quad V ≃ Quad V) :
    mass P = ∑ x, ∑ y, (relset (fun z u => unpack P (e ((x,y),(z,u))))).card := by
  rw [mass, ← e.sum_comp (fun q => if unpack P q then (1 : ℕ) else 0)]
  simp only [relset, card_filter, Fintype.sum_prod_type]

lemma byEnds (P : V → V → V → V → Prop) :
    mass P = ∑ a, ∑ b, (relset (P a b)).card := regroup P (Equiv.refl _)

omit [Fintype V] in
def byMiddleOrder : Quad V ≃ Quad V where
  toFun q := (q.2, (q.1.2, q.1.1))
  invFun q := ((q.2.2, q.2.1), q.1)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Walk (E : V → V → Prop) (a b v w : V) := E a v ∧ E w v ∧ E w b

lemma mass_walk (E : V → V → Prop) : mass (Walk E) =
    ∑ p ∈ relset E, (univ.filter fun a => E a p.2).card * (univ.filter (E p.1)).card := by
  rw [regroup _ byMiddleOrder, sum_rel E (fun w v =>
      (univ.filter fun a => E a v).card * (univ.filter (E w)).card)]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro v _
  change (relset fun a b => E a v ∧ E w v ∧ E w b).card = _
  by_cases h : E w v
  · rw [if_pos h, ← card_product]
    congr 1
    ext p
    simp [relset, h]
  · simp [relset, h]

lemma lower_walk (E : V → V → Prop) (d : ℝ) (hd : 0 ≤ d)
    (hm : ∀ w v, E w v → d ≤ ((univ.filter fun a => E a v).card : ℝ) ∧
        d ≤ ((univ.filter (E w)).card : ℝ)) :
    d ^ 2 * (relset E).card ≤ (mass (Walk E) : ℝ) := by
  rw [mass_walk]
  push_cast
  calc
    _ = ∑ _p ∈ relset E, d ^ 2 := by simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h₁,h₂⟩ := hm p.1 p.2 (mem_rel.mp hp)
      rw [sq]
      exact mul_le_mul h₁ h₂ hd (by positivity)

/-- The restricted relation keeps its original orientation. -/
def restrict (R : V → V → Prop) (X Y : Finset V) (x y : V) := x ∈ X ∧ y ∈ Y ∧ R x y

lemma restrict_row (R : V → V → Prop) (X Y : Finset V) (x : V) :
    univ.filter (restrict R X Y x) = if x ∈ X then Y.filter (R x) else ∅ := by
  by_cases h : x ∈ X <;> ext z <;> simp [restrict, h]

lemma restrict_col (R : V → V → Prop) (X Y : Finset V) (y : V) (hy : y ∈ Y) :
    (univ.filter fun x => restrict R X Y x y) = X.filter fun x => R x y := by
  ext z
  simp [restrict, hy]

lemma restrict_card (R : V → V → Prop) (X Y : Finset V) :
    (relset (restrict R X Y)).card = flags R X Y := by
  rw [← flags_univ]
  simp only [flags, restrict_row, apply_ite Finset.card, card_empty]
  rw [← sum_filter]
  simp

lemma mass_cover (P Q T U : V → V → V → V → Prop)
    (h : ∀ a b v w, P a b v w → Q a b v w ∨ T a b v w ∨ U a b v w) :
    mass P ≤ mass Q + mass T + mass U := by
  simp only [mass, ← sum_add_distrib]
  apply sum_le_sum
  intro q _
  by_cases hp : unpack P q
  · rcases h _ _ _ _ hp with hq|ht|hu
    · change unpack Q q at hq
      simp only [if_pos hp, if_pos hq]; omega
    · change unpack T q at ht
      simp only [if_pos hp, if_pos ht]; omega
    · change unpack U q at hu
      simp [hp, hu]
  · simp [hp]

end HTTrain713.Links
