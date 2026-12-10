import Submission.Incidence

/-! Independent coordinates in finitely many of an uncountable family of distinct vertices. -/
namespace TurEx.Poly
noncomputable section
open scoped Cardinal
open Cardinal Set

def rightEquiv {b a : ℕ} (hab : a ≤ b) : Fin (b-a) ⊕ Fin a ≃ Fin b :=
  Fintype.equivOfCardEq (by simp [Nat.sub_add_cancel hab])

/-- Both parts use exactly `b` field coordinates. -/
def coords {b a : ℕ} {K : Type} (hab : a ≤ b) : IncV K b a → Fin b → K
  | .inl x => x
  | .inr (z,w) => Sum.elim z w ∘ (rightEquiv hab).symm

@[simp] lemma coords_z {b a : ℕ} {K : Type} (hab : a ≤ b)
    (z : Fin (b-a) → K) (w : Fin a → K) (j : Fin (b-a)) :
    coords hab (.inr (z,w)) (rightEquiv hab (.inl j)) = z j := by simp [coords]

@[simp] lemma coords_w {b a : ℕ} {K : Type} (hab : a ≤ b)
    (z : Fin (b-a) → K) (w : Fin a → K) (j : Fin a) :
    coords hab (.inr (z,w)) (rightEquiv hab (.inr j)) = w j := by simp [coords]

lemma tag_coords_inj {b a : ℕ} {K : Type} (hab : a ≤ b) :
    Function.Injective (fun v : IncV K b a ↦ (v.isLeft, coords hab v)) := by
  rintro (x|⟨z,w⟩) (x'|⟨z',w'⟩) h <;> simp only [Prod.mk.injEq, Sum.isLeft_inl,
    Sum.isLeft_inr, reduceCtorEq, false_and, true_and, Sum.inl.injEq, Sum.inr.injEq] at *
  · exact h
  · exact ⟨funext fun i ↦ by simpa using congrFun h (rightEquiv hab (.inl i)),
      funext fun i ↦ by simpa using congrFun h (rightEquiv hab (.inr i))⟩

private lemma base_countable : Countable Over2 := by
  apply mk_le_aleph0_iff.mp
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (ZMod 2) Over2).trans (sup_le mk_le_aleph0 le_rfl)

private lemma countable_closure (B K : Type) [Field B] [Field K] [Algebra B K] [Countable B] :
    Countable (algebraicClosure B K) :=
  mk_le_aleph0_iff.mp <| (Algebra.IsAlgebraic.cardinalMk_le_max B (algebraicClosure B K)).trans
    (sup_le mk_le_aleph0 le_rfl)

private lemma new_coordinate {b : ℕ} {K : Type} [Field K] [Algebra Over2 K]
    (y : ℝ ↪ Bool × (Fin b → K)) (L : Finset ℝ) (U : Finset K) :
    ∃ r ∉ L, ∃ j, Transcendental (Algebra.adjoin Over2 (U : Set K)) ((y r).2 j) := by
  classical
  let B := IntermediateField.adjoin Over2 (U : Set K)
  let A := algebraicClosure B K
  have := base_countable
  have : Countable B := mk_le_aleph0_iff.mp <| (IntermediateField.cardinalMk_adjoin_le Over2 _).trans
    (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  have : Countable A := countable_closure B K
  by_contra! h
  let g (r : ↥((L : Set ℝ)ᶜ)) : Bool × (Fin b → A) := ((y r).1, fun j ↦ ⟨(y r).2 j,
    mem_algebraicClosure_iff.mpr <| IntermediateField.isAlgebraic_adjoin_iff.mpr (not_not.mp (h r r.2 j))⟩)
  have hg : Function.Injective g := by
    intro r t ht
    exact Subtype.ext (y.injective (Prod.ext (congrArg (fun v : Bool × (Fin b → A) ↦ v.1) ht)
      (funext fun j ↦ congrArg (fun v : Bool × (Fin b → A) ↦ ((v.2 j : A) : K)) ht)))
  have hcount : ((L : Set ℝ)ᶜ).Countable := hg.countable
  exact Cardinal.not_countable_real (by simpa using L.countable_toSet.union hcount)

/-- Keep track of the independent scalars themselves, not an ordered transcendence basis. -/
theorem fresh_coordinates {C K : Type} [Fintype C] [Field K] [Algebra Over2 K]
    {c : C → K} (hc : AlgebraicIndependent Over2 c) {b : ℕ} (y : ℝ ↪ Bool × (Fin b → K)) (s : ℕ) :
    ∃ (L : Finset ℝ) (U : Finset K), L.card = s ∧ U.card = Fintype.card C + s ∧
      AlgebraicIndepOn Over2 id (U : Set K) ∧ ∀ x ∈ U,
        x ∈ Set.range c ∨ ∃ r ∈ L, ∃ j, (y r).2 j = x := by
  classical
  induction s with
  | zero =>
    refine ⟨∅, Finset.univ.image c, rfl, ?_, ?_, ?_⟩
    · simp [Finset.card_image_of_injective _ hc.injective]
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hc.coe_range
    · simp
  | succ n ih =>
    obtain ⟨L,U,hL,hU,hi,hm⟩ := ih
    obtain ⟨r,hr,j,hj⟩ := new_coordinate y L U
    have hnot : (y r).2 j ∉ U := fun h ↦ hj <| isAlgebraic_algebraMap
      (⟨(y r).2 j, Algebra.subset_adjoin h⟩ : Algebra.adjoin Over2 (U : Set K))
    refine ⟨insert r L, insert ((y r).2 j) U, by simp [hr,hL], by simp [hnot,hU,Nat.add_assoc], ?_, ?_⟩
    · rw [Finset.coe_insert]; apply hi.insert; rw [Set.image_id]; exact hj
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact .inr ⟨r, Finset.mem_insert_self .., j, rfl⟩
      · rcases hm x hx with hc | ⟨r',hr',j',hj'⟩
        · exact .inl hc
        · exact .inr ⟨r',Finset.mem_insert_of_mem hr',j',hj'⟩
end
end TurEx.Poly
