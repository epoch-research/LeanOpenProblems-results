import Submission.FieldsGeneric

/-! An uncountable family of private vertices supplies as many successive
transcendental coordinates as needed, on distinct blocks. -/
namespace Erdos571.Work.Fields
open Function Set

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Countable k]
variable {J B : Type*} [Uncountable J] [Countable B] {e : ℕ}

private theorem exists_fresh {c : B → K} (hc : AlgebraicIndependent k c)
    (v : J ↪ Vert e K) {n : ℕ} (f : Fin n ↪ J) :
    ∃ j ∉ range f, ∃ i : Fin e, Transcendental (Algebra.adjoin k (range c)) ((v j).2 i) := by
  let A := {x : K | IsAlgebraic (Algebra.adjoin k (range c)) x}
  let S := {j : J | ∀ i, (v j).2 i ∈ A}
  have : Countable A := (countable_algebraic_over hc).to_subtype
  have hS : S.Countable := by
    let label : S → Bool × (Fin e → A) := fun j => ((v j.val).1, fun i => ⟨_, j.property i⟩)
    have hinj : Injective label := by
      intro j j' h
      apply Subtype.ext
      apply v.injective
      exact Prod.ext (congrArg (fun z : Bool × (Fin e → A) => z.1) h) (funext fun i => congrArg (fun z : Bool × (Fin e → A) => (z.2 i).val) h)
    exact hinj.countable.to_set
  have hne : range f ∪ S ≠ univ := fun h => not_countable_univ (h ▸ (countable_range f).union hS)
  obtain ⟨j,hj⟩ := (ne_univ_iff_exists_notMem _).mp hne
  have hbad : ¬ ∀ i, (v j).2 i ∈ A := fun h => hj (Or.inr h)
  obtain ⟨i,hi⟩ := not_forall.mp hbad
  exact ⟨j, (fun h => hj (Or.inl h)), i, hi⟩

/-- Index map for adding one new coordinate after a fixed coefficient family. -/
private def stepIdx (B : Type*) (n : ℕ) : B ⊕ Fin (n+1) → Option (B ⊕ Fin n) :=
  Sum.elim (fun b => some (.inl b)) (Fin.cases none (fun i => some (.inr i)))

private theorem stepIdx_injective (B : Type*) (n : ℕ) : Injective (stepIdx B n) := by
  rintro (b | i) (b' | j) h
  · simpa [stepIdx] using h
  · cases j using Fin.cases <;> simp [stepIdx] at h
  · cases i using Fin.cases <;> simp [stepIdx] at h
  · cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [stepIdx]

/-- Select distinct private vertices and a coordinate in each, independent together with `c`. -/
theorem select_private {c : B → K} (hc : AlgebraicIndependent k c) (v : J ↪ Vert e K) (s : ℕ) :
    ∃ (f : Fin s ↪ J) (i : Fin s → Fin e),
      AlgebraicIndependent k (Sum.elim c (fun l => (v (f l)).2 (i l))) := by
  classical
  induction s with
  | zero =>
    let f : Fin 0 ↪ J := ⟨Fin.elim0, injective_of_subsingleton _⟩
    refine ⟨f, Fin.elim0, (algebraicIndependent_equiv' (Equiv.sumEmpty B (Fin 0)) ?_).mpr hc⟩
    funext z
    rcases z with b | j
    · rfl
    · exact Fin.elim0 j
  | succ n ih =>
    obtain ⟨f,i,hi⟩ := ih
    obtain ⟨j,hj,q,hq⟩ := exists_fresh hi v f
    let f' : Fin (n+1) ↪ J := ⟨Fin.cons j f, Fin.cons_injective_of_injective hj f.injective⟩
    let i' : Fin (n+1) → Fin e := Fin.cons q i
    refine ⟨f', i', ?_⟩
    have H := ((hi.option_iff_transcendental _).mpr hq).comp (stepIdx B n) (stepIdx_injective B n)
    convert! H using 1
    funext z
    rcases z with b | l
    · rfl
    · cases l using Fin.cases <;> rfl

end Erdos571.Work.Fields
