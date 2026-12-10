import Submission.PencilMatroid
import Submission.SecondSnapshot

namespace Erdos104.Pencil
open Set IntermediateField

variable {k U : Type*} [Field k] [Field U] [Algebra k U]

/-- Transport algebraicity along nested subfields in a fixed ambient field, without
any user-installed algebra diamond. -/
theorem algebraic_mono {A B : Subfield U} (h : A ≤ B) {s : U} (hs : IsAlgebraic A s) :
    IsAlgebraic B s :=
  hs.ringHom_of_comp_eq (Subfield.inclusion h) (RingHom.id U) (Subfield.inclusion h).injective rfl

lemma exists_independent (k U : Type*) [Field k] [Field U] [Algebra k U]
    [Countable k] [Uncountable U] (ι : Type*) [Countable ι] :
    ∃ f : ι → U, AlgebraicIndependent k f := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k U
  have : Infinite s := by
    apply not_finite_iff_infinite.mp
    intro hf
    have := Erdos104.Snapshot.countable_adjoin k (countable_range ((↑) : s → U))
    have := hs.isAlgebraic_field
    exact not_countable (α := U) (Erdos104.Snapshot.countable_algebraic_extension (adjoin k (range ((↑) : s → U))))
  let j := (nonempty_embedding_nat ι).some.trans (Infinite.natEmbedding s)
  exact ⟨_,hs.1.comp j j.injective⟩

/-- Group one parameter with two coordinate arrays. -/
abbrev pack {ι : Type*} (t : U) (v x : ι → U) : Option (ι ⊕ ι) → U :=
  fun o ↦ o.elim t (Sum.elim v x)

lemma in_field {ι : Type*} (f : ι → U) (i : ι) : f i ∈ adjoin k (range f) :=
  subset_adjoin _ _ (mem_range_self i)

/-- The affine-line reparametrization is birational before forgetting the time. -/
theorem intercept_independent {ι : Type*} [Finite ι] {v x : ι → U} {t : U}
    (h : AlgebraicIndependent k (pack t v x)) :
    AlgebraicIndependent k (pack t v (fun i ↦ x i - v i*t)) := by
  let y := pack t v (fun i ↦ x i - v i*t)
  let A := adjoin k (range y)
  have hh := in_field (k := k) y
  apply replace_tuple_of_mem h
  rintro (_ | (i | i))
  · exact hh none
  · exact hh (some (.inl i))
  · change x i ∈ A
    have ha : x i-v i*t ∈ A := hh (some (.inr i))
    have hv : v i ∈ A := hh (some (.inl i))
    have ht : t ∈ A := hh none
    convert A.add_mem ha (A.mul_mem hv ht) using 1; ring

/-- Two views at distinct independent parameters jointly recover the entire original
line family. In particular both endpoint coordinate arrays together are independent over k. -/
theorem endpoint_independent {ι : Type*} [Finite ι] {v x y : ι → U} {t t' : U}
    (h : AlgebraicIndependent k (fun o : Option (Option (ι ⊕ ι)) ↦ o.elim t' (pack t v x)))
    (hne : t' ≠ t) (hy : ∀ i, y i = x i + v i * (t'-t)) :
    AlgebraicIndependent k (Sum.elim y x) := by
  let z := fun o : Option (Option (ι ⊕ ι)) ↦ o.elim t' (pack t y x)
  let A := adjoin k (range z)
  have hh := in_field (k := k) z
  have hrec : AlgebraicIndependent k z := by
    apply replace_tuple_of_mem h
    rintro (_ | (_ | (i | i)))
    · exact hh none
    · exact hh (some none)
    · change v i ∈ A
      have h1 : y i ∈ A := hh (some (some (.inl i)))
      have h2 : x i ∈ A := hh (some (some (.inr i)))
      have h3 : t' ∈ A := hh none
      have h4 : t ∈ A := hh (some none)
      have hq : v i = (y i-x i)/(t'-t) := by rw [hy, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
      rw [hq]; exact A.div_mem (A.sub_mem h1 h2) (A.sub_mem h3 h4)
    · exact hh (some (some (.inr i)))
  exact hrec.comp (some ∘ some) ((Option.some_injective _).comp (Option.some_injective _))

end Erdos104.Pencil
