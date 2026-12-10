import Submission.Proof.RectangleIncidenceClocks

/-! # The four-reading determinant as a field identity

A deficient list of four outputs admits a stationary-output derivation moving
an input. Finite algebraicity in all three directions propagates motion to
every row and column. In particular none of the divisions below drops a sheet. -/
namespace Audit104.RectangleIncidence
noncomputable section
open IntermediateField Set
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Naturality of relative algebraic closure, including reflection. -/
theorem map_mem_acl_iff {M : Type*} [Field M] [Algebra k M] (f : L →ₐ[k] M) (s : Set L) (a : L) :
    f a ∈ acl k (f '' s) ↔ a ∈ acl k s := by
  rw [mem_acl,mem_acl,← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq (adjoin k s |>.equivMap f) f f.injective rfl

/-- Equal-sized finite lists: if the closure of `o` contains an independent
list, `o` must itself be independent. Repetition in `o` isn't overlooked. -/
theorem independent_of_acl {ι : Type*} [Finite ι] {v o : ι → L} (hv : AlgebraicIndependent k v)
    (h : ∀ i, v i ∈ acl k (range o)) : AlgebraicIndependent k o := by
  let F := acl k (range o)
  let v' (i : ι) : F := ⟨v i,h i⟩
  let o' (i : ι) : F := ⟨o i,subset_acl _ ⟨i,rfl⟩⟩
  have hv' : AlgebraicIndependent k v' := AlgebraicIndependent.of_comp F.val hv
  have hh : F.val '' range o' = range o := by rw [← range_comp]; rfl
  have hspan : Algebra.IsAlgebraic (adjoin k (range o')) F := ⟨fun z ↦ mem_acl.mp <|
    (map_mem_acl_iff F.val (range o') z).mp (hh ▸ z.2)⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp hspan
  have ho := (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k o'
    hv'.lift_cardinalMk_le_trdeg).1
  exact ho.map' (f := F.val) F.val.injective

abbrev Four := Fin 2 ⊕ Fin 2
abbrev inputs (x y : Fin 2 → L) : Four → L := Sum.elim ![x 1,y 1] ![x 0,y 0]
abbrev outputs (z : Fin 2 → Fin 2 → L) : Four → L := Sum.elim (z 1) (z 0)

theorem independent_corner {x y : Fin 2 → L} (hi : AlgebraicIndependent k (inputs x y)) (i j : Fin 2) :
    AlgebraicIndependent k ![x i,y j] := by
  let ix : Fin 2 → Four := ![if i=0 then .inr 0 else .inl 0,if j=0 then .inr 1 else .inl 1]
  have hinj : Function.Injective ix := by intro a b; fin_cases a <;> fin_cases b <;> simp [ix] <;> split <;> split <;> decide
  have he : inputs x y ∘ ix = ![x i,y j] := by funext a; fin_cases a <;> fin_cases i <;> fin_cases j <;> rfl
  exact he ▸ hi.comp ix hinj

/-- No assumption on how the four scalar successes were selected. The four
ratios come with chain rules against *all* derivations in the given field. -/
theorem deficient_slopes [CharZero L] {x y : Fin 2 → L} {z : Fin 2 → Fin 2 → L}
    (hi : AlgebraicIndependent k (inputs x y)) (hs : ∀ i j, Corner k (x i) (y j) (z i j))
    (hd : ¬AlgebraicIndependent k (outputs z)) : ∃ a b : Fin 2 → Fin 2 → L,
      (∀ i j, a i j ∈ acl k {x i,y j} ∧ b i j ∈ acl k {x i,y j} ∧ a i j ≠ 0 ∧ b i j ≠ 0 ∧
        ∀ d : Derivation k L L, d (z i j) = a i j*d (x i)+b i j*d (y j)) ∧
      (a 0 0/b 0 0)*(a 1 1/b 1 1) = (a 0 1/b 0 1)*(a 1 0/b 1 0) := by
  classical
  choose a b hab using fun i j ↦ corner_partials (independent_corner hi i j) (hs i j)
  refine ⟨a,b,hab,?_⟩
  obtain ⟨l,hl⟩ : ∃ l, inputs x y l ∉ acl k (range (outputs z)) := by
    by_contra! h; exact hd (independent_of_acl hi h)
  let F := adjoin k (range (outputs z))
  obtain ⟨D,hD⟩ := Nonstationary.exists_derivation_one (show Transcendental F (inputs x y l) from fun h ↦ hl (mem_acl.mpr h))
  let d := D.restrictScalars k
  have hz (i j : Fin 2) : d (z i j) = 0 := by
    apply D.map_algebraMap (r := (⟨z i j,subset_adjoin k _ ?_⟩ : F))
    fin_cases i; exact ⟨.inr j,rfl⟩; exact ⟨.inl j,rfl⟩
  have eq (i j) : a i j * d (x i)+b i j * d (y j) = 0 := ((hab i j).2.2.2.2 d).symm.trans (hz i j)
  have iff₀ (i j) : d (x i) = 0 ↔ d (y j) = 0 := by
    constructor <;> intro h <;> simpa [h,(hab i j).2.2.1,(hab i j).2.2.2.1] using eq i j
  have hx (i) : d (x i) ≠ 0 := by
    intro zero
    have hh j := (iff₀ i j).1 zero
    have hh' r := (iff₀ r 0).2 (hh 0)
    have h₀ : d (inputs x y l) = 0 := by cases l with
      | inl j => fin_cases j <;> first | apply hh | apply hh'
      | inr j => fin_cases j <;> first | apply hh | apply hh'
    exact one_ne_zero (hD.symm.trans h₀)
  have hr (i j) : a i j / b i j = -d (y j) / d (x i) := by
    apply (div_eq_div_iff (hab i j).2.2.2.1 (hx i)).mpr
    linear_combination eq i j
  rw [hr,hr,hr,hr]; ring

end
end Audit104.RectangleIncidence
