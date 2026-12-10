import Submission.FlagRouteBase

/-! # Adapters for supplying the dense sample

The upstream probability proof may count a directed sufficient relation, and may produce
positive kernel transitions. Neither symmetry of that input relation nor positivity of
reverse transitions is needed. -/
namespace FlagWalk
open Function SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {C : Complex G}

/-- A robust path with positive transitions automatically has both active cross flags. -/
theorem compatible_of_positive {ell M : ℕ} {x y : C.F}
    (h : ∀ B : Finset V, B.card ≤ M → ∃ w : Fin (ell+1) → C.F,
      w 0 = x ∧ w (Fin.last ell) = y ∧
      (∀ i : Fin ell, 0 < C.K (w i.castSucc) (w i.succ)) ∧ Injective (labels C w) ∧
      ∀ i : Fin (ell+1), i ≠ 0 → i ≠ Fin.last ell → ∀ b : Bool, labels C w (i,b) ∉ B) :
    Compatible C ell M x y := by
  intro B hB
  obtain ⟨w,s,t,step,inj,out⟩ := h B hB
  exact ⟨w,s,t,fun i => C.cross _ _ (step i),inj,out⟩

theorem Compatible.symm {C : Complex G} {ell M} {x y : C.F} (h : Compatible C ell M x y) :
    Compatible C ell M y x := by
  intro B hB
  obtain ⟨w,a,z,step,inj,out⟩ := h B hB
  refine ⟨w ∘ Fin.rev, by simpa using z, by simpa using a, ?_, ?_, ?_⟩
  · intro i
    simpa [Fin.rev_castSucc, Fin.rev_succ] using (step i.rev).symm
  · exact inj.comp (Prod.map_injective.mpr ⟨Fin.rev_involutive.injective, injective_id⟩)
  · intro i hi hj b
    exact out i.rev (fun e => hj (by simpa using congrArg Fin.rev e))
      (fun e => hi (by simpa using congrArg Fin.rev e)) b

theorem Compatible.mono {ell m M : ℕ} {x y : C.F} (h : Compatible C ell M x y) (hm : m ≤ M) :
    Compatible C ell m x y := fun B hB => h B (hB.trans hm)

open scoped Classical in
/-- Missing compatible pairs are a subset of the pairs failing any sufficient *oriented*
input test. In particular an upstream proof is not required to decide `Compatible`. -/
theorem badPairs_le_of_sufficient {ell M N : ℕ} (sample : Fin N → C.F) (R : Fin N → Fin N → Prop)
    (h : ∀ i j, R i j → Compatible C ell M (sample i) (sample j)) : badPairs C ell M sample ≤
      ((univ : Finset (Fin N × Fin N)).filter fun z => ¬ R z.1 z.2).card := by
  classical
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, fun r => (mem_filter.mp hz).2 (h _ _ r)⟩

open scoped Classical in
/-- Row-count expression for use with the discrete bad-pair expectation. -/
theorem badPairs_eq_sum_rows {ell M N : ℕ} (sample : Fin N → C.F) : badPairs C ell M sample =
    ∑ i, ((univ : Finset (Fin N)).filter fun j => ¬ Compatible C ell M (sample i) (sample j)).card := by
  classical
  simp only [badPairs, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]

theorem Fresh.mono {m M : ℕ} (h : Fresh C M) (hm : m ≤ M) : Fresh C m :=
  fun x B hB => h x B (hB.trans hm)

open scoped Classical in
/-- Ordered bad pairs of *distinct* sample indices. -/
noncomputable def badDistinctPairs (C : Complex G) (ell M : ℕ) {N : ℕ} (sample : Fin N → C.F) : ℕ :=
  ((univ : Finset (Fin N × Fin N)).filter fun z => z.1 ≠ z.2 ∧ ¬ Compatible C ell M (sample z.1) (sample z.2)).card

open scoped Classical in
/-- Each failed unordered pair counted once, by its increasing representative. -/
noncomputable def badUnorderedPairs (C : Complex G) (ell M : ℕ) {N : ℕ} (sample : Fin N → C.F) : ℕ :=
  ((univ : Finset (Fin N × Fin N)).filter fun z => z.1 < z.2 ∧ ¬ Compatible C ell M (sample z.1) (sample z.2)).card

theorem badDistinctPairs_le {ell M N : ℕ} (sample : Fin N → C.F) :
    badDistinctPairs C ell M sample ≤ badPairs C ell M sample := by
  classical
  exact card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩

theorem dense_distinct_of_dense {ell M N : ℕ} (sample : Fin N → C.F)
    (dense : 100 * badPairs C ell M sample ≤ N*N) : 50 * badDistinctPairs C ell M sample ≤ N*N :=
  (Nat.mul_le_mul (by decide) (badDistinctPairs_le sample)).trans dense

theorem badDistinctPairs_eq_twice {ell M N : ℕ} (sample : Fin N → C.F) :
    badDistinctPairs C ell M sample = 2 * badUnorderedPairs C ell M sample := by
  classical
  let R (i j : Fin N) := Compatible C ell M (sample i) (sample j)
  let D := (univ : Finset (Fin N × Fin N)).filter fun z => z.1 ≠ z.2 ∧ ¬ R z.1 z.2
  let U := (univ : Finset (Fin N × Fin N)).filter fun z => z.1 < z.2 ∧ ¬ R z.1 z.2
  let flip := (Equiv.prodComm (Fin N) (Fin N)).toEmbedding
  have eqn : D = U ∪ U.map flip := by
    ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨hne,bad⟩ := (mem_filter.mp h).2
      rcases lt_or_gt_of_ne hne with lt|gt
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lt,bad⟩)
      · exact mem_union_right _ (mem_map.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,gt,fun r => bad r.symm⟩,rfl⟩)
    · intro h
      rcases mem_union.mp h with f|b
      · obtain ⟨lt,bad⟩ := (mem_filter.mp f).2
        exact mem_filter.mpr ⟨mem_univ _,lt.ne,bad⟩
      · obtain ⟨⟨a,b⟩,ab,e⟩ := mem_map.mp b
        change (b,a) = (i,j) at e
        cases e
        obtain ⟨lt,bad⟩ := (mem_filter.mp ab).2
        exact mem_filter.mpr ⟨mem_univ _,lt.ne',fun r => bad r.symm⟩
  have dis : Disjoint U (U.map flip) := by
    apply Finset.disjoint_left.mpr
    rintro z hz hm
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_map.mp hm
    exact (mem_filter.mp hij).2.1.asymm (mem_filter.mp hz).2.1
  change D.card = 2 * U.card
  rw [eqn,card_union_of_disjoint dis, card_map, two_mul]

end FlagWalk
