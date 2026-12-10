import Submission.CCSearch
import Submission.RtInsert

/-! Install fresh colored joins greedily. With one batch per request, the batch
fields of the existing used-edge ledger are vacuous. The degree and volume
fields control the excluded vertices throughout the induction. -/
namespace EG.CC
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G U : SimpleGraph V} {k m L A : ℕ}
    {x y : Fin k → V} {c : V → Fin 3} {p : ∀ i, G.Walk (x i) (y i)} {S : Finset (Fin k)}

/-- Even after excluding the root's used neighbors, the current used neighbors,
and the entire saturated set, fewer than `m` candidates are forbidden. -/
private theorem room (g : Rt.Good (m : ℝ) ((L : ℝ)+2) ∅ Fin.val S U p)
    (hk : k ≤ A * Fintype.card V)
    (load : ∀ v, (univ.filter (fun i => x i = v ∨ y i = v)).card ≤ A)
    (htip : 8*(A+2) ≤ m) (hvol : 128*A*Fintype.card V*(L+2) ≤ m*m) (v w : V) :
    (Rt.sat U m ∪ U.neighborFinset w ∪ U.neighborFinset v).card < m := by
  classical
  have htip' : 8*((A : ℝ)+2) ≤ m := by exact_mod_cast htip
  have hvol' : 128*(A : ℝ)*Fintype.card V*((L : ℝ)+2) ≤ (m : ℝ)*m := by exact_mod_cast hvol
  have hm : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have cap (z : V) : (U.degree z : ℝ) ≤ m/4 := by
    have hh : Rt.load S x y z ≤ A := by
      unfold Rt.load
      exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ S))).trans (load z)
    rw [← Rt.deg_eq]; linarith only [g.degBound z, hh, htip',hm]
  have hs : (S.card : ℝ) ≤ (A : ℝ)*Fintype.card V := by
    exact_mod_cast (by simpa using card_le_univ S : S.card ≤ k).trans hk
  have he := g.edgeBound.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  have satCap : ((Rt.sat U m).card : ℝ) ≤ m/4 := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [Rt.sat_budget U m, he, hvol']
  let B := Rt.sat U m
  have hu : (B ∪ U.neighborFinset w ∪ U.neighborFinset v).card ≤ B.card + U.degree w + U.degree v := by
    have h := card_union_le B (U.neighborFinset w)
    have h' := card_union_le (B ∪ U.neighborFinset w) (U.neighborFinset v)
    rw [card_neighborFinset_eq_degree] at h h'
    omega
  have lt : (B.card : ℝ) + U.degree w + U.degree v < m := by
    change (B.card : ℝ) ≤ _ at satCap
    linarith only [satCap,cap w,cap v,hm]
  exact hu.trans_lt (by exact_mod_cast lt)

/-- The coloring and the list data are already fixed; this works for every
admissible family of terminal pairs, including repeated pairs. -/
theorem route_requests {t : ℝ} {R : Layers G t L} (rich : Rich G R c m)
    (conn : G.Preconnected) (hk : k ≤ A * Fintype.card V)
    (ends : ∀ i, x i ≠ y i ∧ c (x i) = c (y i))
    (load : ∀ v, (univ.filter (fun i => x i = v ∨ y i = v)).card ≤ A)
    (htip : 8*(A+2) ≤ m) (hvol : 128*A*Fintype.card V*(L+2) ≤ m*m) :
    ∃ p : ∀ i, G.Walk (x i) (y i), (∀ i, (p i).IsPath) ∧
      (∀ i j, i ≠ j → Disjoint (p i).edges.toFinset (p j).edges.toFinset) ∧ ∀ i, Colored c (p i) := by
  classical
  letI : DecidableEq (Fin k) := fun _ _ => Classical.propDecidable _
  have run (S : Finset (Fin k)) : ∃ (U : SimpleGraph V) (p : ∀ i, G.Walk (x i) (y i)),
      Rt.Good (m : ℝ) ((L : ℝ)+2) ∅ Fin.val S U p ∧ ∀ i ∈ S, Colored c (p i) := by
    induction S using Finset.induction_on with
    | empty =>
      let p : ∀ i, G.Walk (x i) (y i) := fun i => (conn (x i) (y i)).some
      refine ⟨⊥,p,⟨by simp,by simp,by simp,by simp,?_,by simp,?_,?_⟩,by simp⟩
      · exact fun i j hij he => (hij (Fin.ext he)).elim
      · simp [Rt.edgeCount]
      · intro v; simp [Rt.load,Rt.deg]; positivity
    | insert i S hi ih =>
      obtain ⟨U,p,g,old⟩ := ih
      obtain ⟨q,path,short,clr,fresh,cool⟩ := find_join rich (Rt.sat U m) (ends i).2
        (fun v => room g hk load htip hvol v (y i))
      have jq : Rt.JoinOK (m : ℝ) ((L : ℝ)+2) ∅ Fin.val S U p i q := by
        refine ⟨path,by exact_mod_cast short,by simp,fresh,?_,?_⟩
        · exact fun j hij he => (hij (Fin.ext he)).elim
        · intro v hv he
          exact lt_of_not_ge fun h => cool v hv (fun h => he (Or.inl h.symm))
            (fun h => he (Or.inr h.symm)) (mem_filter.mpr ⟨mem_univ _,h⟩)
      refine ⟨_,_,Rt.install hi (ends i).1 g jq,?_⟩
      intro j hj
      by_cases hji : j = i
      · subst j; rwa [Function.update_self]
      · rw [Function.update_of_ne hji]; exact old j ((mem_insert.mp hj).resolve_left hji)
  obtain ⟨_,p,g,colors⟩ := run univ
  exact ⟨p,fun i => g.path i (mem_univ _),fun i j => g.separate i (mem_univ _) j (mem_univ _),
    fun i => colors i (mem_univ _)⟩

end
end EG.CC
