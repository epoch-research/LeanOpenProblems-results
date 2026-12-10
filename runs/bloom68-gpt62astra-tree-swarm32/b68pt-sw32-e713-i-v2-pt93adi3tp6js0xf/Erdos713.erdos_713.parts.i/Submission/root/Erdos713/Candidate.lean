import Submission.Erdos713.Power
import Submission.Erdos713.HubCapacity
import Submission.Erdos713.BoolGridData

/-! # The candidate family and dense realizations along geometric orders -/
namespace Erdos713.BoolNet
open SimpleGraph Filter Asymptotics
open scoped Classical Topology

abbrev IncEdge := {p : FPoint × FLine // Inc p.1 p.2}

noncomputable def test : E713.Pattern where
  leftSize := Fintype.card FPoint
  rightSize := Fintype.card FLine
  edgeCount := Fintype.card IncEdge
  left i := Fintype.equivFin _ ((Fintype.equivFin IncEdge).symm i).1.1
  right i := Fintype.equivFin _ ((Fintype.equivFin IncEdge).symm i).1.2

noncomputable def roleCode : FPoint ⊕ FLine ≃ test.Role :=
  Equiv.sumCongr (Fintype.equivFin FPoint) (Fintype.equivFin FLine)

@[simp] lemma roleCode_inl (x : FPoint) : roleCode (.inl x) = .inl (Fintype.equivFin _ x) := rfl
@[simp] lemma roleCode_inr (x : FLine) : roleCode (.inr x) = .inr (Fintype.equivFin _ x) := rfl

lemma occurs_iff_strong {X : Type*} (G : SimpleGraph X) : test.Occurs G ↔ HasStrongFailure G := by
  constructor
  · rintro ⟨a,ha,he⟩
    let f := a ∘ roleCode
    refine ⟨f ∘ Sum.inl,f ∘ Sum.inr,?_,?_⟩
    · convert ha.comp roleCode.injective using 1
      funext z; cases z <;> rfl
    · intro p l h
      let j : IncEdge := ⟨(p,l),h⟩
      have e := he (Fintype.equivFin IncEdge j)
      change G.Adj (a (roleCode (.inl p))) (a (roleCode (.inr l)))
      rw [roleCode_inl,roleCode_inr]
      simpa [test,j] using e
  · rintro ⟨p,l,hi,he⟩
    refine ⟨(Sum.elim p l) ∘ roleCode.symm,hi.comp roleCode.symm.injective,?_⟩
    intro j
    let i := (Fintype.equivFin IncEdge).symm j
    change G.Adj (Sum.elim p l (roleCode.symm (.inl (Fintype.equivFin _ i.1.1))))
      (Sum.elim p l (roleCode.symm (.inr (Fintype.equivFin _ i.1.2))))
    rw [←roleCode_inl, ←roleCode_inr, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact he i.1.1 i.1.2 i.2

lemma weak_of_strong {X : Type*} {G : SimpleGraph X} (h : HasStrongFailure G) : HasFailure G := by
  obtain ⟨p,l,hi,hl⟩ := h
  exact ⟨⟨p,fun _ _ e => Sum.inl.inj (hi (show Sum.elim p l (.inl _) = Sum.elim p l (.inl _) from e))⟩,
    ⟨l,fun _ _ e => Sum.inr.inj (hi (show Sum.elim p l (.inr _) = Sum.elim p l (.inr _) from e))⟩,hl⟩

lemma test_free (k t : ℕ) (K : Type) [Field K] [CharP K 2] :
    (test.graph k t).Free (Polar.clones (Polar.graph K) t) := by
  rintro ⟨f⟩
  exact Polar.no_failure K (weak_of_strong ((occurs_iff_strong _).mp
    (E713.Pattern.Capacity.occurs_of_copy (F:=test) (B:=Polar.graph K) (t:=t) (k:=k) f
      (fun {_ _ _ _} h hay haz hby hbz => Polar.c4free h hay hby haz hbz))))

/-- Local conclusion on every finite vertex type, from its statement on `Fin q`. -/
abbrev AllPure := ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)

lemma pure_finite (h : AllPure) {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hb : H.IsBipartite) (he : 2 ≤ H.edgeFinset.card) :
    ∃ α c : ℝ, 0 < c ∧ (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
        (fun n : ℕ => c*(n:ℝ)^α) := by
  let e := Fintype.equivFin W
  let hG := H.map e
  let i : H ≃g hG := SimpleGraph.Iso.map e H
  obtain ⟨α,c,_,hc,hc'⟩ := h (Fintype.card W) hG (hb.of_hom i.symm.toHom)
    (he.trans (le_of_eq (by convert! i.card_edgeFinset_eq)))
  exact ⟨α,c,hc,by simpa only [extremalNumber_congr_right i] using hc'⟩

lemma has_edges (k t : ℕ) : 2 ≤ (test.graph k t).edgeFinset.card := by
  let r : test.Role := .inl (Fintype.equivFin _ FPoint.v)
  let b : E713.Pattern.Book test k := .role r
  let i : Fin (b.length t) := ⟨0,by simp [b,E713.Pattern.Book.length]⟩
  let x : E713.Pattern.Vertex test k t := .core b.left
  let y : E713.Pattern.Vertex test k t := .core b.right
  let z : E713.Pattern.Vertex test k t := .ear b i false
  have xy : (test.graph k t).Adj x y := (E713.Pattern.Arc.book b).adj
  have xz : (test.graph k t).Adj x z := (E713.Pattern.Arc.earL b i).adj
  have hyz : y≠z := by simp [y,z]
  have h₁ : s(x,y) ∈ (test.graph k t).edgeFinset := (test.graph k t).mem_edgeFinset.mpr xy
  have h₂ : s(x,z) ∈ (test.graph k t).edgeFinset := (test.graph k t).mem_edgeFinset.mpr xz
  change 1 < _
  rw [Finset.one_lt_card]
  refine ⟨_,h₁,_,h₂,?_⟩
  simp [hyz]

lemma req_dense (h : AllPure) (k t : ℕ) (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), (test.graph k t).Free G ∧
      (1-ε)*(n:ℝ)*Real.sqrt ((t:ℝ)*n) < 2*(G.edgeFinset.card:ℝ) := by
  obtain ⟨a,c,hc,he⟩ := pure_finite h (test.graph_bipartite k t) (has_edges k t)
  have hh := Polar.eventually_many_edges _ t ht (fun K _ _ _ => test_free k t K) hc he ε hε
  have hnon : test.graph k t ≠ ⊥ := (edgeFinset_nonempty).mp <| Finset.card_pos.mp <| (by have := has_edges k t; omega)
  filter_upwards [hh] with n hn
  obtain ⟨G,hdec,hg⟩ := SimpleGraph.exists_isExtremal_free (V:=Fin n) hnon
  have hdec' : hdec = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  subst hdec
  obtain ⟨hfr,hed⟩ := isExtremal_free_iff.mp hg
  refine ⟨G,hfr,?_⟩
  rw [Fintype.card_fin] at hed
  convert! hn using 2
  exact_mod_cast (show G.edgeFinset.card = extremalNumber n (test.graph k t) by convert! hed)
end Erdos713.BoolNet
