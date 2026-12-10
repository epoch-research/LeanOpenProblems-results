import Submission.DenseBudget
import Submission.AvoidPath

/-! An explicit single-demand oracle for the dense core router. -/

namespace Erdos184.DenseOracle
open DenseBudget SimpleGraph
open scoped Classical

universe u
variable {V : Type u} [Fintype V]

/-- A robust single-query path, in exactly the ambient graph, with endpoints
allowed to be among forbidden vertices. -/
def SolidPath (G : SimpleGraph V) (B X : Finset V) (E : Finset (Sym2 V))
    (x y : V) (L : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length < L ∧
    (∀ z ∈ p.support, z ∈ B) ∧ Disjoint p.edges.toFinset E ∧
    Disjoint (p.support.toFinset \ {x,y}) X

private lemma scale_one_lower {q A : ℕ} (hr : Room q A) : 2 ≤ scale q A 1 := by
  have hjump := scale_jump hr (show 2 ≤ A by have := hr.largeA; omega) (show 1 < 2 by decide)
  have h₂ := scale_pos hr (show 2 ≤ 100 by decide)
  omega

/-- Convert a robust single-query lemma to actual interior avoidance and cubic
length bound at density `1/A`. This numerical interface uses only one natural
mass margin and is also useful with alternate choices of caps. -/
theorem connect {G : SimpleGraph V} {q A s e : ℕ} {C H X : Finset V}
    {x y : V} {E : Finset (Sym2 V)}
    (hcard : Fintype.card V ≤ q) (hr : Room q A) (hs : scale q A 1 ≤ s) (hsC : s ≤ C.card)
    (hcut : ∀ Y ⊆ C, s * min Y.card (C \ Y).card ≤ (G.interedges Y (C \ Y)).card)
    (hx : x ∈ C \ H) (hy : y ∈ C \ H)
    (hmargin : H.card + X.card + e + scale q A 2 ≤ s)
    (hcap : ∀ v, (E.filter (fun d => v ∈ d)).card ≤ e) :
    SolidPath G (C \ H) X E x y (A^3 + 1) := by
  classical
  let Z := H ∪ (X \ {x,y})
  have hz : Z.card ≤ H.card + X.card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_le_card Finset.sdiff_subset) _)
  have hq₂ := scale_pos hr (show 2 ≤ 100 by decide)
  have hxz : x ∈ C \ Z := by
    simp [Z, Finset.mem_sdiff.mp hx]
  have hyz : y ∈ C \ Z := by
    simp [Z, Finset.mem_sdiff.mp hy]
  obtain ⟨p,hp,hpℓ,hps,hpe⟩ := Routing.path_avoiding ((scale_one_lower hr).trans (hs.trans hsC)) hcut
    Z E (f := Z.card) (e := e) (by omega) (Finset.card_le_card Finset.inter_subset_right)
    (fun v _ => hcap v) (Finset.mem_sdiff.mp hxz).1 (Finset.mem_sdiff.mp hxz).2
    (Finset.mem_sdiff.mp hyz).1 (Finset.mem_sdiff.mp hyz).2
  have hlen : p.length ≤ A^3 := DenseBudget.short_len hr <| calc
    _ ≤ p.length * (s - (e+Z.card)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 3 * Fintype.card V := hpℓ
    _ ≤ 3*q := Nat.mul_le_mul_left 3 hcard
  have hedge : Disjoint p.edges.toFinset E := by
    apply Finset.disjoint_left.mpr
    intro a ha
    exact hpe a (List.mem_toFinset.mp ha)
  refine ⟨p,hp,Nat.lt_succ_of_le hlen,?_,hedge,?_⟩
  · intro v hv
    have hz' := hps v hv
    exact Finset.mem_sdiff.mpr ⟨hz'.1,fun h' => hz'.2 (Finset.mem_union_left _ h')⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hvX
    obtain ⟨hvp,hvxy⟩ := Finset.mem_sdiff.mp hv
    have hnf := (hps v (List.mem_toFinset.mp hvp)).2
    exact hnf (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvX,hvxy⟩))


section DecidableQuery
variable [dV : DecidableEq V]
variable {G : SimpleGraph V} [dG : DecidableRel G.Adj] {q A s e : ℕ} {C H X : Finset V}
    {x y : V} {E : Finset (Sym2 V)}
/-- Version with arbitrary explicit decision instances; the result is in the
precise single-demand format accepted by `DemandRouting.route_walks` with
`localOK i p := ∀ z ∈ p.support, z ∈ C \ H`. -/
theorem query
    (hcard : Fintype.card V ≤ q) (hr : Room q A) (hs : scale q A 1 ≤ s) (hsC : s ≤ C.card)
    (hcut : ∀ Y ⊆ C, s * min Y.card (C \ Y).card ≤ (G.interedges Y (C \ Y)).card)
    (hx : x ∈ C \ H) (hy : y ∈ C \ H)
    (hmargin : H.card + X.card + e + scale q A 2 ≤ s)
    (hcap : ∀ v, (E.filter (fun d => v ∈ d)).card ≤ e) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length < A^3 + 1 ∧
    (∀ z ∈ p.support, z ∈ C\H) ∧ Disjoint p.edges.toFinset E ∧
    Disjoint (p.support.toFinset \ {x,y}) X := by
  classical
  have dV_eq : dV = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim ..
  have dG_eq : dG = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim ..
  subst dV
  subst dG
  exact connect hcard hr hs hsC hcut hx hy hmargin hcap

end DecidableQuery
end Erdos184.DenseOracle
