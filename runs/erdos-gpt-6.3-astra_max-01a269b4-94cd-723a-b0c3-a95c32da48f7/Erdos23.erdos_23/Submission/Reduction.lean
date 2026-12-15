import Submission.Residual
import Submission.Layers

/-! # A reduced obstruction to the sharp bipartization bound -/
open SimpleGraph Finset
namespace Erdos23
noncomputable section
open Pentagon
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Existence of this configuration is equivalent to the existence of a counterexample.
There is no divisibility condition on its order. -/
structure Obstruction : Prop where
  live : Nonempty V
  tf : G.CliqueFree 3
  maximal : Saturated G
  lower : 77 * (Fintype.card V : ℝ)^2 < 800 * edges G
  upper : (Fintype.card V : ℝ)^2 <
    3 * 35000^3 * (5*(Fintype.card V : ℝ)^2 - 25*edges G)
  degrees : ∀ x, 4*(Fintype.card V : ℝ)-2 < 25 * d G x
  low : ∃ x, 8*d G x ≤ 3*(Fintype.card V : ℝ)
  pentagons : ∀ c : I → V, (∀ i, G.Adj (c i) (c (i+1))) →
    ∃ x y z, G.Adj x y ∧ G.Adj x z ∧
      (∑ i, d G (c i)) + d G x + d G y + d G z ≤ 3 * (Fintype.card V : ℝ)
  covered : 7 * (Fintype.card V : ℝ)^3 < 200*participation G
  partialCuts : Residual G

/-- A pentagon homomorphism excludes failure even when the order is not a multiple of 5. -/
lemma no_failure_of_map (f : V → I) (hf : ∀ x y, G.Adj x y → link (f x) (f y)) :
    ¬Failure G := by
  intro hg
  apply (failure_iff (fivefold G) _ fivefold_card).mp (Failure.amplify G hg)
  exact of_pentagon_map (fivefold G) _ fivefold_card (fun x => f x.1)
    (fun x y h => hf _ _ (comap_adj.mp h))

lemma obstruction_of_smallest (h : G.CliqueFree 3) (hs : Saturated G) (hg : Failure G)
    (hm : Smaller (Fintype.card V)) : Obstruction G := by
  obtain ⟨hl,hu,hx⟩ := Failure.bounds G h hg
  have hh := residual_of_smallest G h hg hm
  refine ⟨Failure.nonempty G hg,h,hs,hl,hu,Residual.degree G hh,hx,?_,Failure.many_pentagons G h hg,hh⟩
  intro c hc
  by_contra! ho
  obtain ⟨f,hf⟩ := exact_label G h c hc hs ho
  exact no_failure_of_map G f hf hg

def Possible (m : ℕ) := ∃ (W : Type) (_ : Fintype W), Fintype.card W = m ∧
  ∃ H : SimpleGraph W, H.CliqueFree 3 ∧ Failure H

lemma exists_obstruction (h : G.CliqueFree 3) (hg : Failure G) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), Obstruction H := by
  classical
  have hex : ∃ m, Possible m := ⟨_,V,inferInstance,rfl,G,h,hg⟩
  obtain ⟨W,inst,hw,H,ht,hf⟩ := Nat.find_spec hex
  obtain ⟨L,hle,hL,hs⟩ := saturate H ht
  refine ⟨W,inst,L,obstruction_of_smallest L hL hs (Failure.mono H hf hle) ?_⟩
  intro W' i hlt G' ht' hf'
  have hp : Possible (Fintype.card W') := ⟨W',i,rfl,G',ht',hf'⟩
  exact (hlt.trans_eq hw).not_ge (Nat.find_min' hex hp)

/-- Both directions of the reduction, independent of either conjecture declaration. -/
theorem reduction :
    (∀ (n : ℕ) (W : Type) [Fintype W], Fintype.card W = 5*n →
      ∀ H : SimpleGraph W, H.CliqueFree 3 → CanDelete H (n^2)) ↔
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W), ¬Obstruction H) := by
  constructor
  · intro hyp W _ H ho
    have hV := ho.live
    have hh := Failure.amplify H (Residual.failure H ho.partialCuts)
    exact (failure_iff (fivefold H) _ fivefold_card).mp hh
      (hyp _ _ fivefold_card (fivefold H) (tf_pull H ho.tf _))
  · intro hyp n W _ hw H ht
    by_contra hno
    obtain ⟨W',i,G',hg'⟩ := exists_obstruction H ht ((failure_iff H n hw).mpr hno)
    exact hyp W' G' hg'

end
end Erdos23
