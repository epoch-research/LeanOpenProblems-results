import Submission.RouterLayout
import Submission.ClassLift
import Submission.BridgeAvoid

/-! # Combining codegree regions, saved bridges, and short local routes -/
namespace Erdos184.Router
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma Layout.oracle {G : SimpleGraph V} {A s : Finset V} {k r D t cap M b T ell : ℕ}
    (R : Layout (codegreeGraph (fun v => G.neighborFinset v) D) s k r)
    (hA : A ⊆ R.live) (hb : b < r)
    (quota : ∀ x y, (G.neighborFinset x ∩ G.neighborFinset y).card ≤
      2*((G.neighborFinset x ∩ G.neighborFinset y) \ A).card + 2*t)
    (bquota : ∀ i j, (Bridge.links G R.live R.label i j).card ≤
      2*((Bridge.links G R.live R.label i j).filter (fun p => p.1 ∉ A ∧ p.2 ∉ A)).card +
        4*Fintype.card V*t)
    (hq : 2*(b+2*cap)+2*t<D)
    (ht : 4*Fintype.card V*t+4*b*Fintype.card V+4*M<T)
    (hl : (4*k+3)*k ≤ ell) :
    RouteOracle G A (fun x y => (Bridge.strong G R.live R.label T).Reachable (R.label x) (R.label y))
      ell M b cap := by
  intro F B u v hu hv hub hvb hr hf hb' hd
  let ok (w : V) := w ∈ R.live ∧ w ∉ B ∧ (w ∉ A ∨ w = u ∨ w = v)
  suffices he : ReachIn (routeGraph G A F B u v) ((4*k+2+1)*Fintype.card (Fin k)) u v by
    exact he.mono (by simpa [Nat.add_assoc] using hl)
  apply ReachIn.lift_classes _ _ R.label ok (h := 4*k+2) _ _
      (show ok u from ⟨hA hu, hub, Or.inr (Or.inl rfl)⟩)
      (show ok v from ⟨hA hv, hvb, Or.inr (Or.inr rfl)⟩) hr
  · rintro x y ⟨hx,hxb,hxa⟩ ⟨hy,hyb,hya⟩ heq
    exact R.route_within hA (hb'.trans_lt hb) quota (by omega) hd hx hy heq hxb hyb hxa hya
  · intro i j hij
    have hle : B.card * Fintype.card V ≤ b * Fintype.card V := Nat.mul_le_mul_right _ hb'
    obtain ⟨x,y,hx,hy,hxa,hya,hxb,hyb,hxi,hyj,hxy⟩ := Bridge.route_bridge G R.live R.label T A t F B u v hij (by convert (bquota i j) using 1; congr 4) (by nlinarith)
    exact ⟨x,y,⟨hx,hxb,Or.inl hxa⟩,⟨hy,hyb,Or.inl hya⟩,hxi,hyj,hxy⟩

end Erdos184.Router
