import Submission.RouteCounting

/-! # Pinning the first internal point of many heavy routes -/

namespace Erdos571.Routes
open Finset SimpleGraph

open scoped Classical in
/-- If many routes have a prescribed relation on their ends, and fixing their first two
and last vertices bounds multiplicity, one vertex has a dense patch of related pairs
from its neighbors to a small set of reachable ends. -/
theorem pin_heavy {V : Type*} [Fintype V] (G : SimpleGraph V) {j C B Δ : ℕ}
    (hj : 2 ≤ j) (hdeg : ∀ v, G.degree v ≤ Δ) (P : Finset (Route V j))
    (R : V → V → Prop) [DecidableRel R] (hvalid : ∀ p ∈ P, Valid G p)
    (htrip : ∀ x w y, (P.filter fun p ↦ first p = x ∧ p ⟨1,by omega⟩ = w ∧ last p = y).card ≤ B)
    (hR : ∀ p ∈ P, R (first p) (last p)) (hlarge : Fintype.card V * Δ^j < C*P.card) :
    ∃ (w : V) (X Y : Finset V), (∀ x ∈ X, G.Adj w x) ∧ X.card ≤ Δ ∧ Y.card ≤ Δ^(j-1) ∧
      Δ^j < ((X ×ˢ Y).filter (fun z ↦ R z.1 z.2)).card * (C*B) := by
  let snd (p : Route V j) := p ⟨1,by omega⟩
  let pinned (w : V) := P.filter (fun p ↦ snd p = w)
  have hpp : 0 < P.card := by contrapose! hlarge; simp [Nat.eq_zero_of_le_zero hlarge]
  obtain ⟨p, _⟩ := card_pos.mp hpp
  let _ : Nonempty V := ⟨first p⟩
  obtain ⟨w, _, hbest⟩ := (univ : Finset V).exists_max_image (fun z ↦ (pinned z).card) univ_nonempty
  have hw : P.card ≤ (pinned w).card * Fintype.card V := by
    simpa only [card_univ] using
      card_le_mul_card_image_of_maps_to (f := snd) (s := P) (t := univ) (fun _ _ ↦ mem_univ _) _ hbest
  let X := G.neighborFinset w
  let starts := (valids G (j-1)).filter (fun q ↦ first q = w)
  let Y := starts.image last
  have hy : Y.card ≤ Δ^(j-1) := (card_image_le (s := starts) (f := last)).trans (fixed_start_le G Δ hdeg _ w)
  let pairs := (X ×ˢ Y).filter (fun z ↦ R z.1 z.2)
  have mapsTo (q) (hq : q ∈ pinned w) : (first q, last q) ∈ pairs := by
    obtain ⟨hqp, hqw⟩ := mem_filter.mp hq
    have hv := hvalid q hqp
    have hqa : G.Adj (first q) (snd q) := hv.2 ⟨0,by omega⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(G.mem_neighborFinset _ _).mpr (hqw ▸ hqa.symm), ?_⟩, hR q hqp⟩
    let t := seg q 1 (j-1) (by omega)
    refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_valids.mpr (valid_seg hv ..), hqw⟩, ?_⟩
    apply congrArg q; apply Fin.ext; change 1 + (j-1) = j; omega
  have hpairs : (pinned w).card ≤ B*pairs.card := by
    refine card_le_mul_card_image_of_maps_to (f := fun q ↦ (first q, last q)) mapsTo B ?_
    rintro ⟨x,y⟩ _
    apply le_trans _ (htrip x w y)
    apply card_le_card; intro q hq
    obtain ⟨hqw, hends⟩ := mem_filter.mp hq
    obtain ⟨_,hsnd⟩ := mem_filter.mp hqw
    obtain ⟨hx,hy⟩ := Prod.mk.inj hends
    exact mem_filter.mpr ⟨(mem_filter.mp hqw).1,hx,hsnd,hy⟩
  refine ⟨w, X, Y, fun x hx ↦ (G.mem_neighborFinset ..).mp hx, hdeg w, hy, ?_⟩
  have hmul : Fintype.card V * Δ^j < Fintype.card V * (pairs.card*(C*B)) := calc
    _ < C * P.card := hlarge
    _ ≤ C * ((pinned w).card * Fintype.card V) := Nat.mul_le_mul_left C hw
    _ ≤ C * ((B*pairs.card) * Fintype.card V) := by gcongr
    _ = Fintype.card V * (pairs.card*(C*B)) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hmul

end Erdos571.Routes
