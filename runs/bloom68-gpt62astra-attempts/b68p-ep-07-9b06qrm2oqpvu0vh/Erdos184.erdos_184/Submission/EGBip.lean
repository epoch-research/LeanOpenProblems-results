import Submission.EGBipEven
import Submission.EGBipParity

/-!
# Linear cycle/edge partitions of bipartite graphs

`EG.bip_pack` uses the cardinalities of the two specified shores, with no finiteness
assumption on the ambient vertex type. On their union we first correct the degree
parities, then use the winding budget for the remaining even graph.
-/

namespace EG
namespace Bip

open Function Finset

private theorem image_list {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (l : List X) (f : X → Y) : l.toFinset.image f = (l.map f).toFinset := by
  ext; simp

private theorem ring_relabel {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (l : List X) : (ring l).image (Sym2.map f) = ring (l.map f) := by
  unfold ring
  rw [image_list, ← List.map_rotate, List.zip_map, List.map_map, List.map_map]
  rfl

/-- Transport a partition along an injective vertex map. -/
theorem pack_relabel {X Y : Type*} [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (hf : Injective f) {E : Finset (Sym2 X)} {k} (p : Pack E k) : Pack (E.image (Sym2.map f)) k := by
  induction p with
  | empty => simpa using (Pack.empty (V := Y))
  | one e => simpa using Pack.one (Sym2.map f e)
  | cycle l hn hl =>
    rw [ring_relabel]
    exact Pack.cycle _ (hn.map hf) (by simpa using hl)
  | join _ _ hd ih jh =>
    rw [image_union]; exact ih.join jh ((disjoint_image (Sym2.map.injective hf)).mpr hd)
  | mono _ h ih => exact ih.mono h

/-- Packing an indexed finite bipartite graph, including its parity-correction singles. -/
theorem finite_pack {K X : Type*} [Fintype K] [Fintype X] [LinearOrder X]
    (pt : K × Bool → X) (inj : Injective (edge pt)) (side : X → Bool)
    (hc : ∀ e, side (pt (e,true)) = !side (pt (e,false))) :
    Pack (univ.image (edge pt)) (2 * Fintype.card X) := by
  classical
  obtain ⟨F, hF, hev⟩ := even_complement pt
  let pt' (h : ↥Fᶜ × Bool) := pt (h.1.val,h.2)
  have hed : edge pt' = edge pt ∘ Subtype.val := rfl
  have p := even_pack pt' (inj.comp Subtype.val_injective) side (fun e ↦ hc e.val) hev
  rw [hed, ← image_image, univ_eq_attach, attach_image_val] at p
  have all := p.join (Pack.singles (F.image (edge pt))) ((disjoint_image inj).mpr disjoint_compl_left)
  have hu : Fᶜ ∪ F = univ := by ext; simp [em']
  rw [← image_union, hu] at all
  exact all.mono (by have := card_image_le (s := F) (f := edge pt); omega)

end Bip

open Finset Function

/-- Every finite simple bipartite edge set partitions into simple cycles and single edges
with cost at most twice the size of its specified vertex support. -/
theorem bip_pack {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (A B : Finset V)
    (hab : Disjoint A B) (he : Across E A B) : Pack E (2 * (A.card + B.card)) := by
  classical
  let T := A ∪ B
  let X := ↥T
  let := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  have ends (e : ↥E) : ∃ x y : X, x.val ∈ A ∧ y.val ∈ B ∧ s(x.val,y.val) = e.val := by
    obtain ⟨e,hm⟩ := e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases he x y hm with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨⟨x,mem_union_left _ hx⟩, ⟨y,mem_union_right _ hy⟩, hx, hy, rfl⟩
      · exact ⟨⟨y,mem_union_left _ hy⟩, ⟨x,mem_union_right _ hx⟩, hy, hx, Sym2.eq_swap⟩
  choose a b ha hb hedge using ends
  let pt (h : ↥E × Bool) : X := if h.2 then b h.1 else a h.1
  let f (v : X) : V := v.val
  have mape (e : ↥E) : Sym2.map f (Bip.edge pt e) = e.val := hedge e
  have uniq : Injective (Bip.edge pt) := by
    intro e e' h; apply Subtype.ext
    rw [← mape e, ← mape e', h]
  let side (v : X) := decide (v.val ∈ B)
  have cross (e : ↥E) : side (pt (e,true)) = !side (pt (e,false)) := by
    have han := disjoint_left.mp hab (ha e)
    simp [side, pt, hb, han]
  let : DecidableEq X := fun x y ↦ LinearOrder.toDecidableEq x y
  have p := Bip.pack_relabel f Subtype.val_injective (Bip.finite_pack pt uniq side cross)
  rw [image_image, (show Sym2.map f ∘ Bip.edge pt = Subtype.val from funext mape),
    univ_eq_attach, attach_image_val] at p
  simpa [X, T, card_union_of_disjoint hab] using p

end EG
