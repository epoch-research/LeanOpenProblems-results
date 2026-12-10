import Submission.EG.Interface
import Submission.EG.ContractLift

/-! # Projection and lifting through routable branch sets

`EG.Branches.contract` is the existential interface. The graph is also
available explicitly as `br.quotientV, br.quotientE Eo`. Only the retained
boundary must cross from `Q` to its exterior (not necessarily all of `H`).

The expansion order is immaterial. At each proxy we make a *single* batch
containing all its cycle visits. After the expansion, its physical spokes and
used route edges are ordinary base edges, on vertices disjoint from every
still-contracted branch. This induction lets the simple-cycle splice apply
even to cycles that visit many proxies.
-/

namespace EG.Contract
open Finset

private theorem expand_family {V Q : Vs} {H J : Ed} {d k : ℕ}
    (br : Branches V Q H J d) (hj : On Q J) (G : Finset Vs) (hG : G ⊆ live br.groups)
    {S : Vs} {B : Ed} (hB : On S B) (ho : V \ Q ⊆ S) (hd : ∀ g ∈ G, Disjoint S g)
    (cov : Covers (edges B br.keep (V \ Q) G) k) :
    ∃ used ⊆ J, Covers ((B ∪ G.biUnion (fun g => cross br.keep g (V \ Q))) ∪ used) k := by
  classical
  let O := V \ Q
  induction G using Finset.induction_on generalizing S B with
  | empty => exact ⟨∅,empty_subset _,by simpa [edges] using cov⟩
  | @insert g G hg ih =>
    obtain ⟨hgg,hgne⟩ := mem_filter.mp (hG (mem_insert_self ..))
    have hrem : G ⊆ live br.groups := fun _ hh => hG (mem_insert_of_mem hh)
    have ne (f) (hf : f ∈ G) : f.Nonempty := (mem_filter.mp (hrem hf)).2
    have ds (f) (hf : f ∈ G) : Disjoint S f := hd f (mem_insert_of_mem hf)
    have dg (f) (hf : f ∈ G) : Disjoint f g :=
      br.disj (mem_filter.mp (hrem hf)).1 hgg (fun h => hg (h ▸ hf))
    have dsg := hd g (mem_insert_self ..)
    have dv : Disjoint (vertices S G) g := by
      apply disjoint_union_left.mpr ⟨dsg,disjoint_left.mpr ?_⟩
      intro x hx hxg
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      exact disjoint_left.mp (dg f hf) (proxy_mem (ne f hf)) hxg
    have ec : edges B br.keep O (insert g G) = edges B br.keep O G ∪ compressed br.keep O g := by
      simp only [edges,biUnion_insert]; ac_rfl
    rw [ec] at cov
    have hy : tips br.keep O g ⊆ vertices S G := fun _ hh => mem_union_left _ (ho (mem_filter.mp hh).1)
    obtain ⟨u,hu,cu⟩ := expand_one dv (proxy_mem hgne) (quotient_on hB ho ne ds) hy
      (fun y hh => (pin_mem hh).1) (fun x hx => (pin_row x).trans (br.row g hgg x hx)) (br.route g hgg) cov
    rw [physical_star (br.col g hgg)] at cu
    -- Group `g` is now wholly in the physical base for the remaining expansions.
    let B' := (B ∪ cross br.keep g O) ∪ u
    have ho' : O ⊆ S ∪ g := ho.trans subset_union_left
    have hb' : On (S ∪ g) B' := on_union (on_union (hB.mono subset_union_left Subset.rfl)
      (on_cross br.keep subset_union_right ho' (dsg.symm.mono_right ho)))
      ((hj.inside g).mono subset_union_right hu)
    have cv' : Covers (edges B' br.keep O G) k := by
      convert cu using 1; dsimp only [B',edges]; ac_rfl
    obtain ⟨u',hu',cu'⟩ := ih hrem hb' ho' (fun f hf => disjoint_union_left.mpr ⟨ds f hf,(dg f hf).symm⟩) cv'
    refine ⟨u ∪ u',union_subset (fun _ he => (mem_filter.mp (hu he)).1) hu',?_⟩
    convert cu' using 1; rw [biUnion_insert]; dsimp only [B',O]; ac_rfl

end EG.Contract

namespace EG.Branches
open Finset Contract
noncomputable section

variable {V Q : Vs} {H J Eo : Ed} {d : ℕ}

/-- Keep all exterior labels, the ungrouped labels in `Q`, and one original
label (the minimum) per nonempty group. -/
def quotientV (br : Branches V Q H J d) : Vs :=
  vertices ((V \ Q) ∪ (Q \ br.groups.biUnion id)) (live br.groups)

/-- Physical edges on the uncompressed part and one spoke per exterior tip
per incident branch. There are no proxy-proxy edges. -/
def quotientE (br : Branches V Q H J d) (Eo : Ed) : Ed :=
  edges (Eo ∪ cross br.keep (Q \ br.groups.biUnion id) (V \ Q)) br.keep (V \ Q) (live br.groups)

theorem quotient_spec (br : Branches V Q H J d) (hQ : Q ⊆ V) (ho : On (V \ Q) Eo) (hj : On Q J)
    (hb : ∀ x y : ℕ, s(x,y) ∈ br.keep → x ∈ Q ∧ y ∈ V \ Q ∨ y ∈ Q ∧ x ∈ V \ Q) :
    On br.quotientV (br.quotientE Eo) ∧
    br.quotientV.card ≤ V.card - Q.card + (Q \ br.groups.biUnion id).card + br.groups.card ∧
    ∀ k : ℕ, Covers (br.quotientE Eo) k → ∃ used ⊆ J, Covers ((Eo ∪ br.keep) ∪ used) k := by
  classical
  let O := V \ Q
  let R := Q \ br.groups.biUnion id
  let S := O ∪ R
  let B := Eo ∪ cross br.keep R O
  let G := live br.groups
  have dro : Disjoint R O := disjoint_sdiff_self_right.mono_left sdiff_subset
  have hon : On S B := on_union (ho.mono subset_union_left Subset.rfl)
    (on_cross br.keep subset_union_right subset_union_left dro)
  have ds (g) (hg : g ∈ G) : Disjoint S g := by
    have hgg := (mem_filter.mp hg).1
    refine disjoint_union_left.mpr ⟨sdiff_disjoint.mono_right (br.sub g hgg),?_⟩
    exact sdiff_disjoint.mono_right (subset_biUnion_of_mem id hgg)
  refine ⟨quotient_on hon subset_union_left (fun _ hg => (mem_filter.mp hg).2) ds,
    quotient_size br.groups hQ,?_⟩
  intro k cover
  obtain ⟨used,hused,hcov⟩ := expand_family br hj G Subset.rfl hon subset_union_left ds cover
  refine ⟨used,hused,?_⟩
  have he : B ∪ G.biUnion (fun g => cross br.keep g O) = Eo ∪ br.keep := by
    dsimp only [B,G,R,O]; rw [union_assoc,boundary_split br.groups hb]
  rwa [he] at hcov

/-- Every cover of the smaller simple quotient lifts at the same budget,
spending only an explicitly accounted-for subset of the pool `J`. -/
theorem contract (br : Branches V Q H J d) (hQ : Q ⊆ V) (ho : On (V \ Q) Eo) (hj : On Q J)
    (hb : ∀ x y : ℕ, s(x,y) ∈ br.keep → x ∈ Q ∧ y ∈ V \ Q ∨ y ∈ Q ∧ x ∈ V \ Q) :
    ∃ (W : Vs) (F : Ed), On W F ∧
      W.card ≤ V.card - Q.card + (Q \ br.groups.biUnion id).card + br.groups.card ∧
      ∀ k : ℕ, Covers F k → ∃ used ⊆ J, Covers ((Eo ∪ br.keep) ∪ used) k :=
  ⟨br.quotientV,br.quotientE Eo,br.quotient_spec hQ ho hj hb⟩

end
end EG.Branches
