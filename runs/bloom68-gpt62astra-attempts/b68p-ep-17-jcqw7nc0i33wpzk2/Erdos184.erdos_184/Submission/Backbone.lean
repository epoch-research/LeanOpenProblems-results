import Submission.BackboneLocal
import Submission.Paths

/-! # Framing the clean within-class and thick-pair backbone (§3)

A path of any length costs just one closure label. `path_partition` needs no
forest payment, so the absolute price constant is 2. The only additional fixed
edges are the simultaneously selected links in the reserve.
-/

namespace EG184

open Backbone in
/-- Pre-routing framing of every backbone edge and the selected links. The
link degree is capped by `D`, and the joint gap end load by `D+6`. -/
theorem backbone_framing (g : Region) (hl : HasLinks g) :
    ∃ (links : Finset Edge) (B : Framing (g.backbone.val + links.val)),
      links ⊆ inside g.F g.R ∧ (∀ v ∈ g.W, (N links g.W v).card ≤ g.D) ∧
      B.price ≤ 2*g.s ∧ B.OK g (g.D+6) := by
  obtain ⟨P, count, good, partition, ends⟩ := path_partition (valid_clean g)
  let p : Fin P.length → List ℕ := P.get
  have hp : P.length ≤ 2*g.s := count.trans (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset))
  have props (i : Fin P.length) := good (p i) (P.get_mem i)
  have edges : (∑ i, (↑(pathEdges (p i)) : Multiset Edge)) = g.backbone.val :=
    (Fin.sum_univ_fun_getElem P (fun l => (↑(pathEdges l) : Multiset Edge))).trans partition
  have in_graph (i : Fin P.length) (e : Edge) (he : e ∈ pathEdges (p i)) : e ∈ g.backbone := by
    change e ∈ g.backbone.val; rw [← edges]
    exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, Multiset.mem_coe.mpr he⟩
  let r (i : Fin P.length) : Route g (p i) := Classical.choice (exists_route g (p i)
    (List.ne_nil_of_length_pos (lt_of_lt_of_le (by decide : 0 < 2) (props i).2.1)) (props i).2.2 (in_graph i))
  obtain ⟨s⟩ := select hl (by omega) r
  choose f local_ok fixed load using fun i => frame_for_route (props i).1 (props i).2.1 (props i).2.2
    (r i) (fun j => s.a ⟨i,j⟩) (fun j => s.b ⟨i,j⟩) (fun j => s.good ⟨i,j⟩) (s.disj i)
  have end_cap (v : ℕ) : (∑ i, pathEnds v (p i)) ≤ 6 := calc
    _ = (P.map (pathEnds v)).sum := Fin.sum_univ_fun_getElem P _
    _ = _ := sum_pathEnds v P
    _ ≤ 6 := Nat.add_le_add (ends v).1 (ends v).2
  obtain ⟨B, price, ok⟩ := framing_of_labels s hp edges end_cap f local_ok fixed load
  exact ⟨s.links, B, s.links_sub, fun v _ => s.degree_le v, price, ok⟩

end EG184
