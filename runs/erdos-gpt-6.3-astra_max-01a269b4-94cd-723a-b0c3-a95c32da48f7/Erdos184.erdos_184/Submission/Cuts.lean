import Submission.Waves
import Submission.Cost

/-!
## Splitting sparse cuts

The number of edges lost at a split into pieces of sizes `x` and `y` is at
most `xy/p`. These losses telescope against the square of the order of the graph.
-/

namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {G : ES V} {U : Finset V} {p N M : ℕ}

lemma split_edges (g : On G U) (A : Finset V) :
    inside G A ∪ inside G (U \ A) ∪ G ∩ rect A (U \ A) = G ∧
    Disjoint (inside G A) (inside G (U \ A)) ∧
    Disjoint (inside G A ∪ inside G (U \ A)) (G ∩ rect A (U \ A)) := by
  refine ⟨es_ext (fun x y => ?_), (g.inside _).disjoint (g.inside _) disjoint_sdiff_self_right,
    es_disj (fun x y => ?_)⟩
  · have h : s(x,y) ∈ G → x ∈ U ∧ y ∈ U := fun e => ⟨g.left e,g.right e⟩
    simp only [mem_union,mem_inter,mem_inside,mem_rect,mem_sdiff]
    tauto
  · simp only [mem_union,mem_inter,mem_inside,mem_rect,mem_sdiff]
    tauto

lemma reduce_cuts (dense : ∀ {F : ES V} {W : Finset V}, On F W → W.card ≤ N → Dense F W p →
      Reduce F W.card (W.card*M)) (g : On G U) (hu : U.card ≤ N) :
    ∃ r, Reduce G U.card r ∧ r*p ≤ U.card*M*p + U.card*U.card := by
  induction U using Finset.strongInductionOn generalizing G with
  | _ U ih =>
    by_cases d : Dense G U p
    · exact ⟨_,dense g hu d,Nat.le_add_right ..⟩
    unfold Dense at d
    push Not at d
    obtain ⟨A,ha,hc⟩ := d
    let B := U \ A
    have hab : A.card + B.card = U.card := by rw [Nat.add_comm]; exact card_sdiff_add_card_eq_card ha
    let C := G ∩ rect A B
    change p * C.card < A.card * B.card at hc
    have hp : 0 < A.card * B.card := by omega
    obtain ⟨y,x⟩ := Nat.pos_of_mul_pos_left hp, Nat.pos_of_mul_pos_right hp
    have au : A ⊂ U := ssubset_iff_of_subset ha |>.mpr (by
      obtain ⟨z,hz⟩ := card_pos.mp y; exact ⟨_,mem_sdiff.mp hz⟩)
    have bu : B ⊂ U := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨z,hz⟩ := card_pos.mp x; exact ⟨_,ha hz,fun m => (mem_sdiff.mp m).2 hz⟩)
    obtain ⟨r,s₁,h₁⟩ := ih A au (g.inside A) (by omega)
    obtain ⟨s,s₂,h₂⟩ := ih B bu (g.inside B) (by omega)
    obtain ⟨eq,e,f⟩ := split_edges g A
    have u := (s₁.add s₂ e).add (Reduce.of_card (E := C) (k := 0) le_rfl) f
    refine ⟨r+s+C.card,?_,?_⟩
    · simpa only [C,B,eq,Nat.add_zero, show A.card + (U \ A).card = U.card from hab] using u
    · rw [← hab]
      nlinarith
end EG
