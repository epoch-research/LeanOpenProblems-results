import Submission.Core
import Submission.HierarchySplit

/-! A deterministic list of candidate full-block cuts. Vertices with many
common neighbors cannot lie on opposite sampled shores after our faults. A
greedy list of at most `4*q` anchor neighborhoods covers either shore in this
relation: each uncovered anchor contributes at least `d/4` new sites. -/

open Finset SimpleGraph
open scoped Classical
namespace EGSolve.Sampling
open Hierarchy (degreeTo)
variable {V : Type*}

noncomputable def nbhd (G : SimpleGraph V) (B : Finset V) (v : V) : Finset V := B.filter (G.Adj v)
@[simp] theorem mem_nbhd {G : SimpleGraph V} {S : Finset V} {x v : V} :
    x ∈ nbhd G S v ↔ x ∈ S ∧ G.Adj v x := mem_filter

theorem nbhd_sub (G : SimpleGraph V) (S : Finset V) (v : V) : nbhd G S v ⊆ S := filter_subset ..

noncomputable def shore (G : SimpleGraph V) (B : Finset V) (K : ℕ) (A : Finset V) : Finset V :=
  B.filter fun x => ∃ a ∈ A, K < ((nbhd G B x) ∩ (nbhd G B a)).card

theorem anchors {G : SimpleGraph V} {B X : Finset V} {d q K : ℕ}
    (hx : X ⊆ B) (hd : 0 < d) (hq : 0 < q) (hsize : B.card ≤ q*d)
    (hdeg : ∀ x ∈ X, d ≤ 2*degreeTo G B x) (hscale : 16*q*K ≤ d) :
    ∃ A ⊆ X, A.card ≤ 4*q ∧ X ⊆ shore G B K A := by
  classical
  let N := nbhd G B
  let T := X.powerset.filter fun A => d*A.card ≤ 4*(A.biUnion N).card
  obtain ⟨A,hA,hmax⟩ := T.exists_max_image card (show T.Nonempty from ⟨∅,by simp [T]⟩)
  obtain ⟨hAX,hgain⟩ := mem_filter.mp hA
  have hcover : A.biUnion N ⊆ B := biUnion_subset.mpr fun a _ => nbhd_sub ..
  have hcard : A.card ≤ 4*q := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc _ = d*A.card := by ring
         _ ≤ 4*(A.biUnion N).card := hgain
         _ ≤ 4*(q*d) := Nat.mul_le_mul_left _ ((card_le_card hcover).trans hsize)
         _ = _ := by ring
  refine ⟨A,mem_powerset.mp hAX,hcard,?_⟩
  intro x hxX
  apply mem_filter.mpr
  refine ⟨hx hxX,?_⟩
  by_contra! hn
  change ∀ a ∈ A, ((N x) ∩ (N a)).card ≤ K at hn
  have hdx : d ≤ 2*(N x).card := hdeg x hxX
  have hnot : x ∉ A := by
    intro h
    have h' : (N x).card ≤ K := by simpa using hn x h
    nlinarith [Nat.mul_le_mul_right K hq]
  have hint : (N x ∩ A.biUnion N).card ≤ A.card*K := by
    have hsub : N x ∩ A.biUnion N ⊆ A.biUnion (fun a => N x ∩ N a) := by
      intro y hy
      obtain ⟨hyx,hyU⟩ := mem_inter.mp hy
      obtain ⟨a,ha,hya⟩ := mem_biUnion.mp hyU
      exact mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨hyx,hya⟩⟩
    exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hn)
  have hover := hint.trans (Nat.mul_le_mul_right K hcard)
  have hU := card_union_add_card_inter (N x) (A.biUnion N)
  have hi : insert x A ∈ T := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hxX (mem_powerset.mp hAX)),?_⟩
    rw [card_insert_of_notMem hnot, biUnion_insert]; nlinarith
  have hm := hmax _ hi
  rw [card_insert_of_notMem hnot] at hm
  omega

end EGSolve.Sampling
