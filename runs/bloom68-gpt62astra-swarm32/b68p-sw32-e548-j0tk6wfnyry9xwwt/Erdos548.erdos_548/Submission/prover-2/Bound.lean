import Submission.Hit
import Submission.ForestInd
import Submission.Rooted

/-! # A potential for rooted tree embedding obstructions

For each host dart `(u,v)`, put the mask's prescribed root at `u` and reserve `v`
for its parent. Measure the waiting time for its other vertices in a uniform
prefix of the remaining host vertices. Summed over darts, the waiting time
is at most the host order times the number of edges of the rooted tree.
-/
namespace Erdos548.Bound
open SimpleGraph Finset Rooted Hit
variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]
variable (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel G.Adj]

abbrev ground (u v : W) := ((univ : Finset W).erase u).erase v

noncomputable def score (U : Finset V) (r : V) : ℚ :=
  ∑ u, ∑ v ∈ G.neighborFinset u, tau (ground u v) (Realizes T G U r u)

omit [DecidableEq W] in
lemma sum_flip (f : W → W → ℚ) :
    ∑ u, ∑ v ∈ G.neighborFinset u, f v u = ∑ u, ∑ v ∈ G.neighborFinset u, f u v := by
  classical
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]; congr 1; ext u
  apply sum_congr rfl; intro v _; by_cases h : G.Adj u v <;> simp [h, G.adj_comm v u]

omit [DecidableEq V] in
lemma score_point (r : V) : score T G {r} r = 0 := by
  unfold score; simp [tau_true_of (P := Realizes T G {r} r _) (fun S _ => Realizes.single T G r _ S)]

lemma score_plant (B : Finset V) (r s : V) (hr : r ∉ B) (hs : s ∈ B)
    (hn : ∀ y ∈ B, T.Adj r y → y = s) :
    score T G (insert r B) r ≤ score T G B s + Fintype.card W := by
  classical
  have hh (u : W) :
      ∑ v ∈ G.neighborFinset u, tau (ground u v) (Realizes T G (insert r B) r u) ≤
      (∑ v ∈ G.neighborFinset u, tau (ground v u) (Realizes T G B s v)) + 1 := by
    have hin : G.neighborFinset u ⊆ univ.erase u := by
      intro v hv; exact mem_erase.mpr ⟨((G.mem_neighborFinset u v).mp hv).ne.symm, mem_univ _⟩
    have hu := @tau_unary W _ (univ.erase u) (G.neighborFinset u) hin
      (Realizes T G (insert r B) r u) (fun v => Realizes T G B s v)
      (fun v _ S _ h => h.mono (subset_insert ..))
      (fun v hv S hS hf => Realizes.addRoot hr hs hn ((G.mem_neighborFinset u v).mp hv)
        (fun hm => (mem_erase.mp ((mem_erase.mp (hS hm)).2)).1 rfl) hf)
    calc
      _ ≤ _ := hu
      _ = _ := by
        congr 1; apply sum_congr rfl; intro v hv; unfold ground; rw [erase_right_comm]
  have hsum := sum_le_sum (s := (univ : Finset W)) (fun u _ => hh u)
  rw [sum_add_distrib, sum_flip G (fun u v => tau (ground u v) (Realizes T G B s u))] at hsum
  simpa [score] using hsum

lemma score_merge (A B : Finset V) (r : V) (hrA : r ∈ A) (hrB : r ∈ B)
    (hAB : A ∩ B = {r}) (hc : ∀ x ∈ A, ∀ y ∈ B, T.Adj x y → x = r ∨ y = r) :
    score T G (A ∪ B) r ≤ score T G A r + score T G B r := by
  unfold score
  rw [← sum_add_distrib]; apply sum_le_sum
  intro u _; rw [← sum_add_distrib]; apply sum_le_sum; intro v _
  apply tau_subadd
  intro S hS F hF hA hB
  simpa only [union_sdiff_of_subset hF] using
    Realizes.merge hrA hrB hAB hc disjoint_sdiff hA hB

theorem score_le (ht : T.IsAcyclic) (S : Finset V) (r : V) (hr : r ∈ S) :
    score T G S r ≤ ((S.card : ℚ) - 1) * Fintype.card W := by
  apply MaskInd.forest_induction T ht
    (P := fun S r => score T G S r ≤ ((S.card : ℚ)-1)*Fintype.card W) _ _ _ S r hr
  · intro r; simp [score_point]
  · intro B r s hr hs hn ih
    have hp := score_plant T G B r s hr hs hn
    rw [card_insert_of_notMem hr, Nat.cast_add, Nat.cast_one]
    linarith
  · intro A B r hrA hrB hAB hc hA hB
    have hp := score_merge T G A B r hrA hrB hAB hc
    have cardadd := card_union_add_card_inter A B
    rw [hAB,card_singleton] at cardadd
    have eq : ((A ∪ B).card : ℚ) + 1 = A.card + B.card := by exact_mod_cast cardadd
    rw [show ((A ∪ B).card : ℚ) - 1 = ((A.card : ℚ)-1) + ((B.card : ℚ)-1) by linarith, add_mul]
    linarith

end Erdos548.Bound
