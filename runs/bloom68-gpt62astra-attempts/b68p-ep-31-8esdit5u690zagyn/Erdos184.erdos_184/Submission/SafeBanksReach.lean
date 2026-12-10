import Submission.BankDefs

/-!
# From sampled cluster tests to safe banks

A coarse edge lifts to an edge between surviving bank vertices: the two possible
forbidden endpoints and the ordered edges of the forbidden graph together cost
less than the sampled link capacity. Inside each part we lift the reachability
from `Layers` to the residual on the whole bank, then concatenate along a coarse walk.
-/

open Finset SimpleGraph

namespace EG184

variable {V : Type*} [Fintype V]

namespace SafeBanks

open Classical in
omit [Fintype V] in
private lemma linkEdges_eq_card (R : V → V → Prop) (X Y : Finset V) :
    Sampling.linkEdges R X Y = (Rel.interedges R X Y).card := by
  simp only [Sampling.linkEdges, bipartiteAbove, Rel.interedges, card_filter, sum_product]

open Classical in
/-- Each deleted vertex spoils at most `|V|` pairs in each orientation, and
an undirected forbidden edge spoils at most two ordered pairs. -/
theorem exists_surviving_link (H F : SimpleGraph V) (C E T D : Finset V)
    (hroom : 2 * D.card * Fintype.card V + 2 * F.edgeFinset.card <
      Sampling.linkEdges (bankLink H C E) T T) :
    ∃ x y : ↥(T \ D), (x : V) ∈ C ∧ (y : V) ∈ E ∧ (Routing.residual H F T D).Adj x y := by
  let bad := ((D ×ˢ (univ : Finset V)) ∪ (univ ×ˢ D)) ∪ F.interedges univ univ
  have hF : (F.interedges univ univ).card = 2 * F.edgeFinset.card := by
    simpa only [SimpleGraph.interedges_def, univ_product_univ] using F.two_mul_card_edgeFinset.symm
  have hbad : bad.card ≤ 2 * D.card * Fintype.card V + 2 * F.edgeFinset.card := calc
    _ ≤ ((D ×ˢ univ).card + (univ ×ˢ D).card) + (F.interedges univ univ).card :=
      (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    _ = _ := by rw [hF]; simp only [card_product, card_univ]; ring
  rw [linkEdges_eq_card] at hroom
  obtain ⟨⟨x, y⟩, hxy, hgood⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hroom)
  obtain ⟨hxT, hyT, hxC, hyE, hH⟩ := Rel.mem_interedges_iff.mp hxy
  have h : x ∉ D ∧ y ∉ D ∧ ¬ F.Adj x y := by
    simpa [bad, SimpleGraph.mem_interedges_iff, not_or, and_assoc] using hgood
  exact ⟨⟨x, mem_sdiff.mpr ⟨hxT, h.1⟩⟩, ⟨y, mem_sdiff.mpr ⟨hyT, h.2.1⟩⟩, hxC, hyE, hH, h.2.2⟩

end SafeBanks

open Classical in
/-- Fault-tolerant routing from cluster hits. The two strict inequalities
are scalar budgets (independent of the bank and the deleted sets). -/
theorem ClusterHits.toSafeBank {G H : SimpleGraph V} {P : Finpartition (univ : Finset V)}
    {n : ℕ} {T : Finset V} (hits : ClusterHits G H P n T) (hv : Fintype.card V ≤ n)
    (hlocal : (n : ℝ) ^ (0.08 : ℝ) + 2 * (n : ℝ) ^ (0.96 : ℝ) < (n : ℝ) ^ (0.985 : ℝ))
    (hlinks : 2 * (n : ℝ) ^ (0.08 : ℝ) * n + 2 * (n : ℝ) ^ (1.03 : ℝ) < (n : ℝ) ^ (1.1 : ℝ)) :
    SafeBank H (zone G P n) n T := by
  refine ⟨hits.size_le, ?_, ?_⟩
  · intro x
    have hx : x ∈ (partOf P x).val := P.mem_part (mem_univ x)
    exact (Layers.bank_degree (hits.hit _ (partOf P x).property) hx).trans
      (Nat.cast_le.mpr (degInto_mono H inter_subset_right x))
  intro F D hD hF hdeg
  have budget : (D.card : ℝ) + 2 * (n : ℝ) ^ (0.96 : ℝ) < (n : ℝ) ^ (0.985 : ℝ) := by
    linarith only [hD, hlocal]
  have within (C : ↥P.parts) (x y : ↥(T \ D)) (hx : (x : V) ∈ C.val) (hy : (y : V) ∈ C.val) :
      (Routing.residual H F T D).Reachable x y := by
    have small {z : ↥(T \ D)} (hz : (z : V) ∈ C.val) : (z : V) ∈ (C.val ∩ T) \ D := by
      obtain ⟨hzT, hzD⟩ := mem_sdiff.mp z.property
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hz, hzT⟩, hzD⟩
    have inc : (↑((C.val ∩ T) \ D) : Set V) ⊆ ↑(T \ D) :=
      coe_subset.mpr (sdiff_subset_sdiff_left D inter_subset_right)
    have h := Layers.bank_preconnected (hits.hit C.val C.property) (fun v _ => hdeg v) budget
      ⟨x, small hx⟩ ⟨y, small hy⟩
    exact h.map ((H \ F).induceHomOfLE inc).toHom
  have room : ((2 * D.card * Fintype.card V + 2 * F.edgeFinset.card : ℕ) : ℝ) < (n : ℝ) ^ (1.1 : ℝ) := by
    push_cast
    refine lt_of_le_of_lt ?_ hlinks
    gcongr
  have bridge (C E : ↥P.parts) (hCE : (coarse G P n).Adj C E) :
      ∃ x y : ↥(T \ D), (x : V) ∈ C.val ∧ (y : V) ∈ E.val ∧ (Routing.residual H F T D).Adj x y :=
    SafeBanks.exists_surviving_link H F C.val E.val T D (Nat.cast_lt.mp (room.trans_le (hits.links C E hCE)))
  have follow {C E : ↥P.parts} (w : (coarse G P n).Walk C E) :
      ∀ x y : ↥(T \ D), (x : V) ∈ C.val → (y : V) ∈ E.val → (Routing.residual H F T D).Reachable x y := by
    induction w with
    | nil => exact within _
    | cons he _ ih =>
      intro x y hx hy
      obtain ⟨u, v, hu, hv', huv⟩ := bridge _ _ he
      exact ((within _ x u hx hu).trans huv.reachable).trans (ih v y hv' hy)
  intro a b hz
  obtain ⟨w⟩ : (coarse G P n).Reachable (partOf P a) (partOf P b) := ConnectedComponent.exact hz
  exact follow w a b (P.mem_part (mem_univ _)) (P.mem_part (mem_univ _))

end EG184
