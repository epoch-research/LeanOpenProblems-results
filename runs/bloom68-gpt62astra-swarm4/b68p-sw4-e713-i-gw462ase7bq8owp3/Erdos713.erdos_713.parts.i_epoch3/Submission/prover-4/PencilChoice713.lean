import Submission.LatinExtract713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Choosing a pencil inside a good set

Deleting oriented edges with at least one bad endpoint costs at most twice
the degree sum of the bad vertices. If more than two oriented edges per vertex
remain on average, we can build a pencil whose center and three lines are good.
A union bound on the excluded transversals then controls the size of its clean set.
-/

namespace Erdos713.PencilChoice

open Finset LatinExtract
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Missing partners, including the diagonal as in the degree-charge count. -/
def missingFinset (v : V) : Finset V :=
  univ.filter fun u => u = v ∨ ¬ ∃ x, G.Adj u x ∧ G.Adj v x

@[simp] theorem mem_missingFinset {u v : V} :
    u ∈ missingFinset G v ↔ u = v ∨ ¬ ∃ x, G.Adj u x ∧ G.Adj v x := by
  simp [missingFinset]

/-- Unfold the filter with the decision procedure in use by the caller. -/
theorem missingFinset_eq_filter (v : V)
    [d : DecidablePred fun u => u = v ∨ ¬ ∃ x, G.Adj u x ∧ G.Adj v x] :
    missingFinset G v = @filter V _ d univ := by
  ext u
  simp

variable [DecidableEq V] [DecidableRel G.Adj]

/-- Count oriented edges. Those starting at bad vertices contribute exactly the
bad degree sum; those starting at good vertices and ending at bad ones
contribute at most the same sum, by reversing the orientation. -/
theorem sum_degree_le_internal_add_twice_bad (good : Finset V) :
    ∑ v, G.degree v ≤ (∑ v ∈ good, ((G.neighborFinset v) ∩ good).card) +
      2 * ∑ v ∈ univ \ good, G.degree v := by
  have hreverse : (∑ v, ((G.neighborFinset v) \ good).card) =
      ∑ w ∈ univ \ good, G.degree w := calc
    _ = ∑ v, ∑ _w ∈ (G.neighborFinset v) \ good, 1 := by simp
    _ = ∑ w ∈ univ \ good, ∑ _v ∈ G.neighborFinset w, 1 := by
      apply sum_comm'
      simp [SimpleGraph.adj_comm]
    _ = _ := by simp
  have hcross : (∑ v ∈ good, ((G.neighborFinset v) \ good).card) ≤
      ∑ w ∈ univ \ good, G.degree w := hreverse ▸
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hsplit : (∑ v ∈ good, ((G.neighborFinset v) ∩ good).card) +
      (∑ v ∈ good, ((G.neighborFinset v) \ good).card) = ∑ v ∈ good, G.degree v := by
    rw [← sum_add_distrib]
    simp
  have htotal : (∑ v ∈ univ \ good, G.degree v) + (∑ v ∈ good, G.degree v) =
      ∑ v, G.degree v := sum_sdiff (subset_univ good)
  omega

/-- A good vertex with three good neighbors, extracted just from the degree sum. -/
theorem exists_three_neighbors (good : Finset V)
    (hd : 2 * Fintype.card V + 2 * (∑ v ∈ univ \ good, G.degree v) < ∑ v, G.degree v) :
    ∃ o ∈ good, 2 < ((G.neighborFinset o) ∩ good).card := by
  by_contra! hsmall
  have hinter : (∑ v ∈ good, ((G.neighborFinset v) ∩ good).card) ≤ 2 * Fintype.card V := calc
    _ ≤ ∑ _v ∈ good, 2 := sum_le_sum hsmall
    _ = 2 * good.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 (card_le_univ good)
  have h := sum_degree_le_internal_add_twice_bad G good
  omega

/-- The four good vertices as a `Pencil`; adjacency and distinctness of the three
lines are part of the type. -/
theorem exists_good_pencil (good : Finset V)
    (hd : 2 * Fintype.card V + 2 * (∑ v ∈ univ \ good, G.degree v) < ∑ v, G.degree v) :
    ∃ P : Pencil G, P.o ∈ good ∧ ∀ i, P.line i ∈ good := by
  obtain ⟨o, ho, hn⟩ := exists_three_neighbors G good hd
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hn
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at ha hb hc
  refine ⟨Pencil.ofNeighbors o a b c ha.1 hb.1 hc.1 hab hac hbc, ho, ?_⟩
  rintro ⟨⟩
  exacts [ha.2, hb.2, hc.2]

omit [DecidableEq V] in
/-- A trimmed coordinate part embeds into the full neighborhood of its line. -/
theorem card_part_le_degree (P : Pencil G) (i : Axis) :
    Fintype.card (P.Part i) ≤ G.degree (P.line i) := by
  have hsub : P.part i ⊆ G.neighborSet (P.line i) := fun _ hx => hx.1.1
  exact (Fintype.card_le_of_injective _ (Set.inclusion_injective hsub)).trans_eq
    (G.card_neighborSet_eq_degree _)

/-- Outside the clean set, a vertex must be the origin, neighbor the origin or
an anchor line, or lack a common neighbor with one of the lines. -/
theorem unclean_subset (P : Pencil G) :
    univ \ P.cleanFinset ⊆ insert P.o (G.neighborFinset P.o ∪
      univ.biUnion fun i => G.neighborFinset (P.line i) ∪ missingFinset G (P.line i)) := by
  intro v hv
  by_contra h
  apply (mem_sdiff.mp hv).2 (P.mem_cleanFinset.mpr ?_)
  simp only [mem_insert, mem_union, SimpleGraph.mem_neighborFinset, mem_biUnion,
    mem_univ, true_and, mem_missingFinset, not_or] at h
  refine ⟨h.1, h.2.1, fun i hi => h.2.2 ⟨i, Or.inl hi⟩, fun i => ?_⟩
  by_contra hn
  apply h.2.2 ⟨i, Or.inr (Or.inr ?_)⟩
  rintro ⟨x, hvx, hix⟩
  exact hn ⟨x, hix, hvx⟩

/-- The union bound before replacing the seven individual costs by `D` and `B`. -/
theorem unclean_card_le (P : Pencil G) :
    (univ \ P.cleanFinset).card ≤ 1 + G.degree P.o +
      ∑ i, (G.degree (P.line i) + (missingFinset G (P.line i)).card) := by
  let E (i : Axis) := G.neighborFinset (P.line i) ∪ missingFinset G (P.line i)
  have h₁ : (univ \ P.cleanFinset).card ≤ (G.neighborFinset P.o ∪ univ.biUnion E).card + 1 :=
    (card_le_card (unclean_subset G P)).trans (card_insert_le ..)
  have h₂ := card_union_le (G.neighborFinset P.o) (univ.biUnion E)
  have h₃ : (univ.biUnion E).card ≤
      ∑ i, (G.degree (P.line i) + (missingFinset G (P.line i)).card) :=
    card_biUnion_le.trans (sum_le_sum fun i _ => card_union_le ..)
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at h₂
  omega

/-- Real-valued clean count, so `D` and `B` need not be rounded. -/
theorem clean_bound (P : Pencil G) {D B : ℝ} (ho : (G.degree P.o : ℝ) ≤ D)
    (hline : ∀ i, (G.degree (P.line i) : ℝ) ≤ D ∧ ((missingFinset G (P.line i)).card : ℝ) ≤ B) :
    (Fintype.card V : ℝ) ≤ (P.cleanFinset.card : ℝ) + 1 + 4 * D + 3 * B := by
  have hsplit : P.cleanFinset.card + (univ \ P.cleanFinset).card = Fintype.card V := by
    simpa only [univ_inter, card_univ] using card_inter_add_card_sdiff univ P.cleanFinset
  calc
    (Fintype.card V : ℝ) = (P.cleanFinset.card : ℝ) + ((univ \ P.cleanFinset).card : ℝ) := by
      exact_mod_cast hsplit.symm
    _ ≤ (P.cleanFinset.card : ℝ) + (1 + (G.degree P.o : ℝ) +
        ∑ i, ((G.degree (P.line i) : ℝ) + (missingFinset G (P.line i)).card)) := by
      apply add_le_add_right
      exact_mod_cast unclean_card_le G P
    _ ≤ (P.cleanFinset.card : ℝ) + (1 + D + ∑ _i : Axis, (D + B)) :=
      add_le_add_right (add_le_add (add_le_add_right ho _) (sum_le_sum fun i _ =>
        add_le_add (hline i).1 (hline i).2)) _
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by decide,
        Nat.cast_ofNat]
      ring

/-- Select a pencil with good anchors, bounded parts, and many clean transversals.
The strict hypothesis counts oriented edges, and all numerical bounds in this
interface are real. The filter uses the caller's decider for missing partners.
No uniqueness of common neighbors is needed for selection. -/
theorem exists_pencil (good : Finset V) {D B : ℝ}
    [∀ v : V, DecidablePred (fun u => u = v ∨ ¬ ∃ x, G.Adj u x ∧ G.Adj v x)]
    (hgood : ∀ v ∈ good, (G.degree v : ℝ) ≤ D ∧
      ((univ.filter fun u => u = v ∨ ¬ ∃ x, G.Adj u x ∧ G.Adj v x).card : ℝ) ≤ B)
    (hd : 2 * (Fintype.card V : ℝ) + 2 * (∑ v ∈ univ \ good, (G.degree v : ℝ)) <
      ∑ v, (G.degree v : ℝ)) :
    ∃ P : Pencil G, P.o ∈ good ∧ (∀ i, P.line i ∈ good) ∧
      (∀ i, (Fintype.card (P.Part i) : ℝ) ≤ D) ∧
      (P.cleanFinset.card : ℝ) + 1 + 4 * D + 3 * B ≥ Fintype.card V := by
  obtain ⟨P, ho, hl⟩ := exists_good_pencil G good (by exact_mod_cast hd)
  refine ⟨P, ho, hl, fun i => le_trans (by exact_mod_cast card_part_le_degree G P i)
    (hgood _ (hl i)).1, clean_bound G P (hgood _ ho).1 (fun i => ?_)⟩
  rw [missingFinset_eq_filter]
  exact hgood _ (hl i)

end
end Erdos713.PencilChoice
