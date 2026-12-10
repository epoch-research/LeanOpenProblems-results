import Submission.HierarchyCount

/-! # Capacitated neighbor proposals by finite Hall

After each round only a sender's *own* old proposals have to be removed
from its outgoing choices. The cut budget bounds these rowwise deletions;
there is no deletion of edges from the graph used for routing.
-/
namespace EG.Candidate
noncomputable section
open Finset Hierarchy
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- Give each sender one allowed recipient, with `r` slots at each recipient. -/
theorem choose_one (C : Finset V) (A : V → Finset V) (r : ℕ)
    (h : ∀ X ⊆ C, X.card ≤ (X.biUnion A).card * r) :
    ∃ g : V → V, (∀ x ∈ C, g x ∈ A x) ∧
      ∀ u, (C.filter fun x => g x = u).card ≤ r := by
  classical
  let slots (x : C) := A x.1 ×ˢ (univ : Finset (Fin r))
  have hall (T : Finset C) : T.card ≤ (T.biUnion slots).card := by
    let X := T.image Subtype.val
    have hXC : X ⊆ C := by
      intro x hx; obtain ⟨z, _, rfl⟩ := mem_image.mp hx; exact z.2
    have hsub : X.biUnion A ×ˢ (univ : Finset (Fin r)) ⊆ T.biUnion slots := by
      intro p hp; obtain ⟨x, hx, hpx⟩ := mem_biUnion.mp (mem_product.mp hp).1
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨z, hz, mem_product.mpr ⟨hpx, mem_univ _⟩⟩
    calc T.card = X.card := (card_image_of_injective _ Subtype.val_injective).symm
         _ ≤ (X.biUnion A).card * r := h X hXC
         _ = (X.biUnion A ×ˢ (univ : Finset (Fin r))).card := by simp
         _ ≤ _ := card_le_card hsub
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  let g (x : V) := if hx : x ∈ C then (f ⟨x, hx⟩).1 else x
  refine ⟨g, fun x hx => ?_, fun u => ?_⟩
  · simpa only [g, dif_pos hx] using (mem_product.mp (hmem ⟨x,hx⟩)).1
  · let T := C.filter fun x => g x = u
    let sender (x : T) : C := ⟨x.1, (mem_filter.mp x.2).1⟩
    have fst (x : T) : (f (sender x)).1 = u := by
      have hu := (mem_filter.mp x.2).2
      simpa only [g, dif_pos (sender x).2, sender] using hu
    have inj : Function.Injective (fun x : T => (f (sender x)).2) := by
      intro x y hxy
      exact Subtype.ext (congrArg (fun z : C => z.1) (hf (Prod.ext ((fst x).trans (fst y).symm) hxy)))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ inj

/-- Hall's numerical condition still holds when each sender omits at most `τ`
old neighbors. Truncate a large Hall test to `⌊|C|/2⌋ ≥ |C|/3` for the cut. -/
theorem residual_hall (C : Finset V) (N d : V → Finset V) {α τ : ℝ} {r : ℕ}
    (ho : 2 ≤ C.card) (hN : ∀ x ∈ C, N x ⊆ C)
    (cut : ElementaryBucketSampling.CutOn N C α τ)
    (slots : 3 ≤ α * r) (hd : ∀ x ∈ C, sz (d x) ≤ τ) :
    ∀ X ⊆ C, X.card ≤ (X.biUnion fun x => N x \ d x).card * r := by
  classical
  intro X hX
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  let W := X.biUnion fun x => N x \ d x
  have hWC : W ⊆ C := biUnion_subset.mpr fun x hx => sdiff_subset.trans (hN x (hX hx))
  obtain ⟨T, hTX, hT⟩ := exists_subset_card_eq (min_le_left X.card (C.card / 2))
  have hpos := hne.card_pos
  have hXC := card_le_card hX
  have h3 : X.card ≤ 3 * T.card := by omega
  have hW : α * sz T ≤ sz W := by
    by_contra! hlt
    have hcut := cut T (hTX.trans hX) W hWC (card_pos.mp (by omega)) (by omega) hlt
    have hrow (x : V) (hx : x ∈ T) : N x ∩ (C \ (T ∪ W)) ⊆ d x := by
      intro y hy; obtain ⟨hyN, hyout⟩ := mem_inter.mp hy
      by_contra hyold
      exact (mem_sdiff.mp hyout).2 (mem_union_right T (mem_biUnion.mpr ⟨x, hTX hx, mem_sdiff.mpr ⟨hyN,hyold⟩⟩))
    have hle : ElementaryBucketSampling.countTo N T (C \ (T ∪ W)) ≤ τ * sz T := by
      calc _ ≤ ∑ _x ∈ T, τ := sum_le_sum fun x hx => (size_mono (hrow x hx)).trans (hd x (hX (hTX hx)))
           _ = _ := by rw [size_const, mul_comm]
    exact (not_lt_of_ge hle) hcut
  have hnum : sz X ≤ sz W * r := calc
    sz X ≤ 3 * sz T := by change (X.card:ℝ) ≤ 3 * T.card; exact_mod_cast h3
    _ ≤ (α * r) * sz T := mul_le_mul_of_nonneg_right slots (size_nn _)
    _ = (α * sz T) * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _)
  change (X.card:ℝ) ≤ (W.card:ℝ) * r at hnum
  exact_mod_cast hnum

/-- Run `k` rounds of capacitated Hall. Entries in each row are distinct, and
a recipient has load at most `k*r`; reciprocal proposals are permitted here. -/
theorem proposal_lists (C : Finset V) (N : V → Finset V) {α τ : ℝ} {r : ℕ}
    (ho : 2 ≤ C.card) (hN : ∀ x ∈ C, N x ⊆ C)
    (cut : ElementaryBucketSampling.CutOn N C α τ) (slots : 3 ≤ α * r)
    (k : ℕ) (hk : (k:ℝ) ≤ τ) :
    ∃ p : V → Finset V, (∀ x ∈ C, p x ⊆ N x ∧ (p x).card = k) ∧
      ∀ u, (C.filter fun x => u ∈ p x).card ≤ k * r := by
  classical
  induction k with
  | zero => exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ k ih =>
    have hk' : (k:ℝ) ≤ τ := by exact le_trans (by exact_mod_cast Nat.le_succ k) hk
    obtain ⟨p, hp, hcap⟩ := ih hk'
    have hd (x : V) (hx : x ∈ C) : sz (p x) ≤ τ := by
      change ((p x).card:ℝ) ≤ τ; rwa [(hp x hx).2]
    obtain ⟨g, hg, hload⟩ := choose_one C _ r (residual_hall C N p ho hN cut slots hd)
    refine ⟨fun x => insert (g x) (p x), fun x hx => ?_, fun u => ?_⟩
    · exact ⟨insert_subset (mem_sdiff.mp (hg x hx)).1 (hp x hx).1, by
          rw [card_insert_of_notMem (mem_sdiff.mp (hg x hx)).2, (hp x hx).2]⟩
    · have hsub : (C.filter fun x => u ∈ insert (g x) (p x)) ⊆
          (C.filter fun x => u ∈ p x) ∪ (C.filter fun x => g x = u) := by
        intro x hx; obtain ⟨hx,hu⟩ := mem_filter.mp hx
        rcases mem_insert.mp hu with he | he
        · exact mem_union_right _ (mem_filter.mpr ⟨hx,he.symm⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)
      exact ((card_le_card hsub).trans (card_union_le ..)).trans
        ((add_le_add (hcap u) (hload u)).trans_eq (Nat.succ_mul k r).symm)

end
end EG.Candidate
