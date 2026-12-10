import Submission.StarDefs

/-!
# Pruning a finite relation to a degree dichotomy

Split the flags first by the original left degree and then by the original
right degree, keeping the larger half each time. Inside the resulting cell,
peel vertices of small positive degree, but only among the originally heavy
vertices. A peeled vertex loses all its flags and is never charged again.
-/

namespace Erdos713.StarAtom

open Finset
open scoped Classical

variable {E V X Y : Type*}

/-- Prune the flags `F` incident to underfull marked vertices. The loss is at
most `m` per marked vertex, and every marked vertex still incident to a flag
has at least `m` remaining flags. No assumption is made on the unmarked ones. -/
theorem exists_pruned_incidence (F : Finset E) (marked : Finset V) (inc : V → E → Prop)
    (m : ℕ) : ∃ T ⊆ F, F.card ≤ T.card + m * marked.card ∧
      ∀ v ∈ marked, 0 < (T.filter (inc v)).card → m ≤ (T.filter (inc v)).card := by
  induction marked using Finset.strongInductionOn generalizing F with
  | _ marked ih =>
    by_cases h : ∀ v ∈ marked, 0 < (F.filter (inc v)).card → m ≤ (F.filter (inc v)).card
    · exact ⟨F, Subset.rfl, Nat.le_add_right .., h⟩
    push Not at h
    obtain ⟨v, hv, _, hcheap⟩ := h
    obtain ⟨T, hT, hcost, hmin⟩ := ih (marked.erase v) (erase_ssubset hv)
      (F.filter fun e => ¬ inc v e)
    refine ⟨T, hT.trans (filter_subset ..), ?_, ?_⟩
    · calc
        F.card = (F.filter (inc v)).card + (F.filter fun e => ¬ inc v e).card :=
          (card_filter_add_card_filter_not (inc v)).symm
        _ ≤ m + (T.card + m * (marked.erase v).card) := Nat.add_le_add hcheap.le hcost
        _ = T.card + m * marked.card := by rw [← card_erase_add_one hv, Nat.mul_succ]; omega
    · intro w hw hpos
      rcases eq_or_ne w v with rfl | hne
      · obtain ⟨e, he⟩ := card_pos.mp hpos
        obtain ⟨heT, hinc⟩ := mem_filter.mp he
        exact ((mem_filter.mp (hT heT)).2 hinc).elim
      · exact hmin w (mem_erase.mpr ⟨hne, hw⟩) hpos

/-- A binary split costs at most a factor of two. -/
private lemma exists_larger_half (F : Finset E) (p : E → Prop) :
    ∃ S ⊆ F, F.card ≤ 2 * S.card ∧ ((∀ e ∈ S, p e) ∨ (∀ e ∈ S, ¬ p e)) := by
  have hsum := card_filter_add_card_filter_not (s := F) p
  by_cases h : (F.filter fun e => ¬ p e).card ≤ (F.filter p).card
  · exact ⟨F.filter p, filter_subset .., by omega, Or.inl fun _ he => (mem_filter.mp he).2⟩
  · exact ⟨F.filter fun e => ¬ p e, filter_subset .., by omega,
      Or.inr fun _ he => (mem_filter.mp he).2⟩

private noncomputable def projectionDegree (F : Finset E) (f : E → V) (v : V) : ℕ :=
  (F.filter fun e => f e = v).card

private noncomputable def heavyVertices (F : Finset E) (f : E → V) (k : ℕ) : Finset V :=
  (F.image f).filter fun v => k < projectionDegree F f v

/-- Charge `k` to each heavy vertex, using the disjoint fibers of `f`. -/
private lemma heavy_budget (F : Finset E) (f : E → V) (k : ℕ) :
    k * (heavyVertices F f k).card ≤ F.card := by
  calc
    _ = ∑ _v ∈ heavyVertices F f k, k := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ heavyVertices F f k, projectionDegree F f v :=
      sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
    _ = (F.filter fun e => f e ∈ heavyVertices F f k).card := sum_card_fiberwise_eq_card_filter ..
    _ ≤ _ := card_filter_le _ _

/-- On an originally light class the degree bound is hereditary. On an
originally heavy class, each surviving endpoint is a marked vertex. -/
private lemma projection_split (f : E → V) {R C T : Finset E} {k m : ℕ}
    (hTR : T ⊆ R) (hTC : T ⊆ C)
    (hclass : (∀ e ∈ C, k < projectionDegree R f (f e)) ∨
      (∀ e ∈ C, ¬ k < projectionDegree R f (f e)))
    (hmin : ∀ v ∈ heavyVertices R f k, 0 < projectionDegree T f v → m ≤ projectionDegree T f v) :
    (∀ v, projectionDegree T f v ≤ k) ∨
      (∀ v, 0 < projectionDegree T f v → m ≤ projectionDegree T f v) := by
  rcases hclass with h | h
  · right
    intro v hp
    obtain ⟨e, he⟩ := card_pos.mp hp
    obtain ⟨heT, rfl⟩ := mem_filter.mp he
    exact hmin _ (mem_filter.mpr ⟨mem_image_of_mem f (hTR heT), h e (hTC heT)⟩) hp
  · left
    intro v
    by_cases hp : 0 < projectionDegree T f v
    · obtain ⟨e, he⟩ := card_pos.mp hp
      obtain ⟨heT, rfl⟩ := mem_filter.mp he
      exact (card_le_card (filter_subset_filter _ hTR)).trans (le_of_not_gt (h e (hTC heT)))
    · omega

private lemma left_card_eq_degree (R : Finset (X × Y)) (x : X) :
    (leftFiber R x).card = projectionDegree R Prod.fst x := by
  apply card_image_of_injOn
  intro a ha b hb he
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

private lemma right_card_eq_degree (R : Finset (X × Y)) (y : Y) :
    (rightFiber R y).card = projectionDegree R Prod.snd y := by
  apply card_image_of_injOn
  intro a ha b hb he
  exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

/-- A subrelation keeping at least one eighth of the flags, with the degree
dichotomy *separately* on each side: either all fibers have size at most
`16 * m`, or every nonempty fiber has size at least `m`. Only the relation
needs to be finite, not the vertex types; the bound also holds for `m = 0`. -/
theorem exists_degree_split_subrelation (R : Finset (X × Y)) (m : ℕ) :
    ∃ T ⊆ R, R.card ≤ 8 * T.card ∧
      ((∀ x, (leftFiber T x).card ≤ 16 * m) ∨
        (∀ x, 0 < (leftFiber T x).card → m ≤ (leftFiber T x).card)) ∧
      ((∀ y, (rightFiber T y).card ≤ 16 * m) ∨
        (∀ y, 0 < (rightFiber T y).card → m ≤ (rightFiber T y).card)) := by
  let k := 16 * m
  let L := heavyVertices R Prod.fst k
  let H := heavyVertices R Prod.snd k
  obtain ⟨B, hBR, hB, hleft⟩ := exists_larger_half R fun e => k < projectionDegree R Prod.fst e.1
  obtain ⟨C, hCB, hC, hright⟩ := exists_larger_half B fun e => k < projectionDegree R Prod.snd e.2
  let inc : X ⊕ Y → X × Y → Prop := Sum.elim (fun x e => e.1 = x) (fun y e => e.2 = y)
  obtain ⟨T, hTC, hcost, hmin⟩ := exists_pruned_incidence C (L.disjSum H) inc m
  have hTB := hTC.trans hCB
  have hTR := hTB.trans hBR
  refine ⟨T, hTR, ?_, ?_, ?_⟩
  · have hL : 16 * (m * L.card) ≤ R.card := by
      simpa only [Nat.mul_assoc] using heavy_budget R Prod.fst (16 * m)
    have hH : 16 * (m * H.card) ≤ R.card := by
      simpa only [Nat.mul_assoc] using heavy_budget R Prod.snd (16 * m)
    rw [card_disjSum, Nat.mul_add] at hcost
    omega
  · simp only [left_card_eq_degree]
    exact projection_split Prod.fst hTR hTB hleft fun x hx =>
      hmin (.inl x) (inl_mem_disjSum.mpr hx)
  · simp only [right_card_eq_degree]
    exact projection_split Prod.snd hTR hTC hright fun y hy =>
      hmin (.inr y) (inr_mem_disjSum.mpr hy)

end Erdos713.StarAtom
