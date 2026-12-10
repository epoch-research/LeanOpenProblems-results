import FormalConjecturesUtil

/-! # Simultaneous pruning by two fiber sizes

Each round tests both fiber sizes in the *same* preceding finset of records.
The budget counts small fibers by their labels in the original finset.
-/

namespace Erdos571.Routing

open Finset

variable {P E S : Type*} [DecidableEq E] [DecidableEq S]

/-- One simultaneous pruning round. -/
def pruneStep (B : Finset P) (e : P → E) (s : P → S) (m l : ℕ) : Finset P :=
  B.filter fun p ↦ m ≤ #(B.filter fun r ↦ e r = e p) ∧ l ≤ #(B.filter fun r ↦ s r = s p)

/-- The survivors after `i` rounds, starting with `A` at round zero. -/
def pruneLists (A : Finset P) (e : P → E) (s : P → S) (m l : ℕ) : ℕ → Finset P
  | 0 => A
  | i + 1 => pruneStep (pruneLists A e s m l i) e s m l

variable (A : Finset P) (e : P → E) (s : P → S) (m l : ℕ)

@[simp] theorem pruneLists_zero : pruneLists A e s m l 0 = A := rfl

theorem pruneLists_succ (i : ℕ) :
    pruneLists A e s m l (i + 1) = pruneStep (pruneLists A e s m l i) e s m l := rfl

/-- Exact membership criterion, in particular thickness into the predecessor. -/
theorem mem_pruneLists_succ {i : ℕ} {p : P} :
    p ∈ pruneLists A e s m l (i + 1) ↔
      p ∈ pruneLists A e s m l i ∧
      m ≤ #((pruneLists A e s m l i).filter fun r ↦ e r = e p) ∧
      l ≤ #((pruneLists A e s m l i).filter fun r ↦ s r = s p) := mem_filter

/-- Survivors form a decreasing family in the inclusion order. -/
theorem pruneLists_antitone : Antitone (pruneLists A e s m l) :=
  antitone_nat_of_succ_le fun _ ↦ filter_subset _ _

/-- A record surviving to round `j` has both required fiber sizes in every earlier round. -/
theorem pruneLists_thick_of_lt {i j : ℕ} (hij : i < j) {p : P}
    (hp : p ∈ pruneLists A e s m l j) :
    m ≤ #((pruneLists A e s m l i).filter fun r ↦ e r = e p) ∧
    l ≤ #((pruneLists A e s m l i).filter fun r ↦ s r = s p) :=
  ((mem_pruneLists_succ A e s m l).mp (pruneLists_antitone A e s m l hij hp)).2

private def smallRecords (B : Finset P) (f : P → E) (k : ℕ) : Finset P :=
  B.filter fun p ↦ #(B.filter fun r ↦ f r = f p) < k

/-- Each occupied label of the discarded records accounts for at most `k` records. -/
private theorem card_smallRecords_le {B : Finset P} (hBA : B ⊆ A) (f : P → E) (k : ℕ) :
    #(smallRecords B f k) ≤ k * #(A.image f) := by
  let C := smallRecords B f k
  have hCB : C ⊆ B := filter_subset _ _
  calc
    #C ≤ k * #(C.image f) := by
      apply card_le_mul_card_image
      intro b hb
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
      have hsmall : #(B.filter fun r ↦ f r = f p) < k := (mem_filter.mp hp).2
      exact (card_le_card (filter_subset_filter _ hCB)).trans hsmall.le
    _ ≤ _ := Nat.mul_le_mul_left k (card_le_card ((image_mono f) (hCB.trans hBA)))

/-- The records lost in one round lie in the union of the two sets of small-fiber records. -/
theorem pruneStep_loss_le [DecidableEq P] {B : Finset P} (hBA : B ⊆ A) :
    #(B \ pruneStep B e s m l) ≤ m * #(A.image e) + l * #(A.image s) := by
  have hsub : B \ pruneStep B e s m l ⊆ smallRecords B e m ∪ smallRecords B s l := by
    intro p hp
    obtain ⟨hpB, hpout⟩ := mem_sdiff.mp hp
    by_cases he : m ≤ #(B.filter fun r ↦ e r = e p)
    · have hs : ¬ l ≤ #(B.filter fun r ↦ s r = s p) :=
        fun hs ↦ hpout (mem_filter.mpr ⟨hpB, he, hs⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hpB, lt_of_not_ge hs⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hpB, lt_of_not_ge he⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add (card_smallRecords_le A hBA e m) (card_smallRecords_le A hBA s l)))

/-- The per-round loss, with the same charge for every round. -/
theorem pruneLists_loss_le [DecidableEq P] (i : ℕ) :
    #(pruneLists A e s m l i \ pruneLists A e s m l (i + 1)) ≤
      m * #(A.image e) + l * #(A.image s) :=
  pruneStep_loss_le A e s m l (B := pruneLists A e s m l i)
    (pruneLists_antitone A e s m l (Nat.zero_le i))

/-- Accumulated loss over `q` pruning rounds. -/
theorem pruneLists_card_bound (q : ℕ) :
    #A ≤ #(pruneLists A e s m l q) + q * (m * #(A.image e) + l * #(A.image s)) := by
  classical
  induction q with
  | zero => simp
  | succ i ih =>
    have hsub : pruneLists A e s m l (i + 1) ⊆ pruneLists A e s m l i :=
      pruneLists_antitone A e s m l (Nat.le_succ i)
    have hpartition := card_sdiff_add_card_eq_card hsub
    have hloss := pruneLists_loss_le A e s m l i
    rw [Nat.succ_mul]
    omega

/-- Finite pruning for any prescribed depth. No positivity is needed for the thresholds.
`hM` asks for the initial lower bound only for occupied `e`-labels. -/
theorem prune_lists [DecidableEq P] (M q : ℕ)
    (hM : ∀ b ∈ A.image e, M ≤ #(A.filter fun r ↦ e r = b)) :
    ∃ L : ℕ → Finset P,
      L 0 = A ∧
      (∀ i, L (i + 1) = (L i).filter fun p ↦
        m ≤ #((L i).filter fun r ↦ e r = e p) ∧ l ≤ #((L i).filter fun r ↦ s r = s p)) ∧
      Antitone L ∧
      (∀ i p, p ∈ L (i + 1) →
        m ≤ #((L i).filter fun r ↦ e r = e p) ∧ l ≤ #((L i).filter fun r ↦ s r = s p)) ∧
      (∀ i, #(L i \ L (i + 1)) ≤ m * #(A.image e) + l * #(A.image s)) ∧
      M * #(A.image e) ≤ #A ∧
      #A ≤ #(L q) + q * (m * #(A.image e) + l * #(A.image s)) := by
  exact ⟨pruneLists A e s m l, rfl, fun _ ↦ rfl, pruneLists_antitone A e s m l,
    fun _ _ hp ↦ ((mem_pruneLists_succ A e s m l).mp hp).2, pruneLists_loss_le A e s m l,
    mul_card_image_le_card A M hM, pruneLists_card_bound A e s m l q⟩

end Erdos571.Routing
