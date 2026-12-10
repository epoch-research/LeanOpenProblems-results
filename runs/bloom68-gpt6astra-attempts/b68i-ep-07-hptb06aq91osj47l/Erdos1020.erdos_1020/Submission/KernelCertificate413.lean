import Mathlib

/-!
A small, independently checkable certificate for the finite weighted kernel
(r, forbidden matching size, n) = (4, 3, 13).
This proves a finite kernel inequality, NOT the full Submission theorem.
The bridge from ordinary hypergraphs by shifting/capping is formalized in
`Submission.Kernel413`. This module only supplies the finite certificate.
-/
namespace EMCKernelCertificate

inductive Tree (α : Type) where
  | leaf : Tree α
  | branch (a b c : α) (left middle right : Tree α) : Tree α

variable {α : Type} [DecidableEq α]
variable (R : α → α → Prop) [DecidableRel R]
variable (bad : α → α → α → Prop) [∀ a b c, Decidable (bad a b c)]
variable (w : α → ℕ) (B : ℕ)

def valid (U : Finset α) : Tree α → Bool
  | .leaf => decide (U.sum w ≤ B)
  | .branch a b c l m r =>
    decide (bad a b c) &&
    valid (U.filter (fun e => ¬ R a e)) l &&
    valid (U.filter (fun e => ¬ R b e)) m &&
    valid (U.filter (fun e => ¬ R c e)) r

theorem sound (F : Finset α)
    (hdown : ∀ a e, R a e → e ∈ F → a ∈ F)
    (hfree : ∀ a b c, bad a b c → a ∈ F → b ∈ F → c ∈ F → False)
    (t : Tree α) (U : Finset α) (hv : valid R bad w B U t = true)
    (hsub : F ⊆ U) : F.sum w ≤ B := by
  induction t generalizing U with
  | leaf =>
    simp only [valid, decide_eq_true_eq] at hv
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)).trans hv
  | branch a b c l m r ihl ihm ihr =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hb, hl⟩, hm⟩, hr⟩ := hv
    have restrict (a : α) (ha : a ∉ F) : F ⊆ U.filter (fun e => ¬ R a e) := by
      intro e he
      exact Finset.mem_filter.mpr ⟨hsub he, fun hae => ha (hdown a e hae he)⟩
    by_cases ha : a ∈ F
    · by_cases hbb : b ∈ F
      · have hc : c ∉ F := fun hc => hfree a b c hb ha hbb hc
        exact ihr _ hr (restrict c hc)
      · exact ihm _ hm (restrict b hbb)
    · exact ihl _ hl (restrict a ha)

abbrev Code := Fin 495

def edgeData : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (1, 2, 3, 4),
  (1, 2, 3, 5),
  (1, 2, 3, 6),
  (1, 2, 3, 7),
  (1, 2, 3, 8),
  (1, 2, 3, 9),
  (1, 2, 3, 10),
  (1, 2, 3, 11),
  (1, 2, 3, 12),
  (1, 2, 4, 5),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 12),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 7, 8),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 11, 12),
  (1, 3, 4, 5),
  (1, 3, 4, 6),
  (1, 3, 4, 7),
  (1, 3, 4, 8),
  (1, 3, 4, 9),
  (1, 3, 4, 10),
  (1, 3, 4, 11),
  (1, 3, 4, 12),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 11, 12),
  (1, 4, 5, 6),
  (1, 4, 5, 7),
  (1, 4, 5, 8),
  (1, 4, 5, 9),
  (1, 4, 5, 10),
  (1, 4, 5, 11),
  (1, 4, 5, 12),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 12),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 11, 12),
  (1, 5, 6, 7),
  (1, 5, 6, 8),
  (1, 5, 6, 9),
  (1, 5, 6, 10),
  (1, 5, 6, 11),
  (1, 5, 6, 12),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 11, 12),
  (1, 6, 7, 8),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 11, 12),
  (1, 7, 8, 9),
  (1, 7, 8, 10),
  (1, 7, 8, 11),
  (1, 7, 8, 12),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 11, 12),
  (1, 8, 9, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 12),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 11, 12),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 11, 12),
  (1, 10, 11, 12),
  (2, 3, 4, 5),
  (2, 3, 4, 6),
  (2, 3, 4, 7),
  (2, 3, 4, 8),
  (2, 3, 4, 9),
  (2, 3, 4, 10),
  (2, 3, 4, 11),
  (2, 3, 4, 12),
  (2, 3, 5, 6),
  (2, 3, 5, 7),
  (2, 3, 5, 8),
  (2, 3, 5, 9),
  (2, 3, 5, 10),
  (2, 3, 5, 11),
  (2, 3, 5, 12),
  (2, 3, 6, 7),
  (2, 3, 6, 8),
  (2, 3, 6, 9),
  (2, 3, 6, 10),
  (2, 3, 6, 11),
  (2, 3, 6, 12),
  (2, 3, 7, 8),
  (2, 3, 7, 9),
  (2, 3, 7, 10),
  (2, 3, 7, 11),
  (2, 3, 7, 12),
  (2, 3, 8, 9),
  (2, 3, 8, 10),
  (2, 3, 8, 11),
  (2, 3, 8, 12),
  (2, 3, 9, 10),
  (2, 3, 9, 11),
  (2, 3, 9, 12),
  (2, 3, 10, 11),
  (2, 3, 10, 12),
  (2, 3, 11, 12),
  (2, 4, 5, 6),
  (2, 4, 5, 7),
  (2, 4, 5, 8),
  (2, 4, 5, 9),
  (2, 4, 5, 10),
  (2, 4, 5, 11),
  (2, 4, 5, 12),
  (2, 4, 6, 7),
  (2, 4, 6, 8),
  (2, 4, 6, 9),
  (2, 4, 6, 10),
  (2, 4, 6, 11),
  (2, 4, 6, 12),
  (2, 4, 7, 8),
  (2, 4, 7, 9),
  (2, 4, 7, 10),
  (2, 4, 7, 11),
  (2, 4, 7, 12),
  (2, 4, 8, 9),
  (2, 4, 8, 10),
  (2, 4, 8, 11),
  (2, 4, 8, 12),
  (2, 4, 9, 10),
  (2, 4, 9, 11),
  (2, 4, 9, 12),
  (2, 4, 10, 11),
  (2, 4, 10, 12),
  (2, 4, 11, 12),
  (2, 5, 6, 7),
  (2, 5, 6, 8),
  (2, 5, 6, 9),
  (2, 5, 6, 10),
  (2, 5, 6, 11),
  (2, 5, 6, 12),
  (2, 5, 7, 8),
  (2, 5, 7, 9),
  (2, 5, 7, 10),
  (2, 5, 7, 11),
  (2, 5, 7, 12),
  (2, 5, 8, 9),
  (2, 5, 8, 10),
  (2, 5, 8, 11),
  (2, 5, 8, 12),
  (2, 5, 9, 10),
  (2, 5, 9, 11),
  (2, 5, 9, 12),
  (2, 5, 10, 11),
  (2, 5, 10, 12),
  (2, 5, 11, 12),
  (2, 6, 7, 8),
  (2, 6, 7, 9),
  (2, 6, 7, 10),
  (2, 6, 7, 11),
  (2, 6, 7, 12),
  (2, 6, 8, 9),
  (2, 6, 8, 10),
  (2, 6, 8, 11),
  (2, 6, 8, 12),
  (2, 6, 9, 10),
  (2, 6, 9, 11),
  (2, 6, 9, 12),
  (2, 6, 10, 11),
  (2, 6, 10, 12),
  (2, 6, 11, 12),
  (2, 7, 8, 9),
  (2, 7, 8, 10),
  (2, 7, 8, 11),
  (2, 7, 8, 12),
  (2, 7, 9, 10),
  (2, 7, 9, 11),
  (2, 7, 9, 12),
  (2, 7, 10, 11),
  (2, 7, 10, 12),
  (2, 7, 11, 12),
  (2, 8, 9, 10),
  (2, 8, 9, 11),
  (2, 8, 9, 12),
  (2, 8, 10, 11),
  (2, 8, 10, 12),
  (2, 8, 11, 12),
  (2, 9, 10, 11),
  (2, 9, 10, 12),
  (2, 9, 11, 12),
  (2, 10, 11, 12),
  (3, 4, 5, 6),
  (3, 4, 5, 7),
  (3, 4, 5, 8),
  (3, 4, 5, 9),
  (3, 4, 5, 10),
  (3, 4, 5, 11),
  (3, 4, 5, 12),
  (3, 4, 6, 7),
  (3, 4, 6, 8),
  (3, 4, 6, 9),
  (3, 4, 6, 10),
  (3, 4, 6, 11),
  (3, 4, 6, 12),
  (3, 4, 7, 8),
  (3, 4, 7, 9),
  (3, 4, 7, 10),
  (3, 4, 7, 11),
  (3, 4, 7, 12),
  (3, 4, 8, 9),
  (3, 4, 8, 10),
  (3, 4, 8, 11),
  (3, 4, 8, 12),
  (3, 4, 9, 10),
  (3, 4, 9, 11),
  (3, 4, 9, 12),
  (3, 4, 10, 11),
  (3, 4, 10, 12),
  (3, 4, 11, 12),
  (3, 5, 6, 7),
  (3, 5, 6, 8),
  (3, 5, 6, 9),
  (3, 5, 6, 10),
  (3, 5, 6, 11),
  (3, 5, 6, 12),
  (3, 5, 7, 8),
  (3, 5, 7, 9),
  (3, 5, 7, 10),
  (3, 5, 7, 11),
  (3, 5, 7, 12),
  (3, 5, 8, 9),
  (3, 5, 8, 10),
  (3, 5, 8, 11),
  (3, 5, 8, 12),
  (3, 5, 9, 10),
  (3, 5, 9, 11),
  (3, 5, 9, 12),
  (3, 5, 10, 11),
  (3, 5, 10, 12),
  (3, 5, 11, 12),
  (3, 6, 7, 8),
  (3, 6, 7, 9),
  (3, 6, 7, 10),
  (3, 6, 7, 11),
  (3, 6, 7, 12),
  (3, 6, 8, 9),
  (3, 6, 8, 10),
  (3, 6, 8, 11),
  (3, 6, 8, 12),
  (3, 6, 9, 10),
  (3, 6, 9, 11),
  (3, 6, 9, 12),
  (3, 6, 10, 11),
  (3, 6, 10, 12),
  (3, 6, 11, 12),
  (3, 7, 8, 9),
  (3, 7, 8, 10),
  (3, 7, 8, 11),
  (3, 7, 8, 12),
  (3, 7, 9, 10),
  (3, 7, 9, 11),
  (3, 7, 9, 12),
  (3, 7, 10, 11),
  (3, 7, 10, 12),
  (3, 7, 11, 12),
  (3, 8, 9, 10),
  (3, 8, 9, 11),
  (3, 8, 9, 12),
  (3, 8, 10, 11),
  (3, 8, 10, 12),
  (3, 8, 11, 12),
  (3, 9, 10, 11),
  (3, 9, 10, 12),
  (3, 9, 11, 12),
  (3, 10, 11, 12),
  (4, 5, 6, 7),
  (4, 5, 6, 8),
  (4, 5, 6, 9),
  (4, 5, 6, 10),
  (4, 5, 6, 11),
  (4, 5, 6, 12),
  (4, 5, 7, 8),
  (4, 5, 7, 9),
  (4, 5, 7, 10),
  (4, 5, 7, 11),
  (4, 5, 7, 12),
  (4, 5, 8, 9),
  (4, 5, 8, 10),
  (4, 5, 8, 11),
  (4, 5, 8, 12),
  (4, 5, 9, 10),
  (4, 5, 9, 11),
  (4, 5, 9, 12),
  (4, 5, 10, 11),
  (4, 5, 10, 12),
  (4, 5, 11, 12),
  (4, 6, 7, 8),
  (4, 6, 7, 9),
  (4, 6, 7, 10),
  (4, 6, 7, 11),
  (4, 6, 7, 12),
  (4, 6, 8, 9),
  (4, 6, 8, 10),
  (4, 6, 8, 11),
  (4, 6, 8, 12),
  (4, 6, 9, 10),
  (4, 6, 9, 11),
  (4, 6, 9, 12),
  (4, 6, 10, 11),
  (4, 6, 10, 12),
  (4, 6, 11, 12),
  (4, 7, 8, 9),
  (4, 7, 8, 10),
  (4, 7, 8, 11),
  (4, 7, 8, 12),
  (4, 7, 9, 10),
  (4, 7, 9, 11),
  (4, 7, 9, 12),
  (4, 7, 10, 11),
  (4, 7, 10, 12),
  (4, 7, 11, 12),
  (4, 8, 9, 10),
  (4, 8, 9, 11),
  (4, 8, 9, 12),
  (4, 8, 10, 11),
  (4, 8, 10, 12),
  (4, 8, 11, 12),
  (4, 9, 10, 11),
  (4, 9, 10, 12),
  (4, 9, 11, 12),
  (4, 10, 11, 12),
  (5, 6, 7, 8),
  (5, 6, 7, 9),
  (5, 6, 7, 10),
  (5, 6, 7, 11),
  (5, 6, 7, 12),
  (5, 6, 8, 9),
  (5, 6, 8, 10),
  (5, 6, 8, 11),
  (5, 6, 8, 12),
  (5, 6, 9, 10),
  (5, 6, 9, 11),
  (5, 6, 9, 12),
  (5, 6, 10, 11),
  (5, 6, 10, 12),
  (5, 6, 11, 12),
  (5, 7, 8, 9),
  (5, 7, 8, 10),
  (5, 7, 8, 11),
  (5, 7, 8, 12),
  (5, 7, 9, 10),
  (5, 7, 9, 11),
  (5, 7, 9, 12),
  (5, 7, 10, 11),
  (5, 7, 10, 12),
  (5, 7, 11, 12),
  (5, 8, 9, 10),
  (5, 8, 9, 11),
  (5, 8, 9, 12),
  (5, 8, 10, 11),
  (5, 8, 10, 12),
  (5, 8, 11, 12),
  (5, 9, 10, 11),
  (5, 9, 10, 12),
  (5, 9, 11, 12),
  (5, 10, 11, 12),
  (6, 7, 8, 9),
  (6, 7, 8, 10),
  (6, 7, 8, 11),
  (6, 7, 8, 12),
  (6, 7, 9, 10),
  (6, 7, 9, 11),
  (6, 7, 9, 12),
  (6, 7, 10, 11),
  (6, 7, 10, 12),
  (6, 7, 11, 12),
  (6, 8, 9, 10),
  (6, 8, 9, 11),
  (6, 8, 9, 12),
  (6, 8, 10, 11),
  (6, 8, 10, 12),
  (6, 8, 11, 12),
  (6, 9, 10, 11),
  (6, 9, 10, 12),
  (6, 9, 11, 12),
  (6, 10, 11, 12),
  (7, 8, 9, 10),
  (7, 8, 9, 11),
  (7, 8, 9, 12),
  (7, 8, 10, 11),
  (7, 8, 10, 12),
  (7, 8, 11, 12),
  (7, 9, 10, 11),
  (7, 9, 10, 12),
  (7, 9, 11, 12),
  (7, 10, 11, 12),
  (8, 9, 10, 11),
  (8, 9, 10, 12),
  (8, 9, 11, 12),
  (8, 10, 11, 12),
  (9, 10, 11, 12)
]

def edge (i : Code) : ℕ × ℕ × ℕ × ℕ := edgeData[i.val]!

def below (a b : Code) : Prop :=
  (edge a).1 ≤ (edge b).1 ∧
  (edge a).2.1 ≤ (edge b).2.1 ∧
  (edge a).2.2.1 ≤ (edge b).2.2.1 ∧
  (edge a).2.2.2 ≤ (edge b).2.2.2

instance : DecidableRel below := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def edgeSet (a : Code) : Finset ℕ :=
  {(edge a).1, (edge a).2.1, (edge a).2.2.1, (edge a).2.2.2}

def forbidden (a b c : Code) : Prop :=
  Disjoint (edgeSet a) (edgeSet b) ∧
  Disjoint (edgeSet a) (edgeSet c) ∧
  Disjoint (edgeSet b) (edgeSet c)

instance (a b c : Code) : Decidable (forbidden a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- 1 + the length of the terminal consecutive run in the edge. -/
def weight (a : Code) : ℕ :=
  1 + if (edge a).2.2.2 = 12 then
        1 + if (edge a).2.2.1 = 11 then
              1 + if (edge a).2.1 = 10 then
                    1 + if (edge a).1 = 9 then 1 else 0
                  else 0
            else 0
      else 0

private def cert0 : Tree Code := .leaf
private def cert1 : Tree Code := .leaf
private def cert2 : Tree Code := .leaf
private def cert3 : Tree Code := .branch 65 267 384 cert0 cert1 cert2
private def cert4 : Tree Code := .leaf
private def cert5 : Tree Code := .leaf
private def cert6 : Tree Code := .leaf
private def cert7 : Tree Code := .branch 103 257 323 cert4 cert5 cert6
private def cert8 : Tree Code := .leaf
private def cert9 : Tree Code := .leaf
private def cert10 : Tree Code := .leaf
private def cert11 : Tree Code := .branch 78 239 395 cert8 cert9 cert10
private def cert12 : Tree Code := .branch 98 259 326 cert3 cert7 cert11
private def cert13 : Tree Code := .leaf
private def cert14 : Tree Code := .leaf
private def cert15 : Tree Code := .leaf
private def cert16 : Tree Code := .branch 123 224 336 cert13 cert14 cert15
private def cert17 : Tree Code := .leaf
private def cert18 : Tree Code := .leaf
private def cert19 : Tree Code := .leaf
private def cert20 : Tree Code := .branch 44 339 377 cert17 cert18 cert19
private def cert21 : Tree Code := .leaf
private def cert22 : Tree Code := .leaf
private def cert23 : Tree Code := .leaf
private def cert24 : Tree Code := .branch 131 227 326 cert21 cert22 cert23
private def cert25 : Tree Code := .branch 107 242 335 cert16 cert20 cert24
private def cert26 : Tree Code := .leaf
private def cert27 : Tree Code := .leaf
private def cert28 : Tree Code := .leaf
private def cert29 : Tree Code := .branch 79 238 395 cert26 cert27 cert28
private def cert30 : Tree Code := .leaf
private def cert31 : Tree Code := .leaf
private def cert32 : Tree Code := .leaf
private def cert33 : Tree Code := .branch 80 256 376 cert30 cert31 cert32
private def cert34 : Tree Code := .leaf
private def cert35 : Tree Code := .leaf
private def cert36 : Tree Code := .leaf
private def cert37 : Tree Code := .branch 153 240 296 cert34 cert35 cert36
private def cert38 : Tree Code := .branch 141 217 325 cert29 cert33 cert37
private def cert39 : Tree Code := .leaf
private def cert40 : Tree Code := .leaf
private def cert41 : Tree Code := .leaf
private def cert42 : Tree Code := .branch 140 227 319 cert39 cert40 cert41
private def cert43 : Tree Code := .leaf
private def cert44 : Tree Code := .leaf
private def cert45 : Tree Code := .branch 152 222 315 cert42 cert43 cert44
private def cert46 : Tree Code := .branch 140 222 321 cert25 cert38 cert45
private def cert47 : Tree Code := .leaf
private def cert48 : Tree Code := .leaf
private def cert49 : Tree Code := .leaf
private def cert50 : Tree Code := .branch 139 242 302 cert47 cert48 cert49
private def cert51 : Tree Code := .leaf
private def cert52 : Tree Code := .leaf
private def cert53 : Tree Code := .leaf
private def cert54 : Tree Code := .branch 137 199 376 cert51 cert52 cert53
private def cert55 : Tree Code := .leaf
private def cert56 : Tree Code := .leaf
private def cert57 : Tree Code := .leaf
private def cert58 : Tree Code := .branch 107 257 320 cert55 cert56 cert57
private def cert59 : Tree Code := .branch 126 256 301 cert50 cert54 cert58
private def cert60 : Tree Code := .leaf
private def cert61 : Tree Code := .leaf
private def cert62 : Tree Code := .leaf
private def cert63 : Tree Code := .branch 122 199 391 cert60 cert61 cert62
private def cert64 : Tree Code := .leaf
private def cert65 : Tree Code := .leaf
private def cert66 : Tree Code := .leaf
private def cert67 : Tree Code := .branch 156 213 321 cert64 cert65 cert66
private def cert68 : Tree Code := .leaf
private def cert69 : Tree Code := .branch 143 221 320 cert63 cert67 cert68
private def cert70 : Tree Code := .leaf
private def cert71 : Tree Code := .leaf
private def cert72 : Tree Code := .leaf
private def cert73 : Tree Code := .leaf
private def cert74 : Tree Code := .leaf
private def cert75 : Tree Code := .branch 151 278 285 cert72 cert73 cert74
private def cert76 : Tree Code := .branch 153 260 287 cert70 cert71 cert75
private def cert77 : Tree Code := .branch 143 242 299 cert59 cert69 cert76
private def cert78 : Tree Code := .branch 105 253 325 cert12 cert46 cert77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid_cert :
    valid below forbidden weight 385 Finset.univ cert78 = true := by
  decide

/-- Every shifted, 3-matching-free kernel on [12] has extension weight at most 385. -/
theorem weighted_kernel_4_3_13 (F : Finset Code)
    (hdown : ∀ a e, below a e → e ∈ F → a ∈ F)
    (hfree : ∀ a b c, forbidden a b c → a ∈ F → b ∈ F → c ∈ F → False) :
    F.sum weight ≤ 385 :=
  sound below forbidden weight 385 F hdown hfree cert78 Finset.univ
    valid_cert (Finset.subset_univ F)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma codes_are_four_sets : ∀ a : Code,
    edgeSet a ⊆ Finset.Icc 1 12 ∧ (edgeSet a).card = 4 := by
  decide

/-- A decreasing binary key depending only on the underlying edge set. -/
def key (a : Code) : ℕ :=
  (edgeSet a).sum (fun v => 2^(12-v))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma key_strictAnti : StrictAnti key := by
  rw [Fin.strictAnti_iff_succ_lt]
  decide

lemma codes_injective : Function.Injective edgeSet := by
  intro a b hab
  apply key_strictAnti.injective
  simp only [key, hab]

end EMCKernelCertificate
