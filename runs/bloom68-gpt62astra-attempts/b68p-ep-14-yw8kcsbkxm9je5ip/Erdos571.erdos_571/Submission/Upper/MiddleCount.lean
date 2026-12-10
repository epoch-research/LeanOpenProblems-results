import Submission.Upper.LocalDefs
import Mathlib.Algebra.Order.Chebyshev

/-! # Amplifying both ends of a relation into ordered lists

The middle witness is part of the key in *both* moment inequalities. Thus
no uniformity over middles (or over either neighborhood) is required. -/

namespace Erdos571.Local.Middle
open Finset

variable {M V : Type*}

/-- Ordered lists in a pool; at this stage repetitions are intentional. -/
def lists (t : ℕ) (X : Finset V) := Fintype.piFinset (fun _ : Fin t ↦ X)

@[simp] lemma mem_lists {t : ℕ} {X : Finset V} {x : Fin t → V} :
    x ∈ lists t X ↔ ∀ i, x i ∈ X := Fintype.mem_piFinset

@[simp] lemma card_lists (t : ℕ) (X : Finset V) : (lists t X).card = X.card^t :=
  Fintype.card_piFinset_const X t

abbrev Row (M V : Type*) (t : ℕ) := Σ _ : M, Σ _ : Fin t → V, Fin t → V

open Classical in
noncomputable def singles (P : Finset M) (X Y : M → Finset V) (R : M → V → V → Prop) :=
  P.sigma fun p ↦ (X p).sigma fun x ↦ (Y p).filter (R p x)

open Classical in
/-- A separate transition for each middle and each compatible pair of lists.
For `⟨p,ys,xs⟩` the lists start at `xs` and end at `ys`. -/
noncomputable def rows (P : Finset M) (X Y : M → Finset V) (R : M → V → V → Prop)
    (t : ℕ) : Finset (Row M V t) :=
  P.sigma fun p ↦ (lists t (Y p)).sigma fun ys ↦ lists t ((X p).filter fun x ↦ ∀ i, R p x (ys i))

@[simp] theorem mem_rows {P : Finset M} {X Y : M → Finset V} {R : M → V → V → Prop}
    {t : ℕ} {e : Row M V t} : e ∈ rows P X Y R t ↔ e.1 ∈ P ∧
    (∀ i, e.2.1 i ∈ Y e.1) ∧ (∀ i, e.2.2 i ∈ X e.1) ∧ ∀ i j, R e.1 (e.2.2 i) (e.2.1 j) := by
  classical simp [rows,forall_and]

/-- Integral Jensen, in reciprocal-density form with a padded key space. -/
private lemma amplify {I : Type*} (S : Finset I) (f : I → ℕ) {N D A t : ℕ} (ht : 0 < t)
    (size : S.card ≤ N) (mass : N*D < A * ∑ i ∈ S, f i) :
    N*D^t < A^t * ∑ i ∈ S, f i ^ t := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have powbd := (pow_sum_le_card_mul_sum_pow (fun (i : I) (_ : i ∈ S) ↦ Nat.zero_le (f i)) l).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size l))
  apply Nat.lt_of_mul_lt_mul_left (a := N^l)
  calc
    N^l * (N * D^(l+1)) = (N*D)^(l+1) := by rw [mul_pow,pow_succ N]; ring
    _ < (A * ∑ i ∈ S, f i)^(l+1) := Nat.pow_lt_pow_left mass (by omega)
    _ ≤ A^(l+1) * (N^l * ∑ i ∈ S, f i^(l+1)) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ powbd
    _ = _ := by ac_rfl

/-- The list biclique count with repetitions, summed over middle witnesses.
It applies also to a single bipartite relation by taking one witness. -/
theorem dense_list_rows (P : Finset M) (X Y : M → Finset V) (R : M → V → V → Prop)
    {N D A t : ℕ} (ht : 0 < t) (size : P.card ≤ N)
    (hX : ∀ p ∈ P, (X p).card ≤ D) (hY : ∀ p ∈ P, (Y p).card ≤ D)
    (mass : N*D*D < A * (singles P X Y R).card) :
    N*D^t*D^t < (A^t)^t * (rows P X Y R t).card := by
  classical
  let d (z : Σ _ : M, V) := ((Y z.1).filter (R z.1 z.2)).card
  have sx : (P.sigma X).card ≤ N*D := by
    rw [card_sigma]; exact (sum_le_sum hX).trans (by simpa using Nat.mul_le_mul_right D size)
  have first := amplify (P.sigma X) d ht sx (by simpa only [singles, card_sigma,sum_sigma,d] using mass)
  let Z (p : M) := lists t (Y p)
  let b (z : Σ _ : M, Fin t → V) := ((X z.1).filter fun x ↦ ∀ i, R z.1 x (z.2 i)).card
  have count (p) : (∑ x ∈ X p, d ⟨p,x⟩^t) = ∑ ys ∈ Z p, b ⟨p,ys⟩ := by
    let r (x : V) (ys : Fin t → V) := ∀ i, R p x (ys i)
    have eq (x : V) : lists t ((Y p).filter (R p x)) = (Z p).bipartiteAbove r x := by
      ext ys; simp [Z,r,forall_and]
    simp only [d,← card_lists,eq]
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  have sz : (P.sigma Z).card ≤ N*D^t := by
    rw [card_sigma]; exact (sum_le_sum fun p hp ↦ (card_lists ..).le.trans (Nat.pow_le_pow_left (hY p hp) t)).trans
      (by simpa using Nat.mul_le_mul_right (D^t) size)
  rw [sum_sigma] at first
  simp_rw [count] at first
  have second := amplify (P.sigma Z) b ht sz (A := A^t) (D := D) (by
    simpa only [sum_sigma,mul_right_comm N] using first)
  simpa only [sum_sigma,rows,card_sigma,card_lists,b,Z] using second

end Erdos571.Local.Middle
