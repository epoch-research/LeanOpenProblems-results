import Submission.E713.PLBDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Finite estimates for the retained rows. Restricting a translation to
retained inputs and outputs loses at most twice the fraction of omitted
rows, because its total extension is a permutation. -/
noncomputable section
open scoped Classical
namespace Erdos713Partial.Prism.PLB
variable {X : Type} [Fintype X]

def loss (I : Finset X) := rate (fun x ↦ x ∉ I)

structure Budget (t : Table X) (b : Base X) (I : Finset X) (ε θ δ : ℝ) : Prop where
  row : ∀ x ∈ I, rate (fun y ↦ ¬Hit t b ε x y) ≤ θ
  nonneg : 0 ≤ θ
  close : ε ≤ δ
  errors : 2*θ + 2*loss I ≤ δ
  small : δ < 1/200

def Live (t : Table X) (b : Base X) (I : Finset X) (ε : ℝ) (x y : X) :=
  y ∈ I ∧ perm t b x y ∈ I ∧ Hit t b ε x y

namespace Budget
variable {t : Table X} {b : Base X} {I : Finset X} {ε θ δ : ℝ} (B : Budget t b I ε θ δ)

lemma kept_rate [Nonempty X] : rate (fun x ↦ x ∈ I) = 1 - loss I := by
  rw [loss, rate_not]; ring

include B
lemma nonempty [Nonempty X] : I.Nonempty := by
  apply (rate_pos_iff (p := fun x ↦ x ∈ I)).mp
  rw [kept_rate]; linarith [B.errors, B.nonneg, B.small]

lemma row_rate {x : X} (hx : x ∈ I) : 1-θ ≤ rate (Hit t b ε x) := by
  let : Nonempty X := ⟨x⟩
  have h := B.row x hx; rw [rate_not] at h; linarith

lemma separation {x y : X} (hx : x ∈ I) (hy : y ∈ I) (ne : x ≠ y) :
    1-δ ≤ (Repair.hamming X).d (perm t b x) (perm t b y) := by
  have le := rate_mono (p := fun a ↦ Hit t b ε x a ∧ Hit t b ε y a)
    (q := fun a ↦ perm t b x a ≠ perm t b y a) (by
      rintro a ⟨ha,hb⟩ eq; apply ne
      have eq' := b.twist.injective eq
      exact (t.tr a).injective ((t.comm ha.dom.1).symm.trans (eq'.trans (t.comm hb.dom.1))))
  rw [Repair.hamming_d]
  apply le_trans _ le
  apply le_trans _ (rate_and_ge _ _)
  have hz : 0 ≤ loss I := rate_nonneg _
  linarith only [B.row_rate hx, B.row_rate hy, B.errors, hz]

lemma inj : Set.InjOn (perm t b) (I : Set X) := by
  intro x hx y hy eq; by_contra ne
  have h := B.separation hx hy ne
  rw [eq, (Repair.hamming X).refl] at h; linarith [B.small]

lemma live_size {x : X} (hx : x ∈ I) :
    (1-δ) * (I.card : ℝ) ≤ num (Live t b I ε x) := by
  let : Nonempty X := ⟨x⟩
  let A (y : X) := y ∈ I
  let P := perm t b x
  have hA : rate A = 1 - loss I := kept_rate
  have hP : rate (fun y ↦ A (P y)) = rate A := rate_comp_equiv P A
  have hL : 1-δ ≤ rate (Live t b I ε x) := by
    unfold Live
    linarith [rate_and_ge (fun y ↦ A (P y)) (Hit t b ε x),
      rate_and_ge A (fun y ↦ A (P y) ∧ Hit t b ε x y), B.row_rate hx, B.errors, B.nonneg]
  have hc : (I.card : ℝ) ≤ Nat.card X := by
    exact_mod_cast (show I.card ≤ Nat.card X by simpa only [Nat.card_eq_fintype_card] using Finset.card_le_univ I)
  calc (1-δ)*(I.card : ℝ) ≤ (1-δ)*Nat.card X := mul_le_mul_of_nonneg_left hc (by linarith [B.small])
    _ ≤ rate (Live t b I ε x) * Nat.card X := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)
    _ = _ := (mul_comm ..).trans (card_mul_rate _)

end Budget
end Erdos713Partial.Prism.PLB
