import Submission.RouteLabels

/-! # Summing the class-lifting fees

The label term is charged once per color; the length term uses the total
number of segments at its level. Both are summable at reciprocal prices.
-/
namespace EG184.Routing
open Finset

variable {l b : ℕ} {s : Scales l b} {m : Marks l} {a : Park l} {d : Batch s}
  {E : ES} {A : Block} {C : ℕ}

def fee (m : Marks l) (d : Batch s) (u : ColorIX s) : ℕ :=
  5*(labels m u.1).card + (d.cls u).card / (s.p u.1)^4

private lemma level_fee (sep : ScaleSep) (hb : 64 ≤ b) (hm : MarkOK s m E A)
    (hd : BatchOK s m a d A C) (i : Fin l) :
    (∑ j : Fin ((s.p i)^4), fee m d ⟨i,j⟩) * s.p i ≤ 6*((C+1)*A.card) := by
  let p := s.p i
  let n := (C+1)*A.card
  let r := (labels m i).card
  let q (j : Fin (p^4)) := (d.cls ⟨i,j⟩).card / p^4
  have hp : 0 < p := price_pos hb i
  have hr : r * p^5 ≤ A.card := (Nat.mul_le_mul_left r
    (Nat.pow_le_pow_right hp (by decide : 5 ≤ 16))).trans (labels_count sep hb hm i)
  have hn : A.card ≤ n := by dsimp [n]; rw [Nat.add_mul]; omega
  have hq : (∑ j, q j) * p ≤ n := by
    apply Nat.le_of_mul_le_mul_right (c := p) _ hp
    calc
      _ = (∑ j, q j) * p^2 := by ring
      _ = ∑ j, q j * p^2 := sum_mul ..
      _ ≤ ∑ j, (d.cls ⟨i,j⟩).card := by
        apply sum_le_sum; intro j _
        exact (Nat.mul_le_mul_left (q j) (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4))).trans
          (Nat.div_mul_le_self ..)
      _ ≤ n*p := hd.sizeTotal i
  change (∑ j, (5*r + q j)) * p ≤ 6*n
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = 5*(r * p^5) + (∑ j, q j)*p := by simp only [Nat.cast_id]; ring
    _ ≤ 6*n := by omega

theorem total_fee (sep : ScaleSep) (hb : 64 ≤ b) (hm : MarkOK s m E A)
    (hd : BatchOK s m a d A C) : ∑ u, fee m d u ≤ 12*((C+1)*A.card) := by
  rw [Fintype.sum_sigma]
  have h := Kernel.sum_inverse univ s.p (fun i => ∑ j, fee m d ⟨i,j⟩) (6*((C+1)*A.card)) 1
    (fun _ _ hij => price_halves sep hb hij) (fun i _ => level_fee sep hb hm hd i)
    (fun i _ => price_pos hb i)
  simpa only [mul_one, ← Nat.mul_assoc, Nat.reduceMul] using h

end EG184.Routing
