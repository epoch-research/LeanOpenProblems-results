import Submission.ClusterCounting
import Submission.ClusterGood

/-! Selection of a row of small, jointly supplied type at a good centre. -/
namespace E713.Cluster
open Finset SimpleGraph Gate
open scoped Classical
noncomputable section

/-- Finite hypotheses for the local argument. `M` bounds a macro ball, not the
number of vertices of the host. The single additive overhead pays for both tests
on a row and for all exceptional incidences. -/
structure Bounds {n : ℕ} (G : SimpleGraph (Fin n)) (k M : ℕ) (τ β a D : ℝ) : Prop where
  free : (graph k).Free G
  pos : 0 < a
  small : a ≤ 1/100
  beta : β ≤ a^2
  dpos : 0 < D
  runit : 1 ≤ (r k : ℝ)
  smax : (s k : ℝ) ≤ (1+a^2)*r k
  deg : ∀ x, ((nb G x).card : ℝ) ≤ (1+β)*D
  threshold : τ*Real.sqrt n ≤ D/2
  macroSize : ∀ b, (near G τ b).card ≤ M
  overhead : (((M+1)*(2^M*h k) : ℕ) : ℝ) ≤ a^2*D

variable {n k M : ℕ} {G : SimpleGraph (Fin n)} {τ β a D : ℝ}
variable (H : Bounds G k M τ β a D)
include H

theorem Bounds.sq_le : a^2 ≤ a := by
  nlinarith only [mul_nonneg H.pos.le (show 0 ≤ 1-a by linarith only [H.small])]

theorem Bounds.rpos : 0 < (r k : ℝ) := lt_of_lt_of_le one_pos H.runit

theorem Bounds.deg_two (b : Fin n) : ((nb G b).card : ℝ) ≤ 2*D :=
  (H.deg b).trans (mul_le_mul_of_nonneg_right (by linarith only [H.beta,H.sq_le,H.small]) H.dpos.le)

theorem Bounds.small_ball_cost {W : Finset (Fin n)} (hw : W.card ≤ M) :
    ((W.card * (2^W.card*h k) : ℕ) : ℝ) ≤ a^2*D := by
  apply le_trans _ H.overhead; apply Nat.cast_le.mpr
  exact Nat.mul_le_mul (hw.trans (Nat.le_succ _))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hw))

theorem Bounds.few {W : Finset (Fin n)} (hw : W.card ≤ M) : ((2^W.card*h k : ℕ) : ℝ) ≤ D/8 := by
  have l : 2^W.card*h k ≤ (M+1)*(2^M*h k) := calc
    _ ≤ 2^M*h k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hw)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ht := (Nat.cast_le (α := ℝ)).mpr l |>.trans H.overhead
  linarith only [ht,mul_le_mul_of_nonneg_right (show a^2 ≤ 1/8 by linarith only [H.sq_le,H.small]) H.dpos.le]

/-- At a good centre select one low-fault row. Remove the union of three explicitly
counted exceptions, so no independence between the tests is needed. -/
theorem choose_row {b : Fin n} (hb : b ∈ good G k τ β (a^2) D) : ∃ x ∈ nb G b,
    (nb G x ∩ near G τ b).card < s k ∧ h k < (Quotient.joint G (nb G x ∩ near G τ b)).card ∧
      ((badYs G k τ β b x).card : ℝ) ≤ a^2*D := by
  let B := near G τ b
  let R := (nb G b).filter (fun x => a^2*D < ((badYs G k τ β b x).card : ℝ))
  let Q := Wedge.crowded G k B
  let T := thin G k B
  obtain ⟨lo,budget⟩ := (mem_filter.mp hb).2
  have rEx : (R.card : ℝ) ≤ D/8 := heavy_rows G (sq_pos_of_pos H.pos) H.dpos budget
  have qEx : (Q.card : ℝ) ≤ D/8 := (Nat.cast_le.mpr (Wedge.crowded_le H.free B)).trans (H.few (H.macroSize b))
  have tEx : (T.card : ℝ) ≤ D/8 := (Nat.cast_le.mpr (thin_le G k B)).trans (H.few (H.macroSize b))
  have count : ((Q ∪ T ∪ R).card : ℝ) ≤ Q.card + (T.card : ℝ) + R.card := by
    exact_mod_cast (card_union_le (Q ∪ T) R).trans (Nat.add_le_add_right (card_union_le Q T) _)
  have lt : ((Q ∪ T ∪ R).card : ℝ) < (nb G b).card := by
    nlinarith only [count,rEx,qEx,tEx,lo,H.dpos,
      mul_le_mul_of_nonneg_right (show a^2 ≤ 1/4 by linarith only [H.sq_le,H.small]) H.dpos.le]
  obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp lt)
  have outside : (x ∉ Q ∧ x ∉ T) ∧ x ∉ R := by simpa only [mem_union,not_or] using hout
  refine ⟨x,hx,lt_of_not_ge (fun hs => outside.1.1 (in_crowded.mpr hs)),
    supply_of_not_thin outside.1.2,le_of_not_gt (fun hh => outside.2 (mem_filter.mpr ⟨hx,hh⟩))⟩

end
end E713.Cluster
