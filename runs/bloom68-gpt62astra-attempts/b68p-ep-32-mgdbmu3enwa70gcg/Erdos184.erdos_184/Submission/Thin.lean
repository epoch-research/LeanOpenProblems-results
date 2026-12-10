import Submission.ThinCycles
import Submission.ThinPeel

/-!
# From near-quadratic stripping to thinning

Write `a = 1 - 1/c`. At density at most `d` (edges divided by order), one
round costs at most `(1 + 18 K) n` blocks and leaves at most
`(1 + 18 K) d^a n` edges. The round first removes long cycles, then strips
the bounded-size stars given by constant-weight Pósa. For `d ≤ 1` it need
not pack anything.

Starting from `m ≤ n²`, the density exponent after `i` rounds is `a^i`.
The number of rounds depends on `c` but not on the order or vertex type.
-/

open SimpleGraph

universe u
namespace Weighted184
namespace Thinning

open Classical in
/-- Linear piece count and a density bound `K n^b` for the remainder. The
factored form of the edge bound also works at order zero. -/
private def Rate (K : ℕ) (b : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), ∃ P : Blocks V, Packing G P ∧
    P.card ≤ K * Fintype.card V ∧ ((rest G P).edgeFinset.card : ℝ) ≤
      K * (Fintype.card V : ℝ)^b * Fintype.card V

private theorem small_oracle {K : ℕ} {a : ℝ} (rough : Rate.{u} K a) (ha : 0 ≤ a) (L : ℝ) :
    SmallOracle.{u} K L (K * L^a) := by
  intro W _ H hL
  obtain ⟨P, hP, hc, hr⟩ := rough H
  exact ⟨P, hP, hc, hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hL ha) (Nat.cast_nonneg K)) (Nat.cast_nonneg _))⟩

open Classical in
private theorem one_round {K : ℕ} {a : ℝ} (rough : Rate.{u} K a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    {V : Type u} [Fintype V] (G : SimpleGraph V) {d : ℝ} (hd : 0 ≤ d)
    (hm : (G.edgeFinset.card : ℝ) ≤ d * Fintype.card V) :
    ∃ P : Blocks V, Packing G P ∧ P.card ≤ (1+18*K) * Fintype.card V ∧
      ((rest G P).edgeFinset.card : ℝ) ≤ (1+18*K : ℕ) * d^a * Fintype.card V := by
  by_cases hsmall : d ≤ 1
  · refine ⟨∅, by simp [Packing], by simp, ?_⟩
    rw [rest_empty]
    have hcoef : (1 : ℝ) ≤ (1+18*K : ℕ) := by exact_mod_cast (show 1 ≤ 1+18*K by omega)
    apply hm.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    calc
      d ≤ d^a := Real.self_le_rpow_of_le_one hd hsmall ha'
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hd _) hcoef
  · have hd1 := le_of_lt (lt_of_not_ge hsmall)
    obtain ⟨P, hP, hc, hlight⟩ := make_light G hd1 hm
    let B := (K : ℝ) * (2*(3*d))^a
    have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
    obtain ⟨Q, hQ, hcQ, hrQ⟩ := pack_light (t := 3*d) (by linarith) hB
      (small_oracle rough ha _) (rest G P) hlight
    have hl := (live (rest G P)).card_le_univ
    refine ⟨P ∪ Q, append_packing hP hQ, ?_, ?_⟩
    · calc
        _ ≤ P.card + Q.card := Finset.card_union_le ..
        _ ≤ Fintype.card V + (3*K)*Fintype.card V := Nat.add_le_add hc
          (hcQ.trans (Nat.mul_le_mul_left _ hl))
        _ = (1+3*K)*Fintype.card V := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · have hsix : (6:ℝ)^a ≤ 6 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha').trans_eq
          (Real.rpow_one _)
      have hbase : 2*(3*d) = 6*d := by ring
      have hcoef : 3*B ≤ (1+18*K : ℕ) * d^a := calc
        _ = (3*K*(6:ℝ)^a) * d^a := by dsimp [B]; rw [hbase, Real.mul_rpow (by norm_num) hd]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd _)
          push_cast
          linarith [mul_le_mul_of_nonneg_left hsix (show 0 ≤ 3*(K:ℝ) by positivity)]
      rw [rest_union]
      exact hrQ.trans (mul_le_mul hcoef (by exact_mod_cast hl) (Nat.cast_nonneg _) (by positivity))

open Classical in
/-- The coefficient is allowed to grow from round to round. For fixed `i`
it is uniform over all graphs, while the density exponent is `a^i`. -/
private theorem iterated {K : ℕ} {a : ℝ} (rough : Rate.{u} K a) (ha : 0 ≤ a) (ha' : a ≤ 1) (i : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ Rate.{u} A (a^i) := by
  induction i with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro V _ G
    refine ⟨∅, by simp [Packing], by simp, ?_⟩
    rw [rest_empty, pow_zero, Real.rpow_one, Nat.cast_one, one_mul, ← sq]
    exact_mod_cast G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow ..)
  | succ i ih =>
    obtain ⟨A, hA, hrate⟩ := ih
    let R := 1+18*K
    let C := max (A+R) (R*A)
    have hsum : A+R ≤ C := le_max_left ..
    have hprod : R*A ≤ C := le_max_right ..
    refine ⟨C, by omega, ?_⟩
    intro V _ G
    let n : ℝ := Fintype.card V
    let d := (A:ℝ)*n^(a^i)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg A) (Real.rpow_nonneg hn _)
    obtain ⟨P, hP, hcP, hrP⟩ := hrate G
    obtain ⟨Q, hQ, hcQ, hrQ⟩ := one_round rough ha ha' (rest G P) hd hrP
    refine ⟨P ∪ Q, append_packing hP hQ, ?_, ?_⟩
    · calc
        _ ≤ P.card + Q.card := Finset.card_union_le ..
        _ ≤ A * Fintype.card V + R * Fintype.card V := Nat.add_le_add hcP hcQ
        _ ≤ _ := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hsum
    · have hApow : (A:ℝ)^a ≤ A := (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hA) ha').trans_eq
          (Real.rpow_one _)
      have hcoef : (R:ℝ)*(A:ℝ)^a ≤ C := (mul_le_mul_of_nonneg_left hApow (Nat.cast_nonneg R)).trans
        (by exact_mod_cast hprod)
      have hpow : d^a = (A:ℝ)^a * n^(a^(i+1)) := by
        rw [show d = (A:ℝ)*n^(a^i) from rfl,
          Real.mul_rpow (Nat.cast_nonneg A) (Real.rpow_nonneg hn _), ← Real.rpow_mul hn, pow_succ]
      rw [rest_union]
      calc
        _ ≤ (R:ℝ)*d^a*n := hrQ
        _ = ((R:ℝ)*(A:ℝ)^a)*n^(a^(i+1))*n := by rw [hpow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hn _)) hn

end Thinning
open Thinning

/-- A near-quadratic stripping oracle suffices for the `1 + 1/20` thinning
bound. All applications of the oracle are in the original universe. -/
theorem thin_of_roughStrip : RoughStrip.{u} → Thin.{u} := by
  classical
  rintro ⟨c, K, hc, hstrip⟩
  let a : ℝ := 1 - 1/(c:ℝ)
  have hc1 : 1 ≤ (c:ℝ) := by exact_mod_cast (show 1 ≤ c from hc)
  have hcpos : 0 < (c:ℝ) := by linarith
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ hcpos).mpr (by simpa using hc1))
  have ha' : a < 1 := sub_lt_self _ (by positivity)
  have rough : Rate.{u} K a := by
    intro V _ G
    obtain ⟨P, hP, hcP, hrP⟩ := hstrip G
    refine ⟨P, hP, hcP, hrP.trans_eq ?_⟩
    rw [show (2:ℝ)-1/(c:ℝ) = a+1 by dsimp [a]; ring,
      Real.rpow_add_of_nonneg (Nat.cast_nonneg _) ha zero_le_one, Real.rpow_one, mul_assoc]
  obtain ⟨i, hi⟩ : ∃ i : ℕ, a^i < (1:ℝ)/20 := exists_pow_lt_of_lt_one (by norm_num) ha'
  obtain ⟨A, _, hA⟩ := iterated rough ha ha'.le i
  refine ⟨A, ?_⟩
  intro V _ G
  obtain ⟨P, hP, hcP, hrP⟩ := hA G
  refine ⟨P, hP, hcP, ?_⟩
  rw [add_comm (1:ℝ), Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) zero_le_one,
    Real.rpow_one, ← mul_assoc]
  by_cases h : 1 ≤ Fintype.card V
  · exact hrP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr h) hi.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · simpa [show Fintype.card V = 0 by omega] using hrP

end Weighted184
