import Submission.ShiftSmooth
import Submission.TagDiags
/-! # Nearly constant ordinary row sums for the complete complement tag -/
namespace Erdos66.ShiftSmooth
open Finset

/-- The raw set for a mixed-radix tag: select curvature, horizontal shift, vertical shift. -/
def rawTagSet {p T J : ℕ} (D : ℕ) (S : ℕ → Finset (ZMod p × ZMod p)) (r : Fin (T*J*J)) : Finset ℕ :=
  cell p D (tagX r) (tagY r) (S (tagA r))

/-- A finite family of indexed planar sets with no more than two roots for each label pair,
and error `E` in the total root count at each fixed ordinary label sum, yields a near-stochastic
(two-digit) ordinary carry matrix when using complementary mixed-radix tags. -/
theorem rawTag_entry_close {p T L : ℕ} [NeZero p] (hT : 0<T) (hL : 0<L) (hp : 2*L^2 ≤ p)
    (S : ℕ → Finset (ZMod p × ZMod p)) {E : ℝ} (hE : 0 ≤ E)
    (hbase : ∀ s U V,
      |(∑ i ∈ shiftRange T s, ((roots (S i) (S (s-i)) U V).card:ℝ)) - (shiftRange T s).card| ≤ E)
    (hcount : ∀ i<T, ∀ j<T, ∀ U V, (roots (S i) (S j) U V).card ≤ 2)
    (h : Fin (T*L^2*L^2)) {u v : ℕ} (hu : u<p) (hv : v<p) (c e : Fin 2) :
    |(∑ a : Fin (T*L^2*L^2), (Erdos66.Carry.kernel (p*p) (rawTagSet (p/L) S a)
        (rawTagSet (p/L) S (h-a)) (u+p*v) c e : ℝ)) - ((T*L^2*L^2:ℕ):ℝ)*ideal p u v c e|
      ≤ 8*(40*(L:ℝ)^3*T + 2*(L:ℝ)^4*E) := by
  let J := L^2
  let D := p/L
  let K := fun (s k t : ℕ) ↦ ∑ i ∈ shiftRange T s,
      diagonalKernel p D J k t (S i) (S (s-i)) u v c e
  let N (s k t : ℕ) : ℝ := ((shiftRange T s).card:ℝ)*(shiftRange J k).card*(shiftRange J t).card
  let I := ideal p u v c e
  have hJ : 0<J := by dsimp [J]; positivity
  have ha (s k t : ℕ) : |K s k t - N s k t*I| ≤
      40*(L:ℝ)^3*T + 2*(L:ℝ)^4*E := by
    have hdiag := diagonalKernel_sum_close hL hp (shiftRange T s) S (fun i ↦ S (s-i))
        (hbase s) (fun i hi U V ↦ hcount i (mem_shiftRange.mp hi).1 (s-i) (mem_shiftRange.mp hi).2.2 U V)
        k t hu hv c e
    apply hdiag.trans
    have hnk : ((shiftRange J k).card:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast card_shiftRange_le ..
    have hnm : ((shiftRange J t).card:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast card_shiftRange_le ..
    have hni : ((shiftRange T s).card:ℝ) ≤ T := by exact_mod_cast card_shiftRange_le ..
    change 40*(L:ℝ)^3*_ + 2*((shiftRange J k).card:ℝ)*(shiftRange J t).card*E ≤ _
    rw [show (L:ℝ)^4=(L:ℝ)^2*(L:ℝ)^2 by ring, ←mul_assoc (2:ℝ) ((L:ℝ)^2) ((L:ℝ)^2)]
    gcongr
  let F a l m a' l' m' : ℝ := Erdos66.Carry.kernel (p*p) (cell p D l m (S a))
      (cell p D l' m' (S a')) (u+p*v) c e
  have hsum := sum_fin_eq_sum_tagDiags hT hJ h F
  change (∑ r : Fin (T*J*J), (Erdos66.Carry.kernel (p*p) (rawTagSet D S r)
        (rawTagSet D S (h-r)) (u+p*v) c e:ℝ)) = ∑ d ∈ tagDiags T J h, K d.1 d.2.1 d.2.2 at hsum
  have hvol : ∑ d ∈ tagDiags T J h, N d.1 d.2.1 d.2.2 = ((T*J*J:ℕ):ℝ) := by
    dsimp [N]
    exact_mod_cast sum_tagDiags_lengths hT hJ h
  change |_ - ((T*J*J:ℕ):ℝ)*I| ≤ _
  rw [hsum, ←hvol, sum_mul, ←sum_sub_distrib]
  calc _ ≤ ∑ d ∈ tagDiags T J h, |K d.1 d.2.1 d.2.2 - N d.1 d.2.1 d.2.2*I| := abs_sum_le_sum_abs ..
       _ ≤ ∑ _d ∈ tagDiags T J h, (40*(L:ℝ)^3*T+2*(L:ℝ)^4*E) := sum_le_sum fun d _ ↦ ha ..
       _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast card_tagDiags_le hT hJ h

/-- Final unmarked f71 row error: `640/L + 32*E/T`, independently of `p` and the target. -/
theorem rawTag_row_close {p T L : ℕ} [NeZero p] (hT : 0<T) (hL : 0<L) (hp : 2*L^2 ≤ p)
    (S : ℕ → Finset (ZMod p × ZMod p)) {E : ℝ} (hE : 0 ≤ E)
    (hbase : ∀ s U V,
      |(∑ i ∈ shiftRange T s, ((roots (S i) (S (s-i)) U V).card:ℝ)) - (shiftRange T s).card| ≤ E)
    (hcount : ∀ i<T, ∀ j<T, ∀ U V, (roots (S i) (S j) U V).card ≤ 2)
    (h : Fin (T*L^2*L^2)) {n : ℕ} (hn : n<p^2) (c : Fin 2) :
    |((∑ a : Fin (T*L^2*L^2), ∑ e, Erdos66.Carry.kernel (p*p) (rawTagSet (p/L) S a)
        (rawTagSet (p/L) S (h-a)) n c e:ℕ):ℝ) - ((T*L^2*L^2:ℕ):ℝ)|
      ≤ (640/(L:ℝ)+32*E/(T:ℝ))*((T*L^2*L^2:ℕ):ℝ) := by
  let u := n%p
  let v := n/p
  have hu : u<p := Nat.mod_lt _ (NeZero.pos p)
  have hv : v<p := (Nat.div_lt_iff_lt_mul (NeZero.pos p)).2 (by simpa [sq] using hn)
  have hn' : n = u+p*v := (Nat.mod_add_div ..).symm
  let J := L^2
  let Q := T*J*J
  let F (e : Fin 2) : ℝ := ∑ a : Fin Q, (Erdos66.Carry.kernel (p*p) (rawTagSet (p/L) S a)
        (rawTagSet (p/L) S (h-a)) n c e:ℝ)
  have he e : |F e - (Q:ℝ)*ideal p u v c e| ≤ 8*(40*(L:ℝ)^3*T+2*(L:ℝ)^4*E) := by
    simpa only [F,hn'] using rawTag_entry_close hT hL hp S hE hbase hcount h hu hv c e
  have hsum : ∑ e : Fin 2, (Q:ℝ)*ideal p u v c e = Q := by simp only [←mul_sum, ideal_sum, mul_one]
  push_cast only [Nat.cast_sum]
  rw [sum_comm]
  change |(∑ e, F e) - Q| ≤ _
  conv_lhs => rw [←hsum, ←sum_sub_distrib]
  calc _ ≤ ∑ e : Fin 2, |F e - (Q:ℝ)*ideal p u v c e| := abs_sum_le_sum_abs ..
       _ ≤ ∑ _e : Fin 2, 8*(40*(L:ℝ)^3*T+2*(L:ℝ)^4*E) := sum_le_sum fun e _ ↦ he e
       _ = (640/(L:ℝ)+32*E/(T:ℝ))*((T*L^2*L^2:ℕ):ℝ) := by
         simp; field_simp; ring
end Erdos66.ShiftSmooth
