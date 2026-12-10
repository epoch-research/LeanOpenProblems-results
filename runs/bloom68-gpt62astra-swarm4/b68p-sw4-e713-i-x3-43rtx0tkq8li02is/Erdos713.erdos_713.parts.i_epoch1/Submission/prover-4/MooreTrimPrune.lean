import Submission.MooreTrimCounts

/-!
# Two successive spanning deletions

First truncate vertices of degree greater than `2*k`. In that capped graph,
mark bad *rows*, by their individual degree, number of misses and repeat charge.
Only then isolate the marked rows. Thus auxiliary joins are certified in the
first graph; they are not required to survive the second deletion.
-/

namespace Erdos713.Moore.Trim

open Finset SimpleGraph

/-- The only rounding information about `⌊√n⌋` used in the counting estimates. -/
structure Scale (n k : ℕ) : Prop where
  large : 2 ≤ k
  square : k^2 ≤ n
  round : n ≤ k^2 + 2*k

theorem Scale.of_sqrt {n : ℕ} (h : 2 ≤ n.sqrt) : Scale n n.sqrt :=
  ⟨h, Nat.sqrt_le' n, by simpa only [sq, two_mul, add_assoc] using Nat.sqrt_le_add n⟩

theorem Scale.upper {n k : ℕ} (h : Scale n k) : n ≤ 2*k^2 := by
  nlinarith only [h.round, Nat.mul_le_mul_right k h.large]

theorem Scale.pos {n k : ℕ} (h : Scale n k) : 0 < n := by
  have := Nat.pow_le_pow_left h.large 2
  have := h.square
  omega

/-- Absorb a fixed multiplicative cost by weakening the inverse precision. -/
theorem shrink {s u C x y : ℕ} (hC : 0 < C) (hb : C*u ≤ s) (h : s*x ≤ C*y) :
    u*x ≤ y := by
  apply Nat.le_of_mul_le_mul_left (c := C) _ hC
  rw [← Nat.mul_assoc]; exact (Nat.mul_le_mul_right _ hb).trans h

variable {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]

private theorem near_of_dart_loss {H : SimpleGraph I} [DecidableRel H.Adj] {k s u L : ℕ}
    (hHG : H ≤ G) (h : Near G k s) (hu : (L+1)*u ≤ s)
    (hloss : s * (Fintype.card G.Dart - Fintype.card H.Dart) ≤ L*(Fintype.card I*k)) :
    Near H k u := by
  have hgap : gap H k ≤ gap G k + (Fintype.card G.Dart - Fintype.card H.Dart) := by
    unfold gap; omega
  refine ⟨shrink (Nat.succ_pos L) hu ?_, ?_⟩
  · nlinarith only [Nat.mul_le_mul_left s hgap, h.darts, hloss]
  · exact (Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans hu)
      (repeatMass_mono G hHG)).trans h.repeats

/-! ## First pass: no maximum-degree hypothesis -/

/-- The capped graph `Q_trim`. -/
abbrev capped (k : ℕ) := isolate G (univ.filter fun x => 2*k < G.degree x)

omit [DecidableEq I] in
theorem capped_le (k : ℕ) : capped G k ≤ G := isolate_le G _

theorem capped_degree (k : ℕ) (x : I) : (capped G k).degree x ≤ 2*k := by
  by_cases hh : 2*k < G.degree x
  · have hz : (capped G k).degree x = 0 := (degree_eq_zero ..).mpr fun _ h =>
      h.2.1 (mem_filter.mpr ⟨mem_univ _,hh⟩)
    omega
  · exact (degree_le_of_le (capped_le G k)).trans (le_of_not_gt hh)

/-- The high-degree tail is paid for by variance, not by the number of bad labels. -/
theorem capped_dart_loss (k : ℕ) : k * (Fintype.card G.Dart - Fintype.card (capped G k).Dart) ≤
    4 * variance G k := by
  let B := univ.filter fun x => 2*k < G.degree x
  have hx (x : I) (hb : x ∈ B) : k*G.degree x ≤ 2 * (Nat.dist (G.degree x) k)^2 := by
    have hc : 2*k < G.degree x := (mem_filter.mp hb).2
    set d := Nat.dist (G.degree x) k
    have hh : d + k = G.degree x := by dsimp [d, Nat.dist]; omega
    have hv := Nat.mul_le_mul (show k ≤ d by omega) (show G.degree x ≤ 2*d by omega)
    nlinarith only [hv]
  have hsum : k * (∑ x ∈ B, G.degree x) ≤ 2 * variance G k := calc
    _ = ∑ x ∈ B, k * G.degree x := mul_sum ..
    _ ≤ ∑ x ∈ B, 2 * (Nat.dist (G.degree x) k)^2 := sum_le_sum hx
    _ ≤ ∑ x, 2 * (Nat.dist (G.degree x) k)^2 := sum_le_sum_of_subset (subset_univ _)
    _ = _ := (mul_sum ..).symm
  have he := isolate_dart_cost G B
  have hd : Fintype.card G.Dart - Fintype.card (capped G k).Dart ≤
      2 * ∑ x ∈ B, G.degree x := by change _ ≤ Fintype.card (capped G k).Dart + _ at he; omega
  nlinarith only [Nat.mul_le_mul_left k hd, hsum]

theorem capped_loss_bound {k s : ℕ} (hscale : Scale (Fintype.card I) k) (hs : s ≤ k)
    (h : Near G k s) : s*(Fintype.card G.Dart - Fintype.card (capped G k).Dart) ≤
      48*(Fintype.card I*k) := by
  have hV := h.defects G (by have := hscale.large; omega) hs hscale.square hscale.round
  apply Nat.le_of_mul_le_mul_right (c := k) _ (by have := hscale.large; omega)
  nlinarith only [Nat.mul_le_mul_left s (capped_dart_loss G k), hV,
    Nat.mul_le_mul_left (Fintype.card I) hscale.upper, Nat.zero_le (s * missTotal G)]

theorem capped_near {k s u : ℕ} (hscale : Scale (Fintype.card I) k)
    (hs : s ≤ k) (hu : 49*u ≤ s) (h : Near G k s) : Near (capped G k) k u :=
  near_of_dart_loss G (capped_le G k) h hu (capped_loss_bound G hscale hs h)

/-! ## Second pass: local certificates in the capped graph -/

/-- Auxiliary-row data at one retained label, always measured in the graph `G`
*before* isolating the bad rows. Other partners need not be retained. -/
structure LocalGood (k t : ℕ) (x : I) : Prop where
  degree_lo : k ≤ G.degree x + k/t
  degree_hi : G.degree x ≤ k + k/t
  misses : (Moore.misses G x).card ≤ Fintype.card I/t
  codeg : ∀ y, x ≠ y → Moore.codeg G x y ≤ k/t

/-- Rows failing the degree, miss, or middle-vertex repeat budget. -/
def bad (k t : ℕ) : Finset I := univ.filter fun x => x ∈ degreeBad G k (k/t) ∨
  Fintype.card I < t*(misses G x).card ∨ Fintype.card I < 8*t^2*centerBad G x

/-- Isolate the bad rows of `G`; this is the second pass when `G = capped Q k`. -/
abbrev core (k t : ℕ) := isolate G (bad G k t)

theorem core_le (k t : ℕ) : core G k t ≤ G := isolate_le G _

private theorem small_codeg {c r k n t : ℕ} (ht : 0 < t) (htk : t ≤ k) (hn : n ≤ 2*k^2)
    (hc : c*(c-1) ≤ r) (hr : 8*t^2*r ≤ n) : c ≤ k/t := by
  apply (Nat.le_div_iff_mul_le ht).mpr
  by_cases h1 : c ≤ 1
  · exact (Nat.mul_le_mul_right t h1).trans (by simpa using htk)
  · have hc2 : c^2 ≤ 2*r := by
      nlinarith only [Nat.mul_le_mul_left c (show c ≤ 2*(c-1) by omega), hc]
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith only [Nat.mul_le_mul_left (t^2) hc2, hr, hn]

theorem good_of_adj {k t : ℕ} (ht : 0 < t) (htk : t ≤ k) (hn : Fintype.card I ≤ 2*k^2)
    {x y : I} (hxy : (core G k t).Adj x y) : LocalGood G k t x := by
  have hnot := hxy.2.1
  have h : ¬ x ∈ degreeBad G k (k/t) ∧ t*(misses G x).card ≤ Fintype.card I ∧
      8*t^2*centerBad G x ≤ Fintype.card I := by simpa [bad] using hnot
  have hd : k ≤ G.degree x + k/t ∧ G.degree x ≤ k+k/t := by simpa [degreeBad] using h.1
  exact ⟨hd.1,hd.2,(Nat.le_div_iff_mul_le ht).mpr (by simpa only [mul_comm] using h.2.1),
    fun z hxz => small_codeg ht htk hn (codeg_mul_pred_le G hxz) h.2.2⟩

omit [DecidableEq I] in
private theorem degree_charge {k t : ℕ} (ht : 0 < t) (hn : Fintype.card I ≤ 2*k^2)
    {x : I} (hx : x ∈ degreeBad G k (k/t)) : Fintype.card I ≤ 2*t^2*(Nat.dist (G.degree x) k)^2 := by
  have hh := (mem_filter.mp hx).2
  have hd : k/t < Nat.dist (G.degree x) k := by unfold Nat.dist; omega
  nlinarith only [hn, Nat.pow_le_pow_left ((Nat.div_lt_iff_lt_mul ht).mp hd).le 2]

omit [DecidableEq I] in
/-- A variance Markov bound at the *integer* degree window `k/t`. -/
theorem degreeBad_charge {k t : ℕ} (ht : 0 < t) (hn : Fintype.card I ≤ 2*k^2) :
    (degreeBad G k (k/t)).card * Fintype.card I ≤ 2*t^2*variance G k := calc
  _ = ∑ _x ∈ degreeBad G k (k/t), Fintype.card I := by simp
  _ ≤ ∑ x ∈ degreeBad G k (k/t), 2*t^2*(Nat.dist (G.degree x) k)^2 :=
    sum_le_sum fun _ hx => degree_charge G ht hn hx
  _ ≤ ∑ x, 2*t^2*(Nat.dist (G.degree x) k)^2 := sum_le_sum_of_subset (subset_univ _)
  _ = _ := (mul_sum ..).symm

/-- The three simultaneous pointwise tests cost just one Markov estimate. -/
theorem bad_charge {k t : ℕ} (ht : 0 < t) (hn : Fintype.card I ≤ 2*k^2) :
    (bad G k t).card * Fintype.card I ≤ 8*t^2*(variance G k + missTotal G + repeatMass G) := by
  let w := fun x => (Nat.dist (G.degree x) k)^2 + (misses G x).card + centerBad G x
  have hh (x : I) (hx : x ∈ bad G k t) : Fintype.card I ≤ 8*t^2*w x := by
    rcases (mem_filter.mp hx).2 with hd | hm | hc
    · exact (degree_charge G ht hn hd).trans (Nat.mul_le_mul (by omega)
        (show (Nat.dist (G.degree x) k)^2 ≤ w x by dsimp [w]; omega))
    · have hmul : t ≤ 8*t^2 := by nlinarith only [Nat.mul_le_mul_right t ht]
      exact hm.le.trans (Nat.mul_le_mul hmul (show (misses G x).card ≤ w x by dsimp [w]; omega))
    · exact hc.le.trans (Nat.mul_le_mul_left _ (show centerBad G x ≤ w x by dsimp [w]; omega))
  calc
    _ = ∑ _x ∈ bad G k t, Fintype.card I := by simp
    _ ≤ ∑ x ∈ bad G k t, 8*t^2*w x := sum_le_sum hh
    _ ≤ ∑ x, 8*t^2*w x := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simp only [← mul_sum, w, sum_add_distrib, variance, missTotal, sum_centerBad]

private theorem Near.count_bad {k s t : ℕ} (h : Near G k s) (ht : 0 < t) (hs : s ≤ k)
    (hscale : Scale (Fintype.card I) k) : s*(bad G k t).card ≤ 56*t^2*Fintype.card I := by
  have hd := h.defects G (by have := hscale.large; omega) hs hscale.square hscale.round
  have hw : s*(variance G k + missTotal G + repeatMass G) ≤ 7*Fintype.card I^2 := by
    nlinarith only [hd,h.repeats]
  apply Nat.le_of_mul_le_mul_right (c := Fintype.card I) _ hscale.pos
  nlinarith only [Nat.mul_le_mul_left s (bad_charge G ht hscale.upper), Nat.mul_le_mul_left (8*t^2) hw]

theorem core_loss_bound {k s t : ℕ} (hscale : Scale (Fintype.card I) k) (ht : 0 < t) (hs : s ≤ k)
    (hd : ∀ x, G.degree x ≤ 2*k) (h : Near G k s) :
    s*(Fintype.card G.Dart - Fintype.card (core G k t).Dart) ≤ 224*t^2*(Fintype.card I*k) := by
  have hB := h.count_bad G ht hs hscale
  let B := bad G k t
  have he := isolate_dart_cost G B
  have hc : (∑ x ∈ B, G.degree x) ≤ B.card*(2*k) := by
    simpa using sum_le_sum (s := B) (g := fun _ => 2*k) (fun x _ => hd x)
  have hh : Fintype.card G.Dart - Fintype.card (core G k t).Dart ≤ 2*(B.card*(2*k)) := by
    change _ ≤ Fintype.card (core G k t).Dart + _ at he; omega
  change s*B.card ≤ _ at hB
  nlinarith only [Nat.mul_le_mul_left s hh, Nat.mul_le_mul_right k hB]

theorem core_near {k s t u : ℕ} (hscale : Scale (Fintype.card I) k) (ht : 0 < t) (hs : s ≤ k)
    (hu : (224*t^2+1)*u ≤ s) (hd : ∀ x, G.degree x ≤ 2*k) (h : Near G k s) :
    Near (core G k t) k u :=
  near_of_dart_loss G (core_le G k t) h hu (core_loss_bound G hscale ht hs hd h)

end Erdos713.Moore.Trim
