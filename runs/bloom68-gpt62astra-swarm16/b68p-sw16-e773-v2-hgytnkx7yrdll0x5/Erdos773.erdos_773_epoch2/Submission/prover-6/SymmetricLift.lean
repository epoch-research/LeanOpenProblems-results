import Submission.BlockLift773

/-! # Signed relatticing with finite-box oscillation

Compare the full integer box with the multiples of `s` in that very box, each with its
own denominator. Only short same-residue pairs in *complete* blocks are compared. The
last, possibly incomplete, block costs at most `2*s*q/(2*R+1)`, including renormalization.
-/

noncomputable section
namespace Erdos773.SplitMajor
open Finset

/-- Both endpoints are included; in particular every box contains zero. -/
abbrev box (R : ℕ) : Finset ℤ := Icc (-(R : ℤ)) R

theorem card_box (R : ℕ) : (box R).card = 2*R+1 := by rw [Int.card_Icc]; omega

theorem mem_box_iff {R : ℕ} {x : ℤ} : x ∈ box R ↔ |x| ≤ (R : ℤ) :=
  mem_Icc.trans abs_le.symm

theorem abs_real_le_of_mem_box {R : ℕ} {x : ℤ} (hx : x ∈ box R) : |(x : ℝ)| ≤ R := by
  exact_mod_cast mem_box_iff.mp hx

theorem mul_mem_box {s R : ℕ} {j : ℤ} (hj : j ∈ box (R/s)) : (s : ℤ)*j ∈ box R := by
  rw [mem_box_iff, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (mem_box_iff.mp hj) (Int.natCast_nonneg _)).trans
    (by exact_mod_cast Nat.mul_div_le R s)

/-- The cap is a single error, not a Lipschitz constant. There is no hypothesis on long
pairs, on different residues, or on points outside the two endpoints. -/
abbrev ShortOsc (s q R : ℕ) (f : ℤ → ℂ) (E : ℝ) : Prop :=
  ∀ x ∈ box R, ∀ x' ∈ box R, x ≡ x' [ZMOD (q : ℤ)] →
    |x-x'| ≤ (s : ℤ)*q → ‖f x - f x'‖ ≤ E

private theorem sum_box_range {A : Type*} [AddCommMonoid A] (R : ℕ) (f : ℤ → A) :
    (∑ x ∈ box R, f x) = ∑ i ∈ range (2*R+1), f (-(R : ℤ)+i) := by
  simp only [box, Int.Icc_eq_finset_map, sum_map, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply]
  rw [show ((R : ℤ)+1-(-(R : ℤ))).toNat = 2*R+1 by omega]

/-- A block of length `s*q` has exactly `q` sampled points, irrespective of the first
offset. The final incomplete block has at most `q`. This includes the zero-block case. -/
private theorem lengths (s q R : ℕ) (hs : 0 < s) (hq : 0 < q) :
    ∃ k r t : ℕ, r ≤ s*q ∧ t ≤ q ∧ 2*R+1 = k*(s*q)+r ∧ 2*(R/s)+1 = k*q+t := by
  let n := 2*R+1
  let k := n/(s*q)
  have hp := Nat.mul_pos hs hq
  have lo : k*(s*q) ≤ n := Nat.div_mul_le_self _ _
  have hi : n < (s*q)*(k+1) := Nat.lt_mul_div_succ _ hp
  have he := Nat.mod_add_div R s
  have hm := Nat.succ_le_of_lt (Nat.mod_lt R hs)
  have h₁ : k*q ≤ 2*(R/s)+1 := by
    apply Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := s) ?_)
    dsimp only [n] at lo
    nlinarith only [lo, he, hm]
  have h₂ : 2*(R/s)+1 ≤ k*q+q := by
    apply Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left (a := s) ?_)
    dsimp only [n] at hi
    nlinarith only [hi, he, Nat.zero_le (R%s)]
  refine ⟨k, n%(s*q), 2*(R/s)+1-k*q, (Nat.mod_lt _ hp).le, by omega,
    ?_, (Nat.add_sub_of_le h₁).symm⟩
  rw [Nat.mul_comm k (s*q)]
  exact (Nat.div_add_mod n (s*q)).symm

private theorem norm_range (n : ℕ) (f : ℕ → ℂ) (h : ∀ i < n, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ range n, f i‖ ≤ n := by
  simpa using norm_sum_le_of_le (range n) (fun i hi => h i (mem_range.mp hi))

/-- Join the matched complete blocks and the two actual tails. If the two tail masses
on the full-sum scale are `r` and `s*t`, the tails plus the change of denominator cost
`r + s*t + |s*t-r| = 2*max r (s*t)`, not three independent boundary errors. -/
private theorem compare_ranges (s q k r t : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hr : r ≤ s*q) (ht : t ≤ q) (F G : ℕ → ℂ)
    (hn : 0 < k*(s*q)+r) (hd : 0 < k*q+t)
    (hf : ∀ i < k*(s*q)+r, ‖F i‖ ≤ 1) (hg : ∀ j < k*q+t, ‖G j‖ ≤ 1)
    (blocks : ∀ b < k, ‖(∑ x ∈ range (s*q), F (b*(s*q)+x)) -
      s • (∑ j ∈ range q, G (b*q+j))‖ ≤ (s : ℝ)*q*E) :
    ‖(∑ i ∈ range (k*(s*q)+r), F i) / ((k*(s*q)+r : ℕ) : ℂ) -
      (∑ j ∈ range (k*q+t), G j) / ((k*q+t : ℕ) : ℂ)‖ ≤
      E + 2*(s : ℝ)*q/((k*(s*q)+r : ℕ) : ℝ) := by
  let K := k*(s*q)
  let L := k*q
  have hcore : ‖(∑ i ∈ range K, F i) - s • (∑ j ∈ range L, G j)‖ ≤ (K : ℝ)*E := by
    rw [SplitBox.sum_blocks k (s*q) F, SplitBox.sum_blocks k q G, smul_sum, ← sum_sub_distrib]
    simpa [K, nsmul_eq_mul, mul_assoc] using
      norm_sum_le_of_le (range k) (fun b hb => blocks b (mem_range.mp hb))
  have hF := norm_range r (fun i => F (K+i)) (fun i hi => hf _ (Nat.add_lt_add_left hi K))
  have hG := norm_range t (fun j => G (L+j)) (fun j hj => hg _ (Nat.add_lt_add_left hj L))
  have hG' := norm_nsmul_le.trans (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg s))
  have htotal : ‖(∑ i ∈ range (K+r), F i) - s • (∑ j ∈ range (L+t), G j)‖ ≤
      (K : ℝ)*E + ((r : ℝ)+s*t) := by
    rw [sum_range_add F K r, sum_range_add G L t, smul_add, add_sub_add_comm]
    exact (norm_add_le ..).trans (add_le_add hcore ((norm_sub_le ..).trans (add_le_add hF hG')))
  have hdisc : |(s : ℝ)*((L+t : ℕ) : ℝ) - ((K+r : ℕ) : ℝ)| ≤ |(s : ℝ)*t-r| := by
    apply le_of_eq
    congr 1
    simp only [K, L, Nat.cast_add, Nat.cast_mul]
    ring
  have H := SplitBox.normalize_block_sums _ _ (K+r) (L+t) s hn hd _ _ htotal
    (norm_range _ _ hg) hdisc
  have hr' : (r : ℝ) ≤ (s : ℝ)*q := by exact_mod_cast hr
  have ht' : (s : ℝ)*t ≤ (s : ℝ)*q := mul_le_mul_of_nonneg_left (by exact_mod_cast ht)
    (Nat.cast_nonneg _)
  have htail : (r : ℝ)+s*t+|(s : ℝ)*t-r| ≤ 2*(s : ℝ)*q := by
    rcases le_total ((s : ℝ)*t) r with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith only [hr']
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith only [ht']
  have hn' : (0 : ℝ) < ((K+r : ℕ) : ℝ) := by exact_mod_cast hn
  refine H.trans ((div_le_iff₀ hn').mpr ?_)
  rw [add_mul, div_mul_cancel₀ _ hn'.ne']
  push_cast
  nlinarith only [htail, mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hE]

/-- The full, separately normalized symmetric integer averages. Only the finite-box
unit bound and one-block same-residue oscillation are used. In particular this applies
when `s*q ≤ R`, but does not require it or even `0 < R`. -/
theorem symmetric_lift (s q R : ℕ) (hs : 0 < s) (hq : 0 < q) (hc : s.Coprime q)
    (f : ℤ → ℂ) (E : ℝ) (hf : ∀ x ∈ box R, ‖f x‖ ≤ 1) (osc : ShortOsc s q R f E) :
    ‖(∑ x ∈ Icc (-(R : ℤ)) R, f x) / ((Icc (-(R : ℤ)) R).card : ℂ) -
      (∑ j ∈ Icc (-((R/s : ℕ) : ℤ)) (R/s : ℕ), f ((s : ℤ)*j)) /
        ((Icc (-((R/s : ℕ) : ℤ)) (R/s : ℕ)).card : ℂ)‖ ≤
      E + 2*(s : ℝ)*q/(2*(R : ℝ)+1) := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨k,r,t,hr,ht,hn,hd⟩ := lengths s q R hs hq
  let F (i : ℕ) := f (-(R : ℤ)+i)
  let G (j : ℕ) := f ((s : ℤ)*(-((R/s : ℕ) : ℤ)+j))
  have ip (T i : ℕ) (hi : i < 2*T+1) : -(T : ℤ)+i ∈ box T := by
    rw [mem_Icc]; omega
  -- The first multiple of `s` is exactly `R % s` steps to the right of `-R`.
  have shift (j : ℕ) : G j = F (R%s+s*j) := by
    apply congrArg f
    have h : ((R%s : ℕ) : ℤ) + (s : ℤ)*(R/s : ℕ) = R := by exact_mod_cast Nat.mod_add_div R s
    simp only [Nat.cast_add, Nat.cast_mul]
    linear_combination -h
  have core (b : ℕ) (hb : b < k) :
      ‖(∑ x ∈ range (s*q), F (b*(s*q)+x)) - s • (∑ j ∈ range q, G (b*q+j))‖ ≤
        (s : ℝ)*q*E := by
    have hmem (i : ℕ) (hi : i < s*q) : -(R : ℤ)+(b*(s*q)+i : ℕ) ∈ box R := by
      apply ip
      rw [hn]
      have h := Nat.mul_le_mul_right (s*q) (Nat.succ_le_of_lt hb)
      rw [Nat.succ_mul] at h
      omega
    have HH := SplitBox.residue_block s q (R%s) hc (Nat.mod_lt _ hs) (fun i => F (b*(s*q)+i)) E
      (fun i hi j hj hij => osc _ (hmem i hi) _ (hmem j hj)
        ((Int.natCast_modEq_iff.mpr (hij.add_left (b*(s*q)))).add_left (-(R : ℤ))) (by
          simp only [Nat.cast_add, add_sub_add_left_eq_sub, abs_le]
          exact_mod_cast (show -((s*q : ℕ) : ℤ) ≤ (i : ℤ)-j ∧ (i : ℤ)-j ≤ (s*q : ℕ) by omega)))
    have hindex (j : ℕ) : G (b*q+j) = F (b*(s*q)+(R%s+s*j)) := by
      rw [shift]; congr 1; ring
    simpa only [hindex] using HH
  have h₀ : (0 : ℤ) ∈ box R := by simp [box]
  have hE : 0 ≤ E := by simpa using osc 0 h₀ 0 h₀ .rfl (by rw [sub_self, abs_zero]; positivity)
  have H := compare_ranges s q k r t E hE hr ht F G (by omega) (by omega)
    (fun i hi => hf _ (ip R i (hn ▸ hi))) (fun j hj => hf _ (mul_mem_box (ip (R/s) j (hd ▸ hj)))) core
  rw [← hn, ← hd] at H
  rw [sum_box_range R, sum_box_range (R/s), card_box, card_box]
  simpa only [F, G, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using H

/-- Convenient radius-scale bound for positive `R`: the boundary cost is at most `s*q/R`.
The main theorem retains the smaller error and also works at radius zero. -/
theorem symmetric_lift_div_radius (s q R : ℕ) (hs : 0 < s) (hq : 0 < q) (hR : 0 < R)
    (hc : s.Coprime q) (f : ℤ → ℂ) (E : ℝ) (hf : ∀ x ∈ box R, ‖f x‖ ≤ 1)
    (osc : ShortOsc s q R f E) :
    ‖(∑ x ∈ box R, f x) / ((box R).card : ℂ) -
      (∑ j ∈ box (R/s), f ((s : ℤ)*j)) / ((box (R/s)).card : ℂ)‖ ≤ E + (s : ℝ)*q/R := by
  refine (symmetric_lift s q R hs hq hc f E hf osc).trans (add_le_add le_rfl ?_)
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hR)).mpr
  nlinarith only [mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- Adapter for an unscaled pointwise estimate `a * |x-x'| * b` in real coordinates,
as in `SplitPhase`. No Lipschitz extension of the profile is required. -/
theorem shortOsc_of_mul_abs_mul {s q R : ℕ} {f : ℤ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x ∈ box R, ∀ x' ∈ box R, x ≡ x' [ZMOD (q : ℤ)] →
      ‖f x - f x'‖ ≤ a * |(x : ℝ)-x'| * b) : ShortOsc s q R f (a*((s : ℝ)*q)*b) := by
  intro x hx x' hx' hq hgap
  exact (h x hx x' hx' hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hgap) ha) hb)

theorem ShortOsc.mono {s q R : ℕ} {f : ℤ → ℂ} {E E' : ℝ}
    (h : ShortOsc s q R f E) (hle : E ≤ E') : ShortOsc s q R f E' :=
  fun x hx x' hx' hq hgap => (h x hx x' hx' hq hgap).trans hle

/-- Uniform complex mean; exactly `(sum over Icc)/(card Icc : ℂ)`. -/
def boxMean (R : ℕ) (f : ℤ → ℂ) : ℂ := (∑ x ∈ box R, f x) / ((box R).card : ℂ)

/-- One coordinate's error in `symmetric_lift`. -/
abbrev liftError (s q R : ℕ) (E : ℝ) : ℝ := E + 2*(s : ℝ)*q/(2*(R : ℝ)+1)

theorem boxMean_congr {R : ℕ} {f g : ℤ → ℂ} (h : ∀ x ∈ box R, f x = g x) :
    boxMean R f = boxMean R g := by simp only [boxMean, sum_congr rfl h]

theorem norm_boxMean_le {R : ℕ} {f : ℤ → ℂ} {B : ℝ} (hf : ∀ x ∈ box R, ‖f x‖ ≤ B) :
    ‖boxMean R f‖ ≤ B := by
  rw [boxMean, norm_div, Complex.norm_natCast, div_le_iff₀ (by rw [card_box]; positivity)]
  simpa only [sum_const, nsmul_eq_mul, mul_comm B] using norm_sum_le_of_le (box R) hf

theorem norm_boxMean_sub_le {R : ℕ} {f g : ℤ → ℂ} {B : ℝ} (h : ∀ x ∈ box R, ‖f x-g x‖ ≤ B) :
    ‖boxMean R f - boxMean R g‖ ≤ B := by
  simpa only [boxMean, sum_sub_distrib, sub_div] using norm_boxMean_le h

/-- When a nested mean is written as one quotient, both cardinalities appear, once each. -/
theorem boxMean_boxMean (R V : ℕ) (F : ℤ → ℤ → ℂ) :
    boxMean R (fun x => boxMean V (F x)) =
      (∑ x ∈ box R, ∑ y ∈ box V, F x y) / (((box R).card : ℂ)*((box V).card : ℂ)) := by
  simp only [boxMean, ← sum_div, div_div, mul_comm]

theorem boxMean_comm (R V : ℕ) (F : ℤ → ℤ → ℂ) :
    boxMean R (fun x => boxMean V (F x)) = boxMean V (fun y => boxMean R (fun x => F x y)) := by
  rw [boxMean_boxMean R V F, boxMean_boxMean V R (fun y x => F x y), sum_comm, mul_comm]

theorem norm_boxMean_boxMean_le {R V : ℕ} {F : ℤ → ℤ → ℂ} {B : ℝ}
    (hf : ∀ x ∈ box R, ∀ y ∈ box V, ‖F x y‖ ≤ B) :
    ‖boxMean R (fun x => boxMean V (F x))‖ ≤ B :=
  norm_boxMean_le (fun x hx => norm_boxMean_le (hf x hx))

/-- Restrict `X` to multiples of `s`, with unchanged independent `Y`. A uniform
pointwise estimate at each `Y` suffices; there is no `Y`-box cardinality loss. -/
theorem symmetric_lift_averaged (s q R V : ℕ) (hs : 0 < s) (hq : 0 < q) (hc : s.Coprime q)
    (F : ℤ → ℤ → ℂ) (E : ℝ) (hf : ∀ y ∈ box V, ∀ x ∈ box R, ‖F x y‖ ≤ 1)
    (osc : ∀ y ∈ box V, ShortOsc s q R (fun x => F x y) E) :
    ‖boxMean R (fun x => boxMean V (F x)) -
      boxMean (R/s) (fun u => boxMean V (F ((s : ℤ)*u)))‖ ≤ liftError s q R E := by
  rw [boxMean_comm R V F, boxMean_comm (R/s) V (fun u => F ((s : ℤ)*u))]
  exact norm_boxMean_sub_le (fun y hy => symmetric_lift s q R hs hq hc _ E (hf y hy) (osc y hy))

/-- The two changes of law in §3: first restrict `X` in `[-S,S]` to `s*u`; on that
sample the bridge identifies `F(s*u,y)` with `G(u,s*y)`. Then *expand* the sampled
second coordinate to the whole `[-s*V,s*V]` box. The two moduli and errors can differ.
Neither an identity at nonintegral `X/s` nor off-box bounds on `F,G` are assumed. -/
theorem symmetric_lift_nested (s qX qW S V : ℕ) (hs : 0 < s) (hqX : 0 < qX) (hqW : 0 < qW)
    (hcX : s.Coprime qX) (hcW : s.Coprime qW) (F G : ℤ → ℤ → ℂ) (EX EW : ℝ)
    (hf : ∀ y ∈ box V, ∀ x ∈ box S, ‖F x y‖ ≤ 1)
    (oscX : ∀ y ∈ box V, ShortOsc s qX S (fun x => F x y) EX)
    (hg : ∀ u ∈ box (S/s), ∀ w ∈ box (s*V), ‖G u w‖ ≤ 1)
    (oscW : ∀ u ∈ box (S/s), ShortOsc s qW (s*V) (G u) EW)
    (matchSample : ∀ u ∈ box (S/s), ∀ y ∈ box V, F ((s : ℤ)*u) y = G u ((s : ℤ)*y)) :
    ‖boxMean S (fun x => boxMean V (F x)) - boxMean (S/s) (fun u => boxMean (s*V) (G u))‖ ≤
      liftError s qX S EX + liftError s qW (s*V) EW := by
  have hX := symmetric_lift_averaged s qX S V hs hqX hcX F EX hf oscX
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hX (norm_boxMean_sub_le ?_))
  intro u hu
  rw [boxMean_congr (matchSample u hu), norm_sub_rev]
  simpa only [boxMean, box, liftError, Nat.mul_div_cancel_left V hs] using
    symmetric_lift s qW (s*V) hs hqW hcW (G u) EW (hg u hu) (oscW u hu)

end Erdos773.SplitMajor
end
