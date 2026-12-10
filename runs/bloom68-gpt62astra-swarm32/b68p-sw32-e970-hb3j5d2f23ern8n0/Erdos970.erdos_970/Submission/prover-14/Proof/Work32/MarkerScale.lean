import Submission.Proof.Work32.MarkerBoxes

/-! Uniform size and shape bounds for the pooled two-marker boxes, retaining the
true lower-sieve endpoint q in every comparison. -/

namespace MarkerBox32
open Finset Real Filter

def InBand (X a b : ℝ) (p : ℕ) : Prop := X^a ≤ (p:ℝ) ∧ (p:ℝ) < X^b

abbrev TopBand (X : ℝ) := InBand X 0.39 0.40
abbrev LowBand (X : ℝ) := InBand X 0.15 0.16

theorem logarithms {X a b : ℝ} {p : ℕ} (hX : 0 < X) (h : InBand X a b p) :
    a*log X ≤ log p ∧ log p < b*log X := by
  have ha := rpow_pos_of_pos hX a
  have hc := Real.log_le_log ha h.1
  have hd := Real.log_lt_log (ha.trans_le h.1) h.2
  simpa [Real.log_rpow hX] using And.intro hc hd

theorem edge_bracket {p : ℕ} (hp : p ≠ 0) :
    edge (Nat.log 2 p) ≤ p ∧ p < 2*edge (Nat.log 2 p) := by
  refine ⟨Nat.pow_log_le_self _ hp, ?_⟩
  simpa [edge, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (b := 2) (by decide) p

theorem edge_log_bracket {p : ℕ} (hp : p ≠ 0) :
    log (edge (Nat.log 2 p)) ≤ log p ∧ log p < log 2 + log (edge (Nat.log 2 p)) := by
  obtain ⟨h₁,h₂⟩ := edge_bracket hp
  have h₁' : (edge (Nat.log 2 p):ℝ) ≤ p := by exact_mod_cast h₁
  have h₂' : (p:ℝ) < 2*edge (Nat.log 2 p) := by exact_mod_cast h₂
  refine ⟨Real.log_le_log (by exact_mod_cast edge_pos _) h₁', ?_⟩
  have h := Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero hp) h₂'
  rwa [Real.log_mul (by norm_num) (by exact_mod_cast (edge_pos _).ne')] at h

private theorem card_log_image_le (I : Finset ℕ) {X : ℝ} (hL : 1 ≤ log X) (hX : 1 ≤ X)
    (hI : ∀ p ∈ I, (p:ℝ) ≤ X) : ((I.image (Nat.log 2)).card : ℝ) ≤ 3 * log X := by
  let m := ⌊X⌋₊
  have hm : m ≠ 0 := (Nat.floor_pos.mpr hX).ne'
  have hinc : I.image (Nat.log 2) ⊆ range (Nat.log 2 m + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor (hI p hp))))
  have hcard := card_le_card hinc
  rw [card_range] at hcard
  have hcard' : ((I.image (Nat.log 2)).card : ℝ) ≤ Nat.log 2 m + 1 := by exact_mod_cast hcard
  have hpow : (2:ℝ)^(Nat.log 2 m) ≤ X := (by exact_mod_cast Nat.pow_log_le_self 2 hm : (2:ℝ)^(Nat.log 2 m) ≤ (m:ℝ)).trans (Nat.floor_le (zero_le_one.trans hX))
  have hlogs := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlogs
  nlinarith [Real.log_two_gt_d9, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 m)) (show 0 ≤ log 2 - 1/2 by linarith [Real.log_two_gt_d9])]

theorem tags_card_log_sq {I J : Finset ℕ} {X : ℝ} (hL : 1 ≤ log X) (hX : 1 ≤ X)
    (hI : ∀ p ∈ I, (p:ℝ) ≤ X) (hJ : ∀ q ∈ J, (q:ℝ) ≤ X) :
    ((tags I J).card : ℝ) ≤ 9*(log X)^2 := by
  rw [tags, card_product, Nat.cast_mul]
  calc
    _ ≤ (3*log X)*(3*log X) := by gcongr; exacts [card_log_image_le I hL hX hI, card_log_image_le J hL hX hJ]
    _ = _ := by ring

/-- The occupied boxes alone are used. The lower edges are strong enough even if the
prime band shaves a whole dyad down to a single term. -/
structure BoxLimits (X : ℝ) (b : Tag) : Prop where
  topLo : X^(0.38:ℝ) ≤ edge b.1
  topHi : (edge b.1 : ℝ) < X^(0.40:ℝ)
  lowLo : X^(0.14:ℝ) ≤ edge b.2
  lowHi : (edge b.2 : ℝ) < X^(0.16:ℝ)
  separated : cutoff b < edge b.1

theorem tag_limits {X : ℝ} (hX : 0 < X) (hL : 1000 ≤ log X)
    {I J : Finset ℕ} (hI : ∀ p ∈ I, TopBand X p) (hJ : ∀ q ∈ J, LowBand X q)
    {b : Tag} (hb : b ∈ tags I J) : BoxLimits X b := by
  obtain ⟨⟨p,hp,hi⟩,⟨q,hq,hj⟩⟩ := mem_tags.mp hb
  obtain rfl : b = tag p q := by exact Prod.ext hi.symm hj.symm
  have pp : 0 < (p:ℝ) := (rpow_pos_of_pos hX _).trans_le (hI p hp).1
  have qp : 0 < (q:ℝ) := (rpow_pos_of_pos hX _).trans_le (hJ q hq).1
  have pn : p ≠ 0 := by exact_mod_cast pp.ne'
  have qn : q ≠ 0 := by exact_mod_cast qp.ne'
  obtain ⟨tp, tp'⟩ := logarithms hX (hI p hp)
  obtain ⟨tq, tq'⟩ := logarithms hX (hJ q hq)
  obtain ⟨ep, ep'⟩ := edge_log_bracket pn
  obtain ⟨eq, eq'⟩ := edge_log_bracket qn
  have ep0 : (0:ℝ) < edge (Nat.log 2 p) := by exact_mod_cast edge_pos _
  have eq0 : (0:ℝ) < edge (Nat.log 2 q) := by exact_mod_cast edge_pos _
  have htwo : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · apply (Real.log_le_log_iff (rpow_pos_of_pos hX _) ep0).mp
    rw [Real.log_rpow hX]; linarith
  · exact (by exact_mod_cast (edge_bracket pn).1 : (edge (Nat.log 2 p):ℝ) ≤ p).trans_lt (hI p hp).2
  · apply (Real.log_le_log_iff (rpow_pos_of_pos hX _) eq0).mp
    rw [Real.log_rpow hX]; linarith
  · exact (by exact_mod_cast (edge_bracket qn).1 : (edge (Nat.log 2 q):ℝ) ≤ q).trans_lt (hJ q hq).2
  · have r : (2*(edge (Nat.log 2 q):ℝ)) < edge (Nat.log 2 p) := by
      apply (Real.log_lt_log_iff (by positivity) ep0).mp
      rw [Real.log_mul (by norm_num) eq0.ne']; linarith
    exact_mod_cast r

/-- Shape at the new pair level and the old *unrounded* marker endpoint. -/
structure Shape (X H : ℝ) (p q : ℕ) : Prop where
  q_pos : 0 < q
  oldPos : 0 < X/((p:ℝ)*q)
  levelPos : 0 < level X H (tag p q)
  baseLo : 0.44 * log X ≤ log (X/((p:ℝ)*q))
  baseHi : log (X/((p:ℝ)*q)) ≤ 0.46 * log X
  deltaLo : (1/100 : ℝ)*log H - log 4 ≤ log (level X H (tag p q)) - log (X/((p:ℝ)*q))
  deltaHi : log (level X H (tag p q)) - log (X/((p:ℝ)*q)) ≤ (1/100 : ℝ)*log H
  deltaNonneg : log (X/((p:ℝ)*q)) ≤ log (level X H (tag p q))
  qLe : q ≤ cutoff (tag p q)
  cutoffLe : log (cutoff (tag p q)) ≤ log q + log 2
  cutoffGood : (cutoff (tag p q):ℝ) ≤ level X H (tag p q)
  squareDown : 2 ≤ log (X/((p:ℝ)*q))/log q
  fourUp : log (level X H (tag p q))/log q ≤ 4

theorem shape {X H : ℝ} (hX : 0 < X) (hL : 1000 ≤ log X) (hH : 0 < H)
    (hHlo : 100*log 4 ≤ log H) (hHhi : H ≤ X^(0.001:ℝ))
    {p q : ℕ} (hI : TopBand X p) (hJ : LowBand X q) : Shape X H p q := by
  have pp : 0 < (p:ℝ) := (rpow_pos_of_pos hX _).trans_le hI.1
  have qp : 0 < (q:ℝ) := (rpow_pos_of_pos hX _).trans_le hJ.1
  have pn : p ≠ 0 := by exact_mod_cast pp.ne'
  have qn : q ≠ 0 := by exact_mod_cast qp.ne'
  obtain ⟨tp, tp'⟩ := logarithms hX hI
  obtain ⟨tq, tq'⟩ := logarithms hX hJ
  obtain ⟨ep, ep'⟩ := edge_log_bracket pn
  obtain ⟨eq, eq'⟩ := edge_log_bracket qn
  have ep0 : (0:ℝ) < edge (Nat.log 2 p) := by exact_mod_cast edge_pos _
  have eq0 : (0:ℝ) < edge (Nat.log 2 q) := by exact_mod_cast edge_pos _
  have logD : log (level X H (tag p q)) = log X + (1/100:ℝ)*log H -
      (log 4 + log (edge (Nat.log 2 p)) + log (edge (Nat.log 2 q))) := by
    dsimp only [level, tag]
    rw [log_div (by positivity) (by positivity), log_mul hX.ne' (by positivity),
      log_rpow hH, log_mul (by positivity) eq0.ne', log_mul (by norm_num) ep0.ne']
  have logE : log (X/((p:ℝ)*q)) = log X - log p - log q := by
    rw [log_div hX.ne' (by positivity), log_mul pp.ne' qp.ne']; ring
  have econ : 0 < X / ((p:ℝ)*q) := by positivity
  have dcon : 0 < level X H (tag p q) := by dsimp only [level, tag]; positivity
  have cutlog : log (cutoff (tag p q)) = log 2 + log (edge (Nat.log 2 q)) := by
    simp only [cutoff, tag, Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num : (2:ℝ) ≠ 0) eq0.ne']
  have log4 : log (4:ℝ) = 2*log 2 := by rw [show (4:ℝ)=2*2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]
  have logUp : log H ≤ 0.001 * log X := by simpa [Real.log_rpow hX] using Real.log_le_log hH hHhi
  have htwo : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have logPosQ : 0 < log q := by linarith only [tq, hL]
  constructor
  · exact Nat.pos_of_ne_zero qn
  · exact econ
  · exact dcon
  · rw [logE]; linarith
  · rw [logE]; linarith
  · rw [logE, logD]; linarith
  · rw [logE, logD]; linarith
  · rw [logE, logD]; linarith
  · exact le_of_lt (edge_bracket qn).2
  · rw [cutlog]; linarith
  · apply (Real.log_le_log_iff (by exact_mod_cast Nat.mul_pos (by decide : 0<2) (edge_pos _)) dcon).mp
    rw [cutlog, logD]; linarith
  · apply (le_div_iff₀ logPosQ).mpr; rw [logE]; linarith
  · apply (div_le_iff₀ logPosQ).mpr; rw [logD]; linarith

end MarkerBox32
