import Submission.BookCentersEnergy

/-! # Charging non-nice ordered pairs at regular centers -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace MarkStab.CenterProof

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Use the narrower degree window before the final Markov cut. -/
def regular (D a : ℝ) : Finset V := univ.filter fun y ↦ |degR G y/D-1| ≤ a/4

theorem regular_bounds {D a : ℝ} (hD : 0 < D) (ha1 : a ≤ 1) {y : V}
    (hy : y ∈ regular G D a) : D/2 ≤ degR G y ∧ degR G y ≤ 2*D := by
  obtain ⟨hl, hu⟩ := abs_le.mp (mem_filter.mp hy).2
  have hlo : 1/2 ≤ degR G y/D := by linarith only [hl, ha1]
  have hhi : degR G y/D ≤ 2 := by linarith only [hu, ha1]
  exact ⟨by linarith only [(le_div_iff₀ hD).mp hlo], (div_le_iff₀ hD).mp hhi⟩

private def badFlag (L : ℕ) (d a : ℝ) (y x : V) : ℝ :=
  if a/2 < |cap G L y x / d - 1| then 1 else 0

private theorem badFlag_nonneg (L : ℕ) (d a : ℝ) (y x : V) : 0 ≤ badFlag G L d a y x := by
  unfold badFlag; split_ifs <;> norm_num

private def badPair (L : ℕ) (d a : ℝ) (y x u : V) : ℝ := if Nice G L d a y x u then 0 else 1

private theorem nPairs_eq (L : ℕ) (d a : ℝ) (y : V) : nPairs G L d a y =
    ∑ x ∈ G.neighborFinset y, ∑ u ∈ G.neighborFinset y, badPair G L d a y x u := by
  rw [nPairs, Finset.card_filter]
  push_cast
  rw [sum_product]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun u _ ↦ ?_
  by_cases h : Nice G L d a y x u <;> simp [badPair, h]

/-- A small codegree in a regular flag window has a definite reciprocal gap. -/
private theorem small_charge {d a z s : ℝ} (hd : 0 < d) (ha : 0 < a) (hz : 0 < z) (hs : 0 < s)
    (hs3 : s ≤ 3*d) (hlo : (1-a/2)*d ≤ s) (hbad : z < (1-a)*d) :
    1 ≤ (10*d/a)*(1/z - 1/s) := by
  have hzd : z ≤ d := by nlinarith only [hbad, mul_nonneg ha.le hd.le]
  have hzs : z*s ≤ 3*d^2 := by nlinarith only [mul_le_mul hzd hs3 hs.le hd.le]
  have hdif : a*d/2 ≤ s-z := by linarith only [hlo, hbad]
  have hkey : a*(z*s) ≤ 10*d*(s-z) := by
    nlinarith only [mul_le_mul_of_nonneg_left hzs ha.le,
      mul_le_mul_of_nonneg_left hdif (by positivity : 0 ≤ 10*d), mul_nonneg ha.le (sq_nonneg d)]
  calc
    (1:ℝ) ≤ 10*d*(s-z)/(a*(z*s)) := (le_div_iff₀ (mul_pos ha (mul_pos hz hs))).mpr (by simpa using hkey)
    _ = _ := by field_simp

/-- Every failed pair pays on at least one of the three accounts. -/
private theorem charge {L : ℕ} {d D e a : ℝ} (I : Input G L d D e) (ha : 0 < a)
    {y x u : V} (hyx : G.Adj y x) (hyu : G.Adj y u) :
    badPair G L d a y x u ≤ miss G L y x u + badFlag G L d a y x + (10*d/a)*gap G L y x u := by
  have hm := miss_nonneg G L y x u
  have hf := badFlag_nonneg G L d a y x
  have hg := mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) I.dpos.le) ha.le)
    (gap_nonneg (L := L) G hyx hyu)
  by_cases hN : Nice G L d a y x u
  · simp only [badPair, if_pos hN]; linarith only [hf, hm, hg]
  by_cases hc : Compatible G L y x u
  · by_cases hF : a/2 < |cap G L y x / d - 1|
    · simp only [badPair, if_neg hN, badFlag, if_pos hF]; linarith only [hg, hm]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (le_of_not_gt hF)
    have hcap : cap G L y x ≤ (1+a)*d := (div_le_iff₀ I.dpos).mp (by linarith only [hhi, ha])
    have hsmall : co G x u < (1-a)*d := lt_of_not_ge fun hz ↦ hN ⟨hz, hcap, hc.2⟩
    have hl : (1-a/2)*d ≤ cap G L y x := (le_div_iff₀ I.dpos).mp (by linarith only [hlo])
    have hcst := small_charge I.dpos ha (co_pos G hyx hyu) (zero_lt_one.trans_le (one_le_cap G L y x))
      (I.capHi y x hyx) hl hsmall
    simpa [badPair, hN, badFlag, hF, gap, hc, miss] using hcst
  · simp only [badPair, if_neg hN, miss, if_neg hc]; linarith only [hf, hg]

private def sumOn (R : Finset V) (f : V → V → V → ℝ) : ℝ :=
  ∑ y ∈ R, ∑ x ∈ G.neighborFinset y, ∑ u ∈ G.neighborFinset y, f y x u

private theorem sumOn_mono (R : Finset V) {f g : V → V → V → ℝ}
    (h : ∀ y x u, G.Adj y x → G.Adj y u → f y x u ≤ g y x u) : sumOn G R f ≤ sumOn G R g :=
  sum_le_sum fun y _ ↦ sum_le_sum fun x hx ↦ sum_le_sum fun u hu ↦
    h y x u ((G.mem_neighborFinset y x).mp hx) ((G.mem_neighborFinset y u).mp hu)

private theorem sumOn_le_walk (R : Finset V) {f : V → V → V → ℝ}
    (h : ∀ y x u, G.Adj y x → G.Adj y u → 0 ≤ f y x u) : sumOn G R f ≤ walkSum G f :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦
    sum_nonneg fun x hx ↦ sum_nonneg fun u hu ↦
      h y x u ((G.mem_neighborFinset y x).mp hx) ((G.mem_neighborFinset y u).mp hu)

/-- A bad dart at a regular center extends in at most `2*D` ways. -/
private theorem regular_flag_le {L : ℕ} {D d a : ℝ} (hD : 0 < D) (ha1 : a ≤ 1) :
    sumOn G (regular G D a) (fun y x _ ↦ badFlag G L d a y x) ≤ 2*D*flagloss G L d (a/2) := by
  let R := regular G D a
  calc
    _ = ∑ y ∈ R, ∑ x ∈ G.neighborFinset y, degR G y * badFlag G L d a y x := by
      simp only [R, sumOn, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, degR]
    _ ≤ ∑ y ∈ R, ∑ x ∈ G.neighborFinset y, (2*D) * badFlag G L d a y x := by
      exact sum_le_sum fun y hy ↦ sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right (regular_bounds G hD ha1 hy).2 (badFlag_nonneg G L d a y x)
    _ = 2*D*(∑ y ∈ R, ∑ x ∈ G.neighborFinset y, badFlag G L d a y x) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦
      sum_nonneg fun x _ ↦ badFlag_nonneg G L d a y x) (by positivity)

/-- The signs of the normalized errors follow from the given upper bounds. -/
theorem errors_nonneg {t L : ℕ} {d D e ε a : ℝ} (I : Input G L d D e)
    (hparam : 8*((t:ℝ)+1)*((L:ℝ)+1)*S G ≤ e*(nR V)^2)
    (hflagloss : flagloss G L d (a/2) ≤ ε*nR V*D) : 0 ≤ e ∧ 0 ≤ ε := by
  have hp : 0 ≤ 8*((t:ℝ)+1)*((L:ℝ)+1)*S G := by unfold S; positivity
  have hf : 0 ≤ flagloss G L d (a/2) := sum_nonneg fun y _ ↦ sum_nonneg fun x _ ↦ badFlag_nonneg G L d a y x
  exact ⟨nonneg_of_mul_nonneg_left (hp.trans hparam) (sq_pos_of_pos I.Npos),
    nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left (hf.trans hflagloss) I.Dpos) I.Npos⟩

/-- The three error sources before any common normalization. In particular the
cost error `ε` is *not* used to enlarge the per-dart or the per-flag count. -/
theorem regular_nPairs_budget {t L : ℕ} {d D e ε a : ℝ} (I : Input G L d D e)
    (hbook : Book713.IsBookFree G t) (hparam : 8*((t:ℝ)+1)*((L:ℝ)+1)*S G ≤ e*(nR V)^2)
    (ha : 0 < a) (ha1 : a ≤ 1) (hcostlow : (1-ε)*(nR V)^2 ≤ W G L) :
    (∑ y ∈ regular G D a, nPairs G L d a y) ≤
      e*(nR V)^2 + 2*D*flagloss G L d (a/2) + (10*d/a)*((e+ε)*(nR V)^2) := by
  let R := regular G D a
  have hm := (sumOn_le_walk G R (fun y x u _ _ ↦ miss_nonneg G L y x u)).trans (miss_le G hbook hparam)
  have hg := (sumOn_le_walk G R (fun _ _ _ h1 h2 ↦ gap_nonneg (L := L) G h1 h2)).trans
    (energy_le G hbook hparam hcostlow)
  have hcoeff : 0 ≤ 10*d/a := div_nonneg (mul_nonneg (by norm_num) I.dpos.le) ha.le
  calc
    _ = sumOn G R (badPair G L d a) := by simp only [R, sumOn, nPairs_eq]
    _ ≤ sumOn G R (fun y x u ↦ miss G L y x u + badFlag G L d a y x + (10*d/a)*gap G L y x u) :=
      sumOn_mono G R (fun _ _ _ h1 h2 ↦ charge G I ha h1 h2)
    _ = sumOn G R (miss G L) + sumOn G R (fun y x _ ↦ badFlag G L d a y x) + (10*d/a)*sumOn G R (gap G L) := by
      simp only [sumOn, sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (add_le_add hm (regular_flag_le G I.Dpos ha1)) (mul_le_mul_of_nonneg_left hg hcoeff)

/-- Total non-nice pair count at the narrower-window degree-regular centers.
The coefficient does not grow with either scale `d,D`. -/
theorem regular_nPairs_le {t L : ℕ} {d D e ε a : ℝ} (I : Input G L d D e)
    (hbook : Book713.IsBookFree G t) (hparam : 8*((t:ℝ)+1)*((L:ℝ)+1)*S G ≤ e*(nR V)^2)
    (hd : 1 ≤ d) (ha : 0 < a) (ha1 : a ≤ 1)
    (hcostlow : (1-ε)*(nR V)^2 ≤ W G L) (hflagloss : flagloss G L d (a/2) ≤ ε*nR V*D) :
    (∑ y ∈ regular G D a, nPairs G L d a y) ≤ 13*((e+ε)/a)*nR V*D^2 := by
  have hflag := mul_le_mul_of_nonneg_left hflagloss (show 0 ≤ 2*D by linarith only [I.Dpos])
  have htotal := (regular_nPairs_budget G I hbook hparam ha ha1 hcostlow).trans
    (add_le_add (add_le_add le_rfl hflag) le_rfl)
  obtain ⟨he, hε⟩ := errors_nonneg G I hparam hflagloss
  let z := (e+ε)/a
  have hze : e ≤ z := (le_div_iff₀ ha).mpr (by linarith only [mul_le_mul_of_nonneg_left ha1 he, hε])
  have hzε : ε ≤ z := (le_div_iff₀ ha).mpr (by linarith only [mul_le_mul_of_nonneg_left ha1 hε, he])
  have hscale : (nR V)^2 ≤ nR V*D^2 := by
    rw [I.eqD]; nlinarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (nR V))]
  have h1 := mul_le_mul hze hscale (sq_nonneg _) (he.trans hze)
  have h2 := mul_le_mul_of_nonneg_right hzε (mul_nonneg I.Npos.le (sq_nonneg D))
  have h3 : (10*d/a)*((e+ε)*(nR V)^2) = 10*z*(nR V*D^2) := by dsimp only [z]; rw [I.eqD]; ring
  change (∑ y ∈ regular G D a, nPairs G L d a y) ≤ 13*z*nR V*D^2
  nlinarith only [htotal, h1, h2, h3]

end MarkStab.CenterProof
