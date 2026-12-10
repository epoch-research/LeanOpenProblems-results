import Submission.Core

/-! Realization of a three-layer pattern by a single finite stage of a motion. -/

noncomputable section

open Filter Finset
open scoped Topology ComplexConjugate

namespace E97
namespace Realization

variable {ι σ : Type} [DecidableEq ι]
variable (D : Pattern ι σ) (P : Params ι) (M : Motion P)

/-- The actual sites; changing one label multiplies a site by its gain ratio. -/
private def site (p : σ) (n : ℕ) : ℂ :=
  (∏ i ∈ D.U p \ D.F p, M.H i n) * ∏ i ∈ D.F p, M.F i n

/-- Product of jets based at `1`, after removing the macrotriangle vertex. -/
private def normalized (p : σ) (n : ℕ) : ℂ :=
  (∏ i ∈ D.U p \ D.F p, M.H i n * P.g) * ∏ i ∈ D.F p, M.F i n / P.g

omit [DecidableEq ι] in
private lemma macro_ne_zero (l : Layer) : macroPt P.g l ≠ 0 := by
  cases l <;> simp [macroPt, P.gnz]

private lemma macro_factor (p : σ) :
    P.g⁻¹ ^ (D.U p \ D.F p).card * P.g ^ (D.F p).card = macroPt P.g (D.layer p) := by
  rw [card_sdiff_of_subset (D.subset p), D.sizeU, D.sizeF]
  cases D.layer p <;> norm_num [Layer.size, Layer.full, macroPt] <;> field_simp [P.gnz]

private lemma site_factor (p : σ) (n : ℕ) :
    site D P M p n = macroPt P.g (D.layer p) * normalized D P M p n := by
  rw [← macro_factor D P p]
  simp only [site, normalized, prod_mul_distrib, prod_div_distrib, prod_const, inv_pow]
  field_simp [P.gnz]

private lemma jet_prod (J : JetRules) (s : Finset ι) (f : ι → ℕ → ℂ) (v a : ι → ℝ)
    (hj : ∀ i, Jet P.u M.e (f i) (v i) (a i)) :
    Jet P.u M.e (fun n => ∏ i ∈ s, f i n) (∑ i ∈ s, v i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    constructor <;> simp [normal, tangent]
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact J.mul P.unit M.epos M.elim0 (hj i) ih

/-- Each full label contributes the same energy constant, independent of its name. -/
private def offset (l : Layer) : ℝ := l.full * (kap P.u ((P.g⁻¹)^2) * smallS^2)

private lemma site_jet (J : JetRules) (p : σ) :
    Jet P.u M.e (normalized D P M p) (phase D P p)
      (offset P (D.layer p) - height D P p + P.u.re / 2 * phase D P p ^ 2) := by
  have jH := jet_prod P M J (D.U p \ D.F p) _ _ _ M.jH
  have jF := jet_prod P M J (D.F p) _ _ _ M.jF
  have j := J.mul P.unit M.epos M.elim0 jH jF
  have hv : (∑ i ∈ D.U p \ D.F p, P.x i) + (∑ i ∈ D.F p, (P.x i + P.z i)) =
      phase D P p := by
    rw [sum_add_distrib, ← add_assoc, sum_sdiff (D.subset p), phase]
  have energy (i : ι) : kap P.u P.g * (P.x i + P.z i)^2 =
      kap P.u ((P.g⁻¹)^2) * smallS^2 - kap P.u P.g * P.x i^2 -
        kap P.u ((P.g⁻¹)^2) * P.z i^2 := by linarith [P.energy i]
  have ha : (∑ i ∈ D.U p \ D.F p, -(kap P.u P.g * P.x i ^ 2)) +
        (∑ i ∈ D.F p, kap P.u P.g * (P.x i + P.z i)^2) =
      offset P (D.layer p) - height D P p + P.u.re / 2 * phase D P p ^ 2 := by
    simp_rw [energy]
    simp only [sum_sub_distrib, sum_neg_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      D.sizeF, height, offset]
    rw [← sum_sdiff (f := fun i => P.x i^2) (D.subset p)]
    ring
  rw [← ha, ← hv]
  exact j

/-- Tilt the support direction by an amount linear in the scale. -/
private def tilt (u : ℂ) (e m : ℝ) : ℂ := u * (1 + ((e*m : ℝ) : ℂ) * Complex.I)

private lemma tilt_score (u x y : ℂ) (e m : ℝ) (he : e ≠ 0) :
    normal (tilt u e m) (x-y) / e^2 =
      (normal u (x-1) / e^2 - normal u (y-1) / e^2) +
        m * (tangent u (x-1) / e - tangent u (y-1) / e) := by
  simp [normal, tangent, tilt, Complex.mul_re, Complex.mul_im]
  field_simp [he]
  ring

private lemma same_support (m : σ → ℝ) (hslope : GoodSlope D P m) (J : JetRules)
    (p q : σ) (hl : D.layer q = D.layer p) (hqp : q ≠ p) :
    ∀ᶠ n in atTop, normal (tilt P.u (M.e n) (m p))
      (normalized D P M q n - normalized D P M p n) < 0 := by
  have hj := site_jet D P M J
  have hN (s : σ) : Tendsto (fun n => normal P.u (normalized D P M s n - 1) / M.e n^2)
      atTop (𝓝 (offset P (D.layer s) - height D P s)) := by
    simpa only [add_sub_cancel_right] using (hj s).nor
  have h := ((hN q).sub (hN p)).add (((hj q).tan.sub (hj p).tan).const_mul (m p))
  have hneg : (offset P (D.layer q) - height D P q - (offset P (D.layer p) - height D P p)) +
      m p * (phase D P q - phase D P p) < 0 := by
    rw [hl]
    linarith [hslope p q hl hqp]
  filter_upwards [h.eventually_lt_const hneg] with n hn
  have hn' : normal (tilt P.u (M.e n) (m p))
      (normalized D P M q n - normalized D P M p n) / (M.e n)^2 < 0 := by
    rw [tilt_score _ _ _ _ _ (M.epos n).ne']
    exact hn
  simpa only [zero_mul] using (div_lt_iff₀ (sq_pos_of_pos (M.epos n))).mp hn'

private lemma other_support (m : σ → ℝ) (J : JetRules)
    (p q : σ) (hl : D.layer q ≠ D.layer p) :
    ∀ᶠ n in atTop, normal (tilt P.u (M.e n) (m p))
      ((macroPt P.g (D.layer q) / macroPt P.g (D.layer p)) * normalized D P M q n -
        normalized D P M p n) < 0 := by
  let ratio := macroPt P.g (D.layer q) / macroPt P.g (D.layer p)
  have h1 (s : σ) : Tendsto (normalized D P M s) atTop (𝓝 1) :=
    J.lim P.unit M.epos M.elim0 (site_jet D P M J s)
  have ht : Tendsto (fun n => tilt P.u (M.e n) (m p)) atTop (𝓝 P.u) := by
    simpa only [tilt, zero_mul, Complex.ofReal_zero, zero_add, add_zero, mul_one] using
      (((M.elim0.mul_const (m p)).ofReal.mul_const Complex.I).const_add 1).const_mul P.u
  have hd : Tendsto (fun n => ratio * normalized D P M q n - normalized D P M p n)
      atTop (𝓝 (ratio-1)) := by simpa only [mul_one] using ((h1 q).const_mul ratio).sub (h1 p)
  have h : Tendsto (fun n => normal (tilt P.u (M.e n) (m p))
      (ratio * normalized D P M q n - normalized D P M p n)) atTop (𝓝 (normal P.u (ratio-1))) :=
    (Complex.continuous_re.tendsto _).comp (((Complex.continuous_conj.tendsto _).comp ht).mul hd)
  exact h.eventually_lt_const (P.outer _ _ hl)

private lemma score_factor (p q : σ) (n : ℕ) (w : ℂ) :
    normal (macroPt P.g (D.layer p) * w) (site D P M q n - site D P M p n) =
      Complex.normSq (macroPt P.g (D.layer p)) * normal w
        ((macroPt P.g (D.layer q) / macroPt P.g (D.layer p)) * normalized D P M q n -
          normalized D P M p n) := by
  let a := macroPt P.g (D.layer p)
  let d := (macroPt P.g (D.layer q) / a) * normalized D P M q n - normalized D P M p n
  have he : site D P M q n - site D P M p n = a * d := by
    rw [site_factor D P M q, site_factor D P M p]
    dsimp [a, d]
    field_simp [macro_ne_zero P (D.layer p)]
  change normal (a * w) _ = Complex.normSq a * normal w d
  rw [he]
  simp only [normal, map_mul]
  rw [show conj a * conj w * (a * d) = (a * conj a) * (conj w * d) by ring,
    Complex.mul_conj, Complex.re_ofReal_mul]

private lemma common_stage [Finite σ] (m : σ → ℝ) (hslope : GoodSlope D P m) (J : JetRules) :
    ∃ n : ℕ, ∀ p q, q ≠ p → normal (macroPt P.g (D.layer p) * tilt P.u (M.e n) (m p))
      (site D P M q n - site D P M p n) < 0 := by
  have each (p q : σ) : ∀ᶠ n in atTop, q ≠ p →
      normal (macroPt P.g (D.layer p) * tilt P.u (M.e n) (m p))
        (site D P M q n - site D P M p n) < 0 := by
    by_cases eq : q = p
    · exact Eventually.of_forall fun _ h => (h eq).elim
    have h : ∀ᶠ n in atTop, normal (tilt P.u (M.e n) (m p))
        ((macroPt P.g (D.layer q) / macroPt P.g (D.layer p)) * normalized D P M q n -
          normalized D P M p n) < 0 := by
      by_cases hl : D.layer q = D.layer p
      · simpa only [hl, div_self (macro_ne_zero P (D.layer p)), one_mul] using
          same_support D P M m hslope J p q hl eq
      · exact other_support D P M m J p q hl
    filter_upwards [h] with n hn _
    rw [score_factor]
    exact mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr (macro_ne_zero P _)) hn
  exact (eventually_all.mpr fun p => eventually_all.mpr (each p)).exists

private def shellRate (l : Layer) : ℕ → ℝ :=
  match l with | .a => M.rhoA | .b => M.rhoB | .c => M.rhoC

private lemma gain_norm {x y : ℂ} (c : ℂ) (h : y = x*c) : ‖y-x‖ = ‖x‖ * ‖c-1‖ := by
  rw [h, ← norm_mul, mul_sub, mul_one]

/-- The three successor moves change exactly one factor. All four successors in each row
therefore lie at the same exact distance, at every stage of the motion. -/
private lemma successor_shell (p : σ) (n : ℕ) :
    ∃ v : Fin 4 ↪ σ, ∀ t, D.layer (v t) ≠ D.layer p ∧
      ‖site D P M (v t) n - site D P M p n‖ = ‖site D P M p n‖ * shellRate P M (D.layer p) n := by
  obtain ⟨v, hv⟩ := D.successors p
  refine ⟨v, fun t => ?_⟩
  obtain ⟨i, hi⟩ := hv t
  cases hl : D.layer p with
  | a =>
    rw [hl] at hi
    obtain ⟨hb, hiU, hU, hF⟩ := hi
    have hh : D.U (v t) \ D.F (v t) = D.U p \ D.F p := by
      rw [hU, hF, insert_sdiff_insert, sdiff_insert_of_notMem hiU]
    have hiF : i ∉ D.F p := fun h => hiU (D.subset p h)
    have hr : site D P M (v t) n = site D P M p n * M.F i n := by
      unfold site
      rw [hh, hF, prod_insert hiF]
      ring
    refine ⟨by simp [hb], ?_⟩
    simpa only [shellRate, M.shellA] using gain_norm (M.F i n) hr
  | b =>
    rw [hl] at hi
    obtain ⟨hc, hiF, hU, hF⟩ := hi
    have hh : D.U (v t) \ D.F (v t) = insert i (D.U p \ D.F p) := by
      rw [hU, hF, sdiff_erase (D.subset p hiF)]
    have hiH : i ∉ D.U p \ D.F p := by simp [hiF]
    have hr : site D P M (v t) n = site D P M p n * (M.H i n / M.F i n) := by
      unfold site
      rw [hh, hF, prod_insert hiH, ← mul_prod_erase (D.F p) (fun j => M.F j n) hiF]
      field_simp [M.fnz i n]
    refine ⟨by simp [hc], ?_⟩
    simpa only [shellRate, M.shellB] using gain_norm (M.H i n / M.F i n) hr
  | c =>
    rw [hl] at hi
    obtain ⟨ha, hiH, hU, hF⟩ := hi
    have hh : D.U (v t) \ D.F (v t) = (D.U p \ D.F p).erase i := by
      rw [hU, hF, erase_sdiff_comm]
    have hr : site D P M (v t) n = site D P M p n * (M.H i n)⁻¹ := by
      unfold site
      rw [hh, hF, ← mul_prod_erase (D.U p \ D.F p) (fun j => M.H j n) hiH]
      field_simp [M.hnz i n]
    refine ⟨by simp [ha], ?_⟩
    simpa only [shellRate, M.shellC] using gain_norm ((M.H i n)⁻¹) hr

end Realization

open Realization in
/-- One finite stage simultaneously gives strict support at every site and four
successors on a positive-radius circle about each site. -/
theorem constructWitness {ι σ : Type} [Finite σ] [Nonempty σ] [DecidableEq ι]
    (D : Pattern ι σ) (P : Params ι) (M : Motion P) (m : σ → ℝ) (hslope : GoodSlope D P m)
    (J : JetRules) : ∃ f : σ → ℂ,
      (∀ p, ∃ u : ℂ, ∀ q, q ≠ p → ((starRingEnd ℂ u) * (f q - f p)).re < 0) ∧
        ∀ i, ∃ r : ℝ, ∃ v : Fin 4 ↪ σ, 0 < r ∧ ∀ t, ‖f (v t) - f i‖ = r := by
  obtain ⟨n, hn⟩ := common_stage D P M m hslope J
  let f : σ → ℂ := fun p => site D P M p n
  have hsupport : ∀ p, ∃ u : ℂ, ∀ q, q ≠ p → ((starRingEnd ℂ u) * (f q - f p)).re < 0 :=
    fun p => ⟨macroPt P.g (D.layer p) * tilt P.u (M.e n) (m p), hn p⟩
  refine ⟨f, hsupport, ?_⟩
  have hinj : Function.Injective f := by
    intro q p h
    by_contra hqp
    obtain ⟨u, hu⟩ := hsupport p
    simpa only [h, sub_self, mul_zero, Complex.zero_re, lt_self_iff_false] using hu q hqp
  intro i
  obtain ⟨v, hv⟩ := successor_shell D P M i n
  refine ⟨_, v, ?_, fun t => (hv t).2⟩
  rw [← (hv 0).2]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne fun h => (hv 0).1 (congrArg D.layer h)))

end E97
