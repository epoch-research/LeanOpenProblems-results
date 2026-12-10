import Submission.StarWindowCheegerSweep

/-!
# Finite unnormalized Cheeger inequality

Cardinal smaller-shore expansion implies the actual graph-energy inequality
`HasGap G (a^2 / (2*N))` under a maximum-degree bound `N`. The proof is finite:
level-set telescoping, edgewise Cauchy--Schwarz, and a proved median shift.
Neither connectedness nor an eigenvalue oracle is an input.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sum_adj_left (f : V → ℝ) :
    (∑ v, ∑ w, if G.Adj v w then f v else 0) =
      ∑ v, (G.degree v : ℝ) * f v := by
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  simp [← SimpleGraph.neighborFinset_eq_filter]

lemma sum_adj_right (f : V → ℝ) :
    (∑ v, ∑ w, if G.Adj v w then f w else 0) =
      ∑ v, (G.degree v : ℝ) * f v := by
  rw [Finset.sum_comm]
  simp_rw [G.adj_comm]
  exact sum_adj_left G f

/-- Cauchy--Schwarz on actual directed edges, with the sharp `2*N` normalization
once the directed double count is removed. -/
lemma variation_sq_le_energy {N : ℝ} (hdegree : ∀ v, (G.degree v : ℝ) ≤ N)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    variation G (fun v => g v ^ 2) ^ 2 ≤
      8 * N * energy G g * (∑ v, g v ^ 2) := by
  classical
  let b : V × V → ℝ := fun e => if G.Adj e.1 e.2 then |g e.1 - g e.2| else 0
  let c : V × V → ℝ := fun e => if G.Adj e.1 e.2 then g e.1 + g e.2 else 0
  have hprod : (∑ e, b e * c e) = variation G (fun v => g v ^ 2) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    dsimp [b, c]
    by_cases ha : G.Adj v w
    · simp only [ha, if_true]
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hg v) (hg w))]
      ring
    · simp [ha]
  have hb : (∑ e, b e ^ 2) = 2 * energy G g := by
    rw [Fintype.sum_prod_type, ← sum_starEnergy]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    dsimp [b, edgeEnergy]
    split_ifs <;> simp
  have hc : (∑ e, c e ^ 2) ≤ 4 * N * (∑ v, g v ^ 2) := by
    calc
      (∑ e, c e ^ 2) ≤ ∑ v, ∑ w,
          ((if G.Adj v w then 2 * g v ^ 2 else 0) +
           (if G.Adj v w then 2 * g w ^ 2 else 0)) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_le_sum
        intro v _
        apply Finset.sum_le_sum
        intro w _
        dsimp [c]
        split_ifs <;> nlinarith [sq_nonneg (g v - g w)]
      _ = 4 * (∑ v, (G.degree v : ℝ) * g v ^ 2) := by
        simp_rw [Finset.sum_add_distrib]
        rw [sum_adj_left, sum_adj_right]
        simp_rw [mul_left_comm (G.degree _ : ℝ) 2, ← Finset.mul_sum]
        ring
      _ ≤ 4 * (N * (∑ v, g v ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_right (hdegree v) (sq_nonneg _)
      _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b c
  rw [hprod, hb] at hcs
  exact hcs.trans ((mul_le_mul_of_nonneg_left hc
    (mul_nonneg (by norm_num) (energy_nonneg G g))).trans_eq (by ring))

/-- Cheeger for one nonnegative half-supported part. -/
theorem cheeger_nonneg {a N : ℝ} (ha : 0 ≤ a) (hN : 0 < N)
    (hexp : CardExpansion G a) (hdegree : ∀ v, (G.degree v : ℝ) ≤ N)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hsmall : 2 * (positiveSupport g).card ≤ Fintype.card V) :
    (a ^ 2 / (2 * N)) * (∑ v, g v ^ 2) ≤ energy G g := by
  classical
  have hsupp : positiveSupport (fun v => g v ^ 2) = positiveSupport g := by
    ext v
    simp only [mem_positiveSupport]
    constructor
    · intro h
      by_contra hn
      have : g v = 0 := le_antisymm (le_of_not_gt hn) (hg v)
      simp [this] at h
    · exact sq_pos_of_pos
  have hs := sweep_le_variation G hexp (fun v => g v ^ 2) (fun v => sq_nonneg _)
    (by simpa only [hsupp] using hsmall)
  have hcs := variation_sq_le_energy G hdegree g hg
  let s := ∑ v, g v ^ 2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hsq := mul_self_le_mul_self (show 0 ≤ 2 * a * s by positivity) hs
  by_cases hz : s = 0
  · change (a ^ 2 / (2 * N)) * s ≤ energy G g
    rw [hz, mul_zero]
    exact energy_nonneg G g
  · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hz)
    have hm : (a ^ 2 * s) * s ≤ (2 * N * energy G g) * s := by
      dsimp [s] at *
      nlinarith
    have hh := (mul_le_mul_iff_left₀ hsp).mp hm
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * N)]
    nlinarith

/-- Every finite real family has a median: both strict sides contain at most half
of the labels. Repeated values are allowed, and the empty type is handled. -/
theorem exists_finite_median (f : V → ℝ) :
    ∃ c : ℝ,
      2 * (Finset.univ.filter fun v => f v < c).card ≤ Fintype.card V ∧
      2 * (Finset.univ.filter fun v => c < f v).card ≤ Fintype.card V := by
  classical
  by_cases he : (Finset.univ : Finset V).Nonempty
  · let good : Finset V := Finset.univ.filter fun v =>
      2 * (Finset.univ.filter fun w => f v < f w).card ≤ Fintype.card V
    have hgood : good.Nonempty := by
      obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset V) f he
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hz : (Finset.univ.filter fun w => f v < f w) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact (not_lt_of_ge (hv w (Finset.mem_univ _))) (Finset.mem_filter.mp hw).2
      simp [hz]
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image good f hgood
    refine ⟨f v, ?_, (Finset.mem_filter.mp hv).2⟩
    by_contra hn
    let lower : Finset V := Finset.univ.filter fun w => f w < f v
    have hlower : lower.Nonempty := by
      apply Finset.card_pos.mp
      dsimp [lower]
      omega
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image lower f hlower
    have hwv : f w < f v := (Finset.mem_filter.mp hw).2
    have hsub : (Finset.univ.filter fun x => f w < f x) ⊆ lowerᶜ := by
      intro x hx
      apply Finset.mem_compl.mpr
      intro hxl
      exact (not_lt_of_ge (hmax x hxl)) (Finset.mem_filter.mp hx).2
    have hc := Finset.card_le_card hsub
    have htotal : lowerᶜ.card + lower.card = Fintype.card V := by
      simpa only [Finset.compl_eq_univ_sdiff, Finset.card_univ] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ lower)
    have hwgood : w ∈ good := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change ¬2 * lower.card ≤ Fintype.card V at hn
      omega
    exact (not_le_of_gt hwv) (hmin w hwgood)
  · have hu := Finset.not_nonempty_iff_eq_empty.mp he
    refine ⟨0, ?_, ?_⟩ <;> simp [hu]

lemma positive_negative_sq (x : ℝ) :
    max x 0 ^ 2 + max (-x) 0 ^ 2 = x ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  · have hxn : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hxn, max_eq_left (neg_nonneg.mpr hxn)]
    ring

lemma positive_negative_diff_sq (x y : ℝ) :
    (max x 0 - max y 0) ^ 2 + (max (-x) 0 - max (-y) 0) ^ 2 ≤ (x - y) ^ 2 := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hx),
      max_eq_right (neg_nonpos.mpr hy)]
    simp
  · have hyn : y ≤ 0 := le_of_not_ge hy
    rw [max_eq_left hx, max_eq_right hyn, max_eq_right (neg_nonpos.mpr hx),
      max_eq_left (neg_nonneg.mpr hyn)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hyn]
  · have hxn : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hxn, max_eq_left hy, max_eq_left (neg_nonneg.mpr hxn),
      max_eq_right (neg_nonpos.mpr hy)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hxn hy]
  · have hxn : x ≤ 0 := le_of_not_ge hx
    have hyn : y ≤ 0 := le_of_not_ge hy
    rw [max_eq_right hxn, max_eq_right hyn, max_eq_left (neg_nonneg.mpr hxn),
      max_eq_left (neg_nonneg.mpr hyn)]
    nlinarith

lemma energy_positive_negative_le (f : V → ℝ) :
    energy G (fun v => max (f v) 0) + energy G (fun v => max (-f v) 0) ≤ energy G f := by
  have h : (∑ v, starEnergy G (fun v => max (f v) 0) v) +
      (∑ v, starEnergy G (fun v => max (-f v) 0) v) ≤ ∑ v, starEnergy G f v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    unfold starEnergy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    unfold edgeEnergy
    split_ifs
    · exact positive_negative_diff_sq (f v) (f w)
    · norm_num
  unfold energy
  linarith

/-- **Finite unnormalized Cheeger inequality.** Actual smaller-shore boundary
expansion and an actual maximum-degree bound imply the `StarWindow.HasGap` API.
The sign and denominator hypotheses are necessary numeric hypotheses, not
spectral assumptions. Isolates, empty graphs, and singleton graphs are allowed. -/
theorem hasGap_of_cardExpansion {a N : ℝ} (ha : 0 ≤ a) (hN : 0 < N)
    (hexp : CardExpansion G a) (hdegree : ∀ v, (G.degree v : ℝ) ≤ N) :
    HasGap G (a ^ 2 / (2 * N)) := by
  classical
  intro f
  obtain ⟨c, hlo, hhi⟩ := exists_finite_median f
  let p : V → ℝ := fun v => max (f v - c) 0
  let m : V → ℝ := fun v => max (-(f v - c)) 0
  have hpSupport : positiveSupport p = Finset.univ.filter (fun v => c < f v) := by
    ext v
    simp [positiveSupport, p]
  have hmSupport : positiveSupport m = Finset.univ.filter (fun v => f v < c) := by
    ext v
    simp [positiveSupport, m]
  have hp := cheeger_nonneg G ha hN hexp hdegree p (fun v => le_max_right _ _)
    (by simpa only [hpSupport] using hhi)
  have hm := cheeger_nonneg G ha hN hexp hdegree m (fun v => le_max_right _ _)
    (by simpa only [hmSupport] using hlo)
  have hparts : energy G p + energy G m ≤ energy G f := by
    simpa only [energy_sub_const] using energy_positive_negative_le G (fun v => f v - c)
  have hsum : (∑ v, p v ^ 2) + (∑ v, m v ^ 2) = ∑ v, (f v - c) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => positive_negative_sq (f v - c)
  have hvar := mul_le_mul_of_nonneg_left (variance_le_sum_sq Finset.univ f c)
    (by positivity : 0 ≤ a ^ 2 / (2 * N))
  rw [← hsum, mul_add] at hvar
  exact hvar.trans ((add_le_add hp hm).trans hparts)

/-- Natural-valued degree-cap version, including `N = 0` (where the requested
quotient and therefore the gap parameter are zero). -/
theorem finite_cheeger {a : ℝ} (ha : 0 ≤ a) (N : ℕ)
    (hexp : CardExpansion G a) (hdegree : ∀ v, G.degree v ≤ N) :
    HasGap G (a ^ 2 / (2 * (N : ℝ))) := by
  by_cases hN : N = 0
  · subst N
    intro f
    simpa using energy_nonneg G f
  · apply hasGap_of_cardExpansion G ha (by exact_mod_cast Nat.pos_of_ne_zero hN) hexp
    intro v
    exact_mod_cast hdegree v

end StarWindow
