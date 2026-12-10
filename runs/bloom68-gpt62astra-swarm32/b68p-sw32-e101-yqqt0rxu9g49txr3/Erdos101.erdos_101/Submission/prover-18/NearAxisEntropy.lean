import Submission.EntropyRankSeparation

/-!
# A quantitative entropy charge for one ordered split

The main theorem `splitLoss_ge_of_order` uses the four-label deficit `F` of
`EntropySplit`. Two labels separately determine the split; the first two
labels have real scores in opposite strict orders on the two children.
With `F ≤ T`, the split costs at least `exp(-8*T)/16384` times the smaller
child probability. No atom cap, uniformity, disjoint alphabets, or disjoint
score supports are needed. In particular, the result applies to uniform
finite event laws. `splitLoss_ge_of_affine_cut` supplies the order witness
for incident lines of increasing slope. These are one-split lemmas, not a
global incidence bound.
-/

namespace Erdos101.EntropySplit.Law

noncomputable section
open Finset
open scoped Classical BigOperators

variable {α A B C D E : Type*} [Fintype α] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]

/-- Symmetric bounded-test API: a certified conditional mean gap for *either*
of the two tested slots suffices. The test and its alphabet may differ by slot. -/
theorem splitLoss_ge_of_test_gap_or (p : Law α) {X : α → A} {Y : α → B} {U : α → C} {V : α → D}
    {J : α → E} (hU : Determines U J) (hV : Determines V J)
    (rX : A → ℝ) (rY : B → ℝ) (hbX : ∀ x, rX x ∈ Set.Icc (0:ℝ) 1)
    (hbY : ∀ y, rY y ∈ Set.Icc (0:ℝ) 1) {j k : E} {u c : ℝ}
    (hu : 0 ≤ u) (hc : 0 < c) (hj : u ≤ p.map J j) (hk : u ≤ p.map J k)
    (hgap : c ≤ |p.condMean X J rX j - p.condMean X J rX k| ∨
      c ≤ |p.condMean Y J rY j - p.condMean Y J rY k|) :
    u * c^2 / 4 ≤ p.splitLoss J X Y U V := by
  rcases hgap with hx | hy
  · exact p.splitLoss_ge_of_test_gap hU hV rX hbX hu hc hj hk hx
  · rw [p.splitLoss_eq hU hV]
    linarith only [p.I_ge_of_test_gap Y J rY hbY hu hc hj hk hy, p.I_nonneg X J]

/-- A positive atom of a positive-mass conditional law belongs to that class
and was positive in the parent law. -/
theorem mem_support_of_cond_pos (p : Law α) (J : α → E) {j : E} (hj : 0 < p.map J j)
    {a : α} (ha : 0 < p.cond J j a) : J a = j ∧ 0 < p a := by
  rw [p.cond_apply_of_ne_zero J hj.ne' a] at ha
  by_cases he : J a = j
  · rw [if_pos he] at ha; exact ⟨he, (div_pos_iff_of_pos_right hj).mp ha⟩
  · simp [he] at ha

/-- For opposite weak signs on two nonnull classes, average absolute
separation gives a signed conditional mean gap in one of the slots. -/
theorem condMean_gap_or_of_mean_abs (p : Law α) (X : α → A) (Y : α → B) (J : α → Bool)
    (rX : A → ℝ) (rY : B → ℝ) (ht : 0 < p.map J true) (hf : 0 < p.map J false)
    (hon : ∀ a, 0 < p a → J a = true → rX (X a) ≤ rY (Y a))
    (hoff : ∀ a, 0 < p a → J a = false → rY (Y a) ≤ rX (X a))
    {g : ℝ} (hg : g ≤ p.expect (fun a => |rY (Y a) - rX (X a)|)) :
    g/2 ≤ |p.condMean X J rX true - p.condMean X J rX false| ∨
    g/2 ≤ |p.condMean Y J rY true - p.condMean Y J rY false| := by
  let m (j : Bool) := (p.cond J j).expect (fun a => |rY (Y a) - rX (X a)|)
  have hm (j) : 0 ≤ m j := sum_nonneg fun a _ => mul_nonneg ((p.cond J j).nonneg a) (abs_nonneg _)
  have hmt : m true = p.condMean Y J rY true - p.condMean X J rX true := by
    rw [condMean_eq, condMean_eq, ← expect_sub]
    apply (p.cond J true).expect_congr_of_support; intro a ha
    obtain ⟨hJ, hpa⟩ := p.mem_support_of_cond_pos J ht ha
    exact abs_of_nonneg (sub_nonneg.mpr (hon a hpa hJ))
  have hmf : m false = p.condMean X J rX false - p.condMean Y J rY false := by
    rw [condMean_eq, condMean_eq, ← expect_sub]
    apply (p.cond J false).expect_congr_of_support; intro a ha
    obtain ⟨hJ, hpa⟩ := p.mem_support_of_cond_pos J hf ha
    rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (hoff a hpa hJ))
  have he : p.map J true * m true + p.map J false * m false =
      p.expect (fun a => |rY (Y a) - rX (X a)|) := by
    simpa only [m, expect, Fintype.sum_bool] using p.expect_cond J (fun a => |rY (Y a) - rX (X a)|)
  have h : g ≤ m true + m false := calc
    g ≤ p.map J true * m true + p.map J false * m false := he ▸ hg
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (hm true) ((p.map J).mass_le_one true))
      (mul_le_of_le_one_left (hm false) ((p.map J).mass_le_one false))
  rw [hmt, hmf] at h
  rcases le_or_gt (g/2) |p.condMean X J rX true - p.condMean X J rX false| with hx | hx
  · exact Or.inl hx
  · right
    linarith only [hx, h, neg_abs_le (p.condMean X J rX true - p.condMean X J rX false),
      le_abs_self (p.condMean Y J rY true - p.condMean Y J rY false)]

/-- The normalized mid-CDF supplies concrete separated tests on at least one
slot of any nontrivial oppositely ordered split of a pair with KL budget `K`. -/
theorem condMean_midCDF_gap_or (p : Law α) (X : α → A) (Y : α → B) (J : α → Bool)
    (hX : A → ℝ) (hY : B → ℝ) {K : ℝ}
    (hK : (p.map (fun a => (X a, Y a))).kl ((p.map X).prod (p.map Y)) ≤ K)
    (ht : 0 < p.map J true) (hf : 0 < p.map J false)
    (hon : ∀ a, 0 < p a → J a = true → hX (X a) < hY (Y a))
    (hoff : ∀ a, 0 < p a → J a = false → hY (Y a) < hX (X a)) :
    let r := (p.map Y).midCDF hY
    rankScale K / 4 ≤ |p.condMean X J (r ∘ hX) true - p.condMean X J (r ∘ hX) false| ∨
    rankScale K / 4 ≤ |p.condMean Y J (r ∘ hY) true - p.condMean Y J (r ∘ hY) false| := by
  let r := (p.map Y).midCDF hY
  have hn (a) (ha : 0 < p a) : hY (Y a) ≠ hX (X a) := by
    cases hJ : J a with
    | true => exact (hon a ha hJ).ne'
    | false => exact (hoff a ha hJ).ne
  have hgap := p.mean_midCDF_gap_ge X Y hX hY hK hn
  have h := p.condMean_gap_or_of_mean_abs X Y J (r ∘ hX) (r ∘ hY) ht hf
    (fun a ha hJ => (p.map Y).monotone_midCDF hY (hon a ha hJ).le)
    (fun a ha hJ => (p.map Y).monotone_midCDF hY (hoff a ha hJ).le) hgap
  rwa [show rankScale K / 2 / 2 = rankScale K / 4 by ring] at h

/-- The uniform charge per unit of smaller-child probability at deficit budget `T`. -/
def orderDrift (T : ℝ) : ℝ := (rankScale (2*T) / 4)^2 / 4

theorem orderDrift_pos (T : ℝ) : 0 < orderDrift T := by
  unfold orderDrift; have := rankScale_pos (2*T); positivity

theorem orderDrift_eq_exp (T : ℝ) : orderDrift T = Real.exp (-8*T) / 16384 := by
  have hs : rankScale (2*T) = Real.exp (-4*T) / 16 := by
    unfold rankScale
    rw [show -2 * (2*T + Real.log 2) = -4*T - (Real.log 2 + Real.log 2) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    ring
  rw [orderDrift, hs]
  calc
    _ = Real.exp (-4*T)^2 / 16384 := by ring
    _ = _ := by rw [pow_two, ← Real.exp_add, show -4*T + -4*T = -8*T by ring]

/-- Strong one-split theorem. Only two complementary pairs need identify the
event. The two score orders need only be strict on the *actual support*, not
under the independent product. A null child is allowed (its charge is zero). -/
theorem ordered_splitLoss_ge_of_pairs (p : Law α) {X : α → A} {Y : α → B} {U : α → C} {V : α → D}
    {J : α → Bool} (hX : A → ℝ) (hY : B → ℝ) {T : ℝ} (hT : p.F X Y U V ≤ T)
    (hxy : Function.Injective (fun a => (X a, Y a))) (huv : Function.Injective (fun a => (U a, V a)))
    (hU : Determines U J) (hV : Determines V J)
    (hon : ∀ a, 0 < p a → J a = true → hX (X a) < hY (Y a))
    (hoff : ∀ a, 0 < p a → J a = false → hY (Y a) < hX (X a)) :
    orderDrift T * min (p.map J true) (p.map J false) ≤ p.splitLoss J X Y U V := by
  let u := min (p.map J true) (p.map J false)
  change orderDrift T * u ≤ _
  have hu : 0 ≤ u := le_min ((p.map J).nonneg true) ((p.map J).nonneg false)
  rcases hu.eq_or_lt with hzero | hp
  · rw [← hzero, mul_zero]; exact p.splitLoss_nonneg hU hV
  have hK := (p.kl_joint_prod_le_two_F hxy huv).trans
    (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 2))
  let r := (p.map Y).midCDF hY
  have hg := p.condMean_midCDF_gap_or X Y J hX hY hK (hp.trans_le (min_le_left ..))
    (hp.trans_le (min_le_right ..)) hon hoff
  calc
    _ = u * (rankScale (2*T) / 4)^2 / 4 := by unfold orderDrift; ring
    _ ≤ _ := p.splitLoss_ge_of_test_gap_or hU hV (r ∘ hX) (r ∘ hY)
      (fun x => (p.map Y).midCDF_mem_Icc hY (hX x)) (fun y => (p.map Y).midCDF_mem_Icc hY (hY y))
      hp.le (div_pos (rankScale_pos _) (by norm_num)) (min_le_left ..) (min_le_right ..) hg

theorem map_false_eq_one_sub_true (p : Law α) (J : α → Bool) :
    p.map J false = 1 - p.map J true := by
  have h := (p.map J).total; rw [Fintype.sum_bool] at h; linarith only [h]

/-- One-split entropy drift with an explicit positive constant depending only
on `T`. In particular, `X` and `Y` may use the same labels across events.
Use the same height function for `hX` and `hY` in that case. -/
theorem splitLoss_ge_of_order (p : Law α) {X : α → A} {Y : α → B} {U : α → C} {V : α → D}
    {J : α → Bool} (hX : A → ℝ) (hY : B → ℝ) {T : ℝ} (hT : p.F X Y U V ≤ T)
    (hp : PairwiseInjective X Y U V) (hU : Determines U J) (hV : Determines V J)
    (hon : ∀ a, J a = true → hX (X a) < hY (Y a))
    (hoff : ∀ a, J a = false → hY (Y a) < hX (X a)) :
    Real.exp (-8*T) / 16384 * min (p.map J true) (1 - p.map J true) ≤ p.splitLoss J X Y U V := by
  rw [← orderDrift_eq_exp, ← p.map_false_eq_one_sub_true J]
  exact p.ordered_splitLoss_ge_of_pairs hX hY hT hp.inj12 hp.inj34 hU hV
    (fun a _ => hon a) (fun a _ => hoff a)

/-- Equivalent input format: the bit is exactly the comparison of the scores,
and actual pairs (unlike independent pairs) do not tie. -/
theorem splitLoss_ge_of_order_iff (p : Law α) {X : α → A} {Y : α → B} {U : α → C} {V : α → D}
    {J : α → Bool} (hX : A → ℝ) (hY : B → ℝ) {T : ℝ} (hT : p.F X Y U V ≤ T)
    (hp : PairwiseInjective X Y U V) (hU : Determines U J) (hV : Determines V J)
    (hord : ∀ a, hX (X a) < hY (Y a) ↔ J a = true) (hne : ∀ a, hX (X a) ≠ hY (Y a)) :
    Real.exp (-8*T) / 16384 * min (p.map J true) (1 - p.map J true) ≤ p.splitLoss J X Y U V := by
  apply p.splitLoss_ge_of_order hX hY hT hp hU hV (fun a => (hord a).2)
  intro a ha
  apply lt_of_le_of_ne _ (hne a).symm
  exact le_of_not_gt (fun h => by simpa [ha] using (hord a).mp h)

/-- If two test lines meet at coordinate `y`, their evaluation difference at
`t` factors into their slope difference and the signed cut distance. -/
theorem affine_cut_eval_sub {c₁ c₂ d₁ d₂ y : ℝ} (t : ℝ) (hmeet : c₁*y + d₁ = c₂*y + d₂) :
    (c₂*t + d₂) - (c₁*t + d₁) = (c₂ - c₁) * (t - y) := by
  linarith only [show (c₂ - c₁) * (t - y) = c₂*t - c₁*t - c₂*y + c₁*y by ring, hmeet]

/-- Concrete one-split form for test lines `x = c(l)*y + d(l)`. The lower
child is `true`, each event designates two incident test lines of increasing
slope, and `U,V` are the two slots reading the cut. The threshold need only
miss event coordinates: coincidence of *independent* test-line evaluations
at `t` is harmless. Interchanging coordinates gives the other cut direction. -/
theorem splitLoss_ge_of_affine_cut (p : Law α) {X Y : α → A} {U : α → C} {V : α → D}
    {J : α → Bool} (c d : A → ℝ) (y : α → ℝ) (t : ℝ) {T : ℝ} (hT : p.F X Y U V ≤ T)
    (hp : PairwiseInjective X Y U V) (hU : Determines U J) (hV : Determines V J)
    (hslope : ∀ a, c (X a) < c (Y a))
    (hmeet : ∀ a, c (X a) * y a + d (X a) = c (Y a) * y a + d (Y a))
    (hcut : ∀ a, y a < t ↔ J a = true) (hmiss : ∀ a, y a ≠ t) :
    Real.exp (-8*T) / 16384 * min (p.map J true) (1 - p.map J true) ≤ p.splitLoss J X Y U V := by
  let h (l : A) := c l * t + d l
  apply p.splitLoss_ge_of_order_iff h h hT hp hU hV
  · intro a
    apply Iff.trans _ (hcut a)
    change c (X a) * t + d (X a) < c (Y a) * t + d (Y a) ↔ y a < t
    rw [← sub_pos, affine_cut_eval_sub t (hmeet a), mul_pos_iff_of_pos_left (sub_pos.mpr (hslope a)), sub_pos]
  · intro a he
    have hz : (c (Y a) - c (X a)) * (t - y a) = 0 := by
      rw [← affine_cut_eval_sub t (hmeet a)]; exact sub_eq_zero.mpr he.symm
    exact hmiss a (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hslope a).ne'))).symm

end
end Erdos101.EntropySplit.Law
