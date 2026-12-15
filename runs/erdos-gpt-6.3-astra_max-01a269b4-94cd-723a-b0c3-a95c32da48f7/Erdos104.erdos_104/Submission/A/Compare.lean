import Submission.A.Foot

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu

namespace CompareFan

variable {p q a b c u a₀ : Pt}

private theorem projection (d x w : Pt) (hx : sq x = 1) :
    dot d w = dot d x * dot x w + det d x * det w x := by
  calc
    _ = dot d w * sq x := by rw [hx, mul_one]
    _ = _ := by unfold dot det sq; ring

/-- On a short chord, the first-order change of squared distance is controlled by
    the angle at the initial point. The remainder includes the center separation. -/
private theorem chord_miss (hp : eqOne b p) (hq : eqOne b q) (ha : eqOne a p) :
    miss a q ≤ len (q-p) * (2 * ang p b a + len (q-p) * len (b-a)) ∧
    (len (q-p) ≤ 1 → len (q-p) * ang p b a ≤ miss a q + len (q-p)^2 * len (b-a)) := by
  let d := q-p
  let x := p-b
  let w := b-a
  have hdx : 2 * dot d x = -(len d ^ 2) := by
    rw [sq_len]
    simp only [d, x, dot, sq, Prod.fst_sub, Prod.snd_sub]
    unfold eqOne at hp hq
    linarith only [hp, hq]
  have hm : miss a q = |2 * dot d w| := by
    unfold miss
    congr 1
    simp only [d, w, dot, sq, Prod.fst_sub, Prod.snd_sub]
    unfold eqOne at hp hq ha
    linarith only [hp, hq, ha]
  have hang : ang p b a = |det w x| := by
    rw [ang_symm, ang]
    congr 1
    simp only [w, x, det, Prod.fst_sub, Prod.snd_sub]
    ring
  have he : 2 * dot d w - 2 * det d x * det w x = -(len d ^ 2) * dot x w := by
    rw [← hdx, projection d x w hp]
    ring
  have herr := abs_abs_sub_abs_le_abs_sub (2 * dot d w) (2 * det d x * det w x)
  rw [he, abs_mul (-(len d ^ 2)), abs_neg, abs_of_nonneg (sq_nonneg (len d)),
    ← hm, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), ← hang] at herr
  have h₁ : |dot x w| ≤ len w := by
    simpa only [x, len_unit hp, one_mul] using dot_le x w
  obtain ⟨hl, hr⟩ := abs_sub_le_iff.mp
    (herr.trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)))
  have ha₀ : 0 ≤ ang p b a := abs_nonneg _
  constructor
  · have hβ : |det d x| ≤ len d := by
      simpa only [x, len_unit hp, mul_one] using det_le d x
    change _ ≤ len d * (2 * ang p b a + len d * len w)
    linarith only [hl, mul_le_mul_of_nonneg_right hβ ha₀]
  · intro hd
    have hβ : len d ≤ 2 * |det d x| := by
      have h₂ : len d ^ 2 ≤ 1 := by
        simpa only [one_pow] using (sq_le_sq₀ (len_nn d) zero_le_one).mpr hd
      have h₃ := det_dot d x
      rw [show len x = 1 from len_unit hp, one_pow, mul_one] at h₃
      rw [← sq_le_sq₀ (len_nn _) (by positivity), mul_pow, sq_abs]
      linarith only [congrArg (fun z : ℝ => z^2) hdx, h₃, sq_nonneg (len d),
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg (len d))]
    change len d * _ ≤ _ + len d ^ 2 * len w
    linarith only [hr, mul_le_mul_of_nonneg_right hβ ha₀]

private theorem move_point (q p a c : Pt) :
    ang q a c ≤ ang p a c + len (q-p) * len (a-c) := by
  have h := abs_sub_abs_le_abs_sub (det (q-a) (q-c)) (det (p-a) (p-c))
  rw [show det (q-a) (q-c) - det (p-a) (p-c) = det (q-p) (a-c) by
    simp only [det, Prod.fst_sub, Prod.snd_sub]; ring] at h
  exact sub_le_iff_le_add'.mp (h.trans (det_le _ _))

private theorem move_center (a a₀ : Pt) (hc : eqOne c p) :
    ang p a c ≤ ang p a₀ c + len (a₀-a) := by
  have h := abs_sub_abs_le_abs_sub (det (p-a) (p-c)) (det (p-a₀) (p-c))
  rw [show det (p-a) (p-c) - det (p-a₀) (p-c) = det (a₀-a) (p-c) by
    simp only [det, Prod.fst_sub, Prod.snd_sub]; ring] at h
  have h' := det_le (a₀-a) (p-c)
  rw [len_unit hc, mul_one] at h'
  exact sub_le_iff_le_add'.mp (h.trans h')

/-- When swapping the centers, only a bilinear error is incurred. -/
private theorem swap_miss (hu : eqOne a₀ u) (hp : eqOne a p) :
    |miss a u - miss a₀ p| ≤ 2 * (len (u-p) * len (a₀-a)) := by
  have he : sq (u-a) - 1 - -(sq (p-a₀) - 1) = 2 * dot (u-p) (a₀-a) := by
    simp only [sq, dot, Prod.fst_sub, Prod.snd_sub]
    unfold eqOne at hu hp
    linarith only [hu, hp]
  have h := abs_abs_sub_abs_le_abs_sub (sq (u-a) - 1) (-(sq (p-a₀) - 1))
  rw [he, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (dot_le _ _) (by norm_num))

private theorem foot_meets {i : Bool} (h : len (a-c) ≤ 2) (hu : eqOne a (foot a c i)) :
    eqOne c (foot a c i) := by
  rw [len_sub] at h
  by_cases hn : len (c-a) = 0
  · have hc := sub_eq_zero.mp (len_eq_zero.mp hn)
    exact hc.symm ▸ hu
  have hproj : 2 * dot (foot a c i - a) (c-a) = sq (c-a) := by
    have hmin : min (len (c-a)/2) 1 = len (c-a)/2 := min_eq_left (by linarith only [h])
    unfold foot
    dsimp only
    rw [add_sub_cancel_left, hmin]
    simp only [dot, sq]
    field_simp
    ring
  change sq (foot a c i - c) = 1
  change sq (foot a c i - a) = 1 at hu
  simp only [sq, dot, Prod.fst_sub, Prod.snd_sub] at hproj hu ⊢
  linarith only [hu, hproj]

variable {K R t L r : ℝ} {rev : Bool} {o p₀ c₀ p₁ a₁ c₁ : Pt}

private theorem unit_dist (ha : eqOne a p) (hb : eqOne b p) : len (a-b) ≤ 2 := by
  have h := tri a p b
  rw [len_sub a p, len_unit ha, len_unit hb] at h
  linarith only [h]

private theorem clustered (hR : 0 ≤ R) (h : len (p-q) * R ≤ t) (h₀ : len (p₀-q) * R ≤ t) :
    len (p-p₀) * R ≤ 2*t := by
  have htri := tri p q p₀
  rw [len_sub q p₀] at htri
  linarith only [h, h₀, mul_le_mul_of_nonneg_right htri hR]

private theorem tip_angles (hk : 0 ≤ K) (h : Tip K R rev o q t p a b c) :
    t ≤ K * ang p b a ∧ t ≤ K * ang p b c ∧ t ≤ K * ang p a c := by
  rw [ang_symm p b a, ang_symm p a c]
  have hg := h.wide.2.2
  unfold gap at hg
  refine ⟨hg.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hk),
    hg.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hk),
    hg.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hk)⟩

/-- The two orientation conventions give the same usable bound for the quadratic
    term of the chord estimate: either the centers or the points are close. -/
private theorem tip_chord (hk : 1 ≤ K) (hR : 32*K^2 ≤ R)
    (h : Tip K R rev o q t p a b c) (h₀ : Tip K R rev o q t p₀ a₀ b c₀) :
    ang p₀ b a₀ ≤ K*t ∧ 4 * len (p-p₀) ≤ 1 ∧
    2*K * (len (p-p₀) * len (b-a₀)) ≤ t ∧
    (len (b-a₀) ≤ K*t ∨ 8*K * len (p-p₀) ≤ t) := by
  have hk₂ : K ≤ K^2 := by nlinarith only [hk]
  have hr : 32*K ≤ R := by linarith only [hR, hk₂]
  have hR₀ : 0 ≤ R := by linarith only [hr, hk]
  have ht := h.wide.1
  have ht₁ : t ≤ 1 := by
    linarith only [h.small, mul_le_mul_of_nonneg_left (show 1 ≤ R by linarith only [hr, hk]) ht.le]
  have hd := len_nn (p-p₀)
  have hKd := mul_nonneg (zero_le_one.trans hk) hd
  have hlen := unit_dist h₀.reg.ia h₀.reg.ib
  have hprod := ang_prod h₀.reg.ia h₀.reg.ib
  have hm := h.mode
  have hm₀ := h₀.mode
  rw [ang_symm p₀ b a₀, len_sub b a₀]
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm hm₀
  · have hdR := clustered hR₀ hm.2 hm₀.2
    have hdK : 8*K^2 * len (p-p₀) ≤ 1 := by
      linarith only [hdR, mul_le_mul_of_nonneg_right hR hd]
    have hdiam : len (a₀+b-2•p₀) ≤ 2 := by
      nlinarith only [chord h₀.reg.ia h₀.reg.ib, sq_nonneg (len (a₀-b))]
    refine ⟨?_, ?_, ?_, Or.inl hm₀.1⟩
    · linarith only [hprod, hm₀.1, mul_le_mul_of_nonneg_left hdiam (len_nn (a₀-b))]
    · linarith only [hdR, mul_le_mul_of_nonneg_right (show 8 ≤ R by linarith only [hr, hk]) hd]
    · linarith only [mul_le_mul_of_nonneg_left hm₀.1 hKd, mul_le_mul_of_nonneg_right hdK ht.le, ht]
  · have hdR := clustered hR₀ hm.2 hm₀.2
    have hdK : 8*K * len (p-p₀) ≤ t := by
      linarith only [hdR, mul_le_mul_of_nonneg_right hr hd, ht]
    refine ⟨?_, ?_, ?_, Or.inr hdK⟩
    · linarith only [hprod, hm₀.1, mul_le_mul_of_nonneg_right hlen (len_nn (a₀+b-2•p₀))]
    · linarith only [hdK, mul_le_mul_of_nonneg_right hk hd, ht₁]
    · linarith only [mul_le_mul_of_nonneg_left hlen hKd, hdK, ht]

/-- Quantitative properties needed from the foot on the perturbed first circle.
    In the clipped case the two scales cannot be very far apart in one direction. -/
private structure Lift (K t r : ℝ) (p a₀ c v : Pt) : Prop where
  first : eqOne a₀ v
  near : len (v-p) ≤ 120*K^2 * r
  slope : len (v-p) * ang p a₀ c ≤ 60*K * (t*r)
  square : len (v-p)^2 * len (a₀-c) ≤ 60*K * (t*r)
  other : eqOne c v ∨ (2 ≤ len (a₀-c) ∧ t ≤ 240*K^3 * r)

private theorem get_lift (hk : 1 ≤ K) (ht : 0 < t) (ht₁ : t ≤ 1)
    (ha : eqOne a p) (hc : eqOne c p) (hwide : t ≤ K * ang p a c)
    (hcent : 16*K * len (a₀-a) ≤ t) (hm : miss a₀ p ≤ 3*K * (t*r)) :
    ∃ i : Bool, Lift K t r p a₀ c (foot a₀ c i) := by
  have hk₀ := zero_le_one.trans hk
  have hangle : t ≤ 2*K * ang p a₀ c := by
    linarith only [ht, hwide, hcent, mul_le_mul_of_nonneg_left (move_center a a₀ hc) hk₀]
  have he : 0 < ang p a₀ c := pos_of_mul_pos_right (ht.trans_le hangle) (by positivity)
  have hn : len (a₀-c) ≤ 3 := by
    linarith only [tri a₀ a c, unit_dist ha hc, hcent, ht₁,
      mul_le_mul_of_nonneg_right hk (len_nn (a₀-a))]
  obtain ⟨i, hi, hs, hq, ho⟩ := near_foot hn hc he
  have hsm : 20 * miss a₀ p ≤ 60*K * (t*r) := by linarith only [hm]
  refine ⟨i, hi, ?_, hs.trans hsm, hq.trans hsm, ?_⟩
  · apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_left hangle (len_nn (foot a₀ c i - p)),
      mul_le_mul_of_nonneg_left (hs.trans hsm) hk₀]
  · by_cases h : len (a₀-c) ≤ 2
    · exact Or.inl (foot_meets h hi)
    rcases ho with ho | ho
    · exact Or.inl ho
    right
    refine ⟨le_of_not_ge h, ?_⟩
    apply le_of_mul_le_mul_left _ ht
    linarith only [(sq_le_sq₀ ht.le (ht.le.trans hangle)).mpr hangle,
      mul_le_mul_of_nonneg_left (ho.trans hsm) (sq_nonneg K)]

/-- Bounds for one tip measured from the reference tip. -/
private structure Bounds (K t : ℝ) (p a b c p₀ a₀ : Pt) : Prop where
  reg : Regular p a b c
  base : eqOne b p₀
  ref_first : eqOne a₀ p₀
  pos : 0 < t
  small : 2 * (K*t) ≤ 1
  wide : t ≤ K * ang p b c
  center : 16*K * len (a₀-a) ≤ t
  short : 4 * len (p-p₀) ≤ 1
  mode : len (b-a₀) ≤ K*t ∨ 8*K * len (p-p₀) ≤ t
  lower : t * len (p-p₀) ≤ 2*K * miss a₀ p
  upper : miss a₀ p ≤ 3*K * (t * len (p-p₀))
  lift : ∃ i : Bool, Lift K t (len (p-p₀)) p a₀ c (foot a₀ c i)

private theorem get_bounds (hk : 1 ≤ K) (hR : 32*K^2 ≤ R)
    (h : Tip K R rev o q t p a b c) (h₀ : Tip K R rev o q t p₀ a₀ b c₀) :
    Bounds K t p a b c p₀ a₀ := by
  have hk₀ := zero_le_one.trans hk
  have ht := h.wide.1
  have hr : 32*K ≤ R := by nlinarith only [hk, hR]
  have hR₀ : 0 ≤ R := by linarith only [hk, hr]
  have hs : 2 * (K*t) ≤ 1 := by
    linarith only [h.small, mul_le_mul_of_nonneg_right hr ht.le, mul_nonneg hk₀ ht.le]
  have ht₁ : t ≤ 1 := by linarith only [hs, mul_le_mul_of_nonneg_right hk ht.le]
  have hcent : 16*K * len (a₀-a) ≤ t := by
    linarith only [clustered hR₀ h₀.first h.first, mul_le_mul_of_nonneg_right hr (len_nn (a₀-a))]
  obtain ⟨hang, hshort, hrem, hmode⟩ := tip_chord hk hR h h₀
  obtain ⟨_, hbc, hac⟩ := tip_angles hk₀ h
  have hba := (tip_angles hk₀ h₀).1
  obtain ⟨hu, hl⟩ := chord_miss h₀.reg.ib h.reg.ib h₀.reg.ia
  have hd := len_nn (p-p₀)
  have hhi : miss a₀ p ≤ 3*K * (t * len (p-p₀)) := by
    have hcoef : 2 * ang p₀ b a₀ + len (p-p₀) * len (b-a₀) ≤ 3*K*t := by
      have hn := mul_nonneg hd (len_nn (b-a₀))
      linarith only [hang, hrem, hn, mul_le_mul_of_nonneg_right hk hn,
        mul_le_mul_of_nonneg_right hk ht.le]
    linarith only [hu, mul_le_mul_of_nonneg_left hcoef hd]
  refine ⟨h.reg, h₀.reg.ib, h₀.reg.ia, ht, hs, hbc, hcent, hshort, hmode, ?_, hhi,
    get_lift hk ht ht₁ h.reg.ia h.reg.ic hac hcent hhi⟩
  have hl' := hl (by linarith only [hshort])
  linarith only [mul_le_mul_of_nonneg_left hl' hk₀, mul_le_mul_of_nonneg_right hba hd,
    mul_le_mul_of_nonneg_right hrem hd]

private theorem first_close (hL : 120*K^2 + 2 ≤ L) (hR : 2*L^2 ≤ R)
    (hu : Lift K t (len (p₁-p₀)) p₁ a₀ c₁ u) (hd : R * len (p₀-p₁) ≤ r) :
    2*L * len (u-p₀) ≤ r := by
  have hl : 0 ≤ L := by linarith only [hL, sq_nonneg K]
  have hn := len_nn (p₁-p₀)
  have hv : len (u-p₀) ≤ L * len (p₁-p₀) := by
    linarith only [tri u p₁ p₀, hu.near, mul_le_mul_of_nonneg_right hL hn, hn]
  rw [len_sub p₀ p₁] at hd
  linarith only [mul_le_mul_of_nonneg_left hv hl, hd, mul_le_mul_of_nonneg_right hR hn]

/-- The first foot is close to the reference point, so its miss from the original
    first circle has scale `t * len (p-p₀)` by the bilinear swap estimate. -/
private theorem first_miss (hk : 1 ≤ K) (h : Bounds K t p a b c p₀ a₀)
    (hu : eqOne a₀ u) (hd : len (u-p₀) ≤ len (p-p₀)) :
    t * len (p-p₀) ≤ 4*K * miss a u ∧ miss a u ≤ 4*K * (t * len (p-p₀)) := by
  have hk₀ := zero_le_one.trans hk
  have hlen := len_nn (p-p₀)
  have htri : len (u-p) ≤ 2 * len (p-p₀) := by
    linarith only [tri u p₀ p, hd, len_sub p₀ p]
  have he : 4*K * (2 * (len (u-p) * len (a₀-a))) ≤ t * len (p-p₀) := by
    linarith only [mul_le_mul_of_nonneg_right h.center hlen,
      mul_le_mul_of_nonneg_right htri (mul_nonneg hk₀ (len_nn (a₀-a)))]
  obtain ⟨hu₁, hu₂⟩ := abs_sub_le_iff.mp (swap_miss hu h.reg.ia)
  constructor
  · linarith only [h.lower, he, mul_le_mul_of_nonneg_left hu₂ hk₀]
  · have hn := mul_nonneg (len_nn (u-p)) (len_nn (a₀-a))
    linarith only [h.upper, hu₁, he, hn, mul_le_mul_of_nonneg_right hk hn,
      mul_le_mul_of_nonneg_right hk (mul_nonneg h.pos.le hlen)]

variable {v : Pt}

/-- If the change of squared distance to `c` is abnormally small, the quadratic
    term must dominate on the chord about `b`. Thus `b` and `c` are far apart;
    in the reversed mode the chord would have been too short for this. -/
private theorem wide_orbit (hk : 1 ≤ K) (h : Bounds K t p a b c p₀ a₀)
    (hr : 0 < len (p-p₀)) (hm : 2 * miss c p₀ ≤ len (p-p₀) * ang p b c) :
    1 ≤ 2 * len (a₀-c) ∧ t ≤ 4*K * len (p-p₀) := by
  have hk₀ := zero_le_one.trans hk
  have hl := (chord_miss h.reg.ib h.base h.reg.ic).2
  rw [len_sub p₀ p] at hl
  have hD : ang p b c ≤ 2 * len (p-p₀) * len (b-c) := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hm, hl (by linarith only [h.short])]
  have ht : t ≤ 4*K * len (p-p₀) := by
    linarith only [h.wide, mul_le_mul_of_nonneg_left hD hk₀,
      mul_le_mul_of_nonneg_left (unit_dist h.reg.ib h.reg.ic) (mul_nonneg hk₀ hr.le)]
  have hb : 0 < len (b-c) := by
    have ha := pos_of_mul_pos_right (h.pos.trans_le h.wide) hk₀
    exact pos_of_mul_pos_right (ha.trans_le hD) (by positivity)
  have hopp : len (b+c-2•p) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [ang_prod h.reg.ib h.reg.ic, hD, mul_le_mul_of_nonneg_right h.short hb.le]
  have hbc : 1 ≤ len (b-c) := by
    nlinarith only [chord h.reg.ib h.reg.ic, hopp, hb, len_nn (b+c-2•p)]
  refine ⟨?_, ht⟩
  rcases h.mode with hnear | hrev
  · linarith only [hbc, tri b a₀ c, hnear, h.small]
  · linarith only [hrev, ht, h.pos]

/-- If the second foot `v` nearly coincides with `p₀`, its displacement from `p`
    controls the entire chord. Use both bounds for this displacement to estimate
    the angle term and the quadratic term on the much smaller chord `v` to `p₀`. -/
private theorem small_miss (hk : 1 ≤ K) (h : Bounds K t p a b c p₀ a₀)
    (hr : 0 < len (p-p₀)) (hv : Lift K t (len (p-p₀)) p a₀ c v) (hc : eqOne c v)
    (hw : 1200*K^2 * len (v-p₀) ≤ len (p-p₀)) (hd : len (p-p₀) ≤ 2 * len (v-p)) :
    2 * miss c p₀ ≤ len (p-p₀) * ang p b c := by
  have hk₀ := zero_le_one.trans hk
  have hw₀ := len_nn (v-p₀)
  have hw' : len (v-p₀) ≤ len (v-p) := by
    have hk₂ : 2 ≤ 1200*K^2 := by nlinarith only [hk]
    linarith only [hd, hw, mul_le_mul_of_nonneg_right hk₂ hw₀]
  have hd₀ : 0 < len (v-p) := by linarith only [hr, hd]
  have hcoef : 2 * ang v a₀ c + len (v-p₀) * len (a₀-c) ≤ 600*K*t := by
    apply le_of_mul_le_mul_left _ hd₀
    linarith only [mul_le_mul_of_nonneg_left (move_point v p a₀ c) hd₀.le,
      mul_le_mul_of_nonneg_right hw' (mul_nonneg hd₀.le (len_nn (a₀-c))),
      hv.slope, hv.square, mul_le_mul_of_nonneg_right hd (mul_nonneg hk₀ h.pos.le)]
  have hm := (chord_miss hv.first h.ref_first hc).1
  rw [len_sub p₀ v] at hm
  linarith only [hm, mul_le_mul_of_nonneg_left hcoef hw₀,
    mul_le_mul_of_nonneg_right h.wide (mul_nonneg hk₀ hw₀),
    mul_le_mul_of_nonneg_right hw (show 0 ≤ ang p b c from abs_nonneg _)]

/-- Failure to separate the second foot forces the original chord and `t` to
    be comparable. This includes the case of a clipped second foot. -/
private theorem close_scales (hk : 1 ≤ K) (h : Bounds K t p a b c p₀ a₀)
    (hr : 0 < len (p-p₀)) (hv : Lift K t (len (p-p₀)) p a₀ c v)
    (hw : 1200*K^2 * len (v-p₀) ≤ len (p-p₀)) :
    len (p-p₀) ≤ 480*K*t ∧ t ≤ 240*K^3 * len (p-p₀) := by
  have hd : len (p-p₀) ≤ 2 * len (v-p) := by
    have hk₂ : 2 ≤ 1200*K^2 := by nlinarith only [hk]
    linarith only [tri p v p₀, len_sub p v, hw, mul_le_mul_of_nonneg_right hk₂ (len_nn (v-p₀))]
  have hboth : 1 ≤ 2 * len (a₀-c) ∧ t ≤ 240*K^3 * len (p-p₀) := by
    rcases hv.other with hc | ⟨hn, ht⟩
    · obtain ⟨hn, ht⟩ := wide_orbit hk h hr (small_miss hk h hr hv hc hw hd)
      have hk₂ : K ≤ K^2 := by nlinarith only [hk]
      have hk₃ : K^2 ≤ K^3 := pow_le_pow_right₀ hk (by decide)
      exact ⟨hn, ht.trans (mul_le_mul_of_nonneg_right (by linarith only [hk, hk₂, hk₃]) hr.le)⟩
    · exact ⟨by linarith only [hn], ht⟩
  refine ⟨?_, hboth.2⟩
  have hs := (sq_le_sq₀ hr.le (hr.le.trans hd)).mpr hd
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_right hs (len_nn (a₀-c)), hv.square,
    mul_le_mul_of_nonneg_right hboth.1 (sq_nonneg (len (p-p₀)))]

private theorem cmp_scales {x y : ℝ} (hk : 1 ≤ K) (hL : 4*K ≤ L) (hR : 2*L^2 ≤ R)
    (ht : 0 < t) (hr : 0 < r) (hx : t*r ≤ 4*K*x ∧ x ≤ 4*K*(t*r))
    (h₁ : r ≤ 2*L*y) (h₂ : y ≤ L*r) : cmp R x (t*y) := by
  have hk₀ := zero_le_one.trans hk
  have hl : 0 ≤ L := by linarith only [hL, hk]
  have hy := pos_of_mul_pos_right (hr.trans_le h₁) (by positivity)
  have hx₀ := pos_of_mul_pos_right ((mul_pos ht hr).trans_le hx.1) (by positivity)
  have hR₁ : 8*K*L ≤ R := by linarith only [hR, mul_le_mul_of_nonneg_right hL hl]
  have hR₂ : 4*K*L ≤ R := by linarith only [hR₁, mul_nonneg hk₀ hl]
  refine ⟨mul_pos ht hy, ?_, ?_⟩
  · linarith only [hx.2, mul_le_mul_of_nonneg_right h₁ (mul_nonneg hk₀ ht.le),
      mul_le_mul_of_nonneg_right hR₁ (mul_nonneg ht.le hy.le)]
  · linarith only [mul_le_mul_of_nonneg_left h₂ ht.le, mul_le_mul_of_nonneg_left hx.1 hl,
      mul_le_mul_of_nonneg_right hR₂ hx₀.le]

private theorem compare_feet (hk : 1 ≤ K) (hL : 1200*K^2 ≤ L) (hC : 240*K^3 ≤ L)
    (hR : 2*L^2 ≤ R) (h : Bounds K t p a b c p₀ a₀) (hr : 0 < len (p-p₀))
    (hu : eqOne a₀ u) (hd : 2*L * len (u-p₀) ≤ len (p-p₀))
    (hv : Lift K t (len (p-p₀)) p a₀ c v) :
    cmp R (miss a u) (t*t) ∨ cmp R (miss a u) (t * len (v-u)) := by
  have hk₂ : K ≤ K^2 := by nlinarith only [hk]
  have hl : 1 ≤ L := by linarith only [hk, hk₂, hL]
  have hd' : len (u-p₀) ≤ len (p-p₀) := by
    linarith only [hd, mul_le_mul_of_nonneg_right hl (len_nn (u-p₀)), len_nn (u-p₀)]
  have hm := first_miss hk h hu hd'
  have hLK : 4*K ≤ L := by linarith only [hk, hk₂, hL]
  by_cases hw : len (p-p₀) ≤ L * len (v-p₀)
  · right
    apply cmp_scales hk hLK hR h.pos hr hm
    · linarith only [hw, hd, mul_le_mul_of_nonneg_left (tri v u p₀) (zero_le_one.trans hl)]
    · have hL' : 120*K^2 + 2 ≤ L := by linarith only [hk, hk₂, hL]
      linarith only [tri v p u, tri p p₀ u, len_sub p₀ u, hv.near, hd',
        mul_le_mul_of_nonneg_right hL' hr.le]
  · left
    have hw' := (mul_le_mul_of_nonneg_right hL (len_nn (v-p₀))).trans (le_of_not_ge hw)
    obtain ⟨h₁, h₂⟩ := close_scales hk h hr hv hw'
    apply cmp_scales hk hLK hR h.pos hr hm
    · have hL' : 480*K ≤ 2*L := by linarith only [hk, hk₂, hL]
      exact h₁.trans (mul_le_mul_of_nonneg_right hL' h.pos.le)
    · exact h₂.trans (mul_le_mul_of_nonneg_right hC hr.le)

end CompareFan
open CompareFan

theorem fan_param (K : ℝ) (hk : 1 ≤ K) : ∃ R : ℝ, 1 ≤ R ∧
  ∀ {rev : Bool} {o q : Pt} {t : ℝ} {p a b c p₀ a₀ c₀ p₁ a₁ c₁ : Pt},
    Tip K R rev o q t p a b c → Tip K R rev o q t p₀ a₀ b c₀ →
    Tip K R rev o q t p₁ a₁ b c₁ → 0 < len (p-p₀) →
    R * len (p₀-p₁) ≤ len (p-p₀) →
    ∃ i : Bool, let u := foot a₀ c₁ i;
      cmp R (miss a u) (t*t) ∨ ∃ j : Bool, cmp R (miss a u) (t * len (foot a₀ c j - u)) := by
  let L := 1200*K^3
  have hk₂ : K ≤ K^2 := by nlinarith only [hk]
  have hk₃ : K^2 ≤ K^3 := pow_le_pow_right₀ hk (by decide)
  have hL : 1200*K^2 ≤ L := by unfold L; linarith only [hk₃]
  have hC : 240*K^3 ≤ L := by unfold L; linarith only [hk, hk₂, hk₃]
  have hl : 1 ≤ L := by linarith only [hk, hk₂, hL]
  have hR : 32*K^2 ≤ 2*L^2 := by nlinarith only [hL, hl, sq_nonneg K]
  refine ⟨2*L^2, by nlinarith only [hl], ?_⟩
  intro rev o q t p a b c p₀ a₀ c₀ p₁ a₁ c₁ h h₀ h₁ hr hsep
  have hb := get_bounds hk hR h h₀
  obtain ⟨i, hu⟩ := (get_bounds hk hR h₁ h₀).lift
  obtain ⟨j, hv⟩ := hb.lift
  have hL' : 120*K^2 + 2 ≤ L := by linarith only [hk, hk₂, hL]
  have hd := first_close hL' le_rfl hu hsep
  refine ⟨i, ?_⟩
  exact (compare_feet hk hL hC le_rfl hb hr hu.first hd hv).imp_right (fun hj => ⟨j, hj⟩)

end Erdos104.A
