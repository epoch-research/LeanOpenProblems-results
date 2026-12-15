import Submission.M.Base

/-! Uniform local bounds and separation of the three families of chords in the chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Erdos104.M
open Erdos104 D A Cu

namespace ConeAux

variable {K q : ℝ} {d : Draw} {E : System} {e f : Edge} {i : R} {a b p t : Pt}

def pole : Pt := (0,1)

lemma fst_abs (p : Pt) : |p.1| ≤ len p := by
  have h := (len_norm p).1
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact (le_max_left _ _).trans h

lemma snd_abs (p : Pt) : |p.2| ≤ len p := by
  have h := (len_norm p).1
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact (le_max_right _ _).trans h

lemma same (d : Draw) (h : idx e i = idx f i) : u d e i = u d f i := by
  unfold u v; rw [h]

lemma incident (hg : Good d E) (he : e ∈ E) (i : R) : eqOne (u d e i) (d.p e) := by
  have h := hg.reg e he
  fin_cases i
  · exact h.ia
  · exact h.ib
  · exact h.ic

lemma opposite (hx : len (a-pole) ≤ K*q) (hb : near q K true p a b) :
    len (pole+b-2•p) ≤ 2*(K*q) := by
  change len (a+b-2•p) ≤ K*q at hb
  have h := len_add (pole-a) (a+b-2•p)
  rw [show pole-a+(a+b-2•p) = pole+b-2•p by abel, len_sub pole a] at h
  linarith only [h, hx, hb]

lemma chart_bound (hk : 1 ≤ K) (hq : 0 < q) (hp : len p ≤ 1/100)
    (ha : eqOne a p) (hx : len (a-pole) ≤ K*q) : ‖z q p‖ ≤ 2*K := by
  have ho : len (p-pole) ≤ 2 := by
    have h := tri p 0 pole
    rw [sub_zero, len_sub 0, sub_zero, show len pole = 1 by norm_num [pole, len, A.sq]] at h
    linarith only [hp, h]
  have hu : len ((p-a)+(p-pole)) ≤ 4 := by
    apply (len_add _ _).trans
    rw [len_unit ha]; linarith only [ho]
  have hd : 2*p.2-p.1^2-p.2^2 = dot ((p-a)+(p-pole)) (pole-a) := by
    simp only [dot, pole, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    unfold eqOne at ha
    linarith only [ha]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  change max |p.1| |(2*p.2-p.1^2-p.2^2)/(2*q)| ≤ _
  apply max_le
  · linarith only [fst_abs p, hp, hk]
  · rw [hd, abs_div, abs_of_pos (show 0 < 2*q by positivity), div_le_iff₀ (by positivity)]
    apply (dot_le _ _).trans
    rw [len_sub pole a]
    exact (mul_le_mul hu hx (len_nn _) (by norm_num)).trans_eq (by ring)

/-- On a fixed circle the vertical chart coordinate is affine in the squared
error from the midpoint of the center and the pole. -/
lemma midpoint_sq (h : eqOne b p) :
    len (pole+b-2•p)^2 = 4 - 2*(2*p.2-p.1^2-p.2^2) - A.sq (b-pole) := by
  simp only [sq_len, A.sq, pole, two_smul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  unfold eqOne at h
  linarith only [h]

lemma opposite_dist (hk : 1 ≤ K) (hq : 0 < q) (hp : eqOne b p) (ht : eqOne b t)
    (hp' : len (pole+b-2•p) ≤ 2*(K*q)) (ht' : len (pole+b-2•t) ≤ 2*(K*q)) :
    ‖z q p - z q t‖ ≤ 4*K^2*q := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · change |p.1-t.1| ≤ _
    have h₁ := abs_le.mp ((fst_abs _).trans hp')
    have h₂ := abs_le.mp ((fst_abs _).trans ht')
    simp only [two_smul, Prod.fst_sub, Prod.fst_add] at h₁ h₂
    have hK : K*q ≤ K^2*q := mul_le_mul_of_nonneg_right (by nlinarith only [hk]) hq.le
    apply abs_le.mpr
    constructor <;> linarith only [h₁, h₂, hK]
  · change |(2*p.2-p.1^2-p.2^2)/(2*q) - (2*t.2-t.1^2-t.2^2)/(2*q)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos (show 0 < 2*q by positivity), div_le_iff₀ (by positivity)]
    have h₁ := pow_le_pow_left₀ (len_nn _) hp' 2
    have h₂ := pow_le_pow_left₀ (len_nn _) ht' 2
    apply abs_le.mpr
    constructor <;> nlinarith only [midpoint_sq hp, midpoint_sq ht, h₁, h₂,
      sq_nonneg (len (pole+b-2•p)), sq_nonneg (len (pole+b-2•t))]

end ConeAux

open ConeAux in
theorem local_all {K : ℝ} (hk : 1 ≤ K) : ∃ L : ℝ, 1 ≤ L ∧
    ∀ {q d E}, Good d E → Rough K q d E →
      Local L E (z q ∘ d.p) ∧ ((∃ i, Axis d E q K i true) → Local (L*q) E (z q ∘ d.p)) := by
  refine ⟨4*K^2, by nlinarith only [hk], ?_⟩
  intro q d E hg hr
  constructor
  · have bound (e : Edge) (he : e ∈ E) :=
      chart_bound hk hr.pos (hr.small e he) (hg.reg e he).ia (hr.left e he)
    refine ⟨0, ?_⟩
    intro e he f hf _
    simp only [Function.comp_apply]
    apply (norm_sub_le _ _).trans
    nlinarith only [bound e he, bound f hf, hk]
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    intro e he f hf h
    have hf₁ := incident hg hf i
    have hf₂ := opposite (hr.left f hf) (hi f hf)
    rw [← same d h] at hf₁ hf₂
    exact opposite_dist hk hr.pos (incident hg he i) hf₁ (opposite (hr.left e he) (hi e he)) hf₂

namespace ConeAux

variable {K q ε σ : ℝ} {d : Draw} {E : System} {e : Edge} {i j : R} {a b p t x y X Y : Pt}

/-- At least one center of each pair looks approximately parallel or antiparallel
to the pole from the point of incidence. -/
def Polar (K q : ℝ) (p a : Pt) :=
  len (a-pole) ≤ 2*(K*q) ∨ len (pole+a-2•p) ≤ 2*(K*q)

lemma pair_polar (hr : Rough K q d E) (he : e ∈ E) (h : i ≠ j) :
    Polar K q (d.p e) (u d e i) ∨ Polar K q (d.p e) (u d e j) := by
  have hx : len (d.x e-pole) ≤ K*q := hr.left e he
  have ok (l : R) (hl : l ≠ 2) : Polar K q (d.p e) (u d e l) := by
    fin_cases l
    · have h0 := len_nn (d.x e-pole)
      exact Or.inl (show len (d.x e-pole) ≤ 2*(K*q) by linarith only [hx, h0])
    · obtain ⟨b, hb⟩ := hr.pair e he
      cases b
      · change len (d.x e-d.y e) ≤ K*q at hb
        have ht := tri (d.y e) (d.x e) pole
        rw [len_sub (d.y e) (d.x e)] at ht
        exact Or.inl (show len (d.y e-pole) ≤ 2*(K*q) by linarith only [hx, ht, hb])
      · exact Or.inr (opposite hx hb)
    · exact (hl rfl).elim
  by_cases hi : i = 2
  · exact Or.inr (ok j (fun hj => h (hi.trans hj.symm)))
  · exact Or.inl (ok i hi)

lemma gap_ang (d : Draw) (e : Edge) (h : i ≠ j) :
    d.g e ≤ ang (d.p e) (u d e i) (u d e j) := by
  have xy : d.g e ≤ ang (d.p e) (d.x e) (d.y e) := min_le_left _ _
  have yz : d.g e ≤ ang (d.p e) (d.y e) (d.z e) := (min_le_right _ _).trans (min_le_left _ _)
  have zx : d.g e ≤ ang (d.p e) (d.z e) (d.x e) := (min_le_right _ _).trans (min_le_right _ _)
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact xy
  · exact zx.trans_eq (ang_symm _ _ _)
  · exact xy.trans_eq (ang_symm _ _ _)
  · exact (h rfl).elim
  · exact yz
  · exact zx
  · exact yz.trans_eq (ang_symm _ _ _)
  · exact (h rfl).elim

lemma w_bound (hc : Polar K q p a) (hb : eqOne b p) :
    |w b p| ≤ ang p a b + 2*(K*q) := by
  have H (v : Pt) (hv : len v ≤ 2*(K*q)) :
      |det (p-a) (p-b) + det v (p-b)| ≤ ang p a b + 2*(K*q) := by
    apply (abs_add_le _ _).trans
    refine add_le_add le_rfl ((det_le _ _).trans ?_)
    rw [len_unit hb, mul_one]; exact hv
  rcases hc with h|h
  · rw [show w b p = det (p-a) (p-b) + det (a-pole) (p-b) by
      simp only [w, pole, det, Prod.fst_sub, Prod.snd_sub]; ring]
    exact H _ h
  · rw [show w b p = -(det (p-a) (p-b) + det (pole+a-2•p) (p-b)) by
      simp only [w, pole, det, two_smul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring, abs_neg]
    exact H _ h

/-- Normalize the tangent by `max 1 (|w|/q)`, with the `q` cleared. -/
def denom (q : ℝ) (a p : Pt) := max q |w a p|

def dir (q : ℝ) (a p : Pt) : Pt := (q*(a.2-p.2)/denom q a p, w a p/denom q a p)

lemma denom_pos (hq : 0 < q) (a p : Pt) : 0 < denom q a p := hq.trans_le (le_max_left _ _)

lemma dir_norm (hq : 0 < q) (ha : eqOne a p) : ‖dir q a p‖ ≤ 1 := by
  have hd := denom_pos hq a p
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · change |q*(a.2-p.2)/denom q a p| ≤ 1
    rw [abs_div, abs_of_pos hd, div_le_one hd, abs_mul, abs_of_pos hq]
    have hy : |a.2-p.2| ≤ 1 := (snd_abs (a-p)).trans_eq ((len_sub _ _).trans (len_unit ha))
    exact (mul_le_of_le_one_right hq.le hy).trans (le_max_left _ _)
  · change |w a p/denom q a p| ≤ 1
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    exact le_max_right _ _

lemma tang_rescale (hq : 0 < q) (a p : Pt) :
    tang q a p = (denom q a p / q) • dir q a p := by
  have hd := denom_pos hq a p
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dir, tang] <;> field_simp

lemma dir_det (hq : 0 < q) (hp : len p ≤ 1/100) (a b : Pt) :
    |det (dir q a p) (dir q b p)| = q*(1-p.2)*ang p a b / (denom q a p * denom q b p) := by
  have h0 : 0 ≤ 1 - p.2 := by linarith only [hp, snd_abs p, le_abs_self p.2]
  have h : det (dir q a p) (dir q b p) =
      q*(1-p.2)*det (p-a) (p-b) / (denom q a p * denom q b p) := by
    simp only [dir, det, Prod.fst_sub, Prod.snd_sub, div_eq_mul_inv, mul_inv, w]
    ring
  rw [h, abs_div, abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg h0,
    abs_of_pos (mul_pos (denom_pos hq a p) (denom_pos hq b p))]
  rfl

/-- Even if the second tangent needs a large rescaling, its determinant
with the first increases proportionately. -/
lemma denom_prod (hk : 1 ≤ K) (hq : 0 < q) (ha : eqOne a p) (hb : eqOne b p)
    (hw : q ≤ K*ang p a b) (hc : Polar K q p a) :
    denom q a p * denom q b p ≤ 2*(K*q) * ((1+2*K^2)*ang p a b) := by
  have hk' := zero_lt_one.trans_le hk
  have hq' : q ≤ 2*(K*q) := by nlinarith only [hk, hq]
  have ha' : denom q a p ≤ 2*(K*q) := by
    have h := w_bound hc ha
    rw [show ang p a a = 0 by simp [ang, det, mul_comm], zero_add] at h
    exact max_le hq' h
  have hb' : denom q b p ≤ ang p a b + 2*(K*q) :=
    max_le (hq'.trans (le_add_of_nonneg_left (abs_nonneg _))) (w_bound hc hb)
  apply mul_le_mul ha' _ (denom_pos hq _ _).le (by positivity)
  apply hb'.trans
  linarith only [mul_le_mul_of_nonneg_left hw hk'.le]

def sep (K : ℝ) := 1 / (4*K*(1+2*K^2))

lemma sep_pos (hk : 1 ≤ K) : 0 < sep K := by
  have := zero_lt_one.trans_le hk
  unfold sep; positivity

lemma apart (hk : 1 ≤ K) (hg : Good d E) (hr : Rough K q d E) (he : e ∈ E) (h : i ≠ j) :
    sep K ≤ |det (dir q (u d e i) (d.p e)) (dir q (u d e j) (d.p e))| := by
  let p := d.p e
  let a := u d e i
  let b := u d e j
  have hk' := zero_lt_one.trans_le hk
  have hp : len p ≤ 1/100 := hr.small e he
  have ha : eqOne a p := incident hg he i
  have hb : eqOne b p := incident hg he j
  have hy : 1/2 ≤ 1-p.2 := by linarith only [hp, snd_abs p, le_abs_self p.2]
  have hw : q ≤ K*ang p a b := (hr.wide e he).trans
    (mul_le_mul_of_nonneg_left (gap_ang d e h) hk'.le)
  have hm : denom q a p * denom q b p ≤ 2*(K*q) * ((1+2*K^2)*ang p a b) := by
    rcases pair_polar hr he h with hc|hc
    · exact denom_prod hk hr.pos ha hb hw hc
    · rw [mul_comm, ang_symm]
      rw [ang_symm] at hw
      exact denom_prod hk hr.pos hb ha hw hc
  change sep K ≤ |det (dir q a p) (dir q b p)|
  rw [dir_det hr.pos hp, sep, div_le_div_iff₀ (by positivity)
    (mul_pos (denom_pos hr.pos a p) (denom_pos hr.pos b p)), one_mul]
  apply hm.trans
  calc
    _ = q*(1/2)*ang p a b * (4*K*(1+2*K^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy hr.pos.le) (abs_nonneg _)) (by positivity)

/-- The sum of the two tangents is parallel to the chord: before dividing
by `2*q` the determinant factors through the difference of squared radii. -/
lemma chord_parallel (hq : 0 < q) (hp : eqOne a p) (ht : eqOne a t) :
    det (z q p-z q t) (tang q a p+tang q a t) = 0 := by
  have h : det (z q p-z q t) (tang q a p+tang q a t) =
      (2-p.2-t.2)*(A.sq (p-a)-A.sq (t-a))/(2*q) := by
    simp only [z, tang, det, w, A.sq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    field_simp
    ring
  change A.sq (p-a) = 1 at hp
  change A.sq (t-a) = 1 at ht
  rw [h, hp, ht, sub_self, mul_zero, zero_div]

/-- A positive combination retains the norm and bin bounds upon division
by the sum of its coefficients. -/
lemma blend {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hx' : ‖x-a‖ ≤ ε) (hy' : ‖y-a‖ ≤ ε) (h : det X (s • x + r • y) = 0) :
    ∃ c : Pt, ‖c‖ ≤ 1 ∧ ‖c-a‖ ≤ ε ∧ det X c = 0 := by
  let c := (s/(s+r)) • x + (r/(s+r)) • y
  have hsum : s/(s+r) + r/(s+r) = 1 := by rw [← add_div, div_self (add_pos hs hr).ne']
  have ball {b : Pt} {D : ℝ} (hx : ‖x-b‖ ≤ D) (hy : ‖y-b‖ ≤ D) : ‖c-b‖ ≤ D := by
    rw [← dist_eq_norm, ← Metric.mem_closedBall] at hx hy ⊢
    exact convex_closedBall b D hx hy (by positivity) (by positivity) hsum
  refine ⟨c, ?_, ball hx' hy', ?_⟩
  · simpa only [sub_zero] using ball (b := 0) (D := 1) (by simpa using hx) (by simpa using hy)
  · have mul (k : ℝ) (z : Pt) : det X (k • z) = k * det X z := by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    simp only [c, div_eq_inv_mul, mul_smul, ← smul_add]
    rw [mul, h, mul_zero]

lemma det_norm (x y : Pt) : |det x y| ≤ 4 * ‖x‖ * ‖y‖ := by
  apply (det_le x y).trans
  exact (mul_le_mul (len_norm x).2 (len_norm y).2 (len_nn _) (by positivity)).trans_eq (by ring)

lemma det_close (h : σ ≤ |det a b|) (ha : ‖a‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hx' : ‖x-a‖ ≤ σ/16) (hy' : ‖y-b‖ ≤ σ/16) : σ/2 ≤ |det x y| := by
  have eq : det x y - det a b = det (x-a) y + det a (y-b) := by
    simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
  have h₁ : |det (x-a) y| ≤ 4*(σ/16) := by
    apply (det_norm _ _).trans
    exact (mul_le_of_le_one_right (by positivity) hy).trans
      (mul_le_mul_of_nonneg_left hx' (by norm_num))
  have h₂ : |det a (y-b)| ≤ 4*(σ/16) := by
    apply (det_norm _ _).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hy') (by norm_num)
  have h₃ := abs_sub_abs_le_abs_sub (det a b) (det x y)
  rw [abs_sub_comm, eq] at h₃
  linarith only [h, h₁, h₂, h₃, abs_add_le (det (x-a) y) (det a (y-b))]

/-- Determinant elimination against the second chord. -/
lemma spread_bound (hs : 0 < σ) (hd : σ/2 ≤ |det x y|) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hX : det X x = 0) (hY : det Y y = 0) : ‖X‖ ≤ 8 / σ * ‖X-Y‖ := by
  have he : det x y • X = det (X-Y) y • x := by
    calc
      _ = det X y • x - det X x • y := by
        apply Prod.ext <;> simp only [det, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
          Prod.snd_sub, smul_eq_mul] <;> ring
      _ = _ := by
        rw [show det (X-Y) y = det X y - det Y y by
          simp only [det, Prod.fst_sub, Prod.snd_sub]; ring, hX, hY, sub_zero, zero_smul, sub_zero]
  have h : σ/2 * ‖X‖ ≤ 4*‖X-Y‖ := calc
    _ ≤ |det x y| * ‖X‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = ‖det x y • X‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖det (X-Y) y • x‖ := by rw [he]
    _ ≤ |det (X-Y) y| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hx
    _ ≤ 4*‖X-Y‖ := (det_norm _ _).trans (mul_le_of_le_one_right (by positivity) hy)
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith only [h]

/-- Bin the three directions using the compact planar coloring from `A`. -/
lemma bins (hε : 0 < ε) : ∃ J : ℕ, ∃ c : (R → Pt) → Fin J,
    ∀ x y, (∀ i, ‖x i‖ ≤ 1) → (∀ i, ‖y i‖ ≤ 1) → c x = c y → ∀ i, ‖x i-y i‖ ≤ ε := by
  classical
  obtain ⟨s,hs,c,hc⟩ := A.ClusterAux.colors hε
  let := hs.fintype
  let e := Fintype.equivFin (R → s)
  refine ⟨_, fun x => e (c ∘ x), ?_⟩
  intro x y hx hy he i
  have eq : c (x i) = c (y i) := congrFun (e.injective he) i
  have bound {v : Pt} (hv : ‖v‖ ≤ 1) : len (v-0) ≤ 4 := by
    rw [sub_zero]; linarith only [(len_norm v).2, hv]
  apply (len_norm _).1.trans
  exact hc (bound (hx i)) (bound (hy i)) (by simpa using eq)

lemma chord_dir (hq : 0 < q) (hp : eqOne a p) (ht : eqOne a t)
    (hp' : ‖dir q a p-b‖ ≤ ε) (ht' : ‖dir q a t-b‖ ≤ ε) :
    ∃ c : Pt, ‖c‖ ≤ 1 ∧ ‖c-b‖ ≤ ε ∧ det (z q p-z q t) c = 0 := by
  have h := chord_parallel hq hp ht
  rw [tang_rescale hq a p, tang_rescale hq a t] at h
  exact blend (div_pos (denom_pos hq a p) hq) (div_pos (denom_pos hq a t) hq)
    (dir_norm hq hp) (dir_norm hq ht) hp' ht' h

end ConeAux

open ConeAux in
theorem cone {K : ℝ} (hk : 1 ≤ K) : ∃ (J : ℕ) (L : ℝ), 1 ≤ L ∧
    ∀ {q d E}, Good d E → Rough K q d E → ∃ c : Edge → Fin J,
      ∀ F ⊆ E, (∀ e ∈ F, ∀ f ∈ F, c e = c f) → Spread L F (z q ∘ d.p) := by
  have hσ := sep_pos hk
  obtain ⟨J, c, hc⟩ := bins (show 0 < sep K/16 by positivity)
  refine ⟨J, max 1 (8 / sep K), le_max_left _ _, ?_⟩
  intro q d E hg hr
  let T (e : Edge) (i : R) := dir q (u d e i) (d.p e)
  have hu (e : Edge) (he : e ∈ E) (i : R) : ‖T e i‖ ≤ 1 := dir_norm hr.pos (incident hg he i)
  refine ⟨c ∘ T, ?_⟩
  intro F hF hmono i j hij e he f hf g hg' h hh hei hfj
  -- Use the tangent triple of e as the common reference for both chords.
  have close (s : Edge) (hs : s ∈ F) (l : R) : ‖T s l - T e l‖ ≤ sep K/16 :=
    hc _ _ (hu s (hF hs)) (hu e (hF he)) (hmono s hs e he) l
  have chord (s : Edge) (hs : s ∈ F) (t : Edge) (ht : t ∈ F) (l : R)
      (hl : idx s l = idx t l) : ∃ V : Pt, ‖V‖ ≤ 1 ∧ ‖V - T e l‖ ≤ sep K/16 ∧
        det (z q (d.p s)-z q (d.p t)) V = 0 := by
    have ht₁ := incident hg (hF ht) l
    have ht₂ := close t ht l
    change ‖dir q (u d t l) (d.p t) - T e l‖ ≤ _ at ht₂
    rw [← same d hl] at ht₁ ht₂
    exact chord_dir hr.pos (incident hg (hF hs) l) ht₁ (close s hs l) ht₂
  obtain ⟨x, hx, hx', hX⟩ := chord e he g hg' i hei
  obtain ⟨y, hy, hy', hY⟩ := chord f hf h hh j hfj
  have hd := det_close (apart hk hg hr (hF he) hij) (hu e (hF he) i) hy hx' hy'
  have hs := spread_bound hσ hd hx hy hX hY
  rw [show z q (d.p e)-z q (d.p g)-(z q (d.p f)-z q (d.p h)) =
      z q (d.p e)-z q (d.p f)-(z q (d.p g)-z q (d.p h)) by abel] at hs
  exact hs.trans (mul_le_mul (le_max_right _ _) (norm_sub_le _ _) (norm_nonneg _) (by positivity))

end Erdos104.M
