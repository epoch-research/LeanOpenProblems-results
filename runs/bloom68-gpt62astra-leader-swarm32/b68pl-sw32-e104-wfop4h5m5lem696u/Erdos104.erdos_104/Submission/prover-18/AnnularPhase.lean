import FormalConjecturesUtil

/-! A rational-function phase test on complex annuli. At a radius avoiding factor
moduli by a large multiplicative margin, a polynomial is uniformly close, in relative
value, to a single rotating monomial. -/

namespace Erdos104.AnnularPhase

noncomputable section
open Complex

/-- A tested radius `t` is `m`-separated from the modulus of the given factor. -/
def Clean (m t : ℝ) (z : ℂ) := m*‖z‖ ≤ t ∨ m*t ≤ ‖z‖

def vprod (s : Multiset ℂ) (w : ℂ) := (s.map (w - ·)).prod

def inside (s : Multiset ℂ) (t : ℝ) := s.countP (fun z => ‖z‖ < t)

def tailC (s : Multiset ℂ) (t : ℝ) := (s.map fun z => if ‖z‖ < t then 1 else -z).prod

def mono (s : Multiset ℂ) (t : ℝ) (w : ℂ) := tailC s t * w^(inside s t)

private def approx (z : ℂ) (t : ℝ) (w : ℂ) := if ‖z‖ < t then w else -z

private lemma mono_cons (z : ℂ) (s : Multiset ℂ) (t : ℝ) (w : ℂ) :
    mono (z ::ₘ s) t w = approx z t w * mono s t w := by
  by_cases h : ‖z‖ < t <;> simp [mono, approx, tailC, inside,h,pow_succ] <;> ring

private lemma approx_ne (t : ℝ) (ht : 0 < t) (z w : ℂ) (hw : w ≠ 0) : approx z t w ≠ 0 := by
  unfold approx
  split_ifs with hz
  · exact hw
  · apply neg_ne_zero.mpr
    intro h; simp [h,ht] at hz

lemma tailC_ne {t : ℝ} (ht : 0 < t) (s : Multiset ℂ) : tailC s t ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [tailC]
  | cons z s ih =>
    rw [tailC, Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (approx_ne t ht z 1 one_ne_zero) ih

private lemma approx_err {m t : ℝ} (hm : 1 < m) (ht : 0 < t) (z w : ℂ) (hw : ‖w‖ = t)
    (h : Clean m t z) : ‖(w-z) / approx z t w - 1‖ ≤ 1/m := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hw ▸ ht)
  have ha := approx_ne t ht z w hw0
  rw [div_sub_one ha, norm_div]
  unfold approx
  split_ifs with hz
  · have hsmall : m*‖z‖ ≤ t := h.resolve_right (by nlinarith)
    have H : w-z-w = -z := by ring
    rw [H,norm_neg,hw,div_le_div_iff₀ ht (by linarith : 0 < m)]
    linarith
  · have hlarge : m*t ≤ ‖z‖ := h.resolve_left (by push Not at hz; nlinarith)
    have H : w-z-(-z) = w := by ring
    rw [H,norm_neg,hw,div_le_div_iff₀ (by linarith : 0 < ‖z‖) (by linarith : 0 < m)]
    linarith

private lemma ratio_prod_err (x y : ℂ) {ε b : ℝ} (hx : ‖x-1‖ ≤ ε) (hε : ε ≤ 1)
    (hy : ‖y-1‖ ≤ b) : ‖x*y-1‖ ≤ ε+2*b := by
  have h2 := norm_sub_norm_le x (1:ℂ)
  simp only [norm_one] at h2
  have H : x*y-1 = (x-1)+x*(y-1) := by ring
  rw [H]
  calc
    _ ≤ ‖x-1‖+‖x*(y-1)‖ := norm_add_le ..
    _ ≤ ε + 2*b := by rw [norm_mul]; gcongr; linarith

/-- Relative error of the rotating monomial on a clean circle. -/
lemma approx_vprod {m t : ℝ} (hm : 1 < m) (ht : 0 < t) (s : Multiset ℂ)
    (h : ∀ z∈s, Clean m t z) (w : ℂ) (hw : ‖w‖=t) :
    ‖vprod s w / mono s t w - 1‖ ≤ ((2:ℝ)^s.card - 1)/m := by
  induction s using Multiset.induction_on with
  | empty => simp [vprod,mono,tailC,inside]
  | cons z s ih =>
    have hz := approx_err hm ht z w hw (h z (by simp))
    have hs := ih (fun x hx => h x (by simp [hx]))
    rw [mono_cons]
    rw [vprod, Multiset.map_cons, Multiset.prod_cons]
    rw [mul_div_mul_comm]
    have he : 1/m ≤ 1 := (div_le_one (by linarith)).mpr hm.le
    refine (ratio_prod_err _ _ hz he hs).trans ?_
    rw [Multiset.card_cons,pow_succ]; ring_nf; rfl

/-- Factored rational difference of two scores in centered coordinates. -/
structure Factors where
  c : ℂ
  hc : c ≠ 0
  zeros : Multiset ℂ
  poles : Multiset ℂ

namespace Factors
variable (f : Factors)

def val (w : ℂ) := f.c*vprod f.zeros w/vprod f.poles w

def phaseC (t : ℝ) := f.c * tailC f.zeros t / tailC f.poles t

def wind (t : ℝ) : ℤ := (inside f.zeros t : ℤ) - inside f.poles t

def model (t : ℝ) (w : ℂ) := f.phaseC t * w^(f.wind t)

lemma phaseC_ne {t : ℝ} (ht : 0 < t) : f.phaseC t ≠ 0 :=
  div_ne_zero (mul_ne_zero f.hc (tailC_ne ht _)) (tailC_ne ht _)

lemma model_prod (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    f.model t w = f.c * mono f.zeros t w / mono f.poles t w := by
  simp only [model, phaseC, wind, zpow_sub₀ hw,zpow_natCast, mono]
  ring

private lemma quotient_err (u v : ℂ) (hu : ‖u-1‖ ≤ 1/100) (hv : ‖v-1‖ ≤ 1/100) :
    ‖u/v-1‖ ≤ 1/32 := by
  have hg := norm_sub_norm_le (1:ℂ) v
  rw [norm_one,norm_sub_rev] at hg
  have hvp : 31/32 < ‖v‖ := by linarith
  rw [div_sub_one (norm_pos_iff.mp (by linarith : 0 < ‖v‖)),norm_div,
    div_le_iff₀ (by linarith)]
  calc
    ‖u-v‖ ≤ ‖u-1‖ + ‖1-v‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ (1/32)*‖v‖ := by rw [norm_sub_rev (1:ℂ) v]; linarith

/-- Simultaneous relative approximation for a quotient, allowing poles on either side. -/
lemma model_err {D : ℕ} {m t : ℝ} (hm : 100*2^D ≤ m) (ht : 0 < t)
    (hD : f.zeros.card ≤ D ∧ f.poles.card ≤ D) (h : ∀ z∈f.zeros+f.poles, Clean m t z)
    (w : ℂ) (hw : ‖w‖=t) : ‖f.val w / f.model t w - 1‖ ≤ 1/32 := by
  have h1 : (1:ℝ) ≤ 2^D := one_le_pow₀ (by norm_num)
  have hm' : 1 < m := by linarith
  have v (s : Multiset ℂ) (hs : s ≤ f.zeros+f.poles) (hc : s.card ≤ D) :
      ‖vprod s w / mono s t w - 1‖ ≤ 1/100 := by
    refine (approx_vprod hm' ht s (fun z hz => h z (Multiset.mem_of_le hs hz)) w hw).trans ?_
    rw [div_le_div_iff₀ (by linarith : 0 < m) (by norm_num : (0:ℝ)<100)]
    have hp : (2:ℝ)^s.card ≤ 2^D := pow_le_pow_right₀ (by norm_num) hc
    linarith
  have hq := quotient_err _ _ (v f.zeros (by simp) hD.1) (v f.poles (by simp) hD.2)
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw ▸ ht)
  convert hq using 1
  simp only [val,model_prod _ _ hw',div_eq_mul_inv,mul_inv_rev]
  field_simp [f.hc]

/-- Unit direction of the leading coefficient at the test radius. -/
def phase (t : ℝ) (ht : 0 < t) : Circle :=
  ⟨f.phaseC t / (‖f.phaseC t‖ : ℝ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr (phaseC_ne f ht)))⟩

def amp (t : ℝ) := ‖f.phaseC t‖*t^(f.wind t)

lemma amp_pos {t : ℝ} (ht : 0 < t) : 0 < f.amp t :=
  mul_pos (norm_pos_iff.mpr <| f.phaseC_ne ht) (zpow_pos ht _)

lemma model_phase {t : ℝ} (ht : 0 < t) (u : Circle) :
    f.model t (t*u) = (f.amp t : ℂ) * ((f.phase t ht * u^(f.wind t) : Circle) : ℂ) := by
  have hz := norm_ne_zero_iff.mpr (f.phaseC_ne ht)
  change _ = _ * ((f.phase t ht : ℂ) * (u:ℂ)^(f.wind t))
  simp only [model,amp,Complex.ofReal_mul,Complex.ofReal_zpow,mul_zpow,phase]
  change f.phaseC t * (_ * _) = _ * (f.phaseC t / _ * _)
  field_simp [Complex.ofReal_ne_zero.mpr hz]

/-- The normalized value after both rotations is within `1/32` of its model phase. -/
lemma unit_err {D : ℕ} {m t : ℝ} (hm : 100*2^D ≤ m) (ht : 0 < t)
    (hD : f.zeros.card ≤ D ∧ f.poles.card ≤ D) (h : ∀ z∈f.zeros+f.poles, Clean m t z)
    (u v : Circle) :
    ‖(v:ℂ)*f.val (t*u)/(f.amp t : ℂ) - ((v * (f.phase t ht * u^(f.wind t)) : Circle) : ℂ)‖ ≤ 1/32 := by
  let w := f.phase t ht * u^(f.wind t)
  have he := model_err f hm ht hD h (t*u) (by simp [Circle.norm_coe, Real.norm_eq_abs, ht.le])
  have hmodel := f.model_phase ht u
  change _ = _ * (w:ℂ) at hmodel
  rw [hmodel] at he
  have hmagn : (f.amp t : ℂ) ≠ 0 := by exact_mod_cast (f.amp_pos ht).ne'
  calc
    _ = ‖((v*w : Circle):ℂ)*(f.val (t*u)/((f.amp t:ℂ)*(w:ℂ))-1)‖ := by
      congr 1; simp only [Circle.coe_mul]; field_simp; dsimp [w]; ring
    _ = ‖f.val (t*u)/((f.amp t:ℂ)*(w:ℂ))-1‖ := by rw [norm_mul, Circle.norm_coe,one_mul]
    _ ≤ _ := he

end Factors

/-- Three strict coordinate comparisons: two for the inner wedge and one for the
outer left half plane. -/
def Test (a b : ℂ) := |a.im| < a.re ∧ b.re < 0

lemma test_scale {a b : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Test (a/(r:ℂ)) (b/(s:ℂ)) ↔ Test a b := by
  simp only [Test, div_ofReal_im,div_ofReal_re,abs_div,abs_of_pos hr,div_lt_div_iff_of_pos_right hr,
    div_neg_iff,not_lt.mpr hs.le, and_false, false_or, hs, and_true]

private lemma two_coords {u v : ℂ} {η : ℝ} (h : ‖u-v‖ ≤ η) :
    |u.re-v.re| ≤ η ∧ |u.im-v.im| ≤ η :=
  ⟨(Complex.abs_re_le_norm (u-v)).trans h,(Complex.abs_im_le_norm (u-v)).trans h⟩

private lemma incompatible {p : Circle} {x y : ℂ} (hx : ‖x-(p:ℂ)‖ ≤ 1/32)
    (hy : ‖y-(p:ℂ)‖ ≤ 1/32) : ¬Test x y := by
  rintro ⟨hi,ho⟩
  obtain ⟨h1,h2⟩ := two_coords hx
  obtain ⟨h3,_⟩ := two_coords hy
  rw [abs_le] at h1 h2 h3
  have a : x.re > 0 := lt_of_le_of_lt (abs_nonneg _) hi
  have hp : |(p:ℂ).re| ≤ 1/32 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp' : |(p:ℂ).im| ≤ 3/32 := by
    rw [abs_lt] at hi
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h := Complex.norm_le_abs_re_add_abs_im (p:ℂ)
  rw [Circle.norm_coe] at h
  linarith

private lemma compatible {p q : Circle} {x y : ℂ} (hx : ‖x-(p:ℂ)‖ ≤ 1/32)
    (hy : ‖y-(q:ℂ)‖ ≤ 1/32) (hp : ‖(p:ℂ)-1‖ < 1/8) (hq : ‖(q:ℂ)+1‖ < 1/8) : Test x y := by
  obtain ⟨h1,h2⟩ := two_coords hx
  obtain ⟨h3,_⟩ := two_coords hy
  obtain ⟨h4,h5⟩ := two_coords hp.le
  rw [← sub_neg_eq_add] at hq
  obtain ⟨h6,_⟩ := two_coords hq.le
  simp only [Complex.one_re,Complex.one_im, Complex.neg_re,sub_zero,abs_le] at h1 h2 h3 h4 h5 h6
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩, by linarith⟩

/-- For any two different winding integers, a finite menu works for all choices of phases.
Compactness provides the menu without choosing a net size or invoking a probabilistic argument. -/
private lemma menu_pair (k l : ℤ) (hne : k ≠ l) : ∃ s : Finset (Circle×Circle),
    ∀ p q : Circle, ∃ m ∈ s,
      ‖((m.2*(p*m.1^k) : Circle):ℂ)-1‖ < 1/8 ∧
      ‖((m.2*(q*m.1^l) : Circle):ℂ)+1‖ < 1/8 := by
  let U (m : Circle × Circle) : Set (Circle × Circle) := {v |
    ‖((m.2*(v.1*m.1^k) : Circle):ℂ)-1‖ < 1/8 ∧
    ‖((m.2*(v.2*m.1^l) : Circle):ℂ)+1‖ < 1/8}
  have hopen (m) : IsOpen (U m) :=
    (isOpen_lt (f := fun v : Circle × Circle => ‖((m.2*(v.1*m.1^k) : Circle):ℂ)-1‖)
      (by fun_prop) continuous_const).inter (isOpen_lt (f := fun v : Circle × Circle => ‖((m.2*(v.2*m.1^l) : Circle):ℂ)+1‖) (by fun_prop) continuous_const)
  have hcov : Set.univ ⊆ ⋃ m, U m := by
    intro v _
    obtain ⟨x,hx⟩ := Circle.exp_surjective (-(v.1/v.2))
    have hlk : l-k ≠ 0 := sub_ne_zero.mpr hne.symm
    let m := Circle.exp (x/(l-k : ℤ))
    have hg : m^(l-k) = -(v.1/v.2) := by
      rw [← hx, ← Circle.exp_intCast_mul]; congr 1; field_simp [hlk]
    have hg' : v.2*m^l = -(v.1*m^k) := by
      have H := congrArg (fun z => z*(v.2*(m^k))) hg
      simpa [zpow_sub,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H
    apply Set.mem_iUnion.mpr
    refine ⟨(m,(v.1*m^k)⁻¹), ?_⟩
    change _ ∧ _
    dsimp only
    rw [hg']
    norm_num
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcov
  use s
  intro p q
  exact Set.mem_iUnion.mp (hs (Set.mem_univ (p,q))) |>.elim (fun m hm =>
    ⟨m, (Set.mem_iUnion.mp hm).choose, (Set.mem_iUnion.mp hm).choose_spec⟩)

private def menu (k l : ℤ) : Finset (Circle × Circle) :=
  if h : k=l then ∅ else (menu_pair k l h).choose

/-- One fixed list of ray/phase pairs for each complexity bound. -/
def menuD (D : ℕ) : Finset (Circle × Circle) := by
  classical
  exact (Finset.Icc (-(D:ℤ)) D).biUnion fun k => (Finset.Icc (-(D:ℤ)) D).biUnion fun l => menu k l

private lemma mono_inside {s : Multiset ℂ} {t v : ℝ} (h : t ≤ v) : inside s t ≤ inside s v := by
  induction s using Multiset.induction_on with
  | empty => simp [inside]
  | cons z s ih =>
    simp only [inside,Multiset.countP_cons] at *
    split_ifs with ht hv <;> first | omega | exact False.elim (hv (ht.trans_le h))

private lemma strict_inside {s : Multiset ℂ} {t v : ℝ} (h : t ≤ v) (z : ℂ) (hz : z ∈ s)
    (hlt : t ≤ ‖z‖) (hgt : ‖z‖ < v) : inside s t < inside s v := by
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem hz
  have H := mono_inside (s := r) h
  simp only [inside,Multiset.countP_cons, not_lt.mpr hlt, if_false,hgt,if_true] at *
  omega

private lemma same_profile (s : Multiset ℂ) (t v : ℝ)
    (h : ∀ z ∈ s, (‖z‖ < t ↔ ‖z‖ < v)) :
    inside s t = inside s v ∧ tailC s t = tailC s v := by
  induction s using Multiset.induction_on with
  | empty => simp [inside,tailC]
  | cons z s ih =>
    have ⟨ih1,ih2⟩ := ih (fun z hz => h z (by simp [hz]))
    simp only [inside,Multiset.countP_cons,tailC,Multiset.map_cons,Multiset.prod_cons] at *
    simp [h z (by simp),ih1,ih2]

namespace Factors
variable (f : Factors)

private lemma wind_mem {D : ℕ} (t : ℝ) (hD : f.zeros.card ≤ D ∧ f.poles.card ≤ D) :
    f.wind t ∈ Finset.Icc (-(D:ℤ)) D := by
  have hm (s : Multiset ℂ) : inside s t ≤ s.card := Multiset.countP_le_card ..
  have := hm f.zeros
  have := hm f.poles
  rw [Finset.mem_Icc,wind]; omega

/-- If the two circles see different windings, some fixed menu entry witnesses strict
dominance. -/
lemma capture_of_wind {D : ℕ} {m t v : ℝ} (hm : 100*2^D ≤ m) (ht : 0 < t) (hv : 0 < v)
    (hD : f.zeros.card ≤ D ∧ f.poles.card ≤ D)
    (h : ∀ z∈f.zeros+f.poles, Clean m t z ∧ Clean m v z) (hw : f.wind t ≠ f.wind v) :
    ∃ p ∈ menuD D, Test ((p.2:ℂ)*f.val (t*p.1)) ((p.2:ℂ)*f.val (v*p.1)) := by
  classical
  obtain ⟨p,hp,hi,ho⟩ := (menu_pair _ _ hw).choose_spec (f.phase t ht) (f.phase v hv)
  refine ⟨p, ?_, ?_⟩
  · simp only [menuD,Finset.mem_biUnion]
    refine ⟨f.wind t, f.wind_mem _ hD, f.wind v, f.wind_mem _ hD, ?_⟩
    simpa [menu,hw] using hp
  · apply (test_scale (f.amp_pos ht) (f.amp_pos hv)).mp
    exact compatible (f.unit_err hm ht hD (fun z hz => (h z hz).1) p.1 p.2)
      (f.unit_err hm hv hD (fun z hz => (h z hz).2) p.1 p.2) hi ho

/-- Conversely, the test can never succeed if **every** factor is either very deep
inside the first circle or very far outside the second. -/
lemma sound {D : ℕ} {m t v : ℝ} (hm : 100*2^D ≤ m) (ht : 0 < t) (htv : t ≤ v)
    (hD : f.zeros.card ≤ D ∧ f.poles.card ≤ D)
    (h : ∀ z∈f.zeros+f.poles, m*‖z‖ ≤ t ∨ m*v ≤ ‖z‖) (p : Circle × Circle) :
    ¬Test ((p.2:ℂ)*f.val (t*p.1)) ((p.2:ℂ)*f.val (v*p.1)) := by
  have h1 : (1:ℝ) ≤ 2^D := one_le_pow₀ (by norm_num)
  have hm1 : 1 < m := by linarith
  have hv := ht.trans_le htv
  have H (z) (hz : z∈f.zeros+f.poles) : (‖z‖ < t ↔ ‖z‖ < v) ∧ Clean m t z ∧ Clean m v z := by
    rcases h z hz with H | H
    · have hzt : ‖z‖ < t := by by_cases h0 : ‖z‖=0 <;> nlinarith [norm_nonneg z]
      exact ⟨iff_of_true hzt (hzt.trans_le htv),Or.inl H,Or.inl (H.trans htv)⟩
    · have hvz : v ≤ ‖z‖ := by nlinarith
      exact ⟨iff_of_false (not_lt.mpr (htv.trans hvz)) (not_lt.mpr hvz),
        Or.inr ((mul_le_mul_of_nonneg_left htv (by linarith)).trans H),Or.inr H⟩
  have ⟨hd,hs⟩ := same_profile f.zeros t v fun z hz => (H z (by simp [hz])).1
  have ⟨hd',hs'⟩ := same_profile f.poles t v fun z hz => (H z (by simp [hz])).1
  have hw : f.wind t = f.wind v := by simp [wind,hd,hd']
  have hc : f.phase t ht = f.phase v hv := by ext; simp [phase,phaseC,hs,hs']
  intro htest
  have he0 := f.unit_err hm ht hD (fun z hz => (H z hz).2.1) p.1 p.2
  have he1 := f.unit_err hm hv hD (fun z hz => (H z hz).2.2) p.1 p.2
  rw [hc,hw] at he0
  exact incompatible he0 he1 ((test_scale (f.amp_pos ht) (f.amp_pos hv)).mpr htest)

/-- A zero between clean radii, with no intervening pole, is captured by the finite
menu. No assumption on the multiplicity or simple-root derivative is needed. -/
lemma hit_of_zero {D : ℕ} {m t v : ℝ} (hm : 100*2^D ≤ m) (ht : 0 < t) (htv : t ≤ v)
    (hD : f.zeros.card ≤ D ∧ f.poles.card ≤ D)
    (h : ∀ z∈f.zeros+f.poles, Clean m t z ∧ Clean m v z)
    (hp : ∀ z∈f.poles, (‖z‖ < t ↔ ‖z‖ < v)) (z : ℂ) (hz : z∈f.zeros) (hi : t ≤ ‖z‖) (ho : ‖z‖ < v) :
    ∃ p ∈ menuD D, Test ((p.2:ℂ)*f.val (t*p.1)) ((p.2:ℂ)*f.val (v*p.1)) := by
  apply f.capture_of_wind hm ht (ht.trans_le htv) hD h
  have Hz := strict_inside htv z hz hi ho
  have Hp := (same_profile f.poles t v hp).1
  simp only [wind,Hp]; omega

end Factors
/-- Guard width and test radius menus, all depending only on the degree bound. -/
def margin (D : ℕ) : ℝ := 100*2^D

def slot (m : ℝ) (i : ℕ) := (m^2)^(i+1)

def expand (D : ℕ) := margin D * slot (margin D) (2*D)

private lemma margin_gt (D : ℕ) : 1 < margin D := by
  have : (1:ℝ) ≤ 2^D := one_le_pow₀ (by norm_num)
  unfold margin; linarith

private lemma slot_gt {m : ℝ} (hm : 1 < m) (i : ℕ) : 1 < slot m i :=
  one_lt_pow₀ (by nlinarith) (by omega)

private lemma slot_mono {m : ℝ} (hm : 1 < m) {i j : ℕ} (h : i ≤ j) : slot m i ≤ slot m j :=
  pow_le_pow_right₀ (by nlinarith) (by omega)

private lemma slot_gap {m : ℝ} (hm : 1 < m) {i j : ℕ} (h : i < j) : m^2 * slot m i ≤ slot m j := by
  have H := slot_mono hm (Nat.succ_le_iff.mpr h)
  rwa [slot,pow_succ', ← slot] at H

private lemma sep_not_dirty_twice {m : ℝ} (hm : 0 < m) {u v : ℝ} (h : m^2*u ≤ v) (z : ℂ) :
    Clean m u z ∨ Clean m v z := by
  by_contra! H
  obtain ⟨h1,h2⟩ := H
  unfold Clean at h1 h2
  push Not at h1 h2
  have := mul_lt_mul_of_pos_left h1.2 hm
  nlinarith [h2.1]

private lemma clean_menu {n : ℕ} (s : Multiset ℂ) (hs : s.card ≤ n) {m : ℝ} (hm : 0 < m)
    (u : Fin (n+1) → ℝ) (hu : ∀ i j, i < j → m^2*u i ≤ u j ∨ m^2*u j ≤ u i) :
    ∃ i, ∀ z∈s, Clean m (u i) z := by
  classical
  by_contra! h
  choose z hz hdirty using h
  let g : Fin (n+1) → s.toFinset := fun i => ⟨z i, by simpa using hz i⟩
  have hf (i j : Fin (n+1)) (hl : i < j) (he : z i = z j) : False := by
    rcases hu i j hl with H | H
    · exact (sep_not_dirty_twice hm H (z j)).elim (fun a => hdirty i (he ▸ a)) (hdirty j)
    · exact (sep_not_dirty_twice hm H (z j)).elim (hdirty j) (fun a => hdirty i (he ▸ a))
  have hg : Function.Injective g := by
    intro i j hij
    have he : z i = z j := congrArg Subtype.val hij
    rcases lt_trichotomy i j with hi | hi | hi
    · exact (hf i j hi he).elim
    · exact hi
    · exact (hf j i hi he.symm).elim
  have H := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin, Fintype.card_coe] at H
  have := s.toFinset_card_le
  omega

/-- One test includes one of the finitely many radii on each side, a ray for evaluating
the two scores, and a phase for the three real comparisons. Choices are independent of
all coefficient data, centers and roots. -/
abbrev Trial (D : ℕ) := Fin (2*D + 1) × Fin (2*D + 1) × Circle × Circle

def trials (D : ℕ) : Finset (Trial D) := Finset.univ ×ˢ (Finset.univ ×ˢ menuD D)

def innerRad {D : ℕ} (i : Fin (2*D+1)) (r : ℝ) := r/slot (margin D) i

def outerRad {D : ℕ} (i : Fin (2*D+1)) (R : ℝ) := R*slot (margin D) i

private lemma rad_bounds {D : ℕ} (i j : Fin (2*D+1)) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    0 < innerRad i r ∧ innerRad i r < r ∧ R < outerRad j R ∧
    margin D * (r/expand D) ≤ innerRad i r ∧ margin D * outerRad j R ≤ R*expand D := by
  let m := margin D
  have hm := margin_gt D
  have hm0 : 0 < margin D := by linarith
  have hs0 i := (slot_gt hm i).trans' (by norm_num : (0:ℝ) < 1)
  have hmax (k : Fin (2*D+1)) := slot_mono hm (show k.val ≤ 2*D by omega)
  have HR : 0 < R := hr.trans_le hR
  refine ⟨div_pos hr (hs0 _),?_,?_,?_,?_⟩
  · exact (div_lt_self hr (slot_gt hm i))
  · exact lt_mul_of_one_lt_right HR (slot_gt hm j)
  · have eq : margin D * (r/expand D) = r / slot (margin D) (2*D) := by
      unfold expand; field_simp
    rw [eq]
    exact div_le_div_of_nonneg_left hr.le (hs0 _) (hmax _)
  · unfold outerRad expand
    rw [← mul_left_comm]; gcongr; apply hmax

namespace Factors
variable (f : Factors)

def runs {D : ℕ} (r R : ℝ) (e : Trial D) : Prop :=
  Test ((e.2.2.2:ℂ)*f.val (innerRad e.1 r*e.2.2.1))
    ((e.2.2.2:ℂ)*f.val (outerRad e.2.1 R*e.2.2.1))

/-- The annular phase test at a **prescribed** zero shell. Clean test radii are found
inside the two bounded menus even when all other roots are arbitrarily ill conditioned. -/
theorem exists_trial {D : ℕ} (hc : f.zeros.card ≤ D ∧ f.poles.card ≤ D)
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hp : ∀ z ∈ f.poles, ‖z‖ ≤ r/expand D ∨ R*expand D ≤ ‖z‖)
    (z : ℂ) (hz : z∈f.zeros) (hiz : r ≤ ‖z‖) (hoz : ‖z‖ ≤ R) :
    ∃ e ∈ trials D, f.runs r R e := by
  have hs : (f.zeros+f.poles).card ≤ 2*D := by rw [Multiset.card_add]; omega
  have hm := margin_gt D
  have hm0 : 0 < margin D := by linarith
  have hs0 i : 0 < slot (margin D) i := (by norm_num : (0:ℝ) < 1).trans (slot_gt hm _)
  obtain ⟨i,hi⟩ := clean_menu _ hs hm0 (fun i => innerRad i r) (by
    intro i j hij
    right
    unfold innerRad
    rw [mul_div_assoc', div_le_div_iff₀ (hs0 _) (hs0 _)]
    have H := mul_le_mul_of_nonneg_right (slot_gap hm hij) hr.le
    linarith)
  obtain ⟨j,hj⟩ := clean_menu _ hs hm0 (fun j => outerRad j R) (by
    intro i j hij
    left
    unfold outerRad
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (slot_gap hm hij) (hr.le.trans hR))
  obtain ⟨hit,hir,hor,hil,hoh⟩ := rad_bounds i j hr hR
  have htv := hir.le.trans (hR.trans hor.le)
  have hpol (a) (ha : a∈f.poles) : ‖a‖ < innerRad i r ↔ ‖a‖ < outerRad j R := by
    rcases hp a ha with H | H
    · have H0 := (mul_le_mul_of_nonneg_left H hm0.le).trans hil
      have hz' : ‖a‖ < innerRad i r := by by_cases h0 : ‖a‖=0 <;> nlinarith [norm_nonneg a]
      exact iff_of_true hz' (hz'.trans_le htv)
    · have H0 := hoh.trans H
      have H1 : outerRad j R ≤ ‖a‖ := by nlinarith [hr.trans_le (hR.trans hor.le)]
      exact iff_of_false (not_lt.mpr (htv.trans H1)) (not_lt.mpr H1)
  obtain ⟨p,hp',ht⟩ := f.hit_of_zero (m := margin D) (D := D) le_rfl hit htv hc
    (fun a ha => ⟨hi a ha,hj a ha⟩) hpol z hz (hir.le.trans hiz) (hoz.trans_lt hor)
  exact ⟨(i,j,p),by simpa [trials],ht⟩

/-- A successful trial certifies a zero in the expanded annulus if all poles are outside. -/
theorem certify {D : ℕ} (hc : f.zeros.card ≤ D ∧ f.poles.card ≤ D)
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hp : ∀ z ∈ f.poles, ‖z‖ ≤ r/expand D ∨ R*expand D ≤ ‖z‖)
    (e : Trial D) (he : f.runs r R e) : ∃ z∈f.zeros, r/expand D < ‖z‖ ∧ ‖z‖ < R*expand D := by
  by_contra! h
  obtain ⟨hit,hir,hor,hil,hoh⟩ := rad_bounds e.1 e.2.1 hr hR
  have hm0 : 0 < margin D := (by norm_num : (0:ℝ)<1).trans (margin_gt _)
  refine f.sound (m := margin D) le_rfl hit (hir.le.trans (hR.trans hor.le)) hc
    (fun a ha => ?_) e.2.2 he
  have H : ‖a‖ ≤ r/expand D ∨ R*expand D ≤ ‖a‖ := by
    rcases Multiset.mem_add.mp ha with H | H
    · exact or_iff_not_imp_left.mpr fun hh => h a H (lt_of_not_ge hh)
    · exact hp a H
  exact H.imp (fun h' => (mul_le_mul_of_nonneg_left h' hm0.le).trans hil) (hoh.trans ·)

end Factors
open Polynomial

/-- Center the polynomial roots at `o` as required by the factor menu. -/
def fromPoly (o : ℂ) (p q : ℂ[X]) (hp : p ≠ 0) (hq : q ≠ 0) : Factors :=
  ⟨p.leadingCoeff / q.leadingCoeff, div_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq),
    p.roots.map (·-o), q.roots.map (·-o)⟩

lemma fromPoly_val (o : ℂ) (p q : ℂ[X]) (hp : p ≠ 0) (hq : q ≠ 0) (w : ℂ) :
    (fromPoly o p q hp hq).val w = p.eval (o+w)/q.eval (o+w) := by
  have H (p : ℂ[X]) : p.eval (o+w) = p.leadingCoeff * vprod (p.roots.map (·-o)) w := by
    rw [(IsAlgClosed.splits _).eval_eq_prod_roots]
    simp only [vprod,Multiset.map_map,Function.comp_def,sub_sub_eq_add_sub]
    congr 3 with z
    ring
  rw [H p,H q]
  simp only [fromPoly, Factors.val]; ring

/-- A score as a pair of polynomials. Distinct sites may have repeated scores except on
pairs whose coincidence is tested. No normalization/coprimality assumption. -/
structure Score where
  P : ℂ[X]
  Q : ℂ[X]
  Q_ne : Q ≠ 0

namespace Score
variable (a b : Score)
def eval (z : ℂ) := a.P.eval z/a.Q.eval z

def complexity (d : ℕ) := a.P.natDegree ≤ d ∧ a.Q.natDegree ≤ d

def N := a.P*b.Q - b.P*a.Q
def H := a.Q*b.Q

lemma H_ne : a.H b ≠ 0 := mul_ne_zero a.Q_ne b.Q_ne

lemma N_degree {d : ℕ} (ha : a.complexity d) (hb : b.complexity d) : (a.N b).natDegree ≤ 2*d :=
  (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le ..).trans (by linarith [ha.1,hb.2]))
    ((natDegree_mul_le ..).trans (by linarith [hb.1,ha.2])))

lemma H_degree {d : ℕ} (ha : a.complexity d) (hb : b.complexity d) : (a.H b).natDegree ≤ 2*d :=
  show (a.Q*b.Q).natDegree ≤ 2*d from le_trans (Polynomial.natDegree_mul_le ..) (by linarith [ha.2,hb.2])

/-- The per-score denominator guard. Only these poles need to be removed from windows. -/
def Clear (D : ℕ) (o : ℂ) (r R : ℝ) :=
  ∀ z∈a.Q.roots, ‖z-o‖ ≤ r/expand D ∨ R*expand D ≤ ‖z-o‖

private def factors (o : ℂ) (hn : a.N b ≠ 0) := fromPoly o (a.N b) (a.H b) hn (a.H_ne b)

private lemma factor_card (o : ℂ) (hn : a.N b ≠ 0) {d : ℕ} (ha : a.complexity d) (hb : b.complexity d) :
    (a.factors b o hn).zeros.card ≤ 2*d ∧ (a.factors b o hn).poles.card ≤ 2*d := by
  simpa only [factors,fromPoly,Multiset.card_map] using
    And.intro ((card_roots' (a.N b)).trans (a.N_degree b ha hb)) ((card_roots' (a.H b)).trans (a.H_degree b ha hb))

private lemma factor_clear (o : ℂ) (hn : a.N b ≠ 0) {D : ℕ} {r R : ℝ} (ha : a.Clear D o r R)
    (hb : b.Clear D o r R) (z) (hz : z∈(a.factors b o hn).poles) :
    ‖z‖ ≤ r/expand D ∨ R*expand D ≤ ‖z‖ := by
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
  rw [H,roots_mul (a.H_ne b),Multiset.mem_add] at hw
  exact hw.elim (ha w) (hb w)

private lemma factor_eval (o : ℂ) (hn : a.N b ≠ 0) (w : ℂ)
    (hq : (a.H b).eval (o+w) ≠ 0) :
    (a.factors b o hn).val w = a.eval (o+w)-b.eval (o+w) := by
  simp only [H,Polynomial.eval_mul,ne_eq,mul_eq_zero, not_or] at hq
  rw [factors,fromPoly_val]; simp only [N,H,eval,Polynomial.eval_mul,Polynomial.eval_sub]; field_simp [hq.1,hq.2]

/-- The three *independently evaluated*, real scores used for a strict dominance query. -/
def ranks {D : ℕ} (o : ℂ) (r R : ℝ) (e : Trial D) : ℝ × ℝ × ℝ :=
  let u := (e.2.2.1 : ℂ)
  let v := (e.2.2.2 : ℂ)
  let x := v*a.eval (o + innerRad e.1 r*u)
  let y := v*a.eval (o + outerRad e.2.1 R*u)
  (x.re-x.im,x.re+x.im,-y.re)

def Above (p q : ℝ × ℝ × ℝ) := q.1 < p.1 ∧ q.2.1 < p.2.1 ∧ q.2.2 < p.2.2

private lemma rank_test (D : ℕ) (o : ℂ) (r R : ℝ) (e : Trial D) :
    Above (a.ranks o r R e) (b.ranks o r R e) ↔
    Test ((e.2.2.2:ℂ)*(a.eval (o+innerRad e.1 r*e.2.2.1)-b.eval (o+innerRad e.1 r*e.2.2.1)))
      ((e.2.2.2:ℂ)*(a.eval (o+outerRad e.2.1 R*e.2.2.1)-b.eval (o+outerRad e.2.1 R*e.2.2.1))) := by
  simp only [Above,ranks,Test,mul_sub,Complex.sub_re,Complex.sub_im,abs_lt]
  constructor
  · rintro ⟨h1,h2,h3⟩; exact ⟨⟨by linarith,by linarith⟩, by linarith⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨by linarith,by linarith,by linarith⟩

private lemma amp_gt (D : ℕ) : 1 < expand D :=
  (margin_gt D).trans (lt_mul_of_one_lt_right (by linarith [margin_gt D]) (slot_gt (margin_gt _) _))

private lemma q_ne {D : ℕ} {o w : ℂ} {r R : ℝ} (ha : a.Clear D o r R) (hb : b.Clear D o r R)
    (hi : r/expand D < ‖w‖) (ho : ‖w‖ < R*expand D) : (a.H b).eval (o+w) ≠ 0 := by
  intro h
  have H : o+w∈(a.H b).roots := (mem_roots (a.H_ne b)).mpr h
  rw [Score.H, roots_mul (a.H_ne b), Multiset.mem_add] at H
  have hbad := H.elim (ha _) (hb _)
  simp only [add_sub_cancel_left] at hbad
  exact hbad.elim (not_le.mpr hi) (not_le.mpr ho)

private lemma rank_runs {D : ℕ} {o : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r≤R)
    (hn : a.N b ≠ 0) (ha : a.Clear D o r R) (hb : b.Clear D o r R) (e : Trial D) :
    Above (a.ranks o r R e) (b.ranks o r R e) ↔ (a.factors b o hn).runs r R e := by
  obtain ⟨hit,hir,hor,hil,hoh⟩ := rad_bounds e.1 e.2.1 hr hR
  have hm := margin_gt D
  have hex := amp_gt D
  have hlo : 0 < r/expand D := div_pos hr (by linarith)
  have hgi : r/expand D < innerRad e.1 r := by nlinarith
  have hgh : outerRad e.2.1 R < R*expand D := by nlinarith [hir.trans (hR.trans_lt hor)]
  have H (t : ℝ) (ht : 0 < t) (hl : r/expand D < t) (hh : t < R*expand D) :
      (a.factors b o hn).val (t*e.2.2.1) = a.eval (o+t*e.2.2.1)-b.eval (o+t*e.2.2.1) := by
    apply a.factor_eval
    apply a.q_ne b ha hb <;> simpa [Circle.norm_coe,Real.norm_eq_abs,abs_of_pos ht]
  rw [rank_test, Factors.runs, H _ hit hgi ((hir.trans_le hR).trans (hor.trans hgh)),
    H _ (hit.trans (hir.trans_le (hR.trans hor.le))) (hgi.trans (hir.trans_le (hR.trans hor.le))) hgh]

/-- Complete finite phase-test interface for rational planar scores of degree ≤`d`.
Any coincidence in the closed annulus `r..R` passes at least one trial. Conversely,
every strict-dominance candidate for any trial certifies a real coincidence somewhere
in the expanded annulus (points are complex; the three comparing ranks are real). -/
theorem window {d : ℕ} (ha : a.complexity d) (hb : b.complexity d) (hn : a.N b ≠ 0)
    {o : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hpa : a.Clear (2*d) o r R) (hpb : b.Clear (2*d) o r R) :
    ((∃ z : ℂ, r ≤ ‖z-o‖ ∧ ‖z-o‖ ≤ R ∧ a.eval z = b.eval z) →
      ∃ e ∈ trials (2*d), Above (a.ranks o r R e) (b.ranks o r R e)) ∧
    (∀ e : Trial (2*d), Above (a.ranks o r R e) (b.ranks o r R e) →
      ∃ z : ℂ, r/expand (2*d) < ‖z-o‖ ∧ ‖z-o‖ < R*expand (2*d) ∧ a.eval z = b.eval z) := by
  let f := a.factors b o hn
  have card := a.factor_card b o hn ha hb
  have hclear := a.factor_clear b o hn hpa hpb
  have hh := amp_gt (2*d)
  have ht : r/expand (2*d) < r := div_lt_self hr hh
  have hv : R < R*expand (2*d) := lt_mul_of_one_lt_right (hr.trans_le hR) hh
  have num (z : ℂ) (hi : r/expand (2*d) < ‖z-o‖) (ho : ‖z-o‖ < R*expand (2*d)) :
      (a.N b).eval z = 0 ↔ a.eval z = b.eval z := by
    have H := a.q_ne b hpa hpb hi ho
    rw [add_sub_cancel] at H
    simp only [Score.H,Polynomial.eval_mul,ne_eq,mul_eq_zero,not_or] at H
    simp only [N,Polynomial.eval_sub,Polynomial.eval_mul,Score.eval,sub_eq_zero, div_eq_div_iff H.1 H.2]
  constructor
  · rintro ⟨z,hi,ho,he⟩
    have hz := (mem_roots hn).mpr ((num z (ht.trans_le hi) (ho.trans_lt hv)).mpr he)
    obtain ⟨e,hem,h⟩ := f.exists_trial card hr hR hclear (z-o) (Multiset.mem_map_of_mem _ hz) hi ho
    exact ⟨e,hem,(a.rank_runs b hr hR hn hpa hpb e).mpr h⟩
  · intro e he
    obtain ⟨y,hy,hi,ho⟩ := f.certify card hr hR hclear e ((a.rank_runs b hr hR hn hpa hpb e).mp he)
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    exact ⟨z,hi,ho,(num z hi ho).mp ((mem_roots hn).mp hz)⟩

end Score
end
end Erdos104.AnnularPhase
