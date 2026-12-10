import Mathlib
/-! # Two-packet and three-packet charts for clustered complex abscissae
`q,R` are extrinsic center and scale found by pair-linear metric stabbing, not
assumed to be a site and diameter of each individual quartet. -/
namespace Erdos101.Mobius7
noncomputable section
open Finset
open scoped Classical Topology

abbrev Pt := ℂ × ℂ

def coord (q : ℂ) (R : ℝ) (x : ℂ) : ℂ := (x-q)/R

def den (q : ℂ) (R c : ℝ) (x : ℂ) : ℂ := (c:ℂ) + coord q R x

def act (q : ℂ) (R c : ℝ) (a b : ℂ) (p : Pt) : Pt :=
  (a + b / den q R c p.1, p.2 / den q R c p.1)

def slope' (q : ℂ) (R c : ℝ) (b : ℂ) (l : Pt) := (l.1 * (q-R*c) + l.2) / b

def line (q : ℂ) (R c : ℝ) (a b : ℂ) (l : Pt) : Pt :=
  (slope' q R c b l, l.1 * R - a * slope' q R c b l)

def meets (l p : Pt) := p.2 = l.1*p.1+l.2

/-- Apex-to-graph parameter rechart, with explicit two-sided incidence. -/
theorem meets_iff {q a b : ℂ} {R c : ℝ} (hR : R ≠ 0) (hb : b ≠ 0) {p l : Pt}
    (hd : den q R c p.1 ≠ 0) :
    meets (line q R c a b l) (act q R c a b p) ↔ meets l p := by
  have hr : (R:ℂ) ≠ 0 := by exact_mod_cast hR
  simp only [meets, line, act, slope']
  field_simp [hd,hb]
  dsimp only [den,coord]
  field_simp [hr]
  constructor
  · intro h
    apply mul_right_cancel₀ (mul_ne_zero hb hr); linear_combination h
  · intro h; linear_combination b * (R:ℂ) * h

lemma line_injective {q a b : ℂ} {R c : ℝ} (hr : R ≠ 0) (hb : b ≠ 0) :
    Function.Injective (line q R c a b) := by
  rintro ⟨m,d⟩ ⟨m',d'⟩ h
  have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
  change slope' q R c b (m,d) = slope' q R c b (m',d') at h₁
  change m*R - a*slope' q R c b (m,d) = m'*R - a*slope' q R c b (m',d') at h₂
  rw [h₁] at h₂; have hr' : (R:ℂ) ≠ 0 := by exact_mod_cast hr
  have hm := mul_right_cancel₀ hr' (sub_left_inj.mp h₂); subst m'
  have h₃ := div_left_inj' hb |>.mp h₁
  exact Prod.ext rfl (add_left_cancel h₃)

lemma act_injective {q a b : ℂ} {R c : ℝ} (hr : R ≠ 0) (hb : b ≠ 0) :
    Set.InjOn (act q R c a b) {p | den q R c p.1 ≠ 0} := by
  rintro ⟨x,y⟩ hx ⟨x',y'⟩ hx' h
  have hf := congrArg Prod.fst h; have hs := congrArg Prod.snd h
  change a + b / den q R c x = a + b / den q R c x' at hf
  have hd : den q R c x = den q R c x' := (mul_left_cancel₀ hb ((div_eq_div_iff hx hx').mp (add_left_cancel hf))).symm
  have hr' : (R:ℂ) ≠ 0 := by exact_mod_cast hr
  have hk : coord q R x = coord q R x' := add_left_cancel hd
  have he : x=x' := sub_left_inj.mp ((div_left_inj' hr').mp hk)
  subst x'; exact Prod.ext rfl ((div_left_inj' hx).mp hs)

/-- Taking the pole just outside the near disk is always possible, even if
there are irrelevant sites elsewhere that must remain affine. -/
lemma choose_pole {X : Type*} (sites : Finset X) (x : X → ℂ) (q : ℂ) (R b : ℝ) :
    ∃ c : ℝ, b < c ∧ c < b+1 ∧ ∀ i ∈ sites, den q R c (x i) ≠ 0 := by
  classical
  let bad := sites.image (fun i => -(coord q R (x i)).re)
  obtain ⟨c,hI,hc⟩ := (Set.Ioo_infinite (a := b) (b := b+1) (by linarith)).exists_notMem_finset bad
  use c,hI.1,hI.2
  intro i hi he
  have hr := congrArg Complex.re he
  simp only [den,Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hr
  apply hc
  exact mem_image.mpr ⟨i,hi,by linarith⟩

/-- Uniform lower bound on denominator modulus by a reverse triangle inequality. -/
lemma lower_near {z : ℂ} {c M : ℝ} (hz : ‖z‖ ≤ M) (h : 0 ≤ c) :
    c-M ≤ ‖(c:ℂ)+z‖ := by
  have hp := norm_sub_le ((c:ℂ)+z) z
  rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h] at hp
  linarith

lemma lower_far (z : ℂ) {c : ℝ} (h : 0 ≤ c) : ‖z‖-c ≤ ‖(c:ℂ)+z‖ := by
  have hp := norm_sub_le ((c:ℂ)+z) (c:ℂ)
  rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h] at hp
  linarith

/-- 2+2 projective chart after an anchor and a scale: `z` is dimensionless.
The estimates use no internal spacing within either pair. -/
theorem two_bounds {z : ℂ} {c ε : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 2) (he : 0 < ε) (hs : ε ≤ 1/4) :
    (‖z‖ ≤ ε → ‖1 - (c:ℂ)/((c:ℂ)+z)‖ ≤ 2*ε) ∧
    (ε⁻¹ ≤ ‖z‖ → ‖(1 - (c:ℂ)/((c:ℂ)+z)) - 1‖ ≤ 4*ε) := by
  have cp : 0 ≤ c := by linarith
  constructor
  · intro hz
    have h₁ := lower_near hz cp
    have h₂ : 1/2 ≤ ‖(c:ℂ)+z‖ := by linarith
    have hn : (c:ℂ)+z ≠ 0 := fun h => by rw [h,_root_.norm_zero] at h₂; linarith
    rw [show 1-(c:ℂ)/((c:ℂ)+z) = z/((c:ℂ)+z) by field_simp; ring, norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hn)).2
    nlinarith only [hz,mul_le_mul_of_nonneg_right h₂ he.le]
  · intro hz
    have h₁ := lower_far z cp
    have h₂ : 1 ≤ ε * ‖z‖ := by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ he).mp hz
    have h₃ := mul_le_mul_of_nonneg_left h₁ he.le
    have hc₁ := mul_le_mul_of_nonneg_left hc' he.le
    have hden : 0 < ‖(c:ℂ)+z‖ := by
      by_contra! hh; have hh' := mul_nonpos_of_nonneg_of_nonpos he.le hh; nlinarith
    simp only [sub_sub_cancel_left, norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg cp]
    apply (div_le_iff₀ hden).2
    linarith only [hc',h₃,hc₁,h₂,hs]



/-- Shrinking a far singleton to the origin keeps all abscissae in the other
three slots inside the unit disk and away from the origin. -/
lemma inside_bounds {z : ℂ} {c M : ℝ} (hM : 0 ≤ M) (hc : 2*M+1 ≤ c) (hc' : c ≤ 2*M+2)
    (hz : ‖z‖ ≤ M) :
    1/(3*M+2) ≤ ‖((c:ℂ)+z)⁻¹‖ ∧ ‖((c:ℂ)+z)⁻¹‖ ≤ 1 ∧ ‖(c:ℂ)+z‖ ≤ 3*M+2 := by
  have h := lower_near hz (by linarith : 0 ≤ c)
  have h₁ : 1 ≤ ‖(c:ℂ)+z‖ := by linarith
  have h₂ := norm_add_le (c:ℂ) z
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at h₂
  have h₃ : ‖(c:ℂ)+z‖ ≤ 3*M+2 := by linarith
  rw [norm_inv,←one_div]
  exact ⟨one_div_le_one_div_of_le (by linarith) h₃,(div_le_one (by linarith)).2 h₁,h₃⟩

lemma separated {x y : ℂ} {c M κ : ℝ} (hM : 0 ≤ M) (hc : 2*M+1 ≤ c) (hc' : c ≤ 2*M+2)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hg : κ ≤ dist x y) :
    κ/(3*M+2)^2 ≤ dist (((c:ℂ)+x)⁻¹) (((c:ℂ)+y)⁻¹) := by
  have cp : 0 ≤ c := by linarith
  have hx' : 0 < ‖(c:ℂ)+x‖ := by linarith [lower_near hx cp]
  have hy' : 0 < ‖(c:ℂ)+y‖ := by linarith [lower_near hy cp]
  simp only [dist_eq_norm,inv_sub_inv (norm_pos_iff.mp hx') (norm_pos_iff.mp hy'),
    add_sub_add_left_eq_sub,norm_div,norm_mul]
  have h := mul_le_mul (inside_bounds hM hc hc' hx).2.2 (inside_bounds hM hc hc' hy).2.2
    hy'.le (by linarith)
  rw [←pow_two] at h
  have h₄ : (3*M+2)^2 > 0 := by positivity
  exact ((div_le_div_iff_of_pos_right h₄).mpr (by simpa [dist_eq_norm,norm_sub_rev x y] using hg)).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hx' hy') h)

lemma outside_bound {z : ℂ} {c M F : ℝ} (hM : 0 ≤ M) (hc : 2*M+1 ≤ c) (hc' : c ≤ 2*M+2)
    (hfar : 2*(2*M+2) ≤ F) (hz : F ≤ ‖z‖) : ‖((c:ℂ)+z)⁻¹‖ ≤ 2/F := by
  have h := lower_far z (by linarith : 0 ≤ c)
  have hp : 0 < ‖(c:ℂ)+z‖ := by linarith
  rw [norm_inv,←one_div, div_le_div_iff₀ hp (by linarith : 0 < F)]
  linarith

private lemma select_palette {β E : Type*} [DecidableEq β] (S : Finset E) (hs : S.Nonempty)
    (B : Finset β) (f : E → β) (hf : ∀ e ∈ S, f e ∈ B) :
    ∃ y ∈ B, ∃ T : Finset E, T ⊆ S ∧ T.Nonempty ∧ S.card ≤ B.card*T.card ∧ ∀ e ∈ T, f e = y := by
  classical
  obtain ⟨x,hx⟩ := hs
  have hy : B.Nonempty := ⟨f x,hf x hx⟩
  have hc : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hy
  obtain ⟨y,hY,hN⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (b := (S.card:ℝ)/B.card) hf hy
    (by rw [nsmul_eq_mul,mul_div_cancel₀ _ hc.ne'])
  let T := S.filter (fun e => f e = y)
  have hN' : S.card ≤ B.card*T.card := by
    have h := (div_le_iff₀ hc).mp hN; rw [mul_comm] at h; exact_mod_cast h
  refine ⟨y,hY,T,filter_subset ..,?_,hN',fun e he => (mem_filter.mp he).2⟩
  apply card_pos.mp
  by_contra! hz
  have hzero := Nat.eq_zero_of_le_zero hz
  rw [hzero,mul_zero] at hN'; exact (not_lt_of_ge hN') (card_pos.mpr ⟨x,hx⟩)

/-- A finite palette chosen BEFORE seeing the pattern, so its size depends
only on packet precision, independent of the number of sites and of the
outer separation scale. -/
theorem tripod_palette {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset (Fin 3 → ℂ), ∀ {E : Type} (S : Finset E), S.Nonempty →
    ∀ u : E → Fin 3 → ℂ, (∀ e ∈ S, ∀ i, ‖u e i‖ ≤ 1) →
      ∃ τ ∈ P, ∃ T : Finset E, T ⊆ S ∧ T.Nonempty ∧ S.card ≤ P.card*T.card ∧
        ∀ e ∈ T, ∀ i, dist (u e i) (τ i) < ε := by
  classical
  obtain ⟨C,hC,hℂ⟩ := Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : Fin 3 → ℂ) 1).totallyBounded ε hε
  use hC.toFinset; intro E S hs u hh
  have cover (e) (he : e ∈ S) : ∃ τ ∈ hC.toFinset, dist (u e) τ < ε := by
    have hb : u e ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]; exact hh e he
    simpa using hℂ hb
  let color (e : E) := if h : e ∈ S then (cover e h).choose else 0
  have hmem e (he : e ∈ S) : color e ∈ hC.toFinset ∧ dist (u e) (color e) < ε := by
    simpa [color,he] using (cover e he).choose_spec
  obtain ⟨τ,hτ,T,hTS,hTN,hTc,ht⟩ := select_palette S hs _ color (fun e he => (hmem e he).1)
  refine ⟨τ,hτ,T,hTS,hTN,hTc,fun e he i => (dist_le_pi_dist ..).trans_lt ?_⟩
  rw [← ht e he]; exact (hmem e (hTS he)).2

lemma norm_coord {q x : ℂ} {R : ℝ} (hr : 0 < R) : ‖coord q R x‖ = dist x q / R := by
  simp [coord,dist_eq_norm,Complex.norm_real,abs_of_pos hr]

lemma dist_coord {q x y : ℂ} {R : ℝ} (hr : 0 < R) :
    dist (coord q R x) (coord q R y) = dist x y / R := by
  simp only [coord,dist_eq_norm,←sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

/-- After metric stabbing of a tight pair and the complementary pair, all
four marked abscissae belong to common arbitrarily narrow disks about zero
and one, without requiring spacing within the disks. -/
theorem rechart_two {V : Type*} (cat : Finset V) (p : V → Pt) (q : ℂ) {R ε : ℝ}
    (hr : 0 < R) (he : 0 < ε) (hs : ε ≤ 1/4) :
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧ (∀ v ∈ cat, den q R c (p v).1 ≠ 0) ∧
      let U := fun v => (act q R c 1 (-(c:ℂ)) (p v)).1
      (∀ v, dist (p v).1 q ≤ ε*R → ‖U v‖ ≤ 2*ε) ∧
      (∀ v, ε⁻¹*R ≤ dist (p v).1 q → dist (U v) 1 ≤ 4*ε) := by
  obtain ⟨c,hc,hc',hden⟩ := choose_pole cat (fun v => (p v).1) q R 1
  have h2 : c < 2 := by linarith
  refine ⟨c,hc,h2,hden,?_,?_⟩
  · intro v hv
    simpa only [act,den,neg_div,sub_eq_add_neg] using (two_bounds (z := coord q R (p v).1) hc.le h2.le he hs).1
      (by rw [norm_coord hr]; exact (div_le_iff₀ hr).mpr hv)
  · intro v hv; rw [dist_eq_norm]
    simpa only [act,den,neg_div,sub_eq_add_neg] using (two_bounds hc.le h2.le he hs (z := coord q R (p v).1)).2
      (by rw [norm_coord hr]; exact (le_div_iff₀ hr).mpr hv)

structure Narrow {E : Type*} (S : Finset E) (u : E → Fin 3 → ℂ) (w : E → ℂ)
    (τ : Fin 3 → ℂ) (M κ F ε : ℝ) : Prop where
  near : ∀ e ∈ S, ∀ i, dist (u e i) (τ i) < ε
  singleton : ∀ e ∈ S, ‖w e‖ ≤ 2/F
  bounded : ∀ e ∈ S, ∀ i, ‖u e i‖ ≤ 1
  lower : ∀ e ∈ S, ∀ i, 1/(3*M+2) ≤ ‖u e i‖
  sep : ∀ e ∈ S, ∀ i j, i ≠ j → κ/(3*M+2)^2 ≤ dist (u e i) (u e j)
  sep_one : ∀ e ∈ S, ∀ i, 1/(3*M+2)-2/F ≤ dist (u e i) (w e)
  center_bnd : ∀ i, ‖τ i‖ ≤ 1+ε
  center_low : ∀ i, 1/(3*M+2)-ε ≤ ‖τ i‖
  center_sep : ∀ i j, i ≠ j → κ/(3*M+2)^2-2*ε ≤ dist (τ i) (τ j)

/-- Common-scale 3+1 normalizer and finite packet freezing. For fixed
`M,κ` one can now take `ε` as any positive *absolute* packet precision from
the three-direction volume gap, before the retained density is calculated.
The chart works on all original sites and all affine graph lines simultaneously.
`P` is independent even of the outer scale `F`, so `F→∞` collapses ONLY the
last slot while allowing a fixed triple of centers by finite stabilization. -/
theorem rechart_three {ε : ℝ} (he : 0 < ε) :
    ∃ P : Finset (Fin 3 → ℂ), ∀ {E V : Type} (S : Finset E), S.Nonempty →
    ∀ (cat : Finset V) (p : V → Pt) (r : E → Fin 3 → V) (b : E → V) (q : ℂ)
      (R M κ F : ℝ), 0 < R → 0 ≤ M → 2*(2*M+2) ≤ F →
      (∀ e ∈ S, ∀ i, dist (p (r e i)).1 q ≤ M*R) →
      (∀ e ∈ S, ∀ i j, i ≠ j → κ*R ≤ dist (p (r e i)).1 (p (r e j)).1) →
      (∀ e ∈ S, F*R ≤ dist (p (b e)).1 q) →
      ∃ c : ℝ, 2*M+1 < c ∧ c < 2*M+2 ∧ (∀ v ∈ cat, den q R c (p v).1 ≠ 0) ∧
      ∃ τ ∈ P, ∃ T : Finset E, T ⊆ S ∧ T.Nonempty ∧ S.card ≤ P.card*T.card ∧
      Narrow T (fun e i => (act q R c 0 1 (p (r e i))).1) (fun e => (act q R c 0 1 (p (b e))).1) τ M κ F ε := by
  classical
  obtain ⟨P,hP⟩ := tripod_palette he
  use P; intro E V S hs cat p r b q R M κ F hr hM hF H₁ H₂ H₃
  obtain ⟨c,hc,hc',hcD⟩ := choose_pole cat (fun v => (p v).1) q R (2*M+1)
  have hc'' : c < 2*M+2 := by linarith
  let u (e : E) (i : Fin 3) := (act q R c 0 1 (p (r e i))).1
  let w (e : E) := (act q R c 0 1 (p (b e))).1
  have act_inv (v : V) : (act q R c 0 1 (p v)).1 = ((c:ℂ)+coord q R (p v).1)⁻¹ := by simp [act,den]
  have hz e (h : e ∈ S) i : ‖coord q R (p (r e i)).1‖ ≤ M := by
    rw [norm_coord hr]; exact (div_le_iff₀ hr).mpr (H₁ _ h _)
  have pair e (h : e ∈ S) i j (hij : i ≠ j) : κ/(3*M+2)^2 ≤ dist (u e i) (u e j) := by
    dsimp only [u]; rw [act_inv, act_inv]
    apply separated hM hc.le hc''.le (hz _ h _) (hz _ h _)
    rw [dist_coord hr]; exact (le_div_iff₀ hr).mpr (H₂ _ h _ _ hij)
  have bounds e (h : e ∈ S) i : 1/(3*M+2) ≤ ‖u e i‖ ∧ ‖u e i‖ ≤ 1 := by
    dsimp only [u]; rw [act_inv]; have H := inside_bounds hM hc.le hc''.le (hz _ h i)
    exact ⟨H.1,H.2.1⟩
  have single e (h : e ∈ S) : ‖w e‖ ≤ 2/F := by
    dsimp only [w]; rw [act_inv]; apply outside_bound hM hc.le hc''.le hF
    rw [norm_coord hr]; exact (le_div_iff₀ hr).mpr (H₃ _ h)
  obtain ⟨τ,hτ,T,hTS,hTn,hTc,hNt⟩ := hP S hs u (fun e h i => (bounds _ h i).2)
  obtain ⟨e₀,h₀⟩ := hTn
  refine ⟨c,hc,hc'',hcD,τ,hτ,T,hTS,⟨e₀,h₀⟩,hTc,hNt,fun e h => single _ (hTS h),
    fun e h i => (bounds _ (hTS h) i).2,fun e h i => (bounds _ (hTS h) i).1,
    fun e h => pair _ (hTS h),?_,?_,?_,?_⟩
  · intro e h i
    have h := bounds e (hTS h) i |>.1; have ht := dist_triangle (u e i) (w e) 0
    simp only [dist_zero_right] at ht; linarith only [h,ht,single _ (hTS ‹e ∈ T›)]
  · intro i; have h := dist_triangle (τ i) (u e₀ i) 0
    rw [dist_comm (τ i) (u e₀ i)] at h; simp only [dist_zero_right] at h
    linarith [(bounds _ (hTS h₀) i).2,hNt _ h₀ i]
  · intro i; have h := dist_triangle (u e₀ i) (τ i) 0; simp only [dist_zero_right] at h
    linarith [(bounds _ (hTS h₀) i).1,hNt _ h₀ i]
  · intro i j hij
    have h := dist_triangle4_right (u e₀ i) (u e₀ j) (τ i) (τ j)
    linarith only [h,pair _ (hTS h₀) i j hij,hNt _ h₀ i,hNt _ h₀ j]

end
end Erdos101.Mobius7



