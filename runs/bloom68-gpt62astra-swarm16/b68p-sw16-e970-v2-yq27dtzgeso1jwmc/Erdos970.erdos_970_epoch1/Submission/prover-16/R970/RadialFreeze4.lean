import Submission.R970.DigitalCRT4

/-!
# Freezing a physical endpoint on a complete log-cell box (f167 §11, f185 §5)

The radius uses the actual natural moduli; the reference radius uses the left
endpoints of their log cells. Widths add in log coordinates. The endpoint is
any real point of `[0,H]`, the frequency is signed, and all means are uniform
vertex-count means. No distribution assumption on the physical labels is used.

* `relative_radius_le`: one-sided loss at most `(card ι + 1) * mesh`.
* `eventually_external_error`: uniform log-power cutoff for the external error.
* `PrimeBox.mean_error_le`, `PrimeBox.eventually_physical_freeze`: finite and
  eventual bounds for the actual physical and twice-switched digital means.
* `base_budget_of_one_radius`: an alternative way to verify the base hypothesis.
-/

namespace Erdos970.RadialFreeze4

open Erdos970.DigitalCRT4 Finset Filter
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Product of the real left endpoints, including the row cell. -/
def baseRadius (ur : ℝ) (u : ι → ℝ) : ℝ := Real.exp (ur + ∑ a, u a)

/-- Total log-width: `s` short-prime axes and one row axis. -/
def logWidth (s : ℕ) (mesh : ℝ) : ℝ := ((s : ℝ) + 1) * mesh

theorem baseRadius_pos (ur : ℝ) (u : ι → ℝ) : 0 < baseRadius ur u := Real.exp_pos _

/-- The inequalities even hold for nonprime natural values in the given cells. -/
theorem radius_bounds {ur mesh : ℝ} {u : ι → ℝ} {r : ℕ} {p : ι → ℕ}
    (hr : (r : ℝ) ∈ Set.Icc (Real.exp ur) (Real.exp (ur + mesh)))
    (hp : ∀ a, (p a : ℝ) ∈ Set.Icc (Real.exp (u a)) (Real.exp (u a + mesh))) :
    baseRadius ur u ≤ ((r * ∏ a, p a : ℕ) : ℝ) ∧
      ((r * ∏ a, p a : ℕ) : ℝ) ≤ baseRadius ur u * Real.exp (logWidth (Fintype.card ι) mesh) := by
  have hlo := prod_le_prod (s := (univ : Finset ι)) (fun a _ ↦ (Real.exp_pos (u a)).le)
    (fun a _ ↦ (hp a).1)
  have hhi := prod_le_prod (s := (univ : Finset ι)) (fun a _ ↦ Nat.cast_nonneg (α := ℝ) (p a))
    (fun a _ ↦ (hp a).2)
  rw [Nat.cast_mul, Nat.cast_prod]
  constructor
  · rw [baseRadius, Real.exp_add, Real.exp_sum]
    exact mul_le_mul hr.1 hlo (by positivity) (Nat.cast_nonneg _)
  · calc
      _ ≤ Real.exp (ur + mesh) * ∏ a, Real.exp (u a + mesh) :=
        mul_le_mul hr.2 hhi (by positivity) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_sum, ← Real.exp_add, baseRadius, ← Real.exp_add]
        congr 1
        simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, logWidth]
        ring

/-- One-sided ratio loss; the constant is one, with no small-width hypothesis. -/
theorem relative_radius_le {ur mesh : ℝ} {u : ι → ℝ} {r : ℕ} {p : ι → ℕ}
    (hr : (r : ℝ) ∈ Set.Icc (Real.exp ur) (Real.exp (ur + mesh)))
    (hp : ∀ a, (p a : ℝ) ∈ Set.Icc (Real.exp (u a)) (Real.exp (u a + mesh))) :
    |baseRadius ur u / ((r * ∏ a, p a : ℕ) : ℝ) - 1| ≤ logWidth (Fintype.card ι) mesh := by
  obtain ⟨hlo, hhi⟩ := radius_bounds hr hp
  let w := logWidth (Fintype.card ι) mesh
  have hg := (baseRadius_pos ur u).trans_le hlo
  have hlow : Real.exp (-w) ≤ baseRadius ur u / ((r * ∏ a, p a : ℕ) : ℝ) := by
    apply (le_div_iff₀ hg).mpr
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    exact hhi
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one₀ hg).mpr hlo))]
  change _ ≤ w
  linarith only [hlow, Real.add_one_le_exp (-w)]

/-- Small relative radial width also permits transferring a size bound from just
one actual radius to the common left endpoint. -/
theorem radius_le_twice_base {G₀ g : ℝ} (hg : 0 < g) (hw : |G₀ / g - 1| ≤ 1 / 2) :
    g ≤ 2 * G₀ := by
  have h : 1 / 2 ≤ G₀ / g := by linarith only [(abs_le.mp hw).1]
  linarith only [(le_div_iff₀ hg).mp h]

theorem base_budget_of_one_radius {H D G₀ g U : ℝ} (hD : 0 < D) (h₀ : 0 < G₀)
    (hg : 0 < g) (hw : |G₀ / g - 1| ≤ 1 / 2) (hU : 0 ≤ U) (h : H / (D * g) ≤ U) :
    H / (D * G₀) ≤ 2 * U := by
  apply (div_le_iff₀ (mul_pos hD h₀)).mpr
  calc
    H ≤ U * (D * g) := (div_le_iff₀ (mul_pos hD hg)).mp h
    _ ≤ U * (D * (2 * G₀)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (radius_le_twice_base hg hw) hD.le) hU
    _ = _ := by ring

variable {v P : ℕ} [NeZero v] [NeZero P]

/-- Bound the mixed-radix offset using the canonical bounded `.val` at *each*
of its own moduli. In particular the representative contributes `1/G₀`, not
`H/(v*P*G₀)`. -/
theorem abs_externalArg_le (rv : ZMod v) (tP : ZMod P) (k : ℤ) {x₀ H G₀ : ℝ}
    (hx : x₀ ∈ Set.Icc 0 H) (h₀ : 0 < G₀) :
    |externalArg rv tP k x₀ G₀| ≤
      |(k : ℝ)| * (1 / G₀ + H / (((v * P : ℕ) : ℝ) * G₀)) := by
  have ha : rv.val + v * tP.val < v * P := calc
    _ < v + v * tP.val := Nat.add_lt_add_right rv.val_lt _
    _ = v * (tP.val + 1) := by ring
    _ ≤ v * P := Nat.mul_le_mul_left _ tP.val_lt
  have hD : (0 : ℝ) < (v * P : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_neZero v) (Nat.pos_of_neZero P))
  have hden := mul_pos hD h₀
  have ha' : ((rv.val + v * tP.val : ℕ) : ℝ) ≤ (v * P : ℕ) := by exact_mod_cast ha.le
  have hx' : |((rv.val + v * tP.val : ℕ) : ℝ) - x₀| ≤ (v * P : ℕ) + H := by
    apply abs_le.mpr
    have hz : (0 : ℝ) ≤ (rv.val + v * tP.val : ℕ) := Nat.cast_nonneg _
    constructor <;> linarith only [hz, ha', hx.1, hx.2, hD]
  rw [externalArg, abs_div, abs_mul, abs_of_pos hden, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ (((v * P : ℕ) : ℝ) + H) / (((v * P : ℕ) : ℝ) * G₀) :=
      div_le_div_of_nonneg_right hx' hden.le
    _ = _ := by rw [add_div]; field_simp

/-- Quantitative external error. One positive integer radius certifies that
`G₀ ≥ 1/2` as soon as the relative-width budget is at most `1/2`.
No positivity of the left *log* endpoints is needed. -/
theorem external_error_le (rv : ZMod v) (tP : ZMod P) (k : ℤ) {g : ℕ} {x₀ H G₀ η T U : ℝ}
    (hg : 0 < g) (hx : x₀ ∈ Set.Icc 0 H) (hw : |G₀ / g - 1| ≤ η) (hη : η ≤ 1 / 2)
    (hk : |(k : ℝ)| ≤ T) (hb : H / (((v * P : ℕ) : ℝ) * G₀) ≤ U) :
    2 * Real.pi * |externalArg rv tP k x₀ G₀| * η ≤ 2 * Real.pi * (T * (2 + U)) * η := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hh := hg1.trans (radius_le_twice_base (Nat.cast_pos.mpr hg) (hw.trans hη))
  have h₀ : 0 < G₀ := by linarith
  have hinv : 1 / G₀ ≤ 2 := (div_le_iff₀ h₀).mpr hh
  have hH := hx.1.trans hx.2
  have ha := (abs_externalArg_le rv tP k hx h₀).trans
    (mul_le_mul hk (add_le_add hinv hb) (by positivity) ((abs_nonneg _).trans hk))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity))
    ((abs_nonneg _).trans hw)

/-! ## Uniform log-power estimates -/

/-- The scalar cutoff depends only on the fixed exponents, coefficient and axis count.
In fact strict excess over `B + K + K'` suffices; no two extra powers are needed. -/
theorem eventually_log_budget (s : ℕ) (A : ℝ) {B K K' Cg : ℝ} (hCg : 0 < Cg)
    (hgap : B + K + K' < Cg) :
    ∀ᶠ H : ℝ in atTop, let L := Real.log H; let w := logWidth s (L ^ (-Cg))
      1 ≤ L ∧ w ≤ 1 / 2 ∧ 2 * Real.pi * (A * L ^ (K + B)) * w ≤ (1 / L ^ K') / 2 := by
  let c := 4 * Real.pi * A * ((s : ℝ) + 1)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hCg).comp Real.tendsto_log_atTop).eventually_ge_atTop (2 * ((s : ℝ) + 1)),
    ((tendsto_rpow_atTop (sub_pos.mpr hgap)).comp Real.tendsto_log_atTop).eventually_ge_atTop c]
    with H hL hw hc
  let L := Real.log H
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  change 2 * ((s : ℝ) + 1) ≤ L ^ Cg at hw
  change c ≤ L ^ (Cg - (B + K + K')) at hc
  refine ⟨hL, ?_, ?_⟩
  · change ((s : ℝ) + 1) * L ^ (-Cg) ≤ 1 / 2
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hpos _) (by norm_num)]
    linarith only [hw]
  · change 2 * Real.pi * (A * L ^ (K + B)) * logWidth s (L ^ (-Cg)) ≤ (1 / L ^ K') / 2
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
    calc
      _ = c * (L ^ (K + B) * L ^ (-Cg) * L ^ K') := by dsimp [c, logWidth]; ring
      _ = c * L ^ (-(Cg - (B + K + K'))) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        congr 2; ring
      _ = c / L ^ (Cg - (B + K + K')) := by rw [Real.rpow_neg hpos.le, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one₀ (Real.rpow_pos_of_pos hpos _)).mpr hc

/-- For example take `C = 4`. The data under the eventual quantifier, including
both moduli and the signed frequency, may all depend on `H`. `g` is any one
actual positive integer radius in the box. -/
theorem eventually_external_error (s : ℕ) (C : ℝ) {B K K' Cg : ℝ}
    (hB : 0 ≤ B) (hCg : 0 < Cg) (hgap : B + K + K' < Cg) :
    ∀ᶠ H : ℝ in atTop, let L := Real.log H; let w := logWidth s (L ^ (-Cg))
      ∀ {v P g : ℕ} [NeZero v] [NeZero P] (rv : ZMod v) (tP : ZMod P) (k : ℤ) {x₀ G₀ : ℝ},
      0 < g → x₀ ∈ Set.Icc 0 H → |G₀ / g - 1| ≤ w → |(k : ℝ)| ≤ L ^ K →
      H / (((v * P : ℕ) : ℝ) * G₀) ≤ C * L ^ B →
      2 * Real.pi * |externalArg rv tP k x₀ G₀| * w ≤ (1 / L ^ K') / 2 := by
  filter_upwards [eventually_log_budget s (2 + C) hCg hgap] with H hh
  let L := Real.log H
  let w := logWidth s (L ^ (-Cg))
  have hL : 1 ≤ L := hh.1
  have hpos := zero_lt_one.trans_le hL
  dsimp only at hh ⊢
  intro v P g _ _ rv tP k x₀ G₀ hg hx hw hk hb
  have he := external_error_le rv tP k hg hx hw hh.2.1 hk hb
  have hB' := Real.one_le_rpow hL hB
  have ht : 2 + C * L ^ B ≤ (2 + C) * L ^ B := by linarith only [hB']
  calc
    _ ≤ 2 * Real.pi * (L ^ K * (2 + C * L ^ B)) * w := he
    _ ≤ 2 * Real.pi * (L ^ K * ((2 + C) * L ^ B)) * w := by
      apply mul_le_mul_of_nonneg_right _ ((abs_nonneg _).trans hw)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Real.rpow_pos_of_pos hpos _).le)
        (by positivity)
    _ = 2 * Real.pi * ((2 + C) * L ^ (K + B)) * w := by rw [Real.rpow_add hpos]; ring
    _ ≤ _ := hh.2.2

/-- With the genuine mesoscopic lower log-height `c L^a ≤ log G₀` (e.g.
`a = .03` in f185), even a *negative* base-budget exponent `B` is allowed:
then the representative term `1/G₀` too is eventually bounded by `L^B`.
Take `z = ur + ∑ i, u i`. -/
theorem eventually_external_error_meso (s : ℕ) (C : ℝ) {a c B K K' Cg : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hCg : 0 < Cg) (hgap : B + K + K' < Cg) :
    ∀ᶠ H : ℝ in atTop, let L := Real.log H; let w := logWidth s (L ^ (-Cg))
      ∀ {v P : ℕ} [NeZero v] [NeZero P] (rv : ZMod v) (tP : ZMod P) (k : ℤ) {x₀ z : ℝ},
      c * L ^ a ≤ z → x₀ ∈ Set.Icc 0 H → |(k : ℝ)| ≤ L ^ K →
      H / (((v * P : ℕ) : ℝ) * Real.exp z) ≤ C * L ^ B →
      2 * Real.pi * |externalArg rv tP k x₀ (Real.exp z)| * w ≤ (1 / L ^ K') / 2 := by
  have ho := ((isLittleO_log_rpow_atTop ha).const_mul_left (-B)).bound hc
  filter_upwards [eventually_log_budget s (1 + C) hCg hgap, Real.tendsto_log_atTop.eventually ho] with H hh hlog
  let L := Real.log H
  have hL : 0 < L := zero_lt_one.trans_le hh.1
  dsimp only at hh ⊢
  intro v P _ _ rv tP k x₀ z hz hx hk hb
  change ‖-B * Real.log L‖ ≤ c * ‖L ^ a‖ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL a)] at hlog
  have hrepr : 1 / Real.exp z ≤ L ^ B := by
    rw [one_div, ← Real.exp_neg, Real.rpow_def_of_pos hL, Real.exp_le_exp]
    linarith only [(le_abs_self _).trans (hlog.trans hz)]
  have hH := hx.1.trans hx.2
  have he := (abs_externalArg_le rv tP k hx (Real.exp_pos z)).trans
    (mul_le_mul hk (add_le_add hrepr hb) (by positivity) (Real.rpow_pos_of_pos hL K).le)
  have he' : |externalArg rv tP k x₀ (Real.exp z)| ≤ (1 + C) * L ^ (K + B) :=
    he.trans_eq (by rw [Real.rpow_add hL]; ring)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity))
    (by dsimp [logWidth]; positivity)).trans hh.2.2

/-! ## The canonical physical endpoint on the whole grid -/

/-- Full finite prime cells, with the row cell above the pairwise disjoint short
cells. Cardinalities of the individual cells need not be equal. -/
structure PrimeBox (ι : Type*) where
  S : ι → Finset ℕ
  R : Finset ℕ
  axis_ne : ∀ a, (S a).Nonempty
  row_ne : R.Nonempty
  axis_prime : ∀ a, ∀ p ∈ S a, Nat.Prime p
  row_prime : ∀ r ∈ R, Nat.Prime r
  disjoint : Pairwise fun a b ↦ Disjoint (S a) (S b)
  below : ∀ a, ∀ p ∈ S a, ∀ r ∈ R, p < r

namespace PrimeBox

variable (D : PrimeBox ι)

/-- A tuple of actual short-prime vertices; the row is averaged separately. -/
abbrev Vertex := (a : ι) → ↥(D.S a)

/-- The physical CRT axes at a vertex. -/
def axes (x : D.Vertex) : Axes ι :=
  Axes.ofPrimes (fun a ↦ (x a).val) (fun a ↦ D.axis_prime a _ (x a).property) (by
    intro a b hab
    by_contra hne
    exact disjoint_iff_ne.mp (D.disjoint hne) _ (x a).property _ (x b).property hab)

def radius (x : D.Vertex) (r : D.R) : ℕ := r.val * (D.axes x).M

theorem radius_eq (x : D.Vertex) (r : D.R) : D.radius x r = r.val * ∏ a, (x a).val := rfl

theorem radius_pos (x : D.Vertex) (r : D.R) : 0 < D.radius x r :=
  Nat.mul_pos (D.row_prime _ r.property).pos (Nat.pos_of_neZero _)

theorem rowCoprime (x : D.Vertex) (r : D.R) : r.val.Coprime (D.axes x).M :=
  (D.axes x).coprime_M_of_lt (D.row_prime _ r.property) (fun a _ ↦ D.below a _ (x a).property _ r.property)

/-- Bounds on *every* prime in the specified cells. -/
def InCells (ur : ℝ) (u : ι → ℝ) (mesh : ℝ) : Prop :=
  (∀ r : D.R, (r.val : ℝ) ∈ Set.Icc (Real.exp ur) (Real.exp (ur + mesh))) ∧
  ∀ a, ∀ p : D.S a, (p.val : ℝ) ∈ Set.Icc (Real.exp (u a)) (Real.exp (u a + mesh))

theorem relative_le {ur mesh : ℝ} {u : ι → ℝ} (hc : D.InCells ur u mesh) (x : D.Vertex) (r : D.R) :
    |baseRadius ur u / D.radius x r - 1| ≤ logWidth (Fintype.card ι) mesh :=
  relative_radius_le (hc.1 r) (fun a ↦ hc.2 a (x a))

variable {v P : ℕ}

/-- The digital CRT trial at the twice-switched *true* labels. -/
def trueTrial (rv : ZMod v) (label : (q : ℕ) → ZMod q) (x : D.Vertex) (r : D.R) : ZMod (D.radius x r) :=
  let tP := switchDigit v rv.val (label P)
  (D.axes x).trial (D.rowCoprime x r) (fun a ↦ switchedDigit v P rv.val tP.val (label (x a).val))
    (switchedDigit v P rv.val tP.val (label r.val))

variable [NeZero v] [NeZero P]

theorem physical_val_eq_mixed (hvP : v.Coprime P) (hG : ∀ x r, (v * P).Coprime (D.radius x r))
    (rv : ZMod v) (label : (q : ℕ) → ZMod q) (x : D.Vertex) (r : D.R) :
    ((D.axes x).physicalResidue (D.rowCoprime x r) hvP (hG x r) rv (label P)
      (fun a ↦ label (x a).val) (label r.val)).val =
      mixedRep rv (switchDigit v rv.val (label P)) (D.trueTrial (P := P) rv label x r) := by
  let : NeZero r.val := ⟨(D.row_prime _ r.property).ne_zero⟩
  exact (D.axes x).physicalResidue_val (D.rowCoprime x r) hvP (hG x r) rv (label P) _ _

variable [DecidableEq ι]

/-- The normalized physical mean uses the canonical *unswitched* bounded residue. -/
def physicalMean (hvP : v.Coprime P) (hG : ∀ x r, (v * P).Coprime (D.radius x r))
    (rv : ZMod v) (label : (q : ℕ) → ZMod q) (k : ℤ) (x₀ : ℝ) : ℂ :=
  𝔼 x : D.Vertex, 𝔼 r : D.R, phase ((k : ℝ) * ((((D.axes x).physicalResidue (D.rowCoprime x r)
    hvP (hG x r) rv (label P) (fun a ↦ label (x a).val) (label r.val)).val : ℝ) - x₀) /
      (v * P * D.radius x r : ℕ))

/-- The normalized digital mean uses precisely the same vertices, including the
entire row cell, with no change of weights. -/
def digitalMean (rv : ZMod v) (label : (q : ℕ) → ZMod q) (k : ℤ) : ℂ :=
  𝔼 x : D.Vertex, 𝔼 r : D.R,
    letI : NeZero (D.radius x r) := ⟨(D.radius_pos x r).ne'⟩
    ZMod.stdAddChar ((k : ZMod (D.radius x r)) * D.trueTrial (P := P) rv label x r)

/-- Apply the mixed-representative perturbation theorem on the full product,
then rewrite each of its two normalized means as an iterated mean. -/
theorem mean_freeze_le {ur mesh : ℝ} {u : ι → ℝ} (hc : D.InCells ur u mesh)
    (hvP : v.Coprime P) (hG : ∀ x r, (v * P).Coprime (D.radius x r))
    (rv : ZMod v) (label : (q : ℕ) → ZMod q) (k : ℤ) (x₀ : ℝ) :
    |‖D.physicalMean hvP hG rv label k x₀‖ - ‖D.digitalMean (P := P) rv label k‖| ≤
      2 * Real.pi * |externalArg rv (switchDigit v rv.val (label P)) k x₀ (baseRadius ur u)| *
        logWidth (Fintype.card ι) mesh := by
  let : ∀ a, Nonempty ↥(D.S a) := fun a ↦ (D.axis_ne a).to_subtype
  let : Nonempty ↥D.R := D.row_ne.to_subtype
  let g (y : D.Vertex × ↥D.R) := D.radius y.1 y.2
  let (y : D.Vertex × ↥D.R) : NeZero (g y) := ⟨(D.radius_pos _ _).ne'⟩
  have h := mixedRep_mean_perturbation (g := g) rv (switchDigit v rv.val (label P))
    (fun y ↦ D.trueTrial (P := P) rv label y.1 y.2) k x₀ (baseRadius_pos ur u) (fun y ↦ D.relative_le hc y.1 y.2)
  simpa only [physicalMean, digitalMean, D.physical_val_eq_mixed,
    ← univ_product_univ (α := D.Vertex) (β := ↥D.R), expect_product] using h

/-- Explicit finite-height perturbation bound for the *physical mean*. Supply,
for instance, `T = L^K` and `U = 4 * L^B`. -/
theorem mean_error_le {ur mesh H T U : ℝ} {u : ι → ℝ} (hc : D.InCells ur u mesh)
    (hw : logWidth (Fintype.card ι) mesh ≤ 1 / 2) (hvP : v.Coprime P)
    (hG : ∀ x r, (v * P).Coprime (D.radius x r)) (rv : ZMod v) (label : (q : ℕ) → ZMod q)
    (k : ℤ) {x₀ : ℝ} (hx : x₀ ∈ Set.Icc 0 H) (hk : |(k : ℝ)| ≤ T)
    (hb : H / (((v * P : ℕ) : ℝ) * baseRadius ur u) ≤ U) :
    |‖D.physicalMean hvP hG rv label k x₀‖ - ‖D.digitalMean (P := P) rv label k‖| ≤
      2 * Real.pi * (T * (2 + U)) * logWidth (Fintype.card ι) mesh := by
  let x : D.Vertex := fun a ↦ Classical.choice (D.axis_ne a).to_subtype
  let r : D.R := Classical.choice D.row_ne.to_subtype
  exact (D.mean_freeze_le hc hvP hG rv label k x₀).trans
    (external_error_le rv (switchDigit v rv.val (label P)) k (D.radius_pos x r) hx
      (D.relative_le hc x r) hw hk hb)

/-- Uniformly for all full boxes, offsets, frequencies, and physical labels at
this height. In particular a physical bias `δ` gives digital bias at least
`δ/2` for `δ = 1/(log H)^K'`. Specialize `ι = Fin s` and `C = 4`. -/
theorem eventually_physical_freeze (C : ℝ) {B K K' Cg : ℝ}
    (hB : 0 ≤ B) (hCg : 0 < Cg) (hgap : B + K + K' < Cg) :
    ∀ᶠ H : ℝ in atTop, let L := Real.log H; let δ := 1 / L ^ K'
      ∀ (D : PrimeBox ι) (ur : ℝ) (u : ι → ℝ), D.InCells ur u (L ^ (-Cg)) →
      ∀ {v P : ℕ} [NeZero v] [NeZero P] (hvP : v.Coprime P)
        (hG : ∀ x r, (v * P).Coprime (D.radius x r)) (rv : ZMod v)
        (label : (q : ℕ) → ZMod q) (k : ℤ) (x₀ : ℝ), x₀ ∈ Set.Icc 0 H → |(k : ℝ)| ≤ L ^ K →
      H / (((v * P : ℕ) : ℝ) * baseRadius ur u) ≤ C * L ^ B →
      let phys := ‖D.physicalMean hvP hG rv label k x₀‖
      let dig := ‖D.digitalMean (P := P) rv label k‖
      |phys - dig| ≤ δ / 2 ∧ (δ ≤ phys → δ / 2 ≤ dig) := by
  filter_upwards [eventually_external_error (Fintype.card ι) C hB hCg hgap] with H he
  dsimp only at he ⊢
  intro D ur u hc v P _ _ hvP hG rv label k x₀ hx hk hb
  let x : D.Vertex := fun a ↦ Classical.choice (D.axis_ne a).to_subtype
  let r : D.R := Classical.choice D.row_ne.to_subtype
  have h := (D.mean_freeze_le hc hvP hG rv label k x₀).trans
    (he rv (switchDigit v rv.val (label P)) k (D.radius_pos x r) hx (D.relative_le hc x r) hk hb)
  exact ⟨h, fun hphys ↦ by linarith only [hphys, (abs_le.mp h).2]⟩

end PrimeBox
end
end Erdos970.RadialFreeze4
