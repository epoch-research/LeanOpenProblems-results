import Mathlib

/-! # Stability of the size-biased arc moment bound

Vertex and arc averages are uniform on possibly different finite nonempty types.
The two losses in `gap_identity` are the cubic Jensen remainder on vertices
and the Cauchy–Schwarz remainder on arcs. No upper bound on `Z` is assumed.
-/

namespace HT713.Moment

open Finset
noncomputable section

/-- The uniform real average on the domain of `f`. -/
abbrev avg {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ := univ.expect f

private theorem avg_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g := expect_le_expect fun i _ => h i

private theorem avg_nn {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ avg f := expect_nonneg fun i _ => h i

variable {V A : Type*} [Fintype V] [Fintype A]

/-- The arc-target law is the vertex law tilted by the nonnegative weight `Z`
with normalizing constant `a`. Nonnegativity is supplied separately. -/
def SizeBiased (Z : V → ℝ) (t : A → V) (a : ℝ) : Prop :=
  ∀ f : V → ℝ, a * avg (fun i => f (t i)) = avg (fun v => Z v * f v)

variable [Nonempty V] [Nonempty A] {Z : V → ℝ} {t : A → V} {U : A → ℝ} {a : ℝ}

omit [Nonempty V] in
theorem SizeBiased.mean (h : SizeBiased Z t a) : avg Z = a := by
  simpa only [avg, Fintype.expect_one, mul_one] using (h (fun _ => 1)).symm

/-- Twice the tangent-line remainder for `z ↦ z √z` about `b²` (for `b ≥ 0`). -/
def vertexLoss (b z : ℝ) : ℝ := (Real.sqrt z - b)^2 * (2 * Real.sqrt z + b)

/-- Arc square remainder with comparison function `b * U`. At `b = 1` this is
`(√(z / u) - √u)²` for positive `u` and nonnegative `z`. -/
def arcLoss (b z u : ℝ) : ℝ := (Real.sqrt z - b * u)^2 / u

private theorem vertexLoss_nn {b : ℝ} (hb : 0 ≤ b) (z : ℝ) : 0 ≤ vertexLoss b z := by
  unfold vertexLoss; positivity

private theorem arcLoss_nn (b z : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ arcLoss b z u :=
  div_nonneg (sq_nonneg _) hu

/-- Exact joint gap; `b = √a` gives the sharp coefficient bound, while `b = 1`
controls both deviations from one. -/
theorem gap_identity (h : SizeBiased Z t a) (hZ : ∀ v, 0 ≤ Z v) (hU : ∀ i, 0 < U i) (b : ℝ) :
    b * avg (fun v => vertexLoss b (Z v)) + a * avg (fun i => arcLoss b (Z (t i)) (U i)) =
      a * avg (fun i => Z (t i) / U i) + a * b^2 * avg U - 3 * b^2 * a + b^4 := by
  have hv (v : V) : vertexLoss b (Z v) =
      2 * (Z v * Real.sqrt (Z v)) - (3 * b) * Z v + b^3 := by
    unfold vertexLoss
    conv_rhs => rw [← Real.sq_sqrt (hZ v)]
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  have he (i : A) : arcLoss b (Z (t i)) (U i) =
      Z (t i) / U i - (2 * b) * Real.sqrt (Z (t i)) + b^2 * U i := by
    unfold arcLoss
    field_simp [(hU i).ne']
    nlinarith only [Real.sq_sqrt (hZ (t i))]
  simp only [avg, hv, he, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    Fintype.expect_const]
  have hb := h (fun v => Real.sqrt (Z v))
  have hm := h.mean
  simp only [avg] at hb hm
  rw [← hb, hm]
  ring

/-- The sharp bound does not require an upper bound on any single arc weight. -/
theorem mean_le_ratio (h : SizeBiased Z t a) (ha : 0 < a) (hZ : ∀ v, 0 ≤ Z v)
    (hU : ∀ i, 0 < U i) (hEU : avg U ≤ 1) : a ≤ avg (fun i => Z (t i) / U i) := by
  let b := Real.sqrt a
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = a := Real.sq_sqrt ha.le
  have hg := gap_identity h hZ hU b
  have hpos := add_nonneg (mul_nonneg hb (avg_nn fun v => vertexLoss_nn hb (Z v)))
    (mul_nonneg ha.le (avg_nn fun i => arcLoss_nn b (Z (t i)) (hU i).le))
  rw [hg, show b^4 = a^2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hb2], hb2] at hpos
  apply le_of_mul_le_mul_left (a := a) _ ha
  nlinarith only [hpos, mul_le_mul_of_nonneg_left hEU (sq_nonneg a)]

/-- In the original deficit normalization the coefficient satisfies `a² ≤ 1 + δ`. -/
theorem sq_le_one_add (h : SizeBiased Z t a) (ha : 0 < a) (hZ : ∀ v, 0 ≤ Z v)
    (hU : ∀ i, 0 < U i) (hEU : avg U ≤ 1) {δ : ℝ}
    (hR : avg (fun i => Z (t i) / U i) ≤ (1 + δ) / a) : a^2 ≤ 1 + δ := by
  have hm := mean_le_ratio h ha hZ hU hEU
  simpa only [sq] using (le_div_iff₀ ha).mp (hm.trans hR)

/-! ## Quantitative stability -/

/-- The arc loss in the usual Cauchy–Schwarz form. -/
theorem arcLoss_one_eq {z u : ℝ} (hz : 0 ≤ z) (hu : 0 < u) :
    arcLoss 1 z u = (Real.sqrt (z / u) - Real.sqrt u)^2 := by
  have h : Real.sqrt z / Real.sqrt u - Real.sqrt u = (Real.sqrt z - u) / Real.sqrt u := by
    field_simp [(Real.sqrt_pos.mpr hu).ne']
    nlinarith only [Real.sq_sqrt hu.le]
  rw [Real.sqrt_div hz, h, div_pow, Real.sq_sqrt hu.le]
  simp [arcLoss]

private theorem avg_abs_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hs : avg (fun i => (f i)^2) ≤ r^2) : avg (fun i => |f i|) ≤ r := by
  apply (sq_le_sq₀ (avg_nn fun i => abs_nonneg (f i)) hr).mp
  refine le_trans ?_ hs
  simpa only [avg, mul_one, one_pow, sq_abs, Fintype.expect_one] using
    expect_mul_sq_le_sq_mul_sq univ (fun i => |f i|) (fun _ => (1 : ℝ))

private theorem sq_le_vloss (z : ℝ) : (Real.sqrt z - 1)^2 ≤ vertexLoss 1 z := by
  unfold vertexLoss
  nlinarith only [mul_nonneg (Real.sqrt_nonneg z) (sq_nonneg (Real.sqrt z - 1))]

private theorem sq_le_aloss (z : ℝ) {u : ℝ} (hu : 0 < u) (h₂ : u ≤ 2) :
    (Real.sqrt z - u)^2 ≤ 2 * arcLoss 1 z u := by
  calc
    _ = arcLoss 1 z u * u := by simp [arcLoss, div_mul_cancel₀ _ hu.ne']
    _ ≤ _ := by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left h₂ (arcLoss_nn 1 z hu.le)

-- Bounding the biased error uses the cubic loss, not a vertex degree cap.
private theorem bias_error {q : ℝ} (hq : 0 ≤ q) :
    q^2 * |q - 1| ≤ |q - 1| + (q - 1)^2 * (2 * q + 1) := by
  calc
    _ = |q - 1| + ((q - 1) * |q - 1|) * (q + 1) := by ring
    _ ≤ |q - 1| + (|q - 1| * |q - 1|) * (q + 1) := by
      gcongr
      exact le_abs_self _
    _ ≤ _ := by
      rw [← sq, sq_abs]
      gcongr
      linarith

private theorem square_error (q : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    |q^2 - u^2| ≤ (q - u)^2 + 2 * u * |q - u| := by
  calc
    _ = |(q-u)^2 + (2*u)*(q-u)| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans_eq (by
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*u)])

private theorem target_error {z u : ℝ} (hz : 0 ≤ z) (hu : 0 < u) (h₂ : u ≤ 2) :
    |z - 1| ≤ (Real.sqrt z - u)^2 + 4 * |Real.sqrt z - u| + 3 * |u - 1| := by
  have h₁ := square_error (Real.sqrt z) hu.le
  rw [Real.sq_sqrt hz] at h₁
  have h₂' : |u^2 - 1| = (u + 1) * |u - 1| := by
    rw [show u^2 - 1 = (u+1)*(u-1) by ring, abs_mul, abs_of_nonneg (by linarith)]
  have h := abs_sub_le z (u^2) 1
  rw [h₂'] at h
  linarith [mul_le_mul_of_nonneg_right h₂ (abs_nonneg (Real.sqrt z - u)),
    mul_le_mul_of_nonneg_right (show u + 1 ≤ 3 by linarith) (abs_nonneg (u - 1))]

/-- The finite near-one estimates. `target` uses the **arc** average, so it
controls the degree mass even on high-degree targets. The last field retains
the square residual before passing to absolute deviations. -/
structure NearOne (Z : V → ℝ) (t : A → V) (U : A → ℝ) (a ε : ℝ) : Prop where
  coeff : |a - 1| ≤ ε
  vertex : avg (fun v => |Z v - 1|) ≤ 6 * Real.sqrt ε
  param : avg (fun i => |U i - 1|) ≤ 12 * Real.sqrt ε
  target : avg (fun i => |Z (t i) - 1|) ≤ 60 * Real.sqrt ε
  residual : avg (fun i => (Real.sqrt (Z (t i) / U i) - Real.sqrt (U i))^2) ≤ 8 * ε

private theorem near_of_gap (h : SizeBiased Z t a) (hZ : ∀ v, 0 ≤ Z v)
    (hU : ∀ i, 0 < U i) (h₂ : ∀ i, U i ≤ 2) {ε : ℝ} (hε : 0 ≤ ε) (hs : ε ≤ 1/4)
    (hc : |a - 1| ≤ ε) (hg : avg (fun v => vertexLoss 1 (Z v)) +
      a * avg (fun i => arcLoss 1 (Z (t i)) (U i)) ≤ 4 * ε) : NearOne Z t U a ε := by
  let r := 2 * Real.sqrt ε
  let q := fun v => Real.sqrt (Z v)
  let L := avg (fun v => vertexLoss 1 (Z v))
  let R := avg (fun i => arcLoss 1 (Z (t i)) (U i))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr2 : r^2 = 4 * ε := by dsimp [r]; rw [mul_pow, Real.sq_sqrt hε]; ring
  have hr1 : r ≤ 1 := by nlinarith only [hr2, hs, sq_nonneg (r-1)]
  have hrs : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right hr1 hr]
  have ha : 1/2 ≤ a := by linarith only [(abs_le.mp hc).1, hs]
  have hL₀ : 0 ≤ L := avg_nn fun v => vertexLoss_nn zero_le_one (Z v)
  have hR₀ : 0 ≤ R := avg_nn fun i => arcLoss_nn 1 (Z (t i)) (hU i).le
  have hLR : L + a*R ≤ r^2 := hr2 ▸ hg
  have hL : L ≤ r^2 := by linarith only [hLR, mul_nonneg (show 0 ≤ a by linarith) hR₀]
  have hR : R ≤ 2*r^2 := by nlinarith only [hLR, hL₀, mul_nonneg (sub_nonneg.mpr ha) hR₀]
  have hvsq : avg (fun v => (q v - 1)^2) ≤ L := avg_mono fun v => sq_le_vloss (Z v)
  have hva : avg (fun v => |q v - 1|) ≤ r := avg_abs_le _ hr (hvsq.trans hL)
  have hbias : a * avg (fun i => |q (t i) - 1|) ≤ avg (fun v => |q v - 1|) + L := calc
    _ = _ := h (fun v => |q v - 1|)
    _ ≤ avg (fun v => |q v - 1| + vertexLoss 1 (Z v)) := avg_mono fun v => by
      simpa only [q, vertexLoss, Real.sq_sqrt (hZ v)] using bias_error (Real.sqrt_nonneg (Z v))
    _ = _ := expect_add_distrib ..
  have hba : avg (fun i => |q (t i) - 1|) ≤ 4*r := by
    nlinarith only [hbias, hva, hL, hrs, mul_nonneg (sub_nonneg.mpr ha)
      (avg_nn fun i => abs_nonneg (q (t i) - 1))]
  have hasq : avg (fun i => (q (t i) - U i)^2) ≤ 4*r^2 := calc
    _ ≤ avg (fun i => 2 * arcLoss 1 (Z (t i)) (U i)) :=
      avg_mono fun i => sq_le_aloss _ (hU i) (h₂ i)
    _ = 2 * R := (mul_expect ..).symm
    _ ≤ _ := by linarith only [hR]
  have haa : avg (fun i => |q (t i) - U i|) ≤ 2*r :=
    avg_abs_le _ (by positivity) (by nlinarith only [hasq])
  have hparam : avg (fun i => |U i - 1|) ≤ 6*r := calc
    _ ≤ avg (fun i => |q (t i) - U i| + |q (t i) - 1|) := avg_mono fun i => by
      rw [abs_sub_comm (q (t i)) (U i)]; exact abs_sub_le ..
    _ = _ + _ := expect_add_distrib ..
    _ ≤ _ := by linarith only [haa, hba]
  have hvert : avg (fun v => |Z v - 1|) ≤ 3*r := calc
    _ ≤ avg (fun v => (q v - 1)^2 + 2*|q v - 1|) := avg_mono fun v => by
      simpa only [q, Real.sq_sqrt (hZ v), one_pow, mul_one] using square_error (q v) zero_le_one
    _ = avg (fun v => (q v - 1)^2) + 2 * avg (fun v => |q v - 1|) := by
      simp only [avg, expect_add_distrib, ← mul_expect]
    _ ≤ _ := by linarith only [hvsq, hL, hrs, hva]
  have htgt : avg (fun i => |Z (t i) - 1|) ≤ 30*r := calc
    _ ≤ avg (fun i => (q (t i) - U i)^2 + 4*|q (t i) - U i| + 3*|U i - 1|) :=
      avg_mono fun i => target_error (hZ _) (hU i) (h₂ i)
    _ = avg (fun i => (q (t i) - U i)^2) + 4 * avg (fun i => |q (t i) - U i|) +
        3 * avg (fun i => |U i - 1|) := by simp only [avg, expect_add_distrib, ← mul_expect]
    _ ≤ _ := by linarith only [hasq, hrs, haa, hparam]
  refine ⟨hc, hvert.trans_eq (by dsimp [r]; ring), hparam.trans_eq (by dsimp [r]; ring),
    htgt.trans_eq (by dsimp [r]; ring), ?_⟩
  calc
    _ = R := expect_congr rfl fun i _ => (arcLoss_one_eq (hZ (t i)) (hU i)).symm
    _ ≤ _ := by linarith only [hR, hr2]

private theorem gap_one (h : SizeBiased Z t a) (hZ : ∀ v, 0 ≤ Z v) (hU : ∀ i, 0 < U i) :
    avg (fun v => vertexLoss 1 (Z v)) + a * avg (fun i => arcLoss 1 (Z (t i)) (U i)) =
      a * avg (fun i => Z (t i) / U i) + a * avg U - 3 * a + 1 := by
  simpa only [one_pow, one_mul, mul_one] using gap_identity h hZ hU 1

/-- Combined Jensen and arc residual budget under the original two deficits.
This estimate itself needs neither small deficits nor a pointwise upper bound on `U`. -/
theorem loss_le (h : SizeBiased Z t a) (ha : 0 < a) (hZ : ∀ v, 0 ≤ Z v)
    (hU : ∀ i, 0 < U i) (hEU : avg U ≤ 1) {ε δ : ℝ} (hlo : 1 - ε ≤ a)
    (hR : avg (fun i => Z (t i) / U i) ≤ (1 + δ) / a) :
    avg (fun v => vertexLoss 1 (Z v)) + a * avg (fun i => arcLoss 1 (Z (t i)) (U i)) ≤
      2 * ε + δ := by
  rw [gap_one h hZ hU]
  linarith only [(le_div_iff₀ ha).mp hR, mul_le_mul_of_nonneg_left hEU ha.le, hlo]

/-- **Finite near-equality theorem, original normalization.** Both deficits may
vary independently. For `e = max ε δ` the coefficient error is at most `e`,
the three L¹ errors are at most `6√e`, `12√e`, `60√e`, respectively, and the
arc square residual is at most `8e`. All constants are independent of the spaces. -/
theorem near_equality (h : SizeBiased Z t a) (hZ : ∀ v, 0 ≤ Z v) (hU : ∀ i, 0 < U i)
    (h₂ : ∀ i, U i ≤ 2) (hEU : avg U ≤ 1) {ε δ : ℝ} (hε : 0 ≤ ε) (hs : max ε δ ≤ 1/4)
    (hlo : 1 - ε ≤ a) (hR : avg (fun i => Z (t i) / U i) ≤ (1 + δ) / a) :
    NearOne Z t U a (max ε δ) := by
  have h₁ := le_max_left ε δ
  have h₂' := le_max_right ε δ
  have he := hε.trans h₁
  have ha : 0 < a := by linarith
  have hu := sq_le_one_add h ha hZ hU hEU hR
  apply near_of_gap h hZ hU h₂ he hs
  · exact abs_sub_le_iff.mpr ⟨by nlinarith only [hu, sq_nonneg (a-1), h₂', he], by linarith⟩
  · linarith only [loss_le h ha hZ hU hEU hlo hR, h₁, h₂', he]

/-- Alternative input with the raw arc moment bounded by `1 + ε` rather than
`(1 + δ)/a`. Only the *lower* coefficient bound is needed here, too. -/
theorem near_equality_of_ratio_le (h : SizeBiased Z t a) (hZ : ∀ v, 0 ≤ Z v)
    (hU : ∀ i, 0 < U i) (h₂ : ∀ i, U i ≤ 2) (hEU : avg U ≤ 1) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : ε ≤ 1/4) (hlo : 1 - ε ≤ a)
    (hR : avg (fun i => Z (t i) / U i) ≤ 1 + ε) : NearOne Z t U a ε := by
  have ha : 0 < a := by linarith
  have hhi := (mean_le_ratio h ha hZ hU hEU).trans hR
  apply near_of_gap h hZ hU h₂ hε hs (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  rw [gap_one h hZ hU]
  nlinarith only [hlo, hε, mul_le_mul_of_nonneg_left hR ha.le, mul_le_mul_of_nonneg_left hEU ha.le,
    mul_le_mul_of_nonneg_right (show a ≤ 2 by linarith) hε]

omit [Nonempty V] [Nonempty A] in
/-- Weighted mass of high targets. One can send the cutoff `κ` to zero slowly,
not just take a fixed exceptional-degree threshold. -/
theorem NearOne.target_tail {ε : ℝ} (H : NearOne Z t U a ε) {κ : ℝ} (hκ : 0 < κ) :
    avg (fun i => if 1 + κ ≤ Z (t i) then Z (t i) else 0) ≤ (1 + 1/κ) * (60 * Real.sqrt ε) := by
  have hp (z : ℝ) : (if 1 + κ ≤ z then z else 0) ≤ (1 + 1/κ) * |z - 1| := by
    split_ifs with hz
    · calc
        z = (z-1) + 1 := by ring
        _ ≤ (z-1) + (z-1)/κ := by gcongr; exact (one_le_div₀ hκ).mpr (by linarith)
        _ = _ := by rw [abs_of_nonneg (by linarith : 0 ≤ z-1)]; ring
    · positivity
  calc
    _ ≤ avg (fun i => (1 + 1/κ) * |Z (t i) - 1|) := avg_mono fun i => hp _
    _ = _ := (mul_expect ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left H.target (by positivity)

omit [Nonempty V] [Nonempty A] in
/-- Vertex second-moment loss on high-degree targets, i.e. the normalized
wedge mass centered there in the degree application. -/
theorem NearOne.wedge_tail {ε : ℝ} (H : NearOne Z t U a ε) (h : SizeBiased Z t a)
    (ha : 0 ≤ a) {κ : ℝ} (hκ : 0 < κ) :
    avg (fun v => if 1 + κ ≤ Z v then (Z v)^2 else 0) ≤ a * ((1 + 1/κ) * (60 * Real.sqrt ε)) := by
  calc
    _ = avg (fun v => Z v * (if 1 + κ ≤ Z v then Z v else 0)) :=
      expect_congr rfl fun v _ => by split_ifs <;> simp [sq]
    _ = _ := (h (fun v => if 1 + κ ≤ Z v then Z v else 0)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.target_tail hκ) ha

open Filter in
open scoped Topology in
/-- The sequential reading of the finite API, with no fixed ambient spaces. -/
theorem tendsto_near_equality {V A : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)] {Z : ∀ n, V n → ℝ} {U : ∀ n, A n → ℝ}
    {t : ∀ n, A n → V n} {a ε δ : ℕ → ℝ} (h : ∀ n, SizeBiased (Z n) (t n) (a n))
    (hz : ∀ n v, 0 ≤ Z n v) (hu : ∀ n i, 0 < U n i) (h₂ : ∀ n i, U n i ≤ 2)
    (heu : ∀ n, avg (U n) ≤ 1) (hε : ∀ n, 0 ≤ ε n) (hlo : ∀ n, 1 - ε n ≤ a n)
    (hR : ∀ n, avg (fun i => Z n (t n i) / U n i) ≤ (1 + δ n) / a n)
    (limε : Tendsto ε atTop (𝓝 0)) (limδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 1) ∧
      Tendsto (fun n => avg (fun v => |Z n v - 1|)) atTop (𝓝 0) ∧
      Tendsto (fun n => avg (fun i => |U n i - 1|)) atTop (𝓝 0) ∧
      Tendsto (fun n => avg (fun i => |Z n (t n i) - 1|)) atTop (𝓝 0) := by
  let e := fun n => max (ε n) (δ n)
  have he : Tendsto e atTop (𝓝 0) := by simpa only [max_self] using limε.max limδ
  have H : ∀ᶠ n in atTop, NearOne (Z n) (t n) (U n) (a n) (e n) :=
    (he.eventually_le_const (by norm_num : (0 : ℝ) < 1/4)).mono fun n hn =>
      near_equality (h n) (hz n) (hu n) (h₂ n) (heu n) (hε n) hn (hlo n) (hR n)
  have hb (c : ℝ) : Tendsto (fun n => c * Real.sqrt (e n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using he.sqrt.const_mul c
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr ?_, ?_, ?_, ?_⟩
  · simp only [Real.dist_eq]
    exact squeeze_zero' (.of_forall fun n => abs_nonneg _) (H.mono fun _ hn => hn.coeff) he
  all_goals apply squeeze_zero' (.of_forall fun n => expect_nonneg fun _ _ => abs_nonneg _)
  exacts [H.mono fun _ hn => hn.vertex, hb 6, H.mono fun _ hn => hn.param, hb 12,
    H.mono fun _ hn => hn.target, hb 60]

end
end HT713.Moment
