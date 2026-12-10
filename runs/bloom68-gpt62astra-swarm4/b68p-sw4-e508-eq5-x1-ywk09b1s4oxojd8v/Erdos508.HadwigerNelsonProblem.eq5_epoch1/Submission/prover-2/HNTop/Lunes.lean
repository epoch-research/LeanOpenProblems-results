import Mathlib
import Submission.HNTop.Interface
import Submission.HNTop.Islands

/-! # The component and triple-locus obstructions for five open plane colors

Distances in the coloring hypotheses are Euclidean, while `Square` has the max metric.
The map `physical` changes from normalized square coordinates to the colored plane.
-/

namespace HNTop

open Set Filter
open scoped Topology

/-- Physical coordinates on the side-four square. -/
noncomputable def physical (x : Square) : ℂ :=
  4 * ((x.1.val : ℂ) + Complex.I * (x.2.val : ℂ))

@[continuity, fun_prop] theorem continuous_physical : Continuous physical := by
  unfold physical
  fun_prop

@[simp] theorem physical_re (x : Square) : (physical x).re = 4 * x.1.val := by
  norm_num [physical, Complex.mul_re, Complex.mul_im]

@[simp] theorem physical_im (x : Square) : (physical x).im = 4 * x.2.val := by
  norm_num [physical, Complex.mul_re, Complex.mul_im]

theorem four_mul_dist_le_physical (x y : Square) :
    4 * dist x y ≤ dist (physical x) (physical y) := by
  rw [Prod.dist_eq, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), max_le_iff]
  constructor
  · simpa [Subtype.dist_eq, Real.dist_eq, dist_eq_norm, Complex.sub_re, ← mul_sub, abs_mul]
      using Complex.abs_re_le_norm (physical x - physical y)
  · simpa [Subtype.dist_eq, Real.dist_eq, dist_eq_norm, Complex.sub_im, ← mul_sub, abs_mul]
      using Complex.abs_im_le_norm (physical x - physical y)

/-- Restrict the closed color supports to the square, after scaling. -/
noncomputable def squareColor (O : Fin 5 → Set ℂ) (i : Fin 5) : Set Square :=
  physical ⁻¹' closure (O i)

theorem squareColor_closed (O : Fin 5 → Set ℂ) (i : Fin 5) : IsClosed (squareColor O i) :=
  isClosed_closure.preimage continuous_physical

theorem squareColor_cover (O : Fin 5 → Set ℂ) (hd : Dense (⋃ i, O i)) :
    (⋃ i, squareColor O i) = univ := by
  simp only [squareColor, ← preimage_iUnion, ← closure_iUnion_of_finite, hd.closure_eq, preimage_univ]

/-- An open color point cannot see its own closed support at unit distance: translating
both endpoints by the same sufficiently small amount keeps the open endpoint in its color. -/
theorem dist_ne_one_open_closure {U : Set ℂ} (ho : IsOpen U)
    (hp : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1) {u y : ℂ} (hu : u ∈ U) (hy : y ∈ closure U) :
    dist u y ≠ 1 := by
  have hcont : Continuous fun z : ℂ ↦ u + (z - y) := by fun_prop
  obtain ⟨z, hz, hzU⟩ := mem_closure_iff.mp hy ((fun z ↦ u + (z - y)) ⁻¹' U)
    (ho.preimage hcont) (by simpa using hu)
  have hn := hp _ hz _ hzU
  simpa [dist_eq_norm, show u + (z - y) - z = u - y by abel] using hn

/-- Points strictly inside the first unit disk and strictly outside the second. -/
def directedLune (p q : ℂ) : Set ℂ := {u | dist u p < 1 ∧ 1 < dist u q}

theorem isOpen_directedLune (p q : ℂ) : IsOpen (directedLune p q) :=
  (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
    (isOpen_lt continuous_const (continuous_id.dist continuous_const))

/-- A connected set in one closed color excludes the corresponding open color from the
whole directed lune of any two of its points, by intermediate values. -/
theorem notMem_color_of_directedLune {U K : Set ℂ} (ho : IsOpen U)
    (hp : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1) (hK : K ⊆ closure U) (hc : IsPreconnected K)
    {p q u : ℂ} (hpK : p ∈ K) (hqK : q ∈ K) (hu : u ∈ directedLune p q) : u ∉ U := by
  intro huU
  obtain ⟨z, hz, he⟩ := hc.intermediate_value hpK hqK
    (f := dist u) (continuous_const.dist continuous_id).continuousOn ⟨hu.1.le, hu.2.le⟩
  exact dist_ne_one_open_closure ho hp huU (hK hz) he

/-- A preconnected subset of a closed physical color has diameter at most one, without
assuming that its points lie in the original open color. -/
theorem dist_le_one_of_preconnected_closure {U K : Set ℂ} (ho : IsOpen U)
    (hp : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1) (hK : K ⊆ closure U) (hc : IsPreconnected K)
    {p q : ℂ} (hpK : p ∈ K) (hqK : q ∈ K) : dist p q ≤ 1 := by
  by_contra! hfar
  obtain ⟨u, hu, huU⟩ := mem_closure_iff.mp (hK hpK) _ (isOpen_directedLune p q)
    ⟨by simp, hfar⟩
  exact notMem_color_of_directedLune ho hp hK hc hpK hqK hu huU

/-- The component-size hypothesis of the clean-link theorem. -/
theorem squareColor_hcomp (O : Fin 5 → Set ℂ) (hop : ∀ i, IsOpen (O i))
    (hproper : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) :
    ∀ i {K : Set Square}, K ⊆ squareColor O i → IsPreconnected K →
      ∀ x ∈ K, ∀ y ∈ K, dist x y < 1 := by
  intro i K hK hc x hx y hy
  have h := dist_le_one_of_preconnected_closure (hop i) (hproper i)
    (image_subset_iff.mpr hK) (hc.image physical continuous_physical.continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  linarith [four_mul_dist_le_physical x y]

/-- Arbitrarily small positive half-separations `t` matched to an odd closed unit star
of radius `r`. Its step is the `(n + 1)`st power of a `(6*n+5)`th root of unity. -/
private theorem small_star_parameters {D : ℝ} (hD : 0 < D) :
    ∃ (N : ℕ) (r t : ℝ) (z : ℂ), Odd N ∧ 0 < r ∧ 0 < t ∧ 2 * t < D ∧
      r ^ 2 + t ^ 2 = 1 ∧ ‖z‖ = 1 ∧ z ^ N = 1 ∧ r * ‖z - 1‖ = 1 := by
  let q (n : ℕ) : ℕ := 6 * n + 5
  let a (n : ℕ) : ℝ := Real.pi / 6 + (Real.pi / 6) / q n
  let r (n : ℕ) : ℝ := (2 * Real.sin (a n))⁻¹
  let t (n : ℕ) : ℝ := Real.sqrt (1 - r n ^ 2)
  have hq (n : ℕ) : (1 : ℝ) ≤ q n := by exact_mod_cast (show 1 ≤ q n by dsimp [q]; omega)
  have hqout : Tendsto (fun n ↦ (q n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ))
    · intro n
      exact_mod_cast (show n ≤ q n by dsimp [q]; omega)
    · exact tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop (𝓝 (Real.pi / 6)) := by
    simpa [a] using (tendsto_const_nhds (x := Real.pi / 6)).add (hqout.const_div_atTop (Real.pi / 6))
  have hr : Tendsto r atTop (𝓝 1) := by
    have hh := (Real.continuous_sin.tendsto (Real.pi / 6)).comp ha
    simpa [r, Real.sin_pi_div_six, Function.comp_def] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hh).inv₀ (by rw [Real.sin_pi_div_six]; norm_num)
  have ht : Tendsto (fun n ↦ 2 * t n) atTop (𝓝 0) := by
    simpa [t] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hr.pow 2)).sqrt)
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hD).exists
  have hp := Real.pi_pos
  have hqpos : 0 < (q n : ℝ) := lt_of_lt_of_le zero_lt_one (hq n)
  have ha_gt : Real.pi / 6 < a n := lt_add_of_pos_right _ (div_pos (by positivity) hqpos)
  have ha_le : a n ≤ Real.pi / 2 := by
    dsimp [a]
    linarith [div_le_self (show 0 ≤ Real.pi / 6 by positivity) (hq n)]
  have hsin : 1 / 2 < Real.sin (a n) := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, ha_le⟩ ha_gt
  have hcpos : 0 < 2 * Real.sin (a n) := by linarith
  have hrpos : 0 < r n := inv_pos.mpr hcpos
  have hrlt : r n < 1 := inv_lt_one_of_one_lt₀ (by linarith : 1 < 2 * Real.sin (a n))
  have hrad : 0 < 1 - r n ^ 2 := by nlinarith [mul_pos hrpos (sub_pos.mpr hrlt)]
  let z : ℂ := Complex.exp (Complex.I * ((2 * a n : ℝ) : ℂ))
  refine ⟨q n, r n, t n, z, ⟨3 * n + 2, by dsimp [q]; omega⟩, hrpos,
    Real.sqrt_pos.mpr hrad, hn, ?_, Complex.norm_exp_I_mul_ofReal _, ?_, ?_⟩
  · dsimp [t]; rw [Real.sq_sqrt hrad.le]; ring
  · have he : (q n : ℝ) * (2 * a n) = (n + 1 : ℝ) * (2 * Real.pi) := by
      dsimp [a]
      field_simp [hqpos.ne']
      dsimp [q]
      push_cast
      ring
    have he' : (q n : ℂ) * ((2 * a n : ℝ) : ℂ) = (↑(n + 1 : ℕ) : ℂ) * (2 * Real.pi) := by
      exact_mod_cast he
    have hz : (q n : ℂ) * (Complex.I * ((2 * a n : ℝ) : ℂ)) =
        (↑(n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination Complex.I * he'
    dsimp [z]; rw [← Complex.exp_nat_mul, hz, Complex.exp_nat_mul_two_pi_mul_I]
  · rw [show ‖z - 1‖ = ‖2 * Real.sin ((2 * a n) / 2)‖ from
      Complex.norm_exp_I_mul_ofReal_sub_one _]
    rw [show (2 * a n) / 2 = a n by ring, Real.norm_of_nonneg hcpos.le]
    exact inv_mul_cancel₀ hcpos.ne'

/-- No root of unity of odd order can be purely imaginary. In particular the star does
not need a generic choice of rotation to avoid the perpendicular bisector. -/
private theorem re_ne_zero_of_odd_root {N : ℕ} (ho : Odd N) {w : ℂ} (hw : w ^ N = 1) :
    w.re ≠ 0 := by
  intro hz
  have hconj : (starRingEnd ℂ) w = -w := Complex.ext (by simp [hz]) (by simp)
  have h := congr_arg (starRingEnd ℂ) hw
  rw [map_pow, hconj, ho.neg_pow, hw, map_one] at h
  norm_num at h

/-- On the circle `|v| = r`, the squared distances to the endpoints `±t` are
`1 ± 2t Re(v)`, so a point off the imaginary axis strictly separates them. -/
private theorem standard_star_lunes {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hcircle : r ^ 2 + t ^ 2 = 1) {w : ℂ} (hw : ‖w‖ = 1) (hwre : w.re ≠ 0) :
    (r : ℂ) * w ∈ directedLune (-(t : ℂ)) t ∪ directedLune (t : ℂ) (-t) := by
  let v := (r : ℂ) * w
  have hvr : ‖v‖ = r := by
    change ‖(r : ℂ) * w‖ = r
    rw [norm_mul, Complex.norm_of_nonneg hr.le, hw, mul_one]
  have hnorm : Complex.normSq v = r ^ 2 := by rw [← Complex.sq_norm, hvr]
  have hcross : (v * (starRingEnd ℂ) (t : ℂ)).re = t * v.re := by simp [Complex.mul_re, mul_comm]
  have hplus : dist v (- (t : ℂ)) ^ 2 = 1 + 2 * (t * v.re) := by
    rw [dist_eq_norm, sub_neg_eq_add, Complex.sq_norm, Complex.normSq_add, hnorm,
      Complex.normSq_ofReal, hcross]
    linarith only [hcircle]
  have hminus : dist v (t : ℂ) ^ 2 = 1 - 2 * (t * v.re) := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_sub, hnorm, Complex.normSq_ofReal, hcross]
    linarith only [hcircle]
  have hvre : v.re ≠ 0 := by rw [show v.re = r * w.re by simp [v]]; exact mul_ne_zero hr.ne' hwre
  rcases lt_or_gt_of_ne hvre with hneg | hpos
  · have hs := mul_neg_of_pos_of_neg ht hneg
    exact Or.inl ⟨lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith only [hplus, hs]),
      lt_of_pow_lt_pow_left₀ 2 dist_nonneg (by linarith only [hminus, hs])⟩
  · have hs := mul_pos ht hpos
    exact Or.inr ⟨lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith only [hminus, hs]),
      lt_of_pow_lt_pow_left₀ 2 dist_nonneg (by linarith only [hplus, hs])⟩

/-- Place the odd star in the two directed lunes of the prescribed centers by a rigid
motion. Only a closed walk (not an injective parametrization) is needed. -/
private theorem star_walk_in_lunes {p q : ℂ} {N : ℕ} {r t : ℝ} {z : ℂ}
    (ho : Odd N) (hr : 0 < r) (ht : 0 < t) (hpq : dist p q = 2 * t)
    (hcircle : r ^ 2 + t ^ 2 = 1) (hz : ‖z‖ = 1) (hroot : z ^ N = 1)
    (hchord : r * ‖z - 1‖ = 1) :
    ∃ v : ℕ → ℂ, v N = v 0 ∧ (∀ k, dist (v k) (v (k + 1)) = 1) ∧
      ∀ k, v k ∈ directedLune p q ∪ directedLune q p := by
  let e := (q - p) / ((2 * t : ℝ) : ℂ)
  have ht2 : 0 < 2 * t := by positivity
  have he : ‖e‖ = 1 := by
    rw [show ‖e‖ = ‖q - p‖ / ‖((2 * t : ℝ) : ℂ)‖ from norm_div _ _,
      ← dist_eq_norm, dist_comm, hpq, Complex.norm_of_nonneg ht2.le, div_self ht2.ne']
  let f (u : ℂ) := p + e * (u + (t : ℂ))
  have hf (u v : ℂ) : dist (f u) (f v) = dist u v := by
    dsimp [f]
    rw [dist_add_left, dist_eq_norm, ← mul_sub, norm_mul, he, one_mul, add_sub_add_right_eq_sub,
      dist_eq_norm]
  have hfneg : f (-t) = p := by simp [f]
  have hfpos : f t = q := by
    have hne : ((2 * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht2.ne'
    change p + (q - p) / ((2 * t : ℝ) : ℂ) * ((t : ℂ) + t) = q
    rw [← two_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, div_mul_cancel₀ _ hne]
    abel
  let u (k : ℕ) := (r : ℂ) * z ^ k
  refine ⟨fun k ↦ f (u k), by simp [u, hroot], ?_, ?_⟩
  · intro k
    rw [hf, dist_comm, dist_eq_norm]
    have heq : u (k + 1) - u k = (r : ℂ) * z ^ k * (z - 1) := by simp only [u, pow_succ]; ring
    rw [heq, norm_mul, norm_mul, Complex.norm_of_nonneg hr.le, norm_pow, hz, one_pow, mul_one]
    exact hchord
  · intro k
    have hw : (z ^ k) ^ N = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hroot, one_pow]
    have h := standard_star_lunes hr ht hcircle (by simp [hz] : ‖z ^ k‖ = 1)
      (re_ne_zero_of_odd_root ho hw)
    change (dist _ _ < 1 ∧ 1 < dist _ _) ∨ (dist _ _ < 1 ∧ 1 < dist _ _)
    rw [← hfneg, ← hfpos]; simp only [hf]
    exact h

/-- A finite configuration in an open window admits a common translation into a dense
open set, still inside the window. -/
private theorem translate_configuration {ι : Type*} [Finite ι] {U G : Set ℂ}
    (hU : IsOpen U) (hG : IsOpen G) (hd : Dense G) (v : ι → ℂ) (hv : ∀ i, v i ∈ U) :
    ∃ δ : ℂ, ∀ i, v i + δ ∈ U ∩ G := by
  let f (i : ι) (δ : ℂ) := v i + δ
  have hc (i) : Continuous (f i) := continuous_const.add continuous_id
  have hd' : Dense (⋂ i, f i ⁻¹' G) := dense_iInter_of_isOpen (fun i ↦ hG.preimage (hc i))
    (fun i ↦ hd.preimage (isOpenMap_add_left (v i)))
  have hU' : IsOpen (⋂ i, f i ⁻¹' U) := isOpen_iInter_of_finite fun i ↦ hU.preimage (hc i)
  obtain ⟨δ, hδU, hδG⟩ := hd'.inter_open_nonempty _ hU' ⟨0, mem_iInter.mpr (by simpa [f] using hv)⟩
  exact ⟨δ, fun i ↦ ⟨mem_iInter.mp hδU i, mem_iInter.mp hδG i⟩⟩

/-- Removing three distinct labels from five leaves at most two. -/
private theorem two_remaining : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
    ∃ d e : Fin 5, ∀ i, i ≠ a → i ≠ b → i ≠ c → i = d ∨ i = e := by decide

private theorem no_two_color_odd_walk {α : Type*} {N : ℕ} (ho : Odd N)
    (col : ℕ → α) {d e : α} (hc : ∀ k ≤ N, col k = d ∨ col k = e)
    (ha : ∀ k < N, col k ≠ col (k + 1)) (hclose : col N = col 0) : False := by
  have hskip (k : ℕ) (hk : k + 2 ≤ N) : col (k + 2) = col k := by
    have h0 := hc k (by omega)
    have h1 := hc (k + 1) (by omega)
    have h2 := hc (k + 2) hk
    have e0 := ha k (by omega)
    have e1 := ha (k + 1) (by omega)
    grind
  have hev (j : ℕ) (hj : 2 * j ≤ N) : col (2 * j) = col 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, hskip (2 * j) (by omega), ih (by omega)]
  obtain ⟨m, hm⟩ := ho
  exact ha (2 * m) (by omega) ((hev m (by omega)).trans ((hm ▸ hclose).symm))

/-- An open region excluding three of the five open colors cannot contain an odd
closed unit walk. Translate *one finite configuration*, not the edges separately. -/
private theorem no_forbidden_walk (O : Fin 5 → Set ℂ) (hop : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hproper : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {a b c : Fin 5} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {U : Set ℂ} (hU : IsOpen U)
    (hex : ∀ p ∈ U, p ∉ O a ∧ p ∉ O b ∧ p ∉ O c)
    {N : ℕ} (ho : Odd N) (v : ℕ → ℂ) (hclose : v N = v 0)
    (hedge : ∀ k, dist (v k) (v (k + 1)) = 1) (hv : ∀ k, v k ∈ U) : False := by
  classical
  obtain ⟨δ, hδ⟩ := translate_configuration hU (isOpen_iUnion hop) hd (fun k : Fin (N + 1) ↦ v k)
    fun k ↦ hv k
  let col (p : ℂ) : Fin 5 := if h : ∃ i, p ∈ O i then h.choose else 0
  have hcol {p : ℂ} (hp : p ∈ ⋃ i, O i) : p ∈ O (col p) := by
    have h := mem_iUnion.mp hp
    simpa only [col, dif_pos h] using h.choose_spec
  let C (k : ℕ) := col (v k + δ)
  have hδ' (k : ℕ) (hk : k ≤ N) : v k + δ ∈ U ∩ (⋃ i, O i) := hδ ⟨k, by omega⟩
  have hC (k : ℕ) (hk : k ≤ N) : v k + δ ∈ O (C k) := hcol (hδ' k hk).2
  obtain ⟨d, e, hde⟩ := two_remaining a b c hab hbc hac
  apply no_two_color_odd_walk ho C (d := d) (e := e) _ _ (by simp [C, hclose])
  · intro k hk
    obtain ⟨hna, hnb, hnc⟩ := hex _ (hδ' k hk).1
    have hm := hC k hk
    apply hde <;> intro h <;> rw [h] at hm <;> contradiction
  · intro k hk he
    have hm := hC k hk.le
    rw [he] at hm
    exact hproper _ _ hm _ (hC (k + 1) hk) (by simpa only [dist_add_right] using hedge k)

/-- The intersection of three specified distinct closed color supports in the plane is
totally disconnected. A nontrivial preconnected subset would realize every sufficiently
small separation, in particular one of the separations used to place an odd star. -/
theorem isTotallyDisconnected_triple_closure (O : Fin 5 → Set ℂ) (hop : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hproper : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {a b c : Fin 5} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsTotallyDisconnected (closure (O a) ∩ closure (O b) ∩ closure (O c)) := by
  intro K hK hc p hp q hq
  by_contra hpq
  obtain ⟨N, r, t, z, ho, hr, ht, hsmall, hcircle, hnorm, hroot, hchord⟩ :=
    small_star_parameters (dist_pos.mpr hpq)
  obtain ⟨q', hq', heq⟩ := hc.intermediate_value hp hq (f := dist p)
    (continuous_const.dist continuous_id).continuousOn
      ⟨by simpa using (show 0 ≤ 2 * t by positivity), hsmall.le⟩
  obtain ⟨v, hclose, hedge, hv⟩ := star_walk_in_lunes ho hr ht heq hcircle hnorm hroot hchord
  let U := directedLune p q' ∪ directedLune q' p
  have hex (i : Fin 5) (hKi : K ⊆ closure (O i)) (u : ℂ) (hu : u ∈ U) : u ∉ O i := by
    rcases hu with hu | hu
    · exact notMem_color_of_directedLune (hop i) (hproper i) hKi hc hp hq' hu
    · exact notMem_color_of_directedLune (hop i) (hproper i) hKi hc hq' hp hu
  exact no_forbidden_walk O hop hd hproper hab hbc hac
    ((isOpen_directedLune _ _).union (isOpen_directedLune _ _))
    (fun u hu ↦ ⟨hex a (fun _ h ↦ (hK h).1.1) u hu, hex b (fun _ h ↦ (hK h).1.2) u hu,
      hex c (fun _ h ↦ (hK h).2) u hu⟩) ho v hclose hedge hv

theorem physical_injective : Function.Injective physical := by
  intro x y he
  have h := four_mul_dist_le_physical x y
  rw [he, dist_self] at h
  exact dist_le_zero.mp (by linarith)

/-- Each of the individual triple intersections in normalized square coordinates is
also totally disconnected: the continuous, injective physical map takes preconnected
subsets into preconnected subsets of the corresponding plane intersection. -/
theorem squareColor_triple (O : Fin 5 → Set ℂ) (hop : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hproper : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {a b c : Fin 5} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsTotallyDisconnected (squareColor O a ∩ squareColor O b ∩ squareColor O c) := by
  intro K hK hc x hx y hy
  have htd := isTotallyDisconnected_triple_closure O hop hd hproper hab hbc hac
  exact physical_injective (htd (physical '' K) (image_subset_iff.mpr hK)
    (hc.image _ continuous_physical.continuousOn) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))

/-- The triple locus on the square is a finite union of closed totally disconnected sets.
This is the total-disconnectedness hypothesis of the clean-link theorem. -/
theorem squareColor_hT (O : Fin 5 → Set ℂ) (hop : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hproper : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) :
    IsTotallyDisconnected {x : Square | HasTriple (squareColor O) x} := by
  let J := {j : Fin 5 × Fin 5 × Fin 5 // j.1 ≠ j.2.1 ∧ j.2.1 ≠ j.2.2 ∧ j.1 ≠ j.2.2}
  let C (j : J) := squareColor O j.val.1 ∩ squareColor O j.val.2.1 ∩ squareColor O j.val.2.2
  have hset : {x : Square | HasTriple (squareColor O) x} = ⋃ j, C j := by
    ext x
    constructor
    · rintro ⟨a, b, c, hab, hbc, hac, ha, hb, hc⟩
      exact mem_iUnion.mpr ⟨⟨(a, b, c), hab, hbc, hac⟩, ⟨ha, hb⟩, hc⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact ⟨_, _, _, j.prop.1, j.prop.2.1, j.prop.2.2, hj.1.1, hj.1.2, hj.2⟩
  rw [hset]
  apply isTotallyDisconnected_iUnion_of_finite
  · intro j
    exact ((squareColor_closed O _).inter (squareColor_closed O _)).inter (squareColor_closed O _)
  · intro j
    exact squareColor_triple O hop hd hproper j.prop.1 j.prop.2.1 j.prop.2.2

#print axioms squareColor_hcomp
#print axioms squareColor_hT

end HNTop
