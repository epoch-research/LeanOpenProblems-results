import Submission.P773Kernel

/-!
# Split pair symbols on the free Gaussian pivot

A symbol keeps its own denominator and its exact radial carrier. A common
multiple is used only to compare an entry (or mean), not to define a feature.
The modular rotation is `π² / num π`, acting on two `ZMod d` coordinates.

* `feature_native` identifies the two cropped chirps exactly at `barπ * a`.
* `major_entry` compares the literal untruncated `raw` entry with the free
  product. `major_mean` uses the equal-index lattices `barπ` and `π` to
  compare the free single-prime mean with the product of two `mu`s.
* `major_entry_shell` and `major_mean_shell` give `1120/P^29` for prime
  norms in `[P,4P)`, `N = P^32`, common period `< P`, and `1+L ≤ P`.
* `panelEntry_eq`, `major_panel_form_shell`, and `scalar_feature_main_shell`
  give the independent-prime expansion, the `25/#U` diagonal cost, and the
  scalar witness. All major results take an explicit split of the remaining
  carrier; they do not assume a minor estimate or a native inverse theorem.
-/
namespace P773PairSymbol
open Finset P773Kernel P773PivotGrid P773Osc1D
open scoped ComplexConjugate NNReal
noncomputable section

/-- A rational part `a/d` and a residual bounded by `A` in units `1/M`. -/
structure Piece (d : ℕ) (M A x : ℝ) where
  a : ℤ
  bound : |(x - (a:ℝ)/d)*M| ≤ A

def Piece.slow {d : ℕ} {M A x : ℝ} (v : Piece d M A x) : ℝ := (x - (v.a:ℝ)/d)*M

lemma Piece.abs_slow {d : ℕ} {M A x : ℝ} (v : Piece d M A x) : |v.slow| ≤ A := v.bound

lemma Piece.error_le {d : ℕ} {M A x : ℝ} (v : Piece d M A x) (hM : 0 < M) :
    |x - (v.a:ℝ)/d| ≤ A/M :=
  (le_div_iff₀ hM).mpr (by simpa only [abs_mul, abs_of_pos hM] using v.bound)

/-- Constructor from an unnormalized slow error. -/
def Piece.of_error {d : ℕ} {M A x : ℝ} (a : ℤ) (hM : 0 < M)
    (h : |x-(a:ℝ)/d| ≤ A/M) : Piece d M A x :=
  ⟨a, by rw [abs_mul, abs_of_pos hM]; exact (le_div_iff₀ hM).mp h⟩

/-- Within-pair split for `chirp t h ⊗ chirp u k`. The carrier `t` is unrestricted. -/
structure Split (d N : ℕ) (A t h u k : ℝ) where
  quad : Piece d ((N:ℝ)^2) A (u-t)
  linRe : Piece d N A h
  linIm : Piece d N A k

/-- Passing to a multiple changes only the rational numerator. -/
def Piece.widen {d D : ℕ} {M A x : ℝ} (v : Piece d M A x) (hd : d ∣ D) (hD : 0 < D) :
    Piece D M A x where
  a := v.a * (D/d:ℕ)
  bound := by
    have hj := Nat.div_pos (Nat.le_of_dvd hD hd) (Nat.pos_of_dvd_of_pos hd hD)
    have hj' : ((D/d:ℕ):ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    have he : (D:ℝ) = (d:ℝ)*((D/d:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
    rw [Int.cast_mul, Int.cast_natCast, he, mul_div_mul_right _ _ hj']; exact v.bound

/-- One possible common period, bounded by the product, without any pairwise
coprimality requirement on the original denominators. -/
def period (a b c : ℕ) := (a.lcm b).lcm c

lemma period_data {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < period a b c ∧ a ∣ period a b c ∧ b ∣ period a b c ∧ c ∣ period a b c ∧
      period a b c ≤ a*b*c :=
  ⟨Nat.lcm_pos (Nat.lcm_pos ha hb) hc, (Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..),
    (Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_left ..), Nat.dvd_lcm_right ..,
    (Nat.lcm_le_mul (Nat.lcm_pos ha hb) hc).trans (Nat.mul_le_mul_right c (Nat.lcm_le_mul ha hb))⟩

/-- Assemble a single pair from three independently produced rational approximations. -/
def Split.ofPieces {dq dh dk N : ℕ} {A t h u k : ℝ} (q : Piece dq ((N:ℝ)^2) A (u-t))
    (r : Piece dh N A h) (i : Piece dk N A k) (hq : 0 < dq) (hr : 0 < dh) (hi : 0 < dk) :
    Split (period dq dh dk) N A t h u k :=
  let H := period_data hq hr hi
  ⟨q.widen H.2.1 H.1, r.widen H.2.2.1 H.1, i.widen H.2.2.2.1 H.1⟩

abbrev Res (d : ℕ) := ZMod d × ZMod d

/-- Rotation on the residue plane. Correct at native points whenever `num π` is a unit. -/
def rotMod (d : ℕ) (π : G) (v : Res d) : Res d :=
  let p := residue d (π^2)
  let j := (num π : ZMod d)⁻¹
  (j*(p.1*v.1 - p.2*v.2), j*(p.1*v.2 + p.2*v.1))

private lemma coords_mul (d : ℕ) (z w : G) :
    ((residue d z).1*(residue d w).1 - (residue d z).2*(residue d w).2,
     (residue d z).1*(residue d w).2 + (residue d z).2*(residue d w).1) = residue d (z*w) := by
  simp [residue, sub_eq_add_neg]

/-- Both rotations send `barπ * a` to `π * a`, in the residue and real planes. -/
lemma rotMod_native {d : ℕ} (π a : G) (hc : d.Coprime (num π)) :
    rotMod d π (residue d (star π*a)) = residue d (π*a) := by
  have hi : π^2*(star π*a) = (num π : G)*(π*a) := by
    rw [num, GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]; ring
  have huv := coords_mul d (π^2) (star π*a)
  rw [hi] at huv
  have hj : (num π : ZMod d)⁻¹ * (num π : ZMod d) = 1 := by
    rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one _ hc.symm
  calc
    _ = ((num π : ZMod d)⁻¹ * (residue d ((num π:G)*(π*a))).1,
         (num π : ZMod d)⁻¹ * (residue d ((num π:G)*(π*a))).2) :=
        congrArg (fun v : Res d => ((num π : ZMod d)⁻¹ * v.1, (num π : ZMod d)⁻¹ * v.2)) huv
    _ = _ := by generalize π*a = z; simp [residue, ← mul_assoc, hj]

lemma rotation_native (π a : G) (hπ : π ≠ 0) : rotation π * ((star π*a : G) : ℂ) = ((π*a : G) : ℂ) := by
  simpa [mul_comm] using rotation_pivot π 1 a hπ

/-- The ordinary additive phase of a residue. Its exponential, not its real lift,
is compatible with addition. -/
def frac (d : ℕ) (v : ZMod d) : ℝ := (v.val:ℝ)/d

lemma e_frac_int {d : ℕ} (hd : 0 < d) (m : ℤ) : e (frac d (m : ZMod d)) = e ((m:ℝ)/d) := by
  let : NeZero d := ⟨hd.ne'⟩
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hv := ZMod.val_intCast (n := d) m
  rw [Int.emod_def] at hv
  have he : ((m : ZMod d).val:ℝ) = (m:ℝ) - (d:ℝ)*((m/(d:ℤ):ℤ):ℝ) := by exact_mod_cast hv
  rw [frac, he, show ((m:ℝ) - d * ((m/(d:ℤ):ℤ):ℝ))/d = (m:ℝ)/d - ((m/(d:ℤ):ℤ):ℝ) by field_simp]
  exact e_sub_int _ _

variable {d N : ℕ} {A t h u k : ℝ}

/-- Rational polynomial on the endpoint residues. -/
def ratPhase (S : Split d N A t h u k) (v : Res d) : ℝ :=
  frac d (S.quad.a * v.2^2 + S.linRe.a * v.1 + S.linIm.a * v.2)

/-- Slow polynomial on the *normalized* endpoint. -/
def slowPhase (S : Split d N A t h u k) (z : ℂ) : ℝ :=
  S.quad.slow*z.im^2 + S.linRe.slow*z.re + S.linIm.slow*z.im

/-- The free single-prime feature. The leading carrier uses the exact norm
of the integer pivot. The real and modular rotations agree on native points,
but are evaluated separately on the free grid. -/
def Feature (S : Split d N A t h u k) (π Y : G) : ℂ := by
  classical
  exact if InSquare (rotation π) N (Y:ℂ) then
    e (t * Complex.normSq (Y:ℂ)) * e (ratPhase S (rotMod d π (residue d Y))) *
      e (slowPhase S (rotation π * ((Y:ℂ)/(N:ℂ)))) else 0

lemma norm_Feature_le (S : Split d N A t h u k) (π Y : G) : ‖Feature S π Y‖ ≤ 1 := by
  classical unfold Feature; split <;> simp

lemma feature_support (S : Split d N A t h u k) {π : G} (hπ : π ≠ 0) :
    Function.support (Feature S π) ⊆ box (2*(N:ℝ)) := by
  intro Y hY
  by_cases hp : InSquare (rotation π) N (Y:ℂ)
  · exact mem_box_of_norm_le (norm_le_of_pass (norm_rotation hπ) (s := rotation π) ⟨hp,hp⟩)
  · exact False.elim (hY (by simp [Feature, hp]))

/-- Entry of two independent single-prime features, with the kernel's normalization. -/
def entry {d' : ℕ} {A' s j v l : ℝ} (S : Split d N A t h u k) (T : Split d' N A' s j v l)
    (π τ : G) : ℂ := (∑ Y ∈ box (2*(N:ℝ)), Feature S π Y * conj (Feature T τ Y)) / (N:ℂ)^2

/-- Pairing with the constant function on the same pivot box. -/
def featureMean (S : Split d N A t h u k) (π : G) : ℂ :=
  (∑ Y ∈ box (2*(N:ℝ)), Feature S π Y) / (N:ℂ)^2

private lemma square_iff_roots (z : G) :
    (|(z:ℂ).re| ≤ (N:ℝ) ∧ |(z:ℂ).im| ≤ (N:ℝ)) ↔ z.re ∈ rootI N ∧ z.im ∈ rootI N := by
  simp only [← GaussianInt.intCast_re, ← GaussianInt.intCast_im, abs_le, rootI, mem_Icc]
  norm_cast

private lemma e_ratPhase_residue (S : Split d N A t h u k) (hd : 0 < d) (z : G) :
    e (ratPhase S (residue d z)) =
      e (((S.quad.a:ℝ)*(z.im:ℝ)^2 + (S.linRe.a:ℝ)*z.re + (S.linIm.a:ℝ)*z.im)/d) := by
  let m : ℤ := S.quad.a*z.im^2 + S.linRe.a*z.re + S.linIm.a*z.im
  simpa only [ratPhase, residue, m, Int.cast_add, Int.cast_mul, Int.cast_pow] using e_frac_int hd m

private lemma slowPhase_unscale (S : Split d N A t h u k) (hN : N ≠ 0) (z : ℂ) :
    slowPhase S (z/(N:ℂ)) = (u-t - (S.quad.a:ℝ)/d)*z.im^2 +
      (h-(S.linRe.a:ℝ)/d)*z.re + (k-(S.linIm.a:ℝ)/d)*z.im := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  simp only [slowPhase, Piece.slow, Complex.div_natCast_im, Complex.div_natCast_re]
  field_simp [hn]

/-- Exact identification with the two cropped chirps on the single native lattice. -/
theorem feature_native (S : Split d N A t h u k) (hd : 0 < d) (hN : 0 < N) (π a : G)
    (hπ : π ≠ 0) (hc : d.Coprime (num π)) :
    Feature S π (star π*a) = tensor N (chirp t h) (chirp u k) (π*a) := by
  classical
  let z := π*a
  have hrot : rotation π * ((star π*a:G):ℂ) = (z:ℂ) := rotation_native _ _ hπ
  have hn : Complex.normSq ((star π*a:G):ℂ) = Complex.normSq (z:ℂ) := by
    rw [← hrot, Complex.normSq_mul, ← Complex.sq_norm (rotation π), norm_rotation hπ]; ring
  have hg : InSquare (rotation π) N ((star π*a:G):ℂ) ↔ z.re ∈ rootI N ∧ z.im ∈ rootI N := by
    unfold InSquare; rw [hrot]; exact square_iff_roots z
  change _ = tensor N _ _ z
  by_cases hz : z.re ∈ rootI N ∧ z.im ∈ rootI N
  · rw [Feature, if_pos (hg.mpr hz), hn, rotMod_native π a hc, mul_div_assoc' (rotation π), hrot]
    rw [e_ratPhase_residue S hd z, slowPhase_unscale S hN.ne']
    simp only [tensor, crop, if_pos hz.1, if_pos hz.2, chirp, ← e_add, Complex.normSq_apply,
      ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    congr 1; ring
  · rw [Feature, if_neg (fun hp => hz (hg.mp hp))]
    by_cases hx : z.re ∈ rootI N
    · simp [tensor, crop, hx, show z.im ∉ rootI N from fun hy => hz ⟨hx,hy⟩]
    · simp [tensor, crop, hx]

/-! ### The common grid test and its regularity -/

/-- Reduce a residue pair from any common multiple. -/
def reduce {d D : ℕ} (hD : d ∣ D) (v : Res D) : Res d :=
  (ZMod.castHom hD (ZMod d) v.1, ZMod.castHom hD (ZMod d) v.2)

@[simp] lemma reduce_residue {d D : ℕ} (hD : d ∣ D) (Y : G) :
    reduce hD (residue D Y) = residue d Y := by
  simp only [reduce, residue, map_intCast]

private def carrierRat {dc : ℕ} {M B x : ℝ} (C : Piece dc M B x) (v : Res dc) : ℝ :=
  frac dc (C.a * (v.1^2 + v.2^2))

private lemma carrier_split {dc : ℕ} {B x : ℝ} (C : Piece dc ((N:ℝ)^2) B x) (hc : 0 < dc)
    (hN : 0 < N) (Y : G) : e (x*Complex.normSq (Y:ℂ)) =
      e (carrierRat C (residue dc Y)) * e (C.slow * Complex.normSq ((Y:ℂ)/(N:ℂ))) := by
  have hr : e (carrierRat C (residue dc Y)) = e (((C.a:ℝ)*((Y.re:ℝ)^2+(Y.im:ℝ)^2))/dc) := by
    have H := e_frac_int hc (C.a*(Y.re^2+Y.im^2))
    simp only [Int.cast_mul, Int.cast_add, Int.cast_pow] at H
    simp only [carrierRat, residue]
    exact H
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hr, ← e_add, Complex.normSq_div, Complex.normSq_natCast, Piece.slow, Complex.normSq_apply]
  simp only [← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  congr 1; field_simp [hn]; ring

variable {d' dc D : ℕ} {B E s j v l : ℝ}

/-- The periodic multiplier for an entry. No assertion is needed about the
regularity or the size of any of the rational numerators. -/
def entryMod (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (C : Piece dc ((N:ℝ)^2) E (t-s)) (hd : d ∣ D) (hd' : d' ∣ D) (hc : dc ∣ D)
    (π τ : G) (i : Res D) : ℂ :=
  e (carrierRat C (reduce hc i) + ratPhase S (rotMod d π (reduce hd i)) -
    ratPhase T (rotMod d' τ (reduce hd' i)))

/-- The slow exponential remaining after cancelling the exact common carrier. -/
def entrySlow (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (C : Piece dc ((N:ℝ)^2) E (t-s)) (r q : ℂ) (z : ℂ) : ℂ :=
  e (C.slow*Complex.normSq z + slowPhase S (r*z) - slowPhase T (q*z))

lemma test_eq_features (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (C : Piece dc ((N:ℝ)^2) E (t-s)) (hd : d ∣ D) (hd' : d' ∣ D) (hc : dc ∣ D)
    (hc0 : 0 < dc) (hN : 0 < N) (π τ Y : G) :
    test D (rotation π) (rotation τ) N (entryMod S T C hd hd' hc π τ)
      (entrySlow S T C (rotation π) (rotation τ)) Y = Feature S π Y * conj (Feature T τ Y) := by
  classical
  by_cases hp : InSquare (rotation π) N (Y:ℂ) <;> by_cases hq : InSquare (rotation τ) N (Y:ℂ)
  all_goals simp only [test, masked, Pass, Feature, hp, hq, and_self, false_and, and_false,
    if_true, if_false, map_zero, mul_zero, zero_mul]
  simp only [entryMod, entrySlow, reduce_residue, map_mul, conj_e]
  let n := Complex.normSq (Y:ℂ)
  let a := ratPhase S (rotMod d π (residue d Y))
  let b := ratPhase T (rotMod d' τ (residue d' Y))
  let f := slowPhase S (rotation π*((Y:ℂ)/(N:ℂ)))
  let g := slowPhase T (rotation τ*((Y:ℂ)/(N:ℂ)))
  have hr : e (t*n)*e a*e f*(e (-(s*n))*e (-b)*e (-g)) = e ((t-s)*n)*e (a+f-b-g) := by
    simp only [← e_add]; congr 1; ring
  rw [hr, carrier_split C hc0 hN]
  simp only [← e_add, Complex.ofReal_natCast]; congr 1; dsimp only [a,b,f,g]; ring

private lemma chord_two (x y : ℝ) : ‖e x-e y‖ ≤ 8*|x-y| := by
  have hh : e x-e y = (e (x-y)-1)*e y := by rw [sub_mul, ← e_add, sub_add_cancel, one_mul]
  rw [hh, norm_mul, norm_e, mul_one]; exact chord_upper _

private lemma sq_diff {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |x^2-y^2| ≤ 4*|x-y| := by
  rw [show x^2-y^2 = (x+y)*(x-y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le x y).trans (by linarith)) (abs_nonneg _)

private lemma normSq_variation {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    |Complex.normSq x - Complex.normSq y| ≤ 4*‖x-y‖ := by
  simp only [← Complex.sq_norm]
  exact (sq_diff (by simpa using hx) (by simpa using hy)).trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num))

private lemma slow_variation (S : Split d N A t h u k) {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    |slowPhase S x-slowPhase S y| ≤ 6*A*‖x-y‖ := by
  have hA := (abs_nonneg _).trans S.quad.abs_slow
  have hre : |x.re-y.re| ≤ ‖x-y‖ := Complex.abs_re_le_norm (x-y)
  have him : |x.im-y.im| ≤ ‖x-y‖ := Complex.abs_im_le_norm (x-y)
  have hq := (sq_diff ((Complex.abs_im_le_norm x).trans hx) ((Complex.abs_im_le_norm y).trans hy)).trans
      (mul_le_mul_of_nonneg_left him (by norm_num))
  rw [show slowPhase S x-slowPhase S y = S.quad.slow*(x.im^2-y.im^2) +
    S.linRe.slow*(x.re-y.re) + S.linIm.slow*(x.im-y.im) by unfold slowPhase; ring]
  calc
    _ ≤ |S.quad.slow*(x.im^2-y.im^2)| + |S.linRe.slow*(x.re-y.re)| + |S.linIm.slow*(x.im-y.im)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ A*(4*‖x-y‖) + A*‖x-y‖ + A*‖x-y‖ := by
      simp only [abs_mul]; gcongr
      · exact S.quad.abs_slow
      · exact S.linRe.abs_slow
      · exact S.linIm.abs_slow
    _ = _ := by ring

/-- A real Lipschitz constant on the normalized radius-two disk. -/
def cost (A B E : ℝ) : ℝ := 8*(6*A+6*B+4*E)

lemma cost_nonneg (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (C : Piece dc ((N:ℝ)^2) E (t-s)) : 0 ≤ cost A B E := by
  have h₁ := (abs_nonneg _).trans S.quad.abs_slow
  have h₂ := (abs_nonneg _).trans T.quad.abs_slow
  have h₃ := (abs_nonneg _).trans C.abs_slow
  unfold cost; positivity

lemma entrySlow_lipschitz (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (C : Piece dc ((N:ℝ)^2) E (t-s)) {r q : ℂ} (hr : ‖r‖ = 1) (hq : ‖q‖ = 1) :
    LipschitzOnWith ⟨cost A B E, cost_nonneg S T C⟩ (entrySlow S T C r q) (Metric.closedBall 0 2) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [Metric.mem_closedBall, dist_zero_right] at hx hy
  rw [dist_eq_norm, dist_eq_norm]
  have rotBound (r : ℂ) (hr : ‖r‖ = 1) (x : ℂ) : ‖r*x‖ = ‖x‖ := by rw [norm_mul, hr, one_mul]
  have hs := slow_variation S ((rotBound r hr x).symm ▸ hx) ((rotBound r hr y).symm ▸ hy)
  have ht := slow_variation T ((rotBound q hq x).symm ▸ hx) ((rotBound q hq y).symm ▸ hy)
  rw [← mul_sub, rotBound r hr] at hs
  rw [← mul_sub, rotBound q hq] at ht
  have hc := mul_le_mul C.abs_slow (normSq_variation hx hy) (abs_nonneg _) ((abs_nonneg _).trans C.abs_slow)
  change ‖e _ - e _‖ ≤ cost A B E * ‖x-y‖
  refine (chord_two _ _).trans ?_
  rw [show C.slow*Complex.normSq x + slowPhase S (r*x) - slowPhase T (q*x) -
      (C.slow*Complex.normSq y + slowPhase S (r*y) - slowPhase T (q*y)) =
      (C.slow*(Complex.normSq x-Complex.normSq y) + (slowPhase S (r*x)-slowPhase S (r*y))) -
      (slowPhase T (q*x)-slowPhase T (q*y)) by ring]
  calc
    _ ≤ 8*((|C.slow| * |Complex.normSq x-Complex.normSq y| + |slowPhase S (r*x)-slowPhase S (r*y)|) +
        |slowPhase T (q*x)-slowPhase T (q*y)|) := by
      gcongr
      rw [← abs_mul]; exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 8*((E*(4*‖x-y‖) + 6*A*‖x-y‖) + 6*B*‖x-y‖) := by gcongr
    _ = _ := by unfold cost; ring

/-! ### Replacing the native lattice by the free pivot -/

/-- Compensated feature entry sampled on a sublattice. -/
def sampled (S : Split d N A t h u k) (T : Split d' N B s j v l) (b π τ : G) : ℂ :=
  (num b:ℂ) * (∑ᶠ a : G, Feature S π (b*a) * conj (Feature T τ (b*a))) / (N:ℂ)^2

/-- The grid comparison before identifying a particular native lattice. This
form also works on the single-prime lattices needed for the mean. -/
theorem entry_grid_bound (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (C : Piece dc ((N:ℝ)^2) E (t-s)) (hd : d ∣ D) (hd' : d' ∣ D) (hc : dc ∣ D)
    (hD : 0 < D) (hN : 0 < N) (b π τ : G) (hb : b ≠ 0) (hπ : π ≠ 0) (hτ : τ ≠ 0)
    (hcop : D.Coprime (num b)) (hsize : Real.sqrt (num b:ℝ) ≤ N) :
    ‖sampled S T b π τ - entry S T π τ‖ ≤
      280*(1+cost A B E)*((D:ℝ)*Real.sqrt (num b:ℝ)/N) := by
  let m := entryMod S T C hd hd' hc π τ
  let w := entrySlow S T C (rotation π) (rotation τ)
  have H Y : test D (rotation π) (rotation τ) N m w Y = Feature S π Y * conj (Feature T τ Y) :=
    test_eq_features S T C hd hd' hc (Nat.pos_of_dvd_of_pos hc hD) hN π τ Y
  have Hn : native b D (rotation π) (rotation τ) N m w = sampled S T b π τ := by
    simp only [native, sampled, num, H, Complex.ofReal_natCast]
  have Hf : free D (rotation π) (rotation τ) N m w = entry S T π τ := by
    rw [free, finsum_eq_sum_of_support_subset _ (free_support _ _ _ (norm_rotation hπ) _ _ _)]
    simp only [entry, H, Complex.ofReal_natCast]
  rw [← Hn, ← Hf]
  exact native_free_bound b hb D hD hcop N hsize _ _ (norm_rotation hπ) (norm_rotation hτ)
    m (fun _ => (norm_e _).le) w _ (fun _ _ => (norm_e _).le)
    (entrySlow_lipschitz S T C (norm_rotation hπ) (norm_rotation hτ))

lemma num_pivot (π τ : G) : num (star π * star τ) = num π * num τ := by
  simp [num, Zsqrtd.norm_mul, Zsqrtd.norm_conj, Int.natAbs_mul]

lemma num_beta (π τ : G) : num (beta π τ) = num π * num τ := by
  simp [num, beta, Zsqrtd.norm_mul, Zsqrtd.norm_conj, Int.natAbs_mul]

private lemma pivot_lower {P : ℕ} {π τ : G} (hp : P ≤ num π) (ht : P ≤ num τ) :
    (P:ℝ) ≤ Real.sqrt ((num π:ℝ)*num τ) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [sq]; exact_mod_cast Nat.mul_le_mul hp ht

private lemma ne_of_num {π : G} (hp : 0 < num π) : π ≠ 0 := by
  rintro rfl; simp [num] at hp

/-- The native summands recover the two kernel endpoints in their original
order. This is exact, and does not require a split of the difference of carriers. -/
lemma sampled_eq_raw {P : ℕ} (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (hP : 0 < P) (hN : 0 < N) (hd : 0 < d) (hd' : 0 < d') (π τ : G)
    (hp : P ≤ num π) (ht : P ≤ num τ) (hcπ : d.Coprime (num π)) (hcτ : d'.Coprime (num τ)) :
    sampled S T (star π*star τ) π τ = raw P N false (beta π τ)
      (tensor N (chirp t h) (chirp u k)) (tensor N (chirp s j) (chirp v l)) := by
  classical
  let b := star π*star τ
  have hπ := ne_of_num (hP.trans_le hp)
  have hτ := ne_of_num (hP.trans_le ht)
  have hlen : (P:ℝ) ≤ ‖(b:ℂ)‖ := by
    rw [length_eq_sqrt, ← num, show num b = _ from num_pivot π τ, Nat.cast_mul]; exact pivot_lower hp ht
  have hpair a : Feature S π (b*a) * conj (Feature T τ (b*a)) =
      tensor N (chirp t h) (chirp u k) (a*beta π τ) *
      conj (tensor N (chirp s j) (chirp v l) (a*star (beta π τ))) := by
    have h₁ := feature_native S hd hN π (star τ*a) hπ hcπ
    have h₂ := feature_native T hd' hN τ (star π*a) hτ hcτ
    simpa only [b, beta, star_mul, star_star, mul_comm, mul_left_comm, mul_assoc] using
      congrArg₂ (fun x y : ℂ => x*conj y) h₁ h₂
  have hsup : Function.support (fun a => Feature S π (b*a) * conj (Feature T τ (b*a))) ⊆ alphaBox P N := by
    intro a ha
    have hz : InSquare (rotation π) N ((b*a:G):ℂ) := by
      by_contra H; exact ha (by simp only [Feature, if_neg H, zero_mul])
    have hh := norm_le_of_pass (norm_rotation hπ) (s := rotation π) ⟨hz,hz⟩
    apply mem_box_of_norm_le
    rw [le_div_iff₀ (by exact_mod_cast hP : (0:ℝ) < P), mul_comm]
    rw [GaussianInt.toComplex_mul, norm_mul] at hh
    exact (mul_le_mul_of_nonneg_right hlen (norm_nonneg _)).trans hh
  change (num b:ℂ) * _ / _ = _
  rw [finsum_eq_sum_of_support_subset _ hsup]
  simp only [hpair, raw, Bool.false_eq_true, false_and, if_false, b, num_pivot, num_beta]
  ring

/-- Fixed-prime major entry comparison on the literal pure chirp tensors of
`P773Kernel.raw ... false`. The two features do not depend on `C` or `D`.
Only divisibility (not equality of the three original periods) is required. -/
theorem major_entry {P : ℕ} (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (C : Piece dc ((N:ℝ)^2) E (t-s)) (hd : d ∣ D) (hd' : d' ∣ D) (hc : dc ∣ D)
    (hD : 0 < D) (hP : 0 < P) (hN : 0 < N) (π τ : G) (hp : P ≤ num π) (ht : P ≤ num τ)
    (hcop : D.Coprime (num π * num τ)) (hsize : Real.sqrt ((num π:ℝ)*num τ) ≤ N) :
    ‖raw P N false (beta π τ) (tensor N (chirp t h) (chirp u k))
        (tensor N (chirp s j) (chirp v l)) - entry S T π τ‖ ≤
      280*(1+cost A B E)*((D:ℝ)*Real.sqrt ((num π:ℝ)*num τ)/N) := by
  have hπ := ne_of_num (hP.trans_le hp)
  have hτ := ne_of_num (hP.trans_le ht)
  obtain ⟨hcπ,hcτ⟩ := Nat.coprime_mul_iff_right.mp hcop
  rw [← sampled_eq_raw S T hP hN (Nat.pos_of_dvd_of_pos hd hD) (Nat.pos_of_dvd_of_pos hd' hD)
    π τ hp ht (Nat.Coprime.of_dvd_left hd hcπ) (Nat.Coprime.of_dvd_left hd' hcτ)]
  simpa only [num_pivot, Nat.cast_mul] using entry_grid_bound S T C hd hd' hc hD hN
    (star π*star τ) π τ (by simp [hπ,hτ]) hπ hτ (by simpa only [num_pivot] using hcop)
      (by simpa only [num_pivot,Nat.cast_mul] using hsize)

/-- Rational prime norms in the full shell `[P,4P)`. -/
def InShell (P : ℕ) (π : G) : Prop := (num π).Prime ∧ P ≤ num π ∧ num π < 4*P

lemma InShell.coprime {P D : ℕ} {π : G} (H : InShell P π) (hD : 0 < D) (hDP : D < P) :
    D.Coprime (num π) := (H.1.coprime_iff_not_dvd.mpr <| fun hd =>
      (not_le_of_gt (hDP.trans_le H.2.1)) (Nat.le_of_dvd hD hd)).symm

private lemma shell_size {P : ℕ} (hP : 2 ≤ P) : 4*(P:ℝ) ≤ (P:ℝ)^32 := by
  have h : (2:ℝ) ≤ P := by exact_mod_cast hP
  calc
    _ ≤ (P:ℝ)^2*P := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (P:ℝ)^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

private lemma shell_length {P : ℕ} {π τ : G} (hp : InShell P π) (ht : InShell P τ) :
    Real.sqrt ((num π:ℝ)*num τ) ≤ 4*P := by
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [sq]; exact_mod_cast Nat.mul_le_mul hp.2.2.le ht.2.2.le

/-- Power saving for the full prime-norm shell, with all denominators and
`1+L` at most the prime scale. The strict period bound guarantees coprimality. -/
theorem major_entry_shell {P : ℕ} (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (C : Piece dc ((N:ℝ)^2) E (t-s)) (hd : d ∣ D) (hd' : d' ∣ D) (hc : dc ∣ D)
    (hD : 0 < D) (hP : 2 ≤ P) (hN : N = P^32) (hDP : D < P) (hL : 1+cost A B E ≤ P)
    (π τ : G) (hp : InShell P π) (ht : InShell P τ) :
    ‖raw P N false (beta π τ) (tensor N (chirp t h) (chirp u k))
        (tensor N (chirp s j) (chirp v l)) - entry S T π τ‖ ≤ 1120/(P:ℝ)^29 := by
  have hp0 : 0 < P := by omega
  have hn0 : 0 < N := by rw [hN]; positivity
  have hn : (N:ℝ) = (P:ℝ)^32 := by exact_mod_cast hN
  have hl := shell_length hp ht
  have hdP : (D:ℝ) ≤ P := by exact_mod_cast hDP.le
  have he := major_entry S T C hd hd' hc hD hp0 hn0 π τ hp.2.1 ht.2.1
    ((hp.coprime hD hDP).mul_right (ht.coprime hD hDP)) (hl.trans ((shell_size hP).trans_eq hn.symm))
  refine he.trans ?_
  rw [hn]
  calc
    _ ≤ 280*(P:ℝ)*(P*(4*P)/(P:ℝ)^32) := by gcongr
    _ = _ := by field_simp; ring

/-! ### Comparing a single feature with the product of scalar means -/

/-- Constant chirps, including the same square gate as the original symbol. -/
private def zeroSplit (d N : ℕ) : Split d N 0 0 0 0 0 where
  quad := ⟨0, by simp⟩
  linRe := ⟨0, by simp⟩
  linIm := ⟨0, by simp⟩

private lemma mul_dummy (S : Split d N A t h u k) (π Y : G) :
    Feature S π Y * conj (Feature (zeroSplit d N) π Y) = Feature S π Y := by
  classical
  by_cases hg : InSquare (rotation π) N (Y:ℂ)
  · have hz : Feature (zeroSplit d N) π Y = 1 := by
      simp [Feature, hg, zeroSplit, ratPhase, frac, slowPhase, Piece.slow, e]
    simp [hz]
  · simp only [Feature, if_neg hg, zero_mul]

private def sampleMean (S : Split d N A t h u k) (b π : G) : ℂ :=
  (num b:ℂ) * (∑ᶠ a : G, Feature S π (b*a)) / (N:ℂ)^2

private lemma mean_grid_bound (S : Split d N A t h u k) (C : Piece dc ((N:ℝ)^2) E t)
    (hd : d ∣ D) (hc : dc ∣ D) (hD : 0 < D) (hN : 0 < N) (b π : G) (hb : b ≠ 0) (hπ : π ≠ 0)
    (hcop : D.Coprime (num b)) (hsize : Real.sqrt (num b:ℝ) ≤ N) :
    ‖sampleMean S b π - featureMean S π‖ ≤ 280*(1+cost A 0 E)*((D:ℝ)*Real.sqrt (num b:ℝ)/N) := by
  have C' : Piece dc ((N:ℝ)^2) E (t-0) := by simpa only [sub_zero] using C
  simpa only [sampled, entry, sampleMean, featureMean, mul_dummy] using
    entry_grid_bound S (zeroSplit d N) C' hd hd hc hD hN b π π hb hπ hπ hcop hsize

lemma feature_one (S : Split d N A t h u k) (hd : 0 < d) (hN : 0 < N) (Y : G) :
    Feature S 1 Y = tensor N (chirp t h) (chirp u k) Y := by
  simpa only [star_one, one_mul] using feature_native S hd hN 1 Y one_ne_zero (by simp [num])

/-- The ordinary, unrotated sum factors on the *closed* square. Its
normalization is `1/N²`, not the inverse cardinality of that square. -/
lemma tensor_box_mean (N : ℕ) (f g : SFn) :
    (∑ Y ∈ box (2*(N:ℝ)), tensor N f g Y) / (N:ℂ)^2 = mu N f * mu N g := by
  classical
  have hn : 0 ≤ (N:ℝ) := by positivity
  have hmem (z : G) : z ∈ box (N:ℝ) ↔ z.re ∈ rootI N ∧ z.im ∈ rootI N := by
    rw [mem_box, GaussianInt.intCast_re, GaussianInt.intCast_im]; exact square_iff_roots z
  have hsub : box (N:ℝ) ⊆ box (2*(N:ℝ)) := by
    intro z hz; obtain ⟨hx,hy⟩ := mem_box.mp hz
    exact mem_box.mpr ⟨by linarith, by linarith⟩
  have hsum := sum_subset (f := tensor N f g) hsub (by
    intro z _ hz
    by_cases hx : z.re ∈ rootI N
    · have hy : z.im ∉ rootI N := fun hy => hz ((hmem z).mpr ⟨hx,hy⟩)
      simp [tensor,crop,hy]
    · simp [tensor,crop,hx])
  let ij : G ≃ ℤ × ℤ := ⟨fun z => (z.re,z.im), fun p => ⟨p.1,p.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hprod : ∑ z ∈ box (N:ℝ), tensor N f g z = ∑ p ∈ rootI N ×ˢ rootI N, f p.1 * g p.2 := by
    apply sum_equiv ij
    · intro z; rw [mem_product]; exact hmem z
    · intro z hz; obtain ⟨hx,hy⟩ := (hmem z).mp hz
      simp [ij,tensor,crop,hx,hy]
  rw [← hsum, hprod, sum_product, mu, mu, div_mul_div_comm, sq, sum_mul_sum]

lemma featureMean_one (S : Split d N A t h u k) (hd : 0 < d) (hN : 0 < N) :
    featureMean S 1 = mu N (chirp t h) * mu N (chirp u k) := by
  simp only [featureMean, feature_one S hd hN]; exact tensor_box_mean ..

/-- Major single-prime scalar comparison. The two compensated middle sums
are *equal*, term by term: the rotated `barπ`-lattice and unrotated `π`-lattice
both evaluate the original tensor at `π*a`. Only two mesh errors are paid. -/
theorem major_mean (S : Split d N A t h u k) (C : Piece dc ((N:ℝ)^2) E t)
    (hd : d ∣ D) (hc : dc ∣ D) (hD : 0 < D) (hN : 0 < N) (π : G) (hπ : π ≠ 0)
    (hcop : D.Coprime (num π)) (hsize : Real.sqrt (num π:ℝ) ≤ N) :
    ‖featureMean S π - mu N (chirp t h) * mu N (chirp u k)‖ ≤
      560*(1+cost A 0 E)*((D:ℝ)*Real.sqrt (num π:ℝ)/N) := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hD
  have hq : num (star π) = num π := by simp [num, Zsqrtd.norm_conj]
  have h₁ := mean_grid_bound S C hd hc hD hN (star π) π (by simpa using hπ) hπ
    (hq.symm ▸ hcop) (hq.symm ▸ hsize)
  have h₂ := mean_grid_bound S C hd hc hD hN π 1 hπ one_ne_zero hcop hsize
  have hm : sampleMean S (star π) π = sampleMean S π 1 := by
    simp only [sampleMean, hq, feature_native S hd0 hN π _ hπ (Nat.Coprime.of_dvd_left hd hcop),
      feature_one S hd0 hN]
  rw [norm_sub_rev, hm, hq] at h₁
  rw [← featureMean_one S hd0 hN]
  calc
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (sampleMean S π 1) _
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by ring)

private lemma single_shell_length {P : ℕ} {π : G} (hP : 2 ≤ P) (hp : InShell P π) :
    Real.sqrt (num π:ℝ) ≤ 2*P := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast hP
  have h : (num π:ℝ) < 4*P := by exact_mod_cast hp.2.2
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg ((P:ℝ)-1)]⟩

/-- Scalar power saving on the same full shell and scales as `major_entry_shell`. -/
theorem major_mean_shell {P : ℕ} (S : Split d N A t h u k) (C : Piece dc ((N:ℝ)^2) E t)
    (hd : d ∣ D) (hc : dc ∣ D) (hD : 0 < D) (hP : 2 ≤ P) (hN : N = P^32)
    (hDP : D < P) (hL : 1+cost A 0 E ≤ P) (π : G) (hp : InShell P π) :
    ‖featureMean S π - mu N (chirp t h) * mu N (chirp u k)‖ ≤ 1120/(P:ℝ)^29 := by
  have hp0 : 0 < P := by omega
  have hn0 : 0 < N := by rw [hN]; positivity
  have hn : (N:ℝ) = (P:ℝ)^32 := by exact_mod_cast hN
  have hl := single_shell_length hP hp
  have h4 : (2:ℝ)*P ≤ 4*P := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hdP : (D:ℝ) ≤ P := by exact_mod_cast hDP.le
  have he := major_mean S C hd hc hD hn0 π (ne_of_num hp.1.pos) (hp.coprime hD hDP)
    (hl.trans (h4.trans ((shell_size hP).trans_eq hn.symm)))
  refine he.trans ?_
  rw [hn]
  calc
    _ ≤ 560*(P:ℝ)*(P*(2*P)/(P:ℝ)^32) := by gcongr
    _ = _ := by field_simp; ring

/-! ### Prime panels: average first, then form the Gram entry -/

/-- Prime-averaged pair symbol. A sum over independently selected endpoints
is the Gram matrix of these panels, not a common-prime average. -/
def Panel (S : Split d N A t h u k) (U : Finset G) (Y : G) : ℂ :=
  (∑ π ∈ U, Feature S π Y) / (U.card:ℂ)

def panelEntry (S : Split d N A t h u k) (T : Split d' N B s j v l) (U V : Finset G) : ℂ :=
  (∑ Y ∈ box (2*(N:ℝ)), Panel S U Y * conj (Panel T V Y)) / (N:ℂ)^2

def panelMean (S : Split d N A t h u k) (U : Finset G) : ℂ :=
  (∑ Y ∈ box (2*(N:ℝ)), Panel S U Y) / (N:ℂ)^2

private lemma norm_average_le {ι : Type*} (U : Finset ι) (f : ι → ℂ) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ i ∈ U, ‖f i‖ ≤ K) : ‖(∑ i ∈ U, f i)/(U.card:ℂ)‖ ≤ K := by
  by_cases hU : U.card = 0
  · simpa [hU] using hK
  · have hn : (0:ℝ) < U.card := by exact_mod_cast Nat.pos_of_ne_zero hU
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn]
    simpa only [sum_const, nsmul_eq_mul, mul_comm K] using norm_sum_le_of_le U h

lemma norm_Panel_le (S : Split d N A t h u k) (U : Finset G) (Y : G) : ‖Panel S U Y‖ ≤ 1 :=
  norm_average_le U _ 1 (by norm_num) (fun π _ => norm_Feature_le S π Y)

/-- Exact expansion, valid also for empty or different panels. -/
theorem panelEntry_eq (S : Split d N A t h u k) (T : Split d' N B s j v l) (U V : Finset G) :
    panelEntry S T U V = (∑ π ∈ U, ∑ τ ∈ V, entry S T π τ)/((U.card:ℂ)*V.card) := by
  have H Y : Panel S U Y * conj (Panel T V Y) =
      (∑ π ∈ U, ∑ τ ∈ V, Feature S π Y * conj (Feature T τ Y))/((U.card:ℂ)*V.card) := by
    simp only [Panel, map_div₀, Complex.conj_natCast, map_sum, div_mul_div_comm, sum_mul_sum]
  simp only [panelEntry, H, entry, ← sum_div, div_div]
  rw [mul_comm ((U.card:ℂ)*V.card), sum_comm]
  congr 1
  exact sum_congr rfl (fun _ _ => sum_comm)

lemma panelMean_eq (S : Split d N A t h u k) (U : Finset G) :
    panelMean S U = (∑ π ∈ U, featureMean S π)/(U.card:ℂ) := by
  simp only [panelMean, Panel, featureMean, ← sum_div, div_div]
  rw [sum_comm, mul_comm (U.card:ℂ)]

/-- Taking independent prime panels preserves the scalar main and the same
error (no factor depending on the number of primes). -/
theorem major_panel_mean_shell {P : ℕ} (S : Split d N A t h u k) (C : Piece dc ((N:ℝ)^2) E t)
    (hd : d ∣ D) (hc : dc ∣ D) (hD : 0 < D) (hP : 2 ≤ P) (hN : N = P^32)
    (hDP : D < P) (hL : 1+cost A 0 E ≤ P) (U : Finset G) (hU : U.Nonempty)
    (hp : ∀ π ∈ U, InShell P π) :
    ‖panelMean S U - mu N (chirp t h) * mu N (chirp u k)‖ ≤ 1120/(P:ℝ)^29 := by
  let z := mu N (chirp t h) * mu N (chirp u k)
  have hn : (U.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hU).ne'
  have H : (∑ π ∈ U, (featureMean S π-z))/(U.card:ℂ) = panelMean S U-z := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn, panelMean_eq]
  change ‖panelMean S U-z‖ ≤ _
  rw [← H]
  exact norm_average_le U _ _ (by positivity) (fun π hπ => major_mean_shell S C hd hc hD hP hN hDP hL π (hp π hπ))

/-- Normalized pivot box mass is at most 25 for positive integer `N`. -/
lemma box_mass (hN : 0 < N) : ((box (2*(N:ℝ))).card:ℝ) ≤ 25*(N:ℝ)^2 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ _ := card_box (by positivity)
    _ ≤ (5*(N:ℝ))^2 := by gcongr; linarith
    _ = _ := by ring

lemma norm_entry_le (S : Split d N A t h u k) (T : Split d' N B s j v l) (hN : 0 < N) (π τ : G) :
    ‖entry S T π τ‖ ≤ 25 := by
  have H Y (_ : Y ∈ box (2*(N:ℝ))) : ‖Feature S π Y * conj (Feature T τ Y)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]; exact mul_le_one₀ (norm_Feature_le ..) (norm_nonneg _) (norm_Feature_le ..)
  rw [entry, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact (norm_sum_le_of_le _ H).trans (by simpa using box_mass hN)

/-- Comparison with the actual law (which deletes the prime diagonal).
For the Gram panel the two primes are independent, so diagonal deletion
costs at most `25 / #U`, measured on the free side. -/
theorem major_panel_form_shell {P : ℕ} (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (C : Piece dc ((N:ℝ)^2) E (t-s)) (hd : d ∣ D) (hd' : d' ∣ D) (hc : dc ∣ D)
    (hD : 0 < D) (hP : 2 ≤ P) (hN : N = P^32) (hDP : D < P) (hL : 1+cost A B E ≤ P)
    (U : Finset G) (hU : U.Nonempty) (hu : ∀ π ∈ U, InShell P π) :
    ‖form P N U false (chirp t h) (chirp u k) (chirp s j) (chirp v l) - panelEntry S T U U‖ ≤
      1120/(P:ℝ)^29 + 25/U.card := by
  classical
  let R π τ := raw P N false (beta π τ) (tensor N (chirp t h) (chirp u k)) (tensor N (chirp s j) (chirp v l))
  let F := entry S T
  let err := 1120/(P:ℝ)^29
  have he : 0 ≤ err := by dsimp [err]; positivity
  have hM : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hU
  have hN0 : 0 < N := hN ▸ pow_pos (by omega) _
  let diff π := (∑ τ ∈ U.erase π, (R π τ - F π τ)) - F π π
  have H : form P N U false (chirp t h) (chirp u k) (chirp s j) (chirp v l) - panelEntry S T U U =
      (∑ π ∈ U, diff π)/(U.card:ℂ)^2 := by
    rw [panelEntry_eq, ← sq, form, law, div_sub_div_same, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro π hπ
    change (∑ τ ∈ U.erase π, R π τ) - ∑ τ ∈ U, F π τ = _
    rw [← sum_erase_add U (F π) hπ]; simp only [diff, sum_sub_distrib]; abel
  have hdiff π (hπ : π ∈ U) : ‖diff π‖ ≤ (U.card:ℝ)*err + 25 := by
    refine (norm_sub_le ..).trans (add_le_add ?_ (norm_entry_le S T hN0 π π))
    have hb τ (hτ : τ ∈ U.erase π) : ‖R π τ - F π τ‖ ≤ err :=
      major_entry_shell S T C hd hd' hc hD hP hN hDP hL π τ (hu π hπ) (hu τ (mem_of_mem_erase hτ))
    refine (norm_sum_le_of_le _ hb).trans ?_
    rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) he
  rw [H, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (U.card:ℝ)*((U.card:ℝ)*err+25)/(U.card:ℝ)^2 := by
      gcongr; simpa only [sum_const, nsmul_eq_mul] using norm_sum_le_of_le _ hdiff
    _ = _ := by change _ = err + _; field_simp

/-- Cauchy's inequality against the constant free-pivot witness. It also
applies to arbitrary finite linear combinations of panels. -/
theorem scalar_witness (hN : 0 < N) (f : G → ℂ) :
    ‖(∑ Y ∈ box (2*(N:ℝ)), f Y)/(N:ℂ)^2‖^2 ≤
      25*((∑ Y ∈ box (2*(N:ℝ)), ‖f Y‖^2)/(N:ℝ)^2) := by
  let X := box (2*(N:ℝ))
  have hcs : (∑ Y ∈ X, ‖f Y‖)^2 ≤ (X.card:ℝ)*∑ Y ∈ X, ‖f Y‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℝ)) (fun Y => ‖f Y‖)
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow]
  calc
    _ ≤ ((X.card:ℝ)*∑ Y ∈ X, ‖f Y‖^2)/((N:ℝ)^2)^2 := by
      gcongr; exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le X f) 2).trans hcs
    _ ≤ ((25*(N:ℝ)^2)*∑ Y ∈ X, ‖f Y‖^2)/((N:ℝ)^2)^2 := by gcongr; exact box_mass hN
    _ = _ := by dsimp only [X]; field_simp

lemma panelEntry_self (S : Split d N A t h u k) (U : Finset G) :
    (panelEntry S S U U).re = (∑ Y ∈ box (2*(N:ℝ)), ‖Panel S U Y‖^2)/(N:ℝ)^2 := by
  simp only [panelEntry, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- In particular the major panel carries the scalar product of the two
ordinary means, with the absolute witness constant `1/25`. -/
theorem scalar_feature_main_shell {P : ℕ} (S : Split d N A t h u k) (C : Piece dc ((N:ℝ)^2) E t)
    (hd : d ∣ D) (hc : dc ∣ D) (hD : 0 < D) (hP : 2 ≤ P) (hN : N = P^32)
    (hDP : D < P) (hL : 1+cost A 0 E ≤ P) (U : Finset G) (hU : U.Nonempty)
    (hp : ∀ π ∈ U, InShell P π) :
    (max 0 (‖mu N (chirp t h)*mu N (chirp u k)‖ - 1120/(P:ℝ)^29))^2 ≤ 25*(panelEntry S S U U).re := by
  have hN0 : 0 < N := hN ▸ pow_pos (by omega) _
  have hm := major_panel_mean_shell S C hd hc hD hP hN hDP hL U hU hp
  have hh := norm_le_norm_add_norm_sub (panelMean S U) (mu N (chirp t h)*mu N (chirp u k))
  have h : max 0 (‖mu N (chirp t h)*mu N (chirp u k)‖ - 1120/(P:ℝ)^29) ≤ ‖panelMean S U‖ :=
    max_le (norm_nonneg _) (by linarith)
  rw [panelEntry_self]
  exact (pow_le_pow_left₀ (le_max_left ..) h 2).trans (scalar_witness hN0 (Panel S U))

end
end P773PairSymbol
