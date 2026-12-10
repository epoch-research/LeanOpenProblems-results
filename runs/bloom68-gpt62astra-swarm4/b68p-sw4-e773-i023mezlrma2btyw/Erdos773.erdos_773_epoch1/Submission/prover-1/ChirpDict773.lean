import Submission.P773Kernel
import Submission.LiftCore773
import Submission.Finish773

/-!
# The real chirp dictionary on the signed root interval

The probes are real parts of arbitrarily phased *complex* quadratic chirps. `H` is
an ordinary convex hull, not a closed hull or an approximation. `corr` uses the same
probability normalization as `ip`; the comparison with the kernel's `1/n` normalization
is separate.
-/
namespace ChirpDict773
noncomputable section
open Finset Finish773 Erdos773.Native P773Kernel
open P773Osc1D (e norm_e)
open scoped ComplexConjugate Pointwise

/- The local minimal kernel only exports the definition and norm of `e`. -/
private lemma phase_add (a b : ℝ) : e (a + b) = e a * e b := by
  simp [e, mul_add, Complex.exp_add]

private lemma phase_int (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I m using 2; ring

private lemma phase_zero : e 0 = 1 := by simp [e]

private lemma phase_half : e (1 / 2) = -1 := by
  rw [e, show 2 * Real.pi * (1 / 2) = Real.pi by ring, mul_comm, Complex.exp_pi_mul_I]

private lemma conj_phase (a : ℝ) : conj (e a) = e (-a) := by
  simp [e, ← Complex.exp_conj, map_ofNat]

lemma conj_chirp (t h : ℝ) (u : ℤ) : conj (chirp t h u) = chirp (-t) (-h) u := by
  rw [chirp, conj_phase, chirp]; congr 1; ring

/-- The phase is independent of the two polynomial coefficients. -/
def atom (n : ℕ) (θ t h : ℝ) (i : I n) : ℝ := (e θ * chirp t h (coord i)).re

/-- All oriented Dirac probes, before convexification. -/
def atoms (n : ℕ) : Set (I n → ℝ) :=
  Set.range (fun p : ℝ × ℝ × ℝ => atom n p.1 p.2.1 p.2.2)

/-- Compact convex signed dictionary ball. -/
def H (n : ℕ) : Set (I n → ℝ) := convexHull ℝ (atoms n)

lemma atom_mem_atoms (n : ℕ) (θ t h : ℝ) : atom n θ t h ∈ atoms n := ⟨(θ,t,h), rfl⟩

lemma atom_mem (n : ℕ) (θ t h : ℝ) : atom n θ t h ∈ H n :=
  subset_convexHull ℝ _ (atom_mem_atoms n θ t h)

lemma atom_period (n : ℕ) (θ t h : ℝ) (a b c : ℤ) :
    atom n (θ+a) (t+b) (h+c) = atom n θ t h := by
  funext i
  have he : (t+b)*(coord i : ℝ)^2 + (h+c)*coord i =
      (t*(coord i : ℝ)^2 + h*coord i) + ((b * coord i ^ 2 + c * coord i : ℤ) : ℝ) := by
    push_cast; ring
  simp only [atom, chirp, he, phase_add, phase_int, mul_one]

abbrev Cube := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

/-- The actual atom set (all real coefficients) is already the image of `[0,1]³`. -/
theorem atoms_eq_range_cube (n : ℕ) : atoms n =
    Set.range (fun p : Cube => atom n p.1 p.2.1 p.2.2) := by
  ext v
  constructor
  · rintro ⟨⟨θ,t,h⟩, rfl⟩
    let red (a : ℝ) : Set.Icc (0 : ℝ) 1 := ⟨Int.fract a, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    refine ⟨(red θ, red t, red h), ?_⟩
    simpa only [red, Int.fract_add_floor] using
      (atom_period n (Int.fract θ) (Int.fract t) (Int.fract h) ⌊θ⌋ ⌊t⌋ ⌊h⌋).symm
  · rintro ⟨p, rfl⟩; exact atom_mem_atoms ..

lemma continuous_cube_atom (n : ℕ) : Continuous (fun p : Cube => atom n p.1 p.2.1 p.2.2) := by
  unfold atom chirp e
  fun_prop

lemma compact_atoms (n : ℕ) : IsCompact (atoms n) := by
  rw [atoms_eq_range_cube]; exact isCompact_range (continuous_cube_atom n)

/-- The Carathéodory representation with its finite index reindexed to `Fin m`. -/
private theorem mem_hull_mix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {x : E} : x ∈ convexHull ℝ s ↔
    ∃ (m : ℕ) (_ : m ≤ Module.finrank ℝ E + 1) (w : stdSimplex ℝ (Fin m)) (z : Fin m → s),
      (∑ j, w.1 j • (z j : E)) = x := by
  classical
  constructor
  · intro hx
    obtain ⟨ι, inst, z, w, hz, hi, hw₀, hw, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let f := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _)),
      ⟨fun j => w (f j), fun _ => (hw₀ _).le, (f.sum_comp w).trans hw⟩,
      fun j => ⟨z (f j), hz (Set.mem_range_self _)⟩, ?_⟩
    exact (f.sum_comp (fun j => w j • z j)).trans hx
  · rintro ⟨_, _, w, z, hx⟩
    exact mem_convexHull_of_exists_fintype w.1 (fun j => (z j : E)) w.2.1 w.2.2 (fun j => (z j).2) hx

/-- In finite dimension there is no closure step: Carathéodory bounds the necessary
number of terms, and each fixed length is a compact simplex times a compact power. -/
private theorem compact_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let mix (m : ℕ) (p : stdSimplex ℝ (Fin m) × (Fin m → s)) : E := ∑ j, p.1.1 j • (p.2 j : E)
  let D := Module.finrank ℝ E + 2
  have h : convexHull ℝ s = ⋃ m : Fin D, Set.range (mix m.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨m,hm,w,z,hwz⟩ := mem_hull_mix.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨m, Nat.lt_succ_of_le hm⟩, (w,z), hwz⟩
    · intro hx
      obtain ⟨m, p, rfl⟩ := Set.mem_iUnion.mp hx
      exact mem_hull_mix.mpr ⟨m.val, Nat.le_of_lt_succ m.isLt, p.1, p.2, rfl⟩
  rw [h]
  apply isCompact_iUnion; intro m
  apply isCompact_range
  apply continuous_finsetSum _; intro j _
  exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))

lemma compact_H (n : ℕ) : IsCompact (H n) := compact_hull (compact_atoms n)

lemma one_mem (n : ℕ) : (1 : I n → ℝ) ∈ H n := by
  have h : atom n 0 0 0 = 1 := by funext i; simp [atom, chirp, phase_zero]
  exact h ▸ atom_mem n 0 0 0

lemma neg_atom (n : ℕ) (θ t h : ℝ) : -atom n θ t h = atom n (θ + 1 / 2) t h := by
  funext i; simp only [Pi.neg_apply, atom, phase_add, phase_half, mul_neg_one, neg_mul, Complex.neg_re]

private lemma neg_mem_atoms {n : ℕ} {v : I n → ℝ} (hv : v ∈ atoms n) : -v ∈ atoms n := by
  obtain ⟨⟨θ,t,h⟩, rfl⟩ := hv
  rw [neg_atom]; exact atom_mem_atoms ..

lemma neg_mem {n : ℕ} {v : I n → ℝ} (hv : v ∈ H n) : -v ∈ H n := by
  have ha : -(atoms n) = atoms n := by
    ext a
    change -a ∈ atoms n ↔ a ∈ atoms n
    exact ⟨fun h => by simpa only [neg_neg] using neg_mem_atoms h, neg_mem_atoms⟩
  have hH : -(H n) = H n := by rw [H, ← convexHull_neg, ha]
  rw [← hH]; change - -v ∈ H n; simpa only [neg_neg] using hv

lemma box_atom (n : ℕ) (θ t h : ℝ) : Box (atom n θ t h) 1 := by
  intro i
  simpa only [norm_mul, chirp, norm_e, mul_one, atom] using
    Complex.abs_re_le_norm (e θ * chirp t h (coord i))

/-- A two-sided linear inequality needs only be checked on the Dirac probes. -/
private lemma abs_linear_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (f : E →ₗ[ℝ] ℝ) {b : ℝ} (hs : ∀ v ∈ s, |f v| ≤ b) {x : E} (hx : x ∈ convexHull ℝ s) :
    |f x| ≤ b := by
  apply abs_le.mpr
  exact convexHull_min (t := f ⁻¹' Set.Icc (-b) b) (fun v hv => abs_le.mp (hs v hv))
    ((convex_Icc _ _).linear_preimage f) hx

/-- Ready to use in the scalar lift, for every interval, including `n=0`. -/
theorem dict (n : ℕ) : Dict (H n) where
  nonempty := ⟨1, one_mem n⟩
  compact := compact_H n
  convex := convex_convexHull ℝ _
  symm := fun _ => neg_mem
  bound v hv i := by
    apply abs_linear_hull (s := atoms n) (LinearMap.proj i) _ hv
    rintro _ ⟨⟨θ,t,h⟩, rfl⟩; exact box_atom n θ t h i

lemma neg_one_mem (n : ℕ) : (-1 : I n → ℝ) ∈ H n := neg_mem (one_mem n)

/- ## Dirac tests and complex chirp bias -/

/-- Complex probability-normalized correlation, with a plus chirp convention.
Changing to a conjugated chirp just changes `(t,h)` to `(-t,-h)`. -/
def corr {n : ℕ} (x : I n → ℝ) (t h : ℝ) : ℂ :=
  (∑ i, (x i : ℂ) * chirp t h (coord i)) / (Fintype.card (I n) : ℂ)

/-- Choosing the orientation gives the entire norm, not merely a real or imaginary part. -/
lemma exists_phase (z : ℂ) : ∃ θ : ℝ, e θ * z = (‖z‖ : ℂ) := by
  let a := z.arg / (2 * Real.pi)
  have ha : 2 * Real.pi * a = z.arg := by dsimp [a]; field_simp
  have hz : (‖z‖ : ℂ) * e a = z := by
    rw [e, ha, mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z
  refine ⟨-a, ?_⟩
  calc
    e (-a) * z = (‖z‖ : ℂ) * (e (-a) * e a) := by
      conv_lhs => rw [← hz]
      ring
    _ = _ := by rw [← phase_add, neg_add_cancel, phase_zero, mul_one]

lemma ip_atom {n : ℕ} (x : I n → ℝ) (θ t h : ℝ) :
    ip x (atom n θ t h) = (e θ * corr x t h).re := by
  simp only [ip, av, corr, ← mul_div_assoc, mul_sum, ← Complex.ofReal_natCast,
    Complex.div_ofReal_re, Complex.re_sum]
  apply congrArg (fun a : ℝ => a / _)
  apply sum_congr rfl; intro i _
  rw [mul_left_comm]; simp [atom]

lemma exists_ip_atom_eq_norm_corr {n : ℕ} (x : I n → ℝ) (t h : ℝ) :
    ∃ θ, ip x (atom n θ t h) = ‖corr x t h‖ := by
  obtain ⟨θ,hθ⟩ := exists_phase (corr x t h)
  exact ⟨θ, by rw [ip_atom, hθ, Complex.ofReal_re]⟩

private def pairing {n : ℕ} (x : I n → ℝ) : (I n → ℝ) →ₗ[ℝ] ℝ where
  toFun := ip x
  map_add' u v := by simp only [ip, Pi.add_apply, mul_add, av_add]
  map_smul' a v := ip_smul_right x v a

/-- Convex combinations cannot enlarge the supremum of the absolute real pairing. -/
theorem biasLe_iff_atom {n : ℕ} {x : I n → ℝ} {b : ℝ} : BiasLe (H n) x b ↔
    ∀ θ t h : ℝ, |ip x (atom n θ t h)| ≤ b := by
  refine ⟨fun hb θ t h => hb _ (atom_mem n θ t h), ?_⟩
  intro hb v hv
  refine abs_linear_hull (pairing x) ?_ hv
  rintro _ ⟨⟨θ,t,h⟩,rfl⟩; exact hb θ t h

/-- Dirac characterization of the full closed convex dictionary bias. -/
theorem biasLe_iff_corr {n : ℕ} {x : I n → ℝ} {b : ℝ} :
    BiasLe (H n) x b ↔ ∀ t h : ℝ, ‖corr x t h‖ ≤ b := by
  constructor
  · intro hb t h
    obtain ⟨θ, hθ⟩ := exists_ip_atom_eq_norm_corr x t h
    exact hθ ▸ (le_abs_self _).trans (hb _ (atom_mem n θ t h))
  · intro hb; apply biasLe_iff_atom.mpr; intro θ t h
    rw [ip_atom]
    exact (Complex.abs_re_le_norm _).trans (by simpa only [norm_mul, norm_e, one_mul] using hb t h)

/-- Supremum over ALL real quadratic and linear frequencies. -/
def Gamma {n : ℕ} (x : I n → ℝ) : ℝ := sSup (Set.range (fun p : ℝ × ℝ => ‖corr x p.1 p.2‖))

lemma norm_corr_le_L1 {n : ℕ} (x : I n → ℝ) (t h : ℝ) : ‖corr x t h‖ ≤ L1 x := by
  obtain ⟨θ, hθ⟩ := exists_ip_atom_eq_norm_corr x t h
  rw [← hθ]; exact (le_abs_self _).trans ((abs_ip_le (box_atom n θ t h)).trans_eq (one_mul _))

lemma norm_corr_le_Gamma {n : ℕ} (x : I n → ℝ) (t h : ℝ) : ‖corr x t h‖ ≤ Gamma x := by
  apply le_csSup (s := Set.range (fun p : ℝ × ℝ => ‖corr x p.1 p.2‖))
  · exact ⟨L1 x, fun _ ⟨p,he⟩ => he ▸ norm_corr_le_L1 x p.1 p.2⟩
  · exact ⟨(t,h),rfl⟩

lemma Gamma_nonneg {n : ℕ} (x : I n → ℝ) : 0 ≤ Gamma x :=
  (norm_nonneg _).trans (norm_corr_le_Gamma x 0 0)

theorem biasLe_iff_Gamma {n : ℕ} {x : I n → ℝ} {b : ℝ} : BiasLe (H n) x b ↔ Gamma x ≤ b := by
  rw [biasLe_iff_corr]
  exact ⟨fun hb => csSup_le (Set.range_nonempty _) (fun _ ⟨p,he⟩ => he ▸ hb p.1 p.2),
    fun hb t h => (norm_corr_le_Gamma x t h).trans hb⟩

/-- Reindex arbitrary complex data on the *literal* `rootI`. -/
theorem sum_rootI {n : ℕ} (f : ℤ → ℂ) :
    (∑ u ∈ rootI n, f u) = ∑ i : I n, f (coord i) := by
  rw [sum_subtype _ (fun u => (show u ∈ rootI n ↔ u ∈ Set.Icc (-(n:ℤ)) n from mem_Icc))]
  refine Fintype.sum_equiv (coordEquiv n).symm _ _ fun u => ?_
  exact congrArg f (congrArg Subtype.val ((coordEquiv n).apply_symm_apply u)).symm

/-- The finite model used in `LiftKernel773.extC`, definitionally the same zero extension. -/
def extend {n : ℕ} (x : I n → ℝ) : SFn := fun u => (eval x u : ℂ)

/-- Raw sums as returned by a mixed inverse, before division by either denominator. -/
theorem root_sum_eq {n : ℕ} (x : I n → ℝ) (t h : ℝ) :
    (∑ u ∈ rootI n, extend x u * chirp t h u) = (Fintype.card (I n) : ℂ) * corr x t h := by
  have hC : (Fintype.card (I n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_rootI]; simp only [extend, eval_coord, corr]; field_simp

/-- The minus-sign convention of an inverse produces exactly the same bias cut. -/
theorem norm_negPhase_sum_le_of_bias {n : ℕ} {x : I n → ℝ} {b : ℝ} (hb : BiasLe (H n) x b) (t h : ℝ) :
    ‖∑ u ∈ rootI n, extend x u * e (-(t*(u:ℝ)^2 + h*u))‖ ≤ (2*(n:ℝ)+1) * b := by
  have he (u : ℤ) : e (-(t*(u:ℝ)^2 + h*u)) = chirp (-t) (-h) u := by unfold chirp; congr 1; ring
  simp_rw [he]; rw [root_sum_eq, norm_mul, Complex.norm_natCast]
  simpa only [I, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    mul_le_mul_of_nonneg_left (biasLe_iff_corr.mp hb (-t) (-h)) (Nat.cast_nonneg (Fintype.card (I n)) : (0:ℝ) ≤ _)

/-- Native correlation, with the kernel's `1/n` mean and no conjugation in the chirp. -/
def nativeCorr {n : ℕ} (x : I n → ℝ) (t h : ℝ) : ℂ :=
  mu n (fun u => extend x u * chirp t h u)

def nativeScale (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) / n

lemma nativeScale_pos {n : ℕ} (hn : 0 < n) : 0 < nativeScale n := by unfold nativeScale; positivity

lemma nativeScale_le_three {n : ℕ} (hn : 0 < n) : nativeScale n ≤ 3 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr; linarith

lemma nativeCorr_eq {n : ℕ} (x : I n → ℝ) (t h : ℝ) :
    nativeCorr x t h = (nativeScale n : ℂ) * corr x t h := by
  have hC : (Fintype.card (I n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : (nativeScale n : ℂ) = (Fintype.card (I n) : ℂ) / n := by simp [nativeScale, I]
  rw [nativeCorr, mu, sum_rootI, hs, corr, div_mul_div_comm, mul_comm (Fintype.card (I n) : ℂ),
    mul_div_mul_right _ _ hC]
  simp only [extend, eval_coord]

lemma norm_nativeCorr_eq {n : ℕ} (x : I n → ℝ) (t h : ℝ) :
    ‖nativeCorr x t h‖ = nativeScale n * ‖corr x t h‖ := by
  rw [nativeCorr_eq, norm_mul, Complex.norm_of_nonneg (show 0 ≤ nativeScale n by unfold nativeScale; positivity)]

/-- Exact native version; there is no factor two from discarding the imaginary part. -/
theorem biasLe_iff_nativeCorr {n : ℕ} (hn : 0 < n) {x : I n → ℝ} {b : ℝ} :
    BiasLe (H n) x b ↔ ∀ t h : ℝ, ‖nativeCorr x t h‖ ≤ nativeScale n * b := by
  simp only [biasLe_iff_corr, norm_nativeCorr_eq, mul_le_mul_iff_right₀ (nativeScale_pos hn)]

lemma norm_nativeCorr_le_of_bias {n : ℕ} (hn : 0 < n) {x : I n → ℝ} {b : ℝ}
    (hb : BiasLe (H n) x b) (t h : ℝ) : ‖nativeCorr x t h‖ ≤ 3 * b :=
  (biasLe_iff_nativeCorr hn |>.mp hb t h).trans (mul_le_mul_of_nonneg_right (nativeScale_le_three hn)
    ((Gamma_nonneg _).trans (biasLe_iff_Gamma.mp hb)))

/-- Literal supremum of the correlations with native normalization. -/
def nativeGamma {n : ℕ} (x : I n → ℝ) : ℝ :=
  sSup (Set.range (fun p : ℝ × ℝ => ‖nativeCorr x p.1 p.2‖))

/-- The `hcut` bound for an inverse theorem using the native supremum. -/
theorem abs_nativeGamma_le_of_bias {n : ℕ} (hn : 0 < n) {x : I n → ℝ} {b : ℝ}
    (hb : BiasLe (H n) x b) : |nativeGamma x| ≤ 3 * b := by
  let s := Set.range (fun p : ℝ × ℝ => ‖nativeCorr x p.1 p.2‖)
  have hu : ∀ r ∈ s, r ≤ 3 * b := fun _ ⟨p,he⟩ => he ▸ norm_nativeCorr_le_of_bias hn hb p.1 p.2
  have h0 : 0 ≤ sSup s := le_csSup_of_le ⟨_,hu⟩ (Set.mem_range_self (0,0)) (norm_nonneg _)
  exact (abs_of_nonneg h0).trans_le (csSup_le (Set.range_nonempty _) hu)

open Filter Scales773 in
/-- Probability-normalized family cut: the exponent is uniform in the frequencies. -/
theorem tiny_Gamma_iff {α : Type*} {U : Ultrafilter α} {N : α → ℕ} {X : α → ℝ} (x : (i : α) → I (N i) → ℝ) :
    Tiny U X (fun i => Gamma (x i)) ↔ ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in U, BiasLe (H (N i)) (x i) (X i ^ (-a)) := by
  simp only [Tiny, biasLe_iff_Gamma, abs_of_nonneg (Gamma_nonneg _)]

open Filter Scales773 in
/-- For the native normalization the constant 3 is absorbed in the power saving. -/
theorem tiny_nativeGamma_of_bias {α : Type*} {U : Ultrafilter α} {N : α → ℕ} (hN : Tendsto N U atTop)
    (x : (i : α) → I (N i) → ℝ)
    (hb : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in U, BiasLe (H (N i)) (x i) ((N i : ℝ) ^ (-a))) :
    Tiny U (fun i => (N i : ℝ)) (fun i => nativeGamma (x i)) := by
  obtain ⟨a,ha,hb⟩ := hb
  have hX : Tendsto (fun i => (N i : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hN
  refine ⟨a/2, half_pos ha, ?_⟩
  filter_upwards [hb, hN.eventually_ge_atTop 1, eventually_mul_rpow_le hX 3 (show -a < -(a/2) by linarith)]
    with i hi hn hc using (abs_nativeGamma_le_of_bias hn hi).trans hc

/- ## Finite expansions, without closure, approximation, or a dimension factor in the mass -/

/-- A literal finite convex combination of phased real chirps. -/
theorem exists_atom_combination {n : ℕ} {v : I n → ℝ} (hv : v ∈ H n) :
    ∃ (m : ℕ) (w θ t h : Fin m → ℝ), m ≤ 2*n+2 ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, v i = ∑ j, w j * atom n (θ j) (t j) (h j) i := by
  obtain ⟨m,hm,w,z,hwz⟩ := mem_hull_mix.mp hv
  have hz (j : Fin m) : ∃ p : ℝ × ℝ × ℝ, atom n p.1 p.2.1 p.2.2 = (z j : I n → ℝ) := (z j).2
  choose p hp using hz
  refine ⟨m,w.1,fun j => (p j).1,fun j => (p j).2.1,fun j => (p j).2.2,
    by simpa only [I, Module.finrank_pi, Fintype.card_fin] using hm, w.2.1,w.2.2,?_⟩
  intro i; rw [← hwz]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp]

/-- Each real atom uses a chirp and its conjugate, each with coefficient norm `1/2`. -/
lemma ofReal_atom (n : ℕ) (θ t h : ℝ) (i : I n) : (atom n θ t h i : ℂ) =
    e θ / 2 * chirp t h (coord i) + e (-θ) / 2 * chirp (-t) (-h) (coord i) := by
  rw [atom, Complex.re_eq_add_conj, map_mul, conj_phase, conj_chirp]; ring

/-- Explicit finite complex chirp polynomial, with no quotient by coincident terms. -/
structure Poly where
  size : ℕ
  coeff : Fin size → ℂ
  quad : Fin size → ℝ
  lin : Fin size → ℝ

def Poly.value (p : Poly) (u : ℤ) : ℂ := ∑ j, p.coeff j * chirp (p.quad j) (p.lin j) u

def Poly.mass (p : Poly) : ℝ := ∑ j, ‖p.coeff j‖

lemma Poly.mass_nonneg (p : Poly) : 0 ≤ p.mass := sum_nonneg fun _ _ => norm_nonneg _

/-- Only coordinates inside `rootI` have to match; neither the polynomial nor its
uncropped chirps are asserted to vanish outside. -/
def Poly.Matches (p : Poly) {n : ℕ} (x : I n → ℝ) : Prop := ∀ i, (x i : ℂ) = p.value (coord i)

/-- Includes `J=0` and negative `J` (allowed by `AtMass`). The two coefficients per
real atom absorb its orientation, and their absolute values sum to the scaled weight. -/
theorem atMass_poly_abs {n : ℕ} {x : I n → ℝ} {J : ℝ} (hx : AtMass (H n) J x) :
    ∃ p : Poly, p.size ≤ 2*(2*n+2) ∧ p.mass = |J| ∧ p.Matches x := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨m,w,θ,t,h,hm,hw₀,hw,hv⟩ := exists_atom_combination hv
  let c (φ : Fin m → ℝ) (j : Fin m) : ℂ := (J : ℂ) * w j * (e (φ j) / 2)
  let p : Poly := ⟨m+m, Fin.append (c θ) (c (-θ)), Fin.append t (-t), Fin.append h (-h)⟩
  have hc (φ : Fin m → ℝ) (j : Fin m) : ‖c φ j‖ = |J| * w j / 2 := by
    simp only [c, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw₀ j),
      norm_e, Complex.norm_two]; ring
  refine ⟨p, by change m+m ≤ _; omega, ?_, ?_⟩
  · simp only [p, Poly.mass, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hc, ← sum_div,
      ← mul_sum, hw, mul_one]; ring
  · intro i
    change ((J * v i : ℝ) : ℂ) = p.value (coord i)
    simp only [hv i, Complex.ofReal_mul, Complex.ofReal_sum, p, Poly.value, Fin.sum_univ_add,
      Fin.append_left, Fin.append_right, Pi.neg_apply, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    rw [ofReal_atom]; dsimp [c]; ring

/-- Nonnegative-budget API, as used by `SubpowMass`. -/
theorem atMass_poly {n : ℕ} {x : I n → ℝ} {J : ℝ} (hJ : 0 ≤ J) (hx : AtMass (H n) J x) :
    ∃ p : Poly, p.mass ≤ J ∧ p.Matches x := by
  obtain ⟨p,_,hp,hm⟩ := atMass_poly_abs hx
  exact ⟨p,(hp.trans (abs_of_nonneg hJ)).le,hm⟩

/-- Unbundled index/coefficients/frequencies for a structured single-slot test. -/
theorem atMass_fin {n : ℕ} {x : I n → ℝ} {J : ℝ} (hJ : 0 ≤ J) (hx : AtMass (H n) J x) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (t h : Fin m → ℝ), (∑ j, ‖c j‖) ≤ J ∧
      ∀ i, (x i : ℂ) = ∑ j, c j * chirp (t j) (h j) (coord i) := by
  obtain ⟨p,hp,hm⟩ := atMass_poly hJ hx
  exact ⟨p.size,p.coeff,p.quad,p.lin,hp,hm⟩

lemma Poly.Matches.on_rootI {n : ℕ} {x : I n → ℝ} {p : Poly} (hp : p.Matches x) {u : ℤ}
    (hu : u ∈ rootI n) : extend x u = p.value u := by
  let z : Set.Icc (-(n:ℤ)) n := ⟨u, mem_Icc.mp hu⟩
  let i := (coordEquiv n).symm z
  have hi : coord i = u := congrArg Subtype.val ((coordEquiv n).apply_symm_apply z)
  rw [← hi]; simpa only [extend, eval_coord] using hp i

/-- Exact after cropping on *every* integer, including those outside the interval. -/
lemma Poly.Matches.crop_eq {n : ℕ} {x : I n → ℝ} {p : Poly} (hp : p.Matches x) (u : ℤ) :
    crop n (extend x) u = ∑ j, p.coeff j * crop n (chirp (p.quad j) (p.lin j)) u := by
  by_cases hu : u ∈ rootI n
  · simpa only [crop, if_pos hu, Poly.value] using hp.on_rootI hu
  · simp [crop, hu]

lemma Poly.Matches.mu_eq {n : ℕ} {x : I n → ℝ} {p : Poly} (hp : p.Matches x) :
    mu n (extend x) = ∑ j, p.coeff j * mu n (chirp (p.quad j) (p.lin j)) := by
  unfold mu
  rw [sum_congr rfl (fun u (hu : u ∈ rootI n) => hp.on_rootI hu)]
  unfold Poly.value
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun j _ => by rw [← mul_sum, mul_div_assoc]

private lemma mul_expansions {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a f : ι → ℂ) (b g : κ → ℂ) :
    (∑ i, a i * f i) * (∑ j, b j * g j) = ∑ k : ι × κ, (a k.1 * b k.2) * (f k.1 * g k.2) := by
  rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def Poly.pairCoeff (p q : Poly) (k : Fin p.size × Fin q.size) : ℂ := p.coeff k.1 * q.coeff k.2

lemma Poly.pairMass (p q : Poly) : (∑ k, ‖p.pairCoeff q k‖) = p.mass * q.mass := by
  simp only [Poly.pairCoeff, Poly.mass, Fintype.sum_prod_type, norm_mul, Fintype.sum_mul_sum]

lemma Poly.Matches.tensor_eq {n : ℕ} {x y : I n → ℝ} {p q : Poly} (hp : p.Matches x) (hq : q.Matches y)
    (z : G) : tensor n (extend x) (extend y) z = ∑ k, p.pairCoeff q k *
      tensor n (chirp (p.quad k.1) (p.lin k.1)) (chirp (q.quad k.2) (q.lin k.2)) z := by
  rw [tensor, hp.crop_eq, hq.crop_eq]; exact mul_expansions ..

lemma Poly.Matches.mu_mul_eq {n : ℕ} {x y : I n → ℝ} {p q : Poly} (hp : p.Matches x) (hq : q.Matches y) :
    mu n (extend x) * mu n (extend y) = ∑ k, p.pairCoeff q k *
      (mu n (chirp (p.quad k.1) (p.lin k.1)) * mu n (chirp (q.quad k.2) (q.lin k.2))) := by
  rw [hp.mu_eq, hq.mu_eq]; exact mul_expansions ..

/-- One flat finite pair-symbol list, with the same coefficients for the literal
cropped kernel tensor and its scalar mean product. No support restriction on `z`. -/
theorem atMass_pair {n : ℕ} {x y : I n → ℝ} {J R : ℝ} (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hx : AtMass (H n) J x) (hy : AtMass (H n) R y) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (t h u l : Fin m → ℝ), (∑ j, ‖c j‖) ≤ J * R ∧
      (∀ z, tensor n (extend x) (extend y) z = ∑ j, c j * tensor n (chirp (t j) (h j)) (chirp (u j) (l j)) z) ∧
      mu n (extend x) * mu n (extend y) = ∑ j, c j * (mu n (chirp (t j) (h j)) * mu n (chirp (u j) (l j))) := by
  obtain ⟨p,hp,hpx⟩ := atMass_poly hJ hx
  obtain ⟨q,hq,hqy⟩ := atMass_poly hR hy
  let f : Fin (p.size*q.size) ≃ Fin p.size × Fin q.size := finProdFinEquiv.symm
  refine ⟨p.size*q.size, fun j => p.pairCoeff q (f j), fun j => p.quad (f j).1, fun j => p.lin (f j).1,
    fun j => q.quad (f j).2, fun j => q.lin (f j).2, ?_, ?_, ?_⟩
  · rw [f.sum_comp (fun k => ‖p.pairCoeff q k‖), Poly.pairMass]
    exact mul_le_mul hp hq q.mass_nonneg hJ
  · intro z; exact (hpx.tensor_eq hqy z).trans (f.sum_comp _).symm
  · exact (hpx.mu_mul_eq hqy).trans (f.sum_comp _).symm

/- ## Optional matrix-entry interface to a pair-symbol positivity bound -/

private def gram {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ) (K : ι → κ → ℂ) : ℂ :=
  ∑ i, ∑ j, (a i * conj (b j)) * K i j

private lemma gram_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ)
    (c : ℂ) (K : ι → κ → ℂ) : c * gram a b K = gram a b (fun i j => c * K i j) := by
  simp only [gram, mul_sum, mul_left_comm c]

private lemma gram_sum {ι κ σ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ)
    (s : Finset σ) (K : σ → ι → κ → ℂ) :
    (∑ z ∈ s, gram a b (K z)) = gram a b (fun i j => ∑ z ∈ s, K z i j) := by
  unfold gram; rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]; simp only [mul_sum]

private lemma raw_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (P n : ℕ) (tr : Bool) (v : G)
    (a : ι → ℂ) (b : κ → ℂ) (F : ι → PFn) (W : κ → PFn) :
    raw P n tr v (fun z => ∑ i, a i * F i z) (fun z => ∑ j, b j * W j z) =
      gram a b (fun i j => raw P n tr v (F i) (W j)) := by
  unfold raw
  rw [← gram_mul, ← gram_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  by_cases hg : tr = true ∧ ¬fourGood (z*v) (z*star v)
  · simp [hg, gram]
  · simp only [if_neg hg, map_sum, map_mul, Fintype.sum_mul_sum, gram]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Exact finite sesquilinearity with both truncation flags and arbitrary shells. -/
theorem law_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (P n : ℕ) (S : Finset G) (tr : Bool)
    (a : ι → ℂ) (b : κ → ℂ) (F : ι → PFn) (W : κ → PFn) :
    law P n S tr (fun z => ∑ i, a i * F i z) (fun z => ∑ j, b j * W j z) =
      ∑ i, ∑ j, (a i * conj (b j)) * law P n S tr (F i) (W j) := by
  change _ = gram a b _
  simp_rw [law, raw_sum, gram_sum, div_eq_inv_mul, gram_mul]

/-- Flat weighted chirp matrix and scalar mean using exactly the same coefficient list.
The list is independent of `P`, the representatives, and the truncation flag. -/
theorem atMass_pair_form {n : ℕ} {x y : I n → ℝ} {J R : ℝ} (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hx : AtMass (H n) J x) (hy : AtMass (H n) R y) :
    ∃ (m : ℕ) (a : Fin m → ℂ) (t h u l : Fin m → ℝ), (∑ j, ‖a j‖) ≤ J * R ∧
      mu n (extend x) * mu n (extend y) = ∑ j, a j * (mu n (chirp (t j) (h j)) * mu n (chirp (u j) (l j))) ∧
      ∀ (P : ℕ) (S : Finset G) (tr : Bool), form P n S tr (extend x) (extend y) (extend x) (extend y) =
        ∑ i, ∑ j, (a i * conj (a j)) * form P n S tr
          (chirp (t i) (h i)) (chirp (u i) (l i)) (chirp (t j) (h j)) (chirp (u j) (l j)) := by
  obtain ⟨m,a,t,h,u,l,ha,hT,hμ⟩ := atMass_pair hJ hR hx hy
  refine ⟨m,a,t,h,u,l,ha,hμ, fun P S tr => ?_⟩
  rw [form, funext hT]; exact law_sum ..

end
end ChirpDict773
