import Submission.P773Kernel
import Submission.LiftCore773
import Submission.Degree773
import Submission.Finish773
import Submission.LiftKernelForm773
import Submission.LiftAsym773

/-!
# Opening the two scalar slices of the truncated double-prime form

`bil_left` and `bil_right` are exact mixed-input identities. The subpower cap is
`Degree773.kernelCap + 4`: the extra constant pays for scalar centering with a `1/N`
mean rather than a probability mean on the `2N+1` signed indices. No analytic inverse
or positivity estimate is used in constructing these kernels.
-/
namespace LiftKernel773
noncomputable section
open Finset Finish773 Erdos773.Native

/- ## Opening a pair of actual integer slots -/

private lemma coord_inj {n : ℕ} : Function.Injective (@coord n) :=
  fun _ _ h => (coordEquiv n).injective (Subtype.ext h)

/-- Contraction against a point mass in an actual integer coordinate gives exactly `eval`,
also outside the signed interval. -/
lemma sum_coord {n : ℕ} (x : I n → ℝ) (u : ℤ) :
    (∑ i, if u = coord i then x i else 0) = eval x u := by
  by_cases hu : u ∈ Set.Icc (-(n : ℤ)) n
  · let j := (coordEquiv n).symm ⟨u, hu⟩
    have hj : coord j = u := congrArg Subtype.val ((coordEquiv n).apply_symm_apply ⟨u,hu⟩)
    rw [← hj, eval_coord]
    simp [coord_inj.eq_iff]
  · have h (i : I n) : u ≠ coord i := fun e => hu (e ▸ coord_mem i)
    simp [h, eval, hu]

private lemma bil_sum {n : ℕ} (T : I n → I n → ℝ) (x y : I n → ℝ) :
    bil T x y = (∑ i, ∑ j, T i j * x i * y j) / (2 * (n : ℝ) + 1)^2 := by
  simp only [bil, ip, act, av, I, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    sq, ← div_div, sum_div, ← mul_div_assoc, mul_sum, sum_div, mul_assoc, mul_left_comm]

private lemma contract {α : Type*} (s : Finset α) (u v : α → ℤ) (F : α → ℝ) {n : ℕ} (x y : I n → ℝ) :
    (∑ i, ∑ j, (∑ r ∈ s.filter (fun r => u r = coord i ∧ v r = coord j), F r) * x i * y j) =
    ∑ r ∈ s, F r * eval x (u r) * eval y (v r) := by
  classical
  let f (i j : I n) (r : α) := F r * (if u r = coord i then x i else 0) * (if v r = coord j then y j else 0)
  calc
    _ = ∑ i, ∑ j, ∑ r ∈ s, f i j r := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [sum_filter, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      by_cases hu : u r = coord i <;> by_cases hv : v r = coord j <;> simp [f, hu, hv]
    _ = ∑ r ∈ s, ∑ i, ∑ j, f i j r := by
      have h (i) : (∑ j, ∑ r ∈ s, f i j r) = ∑ r ∈ s, ∑ j, f i j r := sum_comm
      simp_rw [h]; rw [sum_comm]
    _ = _ := by simp only [f, ← mul_sum, sum_coord, ← sum_mul]

/-- The factor `(2*n+1)²` in `Degree773.kernelEntry` cancels the two probability means
in `bil`. The formula holds for arbitrary record sets and arbitrary two chosen slots. -/
theorem bil_kernelEntry (n m : ℕ) (s : Finset Rec) (π : ℕ → GaussianInt) (u v : Degree773.Slot)
    (F : Rec → ℝ) (x y : I n → ℝ) :
    bil (fun i j => Degree773.kernelEntry n m s π u v (coord i) (coord j) F) x y =
      (∑ r ∈ s, (r.p : ℝ) * r.q * F r * eval x (Degree773.root π u r) * eval y (Degree773.root π v r)) /
        ((n : ℝ)^2 * (m : ℝ)^2) := by
  rw [bil_sum]
  let d := (2 * (n : ℝ) + 1)^2
  let den := (n : ℝ)^2 * (m : ℝ)^2
  let t (i j : I n) := ∑ r ∈ Degree773.fixedSlots s π u v (coord i) (coord j), (r.p : ℝ) * r.q * F r
  change (∑ i, ∑ j, (d / den * t i j) * x i * y j) / d = _
  calc
    _ = (d / den * (∑ i, ∑ j, t i j * x i * y j)) / d := by simp only [mul_sum, mul_assoc]
    _ = (∑ i, ∑ j, t i j * x i * y j) / den := by
      rw [div_mul_eq_mul_div, mul_comm d, div_right_comm, mul_div_cancel_right₀ _ (by dsimp [d]; positivity)]
    _ = _ := congrArg (fun z => z / den) (contract s (Degree773.root π u) (Degree773.root π v)
      (fun r => (r.p : ℝ) * r.q * F r) x y)

/- ## Concrete centered kernels -/

/-- `b=false`: open the two real roots; `b=true`: open the two imaginary roots. -/
def frozen (k : ℕ) (b : Bool) (z : V k) (r : Rec) : ℝ :=
  eval z (rt (false,!b) r) * eval z (rt (true,!b) r)

def rawEntry (k : ℕ) (b : Bool) (z : V k) (i j : I (N k)) : ℝ :=
  Degree773.kernelEntry (N k) (M k) (records k) rep (false,b) (true,b) (coord i) (coord j) (frozen k b z)

/-- The four powers convert *all four* native means to probability means. Two of the
probability means are already built into `bil`; the other two are the frozen `av z`. -/
def centerEntry (k : ℕ) (z : V k) : ℝ := c * stretch (N k)^4 * av z ^ 2

def entry (k : ℕ) (b : Bool) (z : V k) (i j : I (N k)) : ℝ := rawEntry k b z i j - centerEntry k z

private lemma bil_rawEntry (k : ℕ) (b : Bool) (x z y : V k) :
    bil (rawEntry k b z) x y = if b then B k z x z y else B k x z y z := by
  unfold rawEntry
  rw [bil_kernelEntry]
  cases b <;> simp only [if_false, if_true, Bool.false_eq_true, B_eq_records] <;>
    apply congrArg (fun t : ℝ => t / ((N k : ℝ)^2 * (M k : ℝ)^2)) <;>
    refine sum_congr rfl fun r _ => ?_ <;> simp only [frozen, Bool.not_true, Bool.not_false, mon] <;> ring

private lemma bil_sub_const {α : Type*} [Fintype α] [Nonempty α] (T : α → α → ℝ) (a : ℝ) (x y : α → ℝ) :
    bil (fun i j => T i j - a) x y = bil T x y - a * av x * av y := by
  have h (i) : act (fun i j => T i j - a) y i = act T y i - a * av y := by
    simp only [act, sub_mul, av_sub, av_smul]
  calc
    _ = av (fun i => x i * act T y i - (a * av y) * x i) := by
      apply av_congr; intro i; rw [h]; ring
    _ = _ := by rw [av_sub, av_smul]; change bil T x y - _ = _; ring

lemma bil_entry (k : ℕ) (b : Bool) (x z y : V k) :
    bil (entry k b z) x y = if b then D k z x z y else D k x z y z := by
  unfold entry
  rw [bil_sub_const, bil_rawEntry]
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false, D, centerEntry, mean_eq_av] <;> ring

private def point {α : Type*} [Fintype α] [DecidableEq α] (i j : α) : ℝ := if j = i then Fintype.card α else 0

private lemma bil_point {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (A : α → α → ℝ) (i j : α) :
    bil A (point i) (point j) = A i j := by simp [bil, ip, act, av, point, mul_ite, ite_mul, Fintype.card_ne_zero]

lemma entry_symm (k : ℕ) (b : Bool) (z : V k) (i j : I (N k)) : entry k b z i j = entry k b z j i := by
  rw [← bil_point (entry k b z) i j, ← bil_point (entry k b z) j i, bil_entry, bil_entry]
  cases b <;> simpa only [if_true, Bool.false_eq_true, if_false] using D_swap k _ _ _ _

def slices (k : ℕ) : Slices (I (N k)) where
  left := entry k false
  right := entry k true
  left_symm := entry_symm k false
  right_symm := entry_symm k true
  switch x z := by simp [bil_entry]

theorem bil_left (k : ℕ) (x z y : V k) : bil ((slices k).left z) x y = D k x z y z := bil_entry k false x z y

theorem bil_right (k : ℕ) (x z y : V k) : bil ((slices k).right z) x y = D k z x z y := bil_entry k true x z y

/- ## Entry caps -/

def K (k : ℕ) : ℝ := Degree773.kernelCap (N k) (P k) (M k) + 4

theorem one_le_K (k : ℕ) : 1 ≤ K k := by
  have h : 0 ≤ Degree773.kernelCap (N k) (P k) (M k) := by unfold Degree773.kernelCap; positivity
  unfold K; linarith

/-- This bound is also valid on an empty shell, where both the weight and the cap vanish. -/
theorem rawEntry_le (k : ℕ) (b : Bool) (z : V k) {Z : ℝ} (hZ : 0 ≤ Z) (hz : Box z Z) (i j : I (N k)) :
    |rawEntry k b z i j| ≤ Degree773.kernelCap (N k) (P k) (M k) * Z^2 := by
  by_cases hM : M k = 0
  · simp [rawEntry, Degree773.kernelEntry, Degree773.kernelCap, hM]
  have hv (a : ℤ) : |eval z a| ≤ Z := by
    simpa only [extC, Complex.norm_real, Real.norm_eq_abs] using extC_bound hZ hz a
  have hf (r : Rec) (_ : r ∈ records k) : ‖frozen k b z r‖ ≤ Z^2 := by
    rw [Real.norm_eq_abs, frozen, abs_mul, sq]; exact mul_le_mul (hv _) (hv _) (abs_nonneg _) hZ
  exact Degree773.norm_kernelEntry_le (N_pos k) (Nat.pos_of_ne_zero hM)
    (show (false,b) ≠ (true,b) by simp) (fun _ => native_of_mem) (fun _ => hi_of_mem)
    (sq_nonneg Z) hf (coord i) (coord j)

theorem centerEntry_le (k : ℕ) (z : V k) {Z : ℝ} (hz : Box z Z) : |centerEntry k z| ≤ 4 * Z^2 := by
  have h := stretch_bounds (N_pos k)
  have h4 : c * stretch (N k)^4 ≤ 4 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ stretch (N k)) h.2 4) c_pos.le).trans (by norm_num [c])
  have ha := (abs_av z).trans (L1_le_of_box hz)
  have hz' : av z ^ 2 ≤ Z^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [centerEntry, abs_of_nonneg (mul_nonneg (mul_nonneg c_pos.le (by positivity)) (sq_nonneg _))]
  exact mul_le_mul h4 hz' (sq_nonneg _) (by norm_num)

lemma entry_le (k : ℕ) (b : Bool) (z : V k) {Z : ℝ} (hZ : 0 ≤ Z) (hz : Box z Z) (i j : I (N k)) :
    |entry k b z i j| ≤ K k * Z^2 := by
  rw [entry, K, add_mul]
  exact (abs_sub _ _).trans (add_le_add (rawEntry_le k b z hZ hz i j) (centerEntry_le k z hz))

theorem capL (k : ℕ) (z : V k) (Z : ℝ) (hZ : 0 ≤ Z) (hz : Box z Z) (i j : I (N k)) :
    |(slices k).left z i j| ≤ K k * Z^2 := entry_le k false z hZ hz i j

theorem capR (k : ℕ) (z : V k) (Z : ℝ) (hZ : 0 ≤ Z) (hz : Box z Z) (i j : I (N k)) :
    |(slices k).right z i j| ≤ K k * Z^2 := entry_le k true z hZ hz i j

theorem unitCaps (k : ℕ) : UnitCaps (slices k) (K k) :=
  ⟨fun z hz i j => by simpa only [one_pow, mul_one] using capL k z 1 zero_le_one hz i j,
   fun z hz i j => by simpa only [one_pow, mul_one] using capR k z 1 zero_le_one hz i j⟩

open Filter Scales773 in
theorem subpow_K_of_ratio {α : Type*} {U : Ultrafilter α} {k : α → ℕ}
    (hN : Tendsto (fun i => N (k i)) U atTop)
    (hR : Subpow U (fun i => (N (k i) : ℝ)) (fun i => (P (k i) : ℝ) / M (k i))) :
    Subpow U (fun i => (N (k i) : ℝ)) (fun i => K (k i)) := by
  have hX := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hN
  exact (Degree773.subpow_kernelCap hN hR).add (Subpow.const hX 4) hX

open Filter Scales773 in
theorem subpow_K_rich {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {k : ℕ → ℕ}
    (hk : StrictMono k) (hr : RichShells k) : Subpow U (fun i => (N (k i) : ℝ)) (fun i => K (k i)) := by
  apply subpow_K_of_ratio (tendsto_shellN (hk.tendsto_atTop.mono_left hU))
  apply Degree773.subpow_shellRatio
  · refine Eventually.of_forall fun i => ?_
    have hp : 0 < P (k i) := Nat.pow_pos (by decide)
    exact ⟨hp, by simpa only [N, shellN, P, pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 32)⟩
  · intro δ hδ
    simpa only [M, S, PrimeShell773.card_normReps] using (hr δ hδ).filter_mono hU

/- ## Normalized lower bounds and the remaining analytic inputs -/

theorem bil_diag (k : ℕ) (f : V k) : bil ((slices k).left f) f f = count k f - c * mean f^4 := by
  rw [bil_left, D, count]; ring

/-- Holds even for signed tests: the *fourth power* absorbs the sign. -/
theorem diag_le (k : ℕ) (f : V k) : bil ((slices k).left f) f f ≤ count k f - c * avg f^4 := by
  rw [bil_diag]
  apply sub_le_sub_left _
  apply mul_le_mul_of_nonneg_left _ c_pos.le
  rw [mean_eq_av, mul_pow]
  exact le_mul_of_one_le_left (by change 0 ≤ av f ^ 4; positivity) (one_le_pow₀ (stretch_bounds (N_pos k)).1)

theorem count_ge_of_bil (k : ℕ) (f : V k) {err : ℝ} (h : -err ≤ bil ((slices k).left f) f f) :
    c * avg f^4 - err ≤ count k f := by linarith only [diag_le k f, h]

theorem count_ge_negTrial (k : ℕ) (f : V k) : c * avg f^4 - negTrial (slices k) f f ≤ count k f := by
  apply count_ge_of_bil
  exact neg_le.mp (le_max_right ..)

section Asymptotic
open Filter Scales773
variable {α : Type*} {U : Ultrafilter α} {k : α → ℕ} {H : (i : α) → Set (V (k i))}

/-- Only the uncentered mixed inverse is analytic. The constant probe in the dictionary
controls the center on either opening (and no probability/native normalization is dropped). -/
theorem sequentialMixedInv_of_raw (hN : Tendsto (fun i => N (k i)) U atTop)
    (h1 : ∀ᶠ i in U, (1 : V (k i)) ∈ H i)
    (hInv : ∀ y g z : (i : α) → V (k i), (∀ i, Box (y i) 1) → (∀ i, Box (g i) 1) → (∀ i, Box (z i) 1) →
      (∃ a : ℝ, 0 < a ∧ ∀ᶠ i in U, BiasLe (H i) (y i) ((N (k i) : ℝ)^(-a))) →
      Tiny U (fun i => (N (k i) : ℝ)) (fun i => B (k i) (y i) (z i) (g i) (z i)) ∧
      Tiny U (fun i => (N (k i) : ℝ)) (fun i => B (k i) (z i) (y i) (z i) (g i))) :
    SequentialMixedInv U (fun i => (N (k i) : ℝ)) (fun i => slices (k i)) H := by
  rintro y g z hy hg hz hb
  obtain ⟨hl, hr⟩ := hInv y g z hy hg hz hb
  obtain ⟨a, ha, he⟩ := hb
  let X (i : α) : ℝ := N (k i)
  have hX : Tendsto X U atTop := tendsto_natCast_atTop_atTop.comp hN
  have hpow : Tiny U X (fun i => X i ^ (-a)) := ⟨a, ha, Eventually.of_forall fun i =>
    (abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (N (k i))) _)).le⟩
  have hY : Tiny U X (fun i => mean (y i)) := by
    apply ((Subpow.const hX 3).mul_tiny hpow hX).of_eventually_le
    filter_upwards [he, h1] with i hi h1i
    exact (abs_mean_le_of_bias (N_pos _) h1i hi).trans (le_abs_self _)
  have unit (v : (i : α) → V (k i)) (hv : ∀ i, Box (v i) 1) : Subpow U X (fun i => mean (v i)) := by
    apply (Subpow.const hX 3).of_eventually_le
    exact Eventually.of_forall fun i => by simpa using abs_mean_le_of_box (N_pos _) (hv i)
  have hL := ((((Subpow.const hX c).mul_tiny hY hX).mul_subpow (unit z hz) hX).mul_subpow (unit g hg) hX).mul_subpow
    (unit z hz) hX
  have hR : Tiny U X (fun i => c * mean (z i) * mean (y i) * mean (z i) * mean (g i)) :=
    hL.congr (Eventually.of_forall fun i => by dsimp; ring)
  simp_rw [bil_left, bil_right, D]
  exact ⟨hl.sub hL hX, hr.sub hR hX⟩

/-- The signed pair-symbol estimate with native complex scalar means is precisely the
atomic input. The tiny error may depend on the two signed subpower-mass families. -/
theorem atomicNegTiny_of_raw (h : ∀ p q : (i : α) → V (k i),
    SubpowMass U (fun i => (N (k i) : ℝ)) H p → SubpowMass U (fun i => (N (k i) : ℝ)) H q →
    ∃ e : α → ℝ, Tiny U (fun i => (N (k i) : ℝ)) e ∧ ∀ᶠ i in U,
      c * ‖P773Kernel.mu (N (k i)) (extC (p i)) * P773Kernel.mu (N (k i)) (extC (q i))‖^2 - e i ≤
        B (k i) (p i) (q i) (p i) (q i)) :
    AtomicNegTiny U (fun i => (N (k i) : ℝ)) (fun i => slices (k i)) H := by
  intro p q hp hq
  obtain ⟨e, he, hl⟩ := h p q hp hq
  apply he.of_eventually_le
  filter_upwards [hl] with i hi
  rw [negTrial, abs_of_nonneg (le_max_left ..), bil_left, D_pair]
  exact max_le (abs_nonneg _) (by linarith only [hi, le_abs_self (e i)])

end Asymptotic

section RichEstimate
open Filter Scales773
variable {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {k : ℕ → ℕ}
    (hk : StrictMono k) (hr : RichShells k) {H : (i : ℕ) → Set (V (k i))} (hH : ∀ i, Dict (H i))
    (hi : SequentialMixedInv U (fun i => (N (k i) : ℝ)) (fun i => slices (k i)) H)
    (ha : AtomicNegTiny U (fun i => (N (k i) : ℝ)) (fun i => slices (k i)) H)

include hU hk hr hH hi ha

/-- The estimate belongs to the actual uncentered diagonal count, with the same fixed `c`. -/
theorem countLower : CountLower U (fun i => N (k i)) (fun i => count (k i)) c :=
  countLower_of_sequential_atomic (tendsto_shellN (hk.tendsto_atTop.mono_left hU)) hH
    (Eventually.of_forall fun i => one_le_K (k i)) (subpow_K_rich hU hk hr)
    (Eventually.of_forall fun i => unitCaps (k i)) hi ha (Eventually.of_forall fun i f _ => diag_le (k i) f)

/-- Plug the rich-shell cap, support and normalized diagonal into the abstract lift.
The only inputs not supplied here are the dictionary, sequential inverse and signed atomic estimate. -/
theorem hasCountEstimate : HasCountEstimate U (fun i => N (k i)) :=
  ⟨fun i => count (k i), c, c_pos, Eventually.of_forall fun i => countsCollisions (k i),
    countLower hU hk hr hH hi ha⟩

end RichEstimate
end
end LiftKernel773
