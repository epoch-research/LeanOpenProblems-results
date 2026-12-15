import Submission.RSMajor
import Submission.Smooth
import Submission.SliceReduce
import Submission.Hot

/-! # Large tensor pairings give large quadratic sums on a dense set of rotations -/
noncomputable section
namespace E773.GM
open Filter Finset

private theorem tensor_term (f g h k : Fn) (p a : ZZ) :
    tensor f k (left p a) * star (tensor g h (right p a)) = term4 f g h k p a := by
  simp only [tensor, left, right, term4, star_mul]
  ring

private theorem extent_range [Scale] (i : ℕ) (hr : 0 < R i) :
    N i ≤ R i * extent i ∧ extent i ≤ 20 * N i := by
  have he : R i * extent i = 20 * N i := by
    rw [N_eq]; unfold extent spanR Q; ring
  exact ⟨by omega, (Nat.le_mul_of_pos_left _ hr).trans he.le⟩

/-- The supported tensor pairing is the full (uncut) four-variable form. The
second and third projections alone force the summation variable into `box (extent i)`. -/
theorem bil_tensor [Scale] (W : Weights) {f g h k : Fam}
    (hf : Supp f) (hg : Supp g) (hh : Supp h) (hk : Supp k) :
    ∀ᶠ i in U, bil (R i) (N i) (W i) (tensor (f i) (k i)) (tensor (g i) (h i)) =
      LF W f g h k i := by
  filter_upwards [R_pos, hf, hg, hh, hk] with i hr _ hgi hhi _
  unfold bil lattice LF full4
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_left_comm]
  simp_rw [tensor_term]
  refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
  symm
  refine sum_subset (fun _ ha => mem_box_max.mpr
    ((mem_box_max.mp ha).trans (extent_range i hr).2)) ?_
  intro a _ ha
  by_contra hne
  apply ha
  refine LS.SliceAux.in_box hr (N_eq i) hp ?_ ?_
  · by_contra hy; simp [term4, hgi _ hy] at hne
  · by_contra hz; simp [term4, hhi _ hz] at hne

private def duoEnv (X : Duo) (z : ℂ) : ℂ := X.1.env z.re * X.2.env z.im

private def rotEnv (n : ℕ) (X Y : Duo) (p : ZZ) : Field2 := fun a =>
  duoEnv X (star (emb p) * plane n a) * star (duoEnv Y (emb p * plane n a))

private theorem duo_phase (n : ℕ) (X : Duo) (a : ZZ) :
    duo n X a = e ((quadDuo X).eval a) * duoEnv X (plane n a) := by
  simp only [duo, tensor, Wave.fn, quadDuo, Quad.eval, Quad.lead, duoEnv,
    plane_re, plane_im, zero_mul, add_zero, e_add]
  ring

private theorem combine_eval (X Y : Duo) (p a : ZZ) :
    (combine X Y p).eval a = (quadDuo X).eval (left p a) - (quadDuo Y).eval (right p a) := by
  simp only [combine, quadDuo, Quad.eval, Quad.lead, left, right, P1, P2, P3, P4]
  push_cast
  ring

/-- On a fixed rotation, separate the pure quadratic from the four envelopes. -/
private theorem raw_duo (T n : ℕ) (X Y : Duo) (p : ZZ) :
    raw T p (X.1.fn n) (Y.1.fn n) (Y.2.fn n) (X.2.fn n) =
      quadSum T (combine X Y p) (rotEnv n X Y p) := by
  unfold raw quadSum
  refine sum_congr rfl fun a _ => ?_
  rw [← tensor_term]
  change duo n X (left p a) * star (duo n Y (right p a)) = _
  rw [duo_phase, duo_phase, plane_left, plane_right, combine_eval, e_sub, rotEnv, star_mul]
  ring

private theorem slow_mul {r n b m : ℕ} {K L : ℝ} {u v : Field2}
    (hu : Slow r n b m K u) (hv : Slow r n b m L v) :
    Slow r n b m (2*K*L) (fun a => u a * v a) := by
  have hK := (norm_nonneg _).trans (hu.1 0)
  have hL := (norm_nonneg _).trans (hv.1 0)
  constructor
  · intro a
    rw [norm_mul]
    exact (mul_le_mul (hu.1 a) (hv.1 a) (norm_nonneg _) hK).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK (by norm_num)) hL)
  intro a a' ha
  refine (mul_le_mul_of_nonneg_right
    (norm_sub_le_norm_sub_add_norm_sub _ (u a * v a') _) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, add_mul, mul_assoc, mul_right_comm _ ‖v a'‖]
  calc
    _ ≤ K * (L*(r:ℝ)^b * ‖emb a - emb a'‖) + (K*(r:ℝ)^b * ‖emb a - emb a'‖) * L :=
      add_le_add (mul_le_mul (hu.1 a) (hv.2 a a' ha) (by positivity) hK)
        (mul_le_mul (hu.2 a a' ha) (hv.1 a') (by positivity) (by positivity))
    _ = _ := by ring

private theorem slow_star {r n b m : ℕ} {K : ℝ} {u : Field2} (hu : Slow r n b m K u) :
    Slow r n b m K (fun a => star (u a)) := by
  simpa only [Slow, ← star_sub, norm_star] using hu

/-- A coordinate of the rotated lattice has Lipschitz constant at most `4*r/n`. -/
private theorem slow_wave {r n : ℕ} {K : ℝ} {w : Wave}
    (hr : 0 < r) (hn : 0 < n) (hw : w.Ok r 510 K) {z : ℂ} (hz : ‖z‖ ≤ 4*r)
    (φ : ℂ → ℝ) (hφ : ∀ x y, |φ x - φ y| ≤ ‖x-y‖) :
    Slow r n 590 1 (4*K) (fun a => w.env (φ (z * plane n a))) := by
  have hK : 0 ≤ K := zero_le_one.trans hw.1
  refine ⟨fun _ => (hw.2.1 _).trans (le_mul_of_one_le_left hK (by norm_num)), ?_⟩
  intro a a' _
  calc
    _ ≤ K * (r:ℝ)^510 * ‖z * plane n a - z * plane n a'‖ * n :=
      mul_le_mul_of_nonneg_right ((hw.2.2.1 _ _).trans
        (mul_le_mul_of_nonneg_left (hφ _ _) (by positivity))) (Nat.cast_nonneg _)
    _ = K * (r:ℝ)^510 * ‖z‖ * ‖emb a - emb a'‖ := by
      rw [← mul_sub, plane, plane, ← sub_div, norm_mul, norm_div, Complex.norm_natCast,
        ← mul_assoc, mul_assoc _ (_ / _), div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    _ ≤ K * (r:ℝ)^510 * (4*r) * ‖emb a - emb a'‖ := by gcongr
    _ = 4*K * (r:ℝ)^511 * ‖emb a - emb a'‖ := by ring
    _ ≤ _ := by
      have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
      gcongr; norm_num

private theorem slow_duo [Scale] {X : ℕ → Duo} (hX : GoodDuo X) :
    ∃ K : ℕ → ℝ, Mild (val K) ∧ ∀ᶠ i in U, ∀ z : ℂ, ‖z‖ ≤ 4*R i →
      Slow (R i) (N i) 590 1 (K i) (fun a => duoEnv (X i) (z * plane (N i) a)) := by
  obtain ⟨⟨k,hk,hke⟩,⟨l,hl,hle⟩⟩ := hX
  refine ⟨fun i => 2*(4*k i)*(4*l i),
    ((mild_num 2).mul ((mild_num 4).mul hk)).mul ((mild_num 4).mul hl), ?_⟩
  filter_upwards [R_pos, N_pos, hke, hle] with i hr hn h₁ h₂
  intro z hz
  exact slow_mul (slow_wave hr hn h₁ hz Complex.re (fun x y => Complex.abs_re_le_norm (x-y)))
    (slow_wave hr hn h₂ hz Complex.im (fun x y => Complex.abs_im_le_norm (x-y)))

/-- A non-negligible pairing supplies a strong quadratic sum for every rotation
in a dense subset of the shell. -/
theorem denseForm [Scale] {W : Weights} (hw : BddW W) : DenseForm W := by
  intro X Y hX hY hb
  -- Transfer to the cut form so that we can use its dense large-row estimate.
  have hf := hX.1.pack.bdd
  have hg := hY.1.pack.bdd
  have hh := hY.2.pack.bdd
  have hk := hX.2.pack.bdd
  have hclose := (Close.of_ev (bil_tensor W hf.1 hg.1 hh.1 hk.1)).trans
    (Close.symm (L_to_full hw hf hg hh hk.ltwo))
  obtain ⟨S,C,hC,hS,hl⟩ := L_to_hot hw hf hg hh hk.ltwo (fun ht => hb (hclose.vc_tiny ht))
  refine ⟨S, ⟨hS, hl.mono fun _ hi _ hp => (hi _ hp).1.1⟩, ?_⟩
  intro p hp
  obtain ⟨A,hA,hAe⟩ := slow_duo hX
  obtain ⟨B,hB,hBe⟩ := slow_duo hY
  refine ⟨extent, fun _ => 1, fun i => 2*A i*B i, fun i => rotEnv (N i) (X i) (Y i) (p i),
    mild_const (↑(1:ℕ)), ((mild_num 2).mul hA).mul hB, ?_, ?_⟩
  · filter_upwards [R_pos, hl, hp, hAe, hBe] with i hr hi hpi ha hb'
    have hu := (norm_shell (hi _ hpi).1.1).2
    refine ⟨Nat.one_pos, (extent_range i hr).1, (extent_range i hr).2, ?_⟩
    exact slow_mul (ha (star (emb (p i))) (by rwa [norm_star])) (slow_star (hb' _ hu))
  · apply SLe.intro ((mild_num 400).mul hC) (sq_nonneg _)
    to_ev
    filter_upwards [hl, hp] with i hi hpi
    rw [← raw_duo, mul_assoc]
    calc
      (extent i:ℝ)^2 = 400 * (spanR i:ℝ)^2 := by rw [extent]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hi _ hpi).2 (by norm_num)

end E773.GM
