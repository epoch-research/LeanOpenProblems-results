import Submission.GMSpatialData

/-! # Quadrature with residue classes

Each residue class is a translated copy of a coarser lattice. We remove the
translation using the Lipschitz bound, then apply conformal quadrature on that
lattice, whose extra Jacobian supplies the uniform residue average.
-/
noncomputable section
namespace E773.GM
open Filter Finset

private def inClass {m : ℕ} (s : GU.Pair m) (b : ZZ) : ZZ :=
  ((s.1.val : ℤ) + m * b.1, (s.2.val : ℤ) + m * b.2)

private lemma inClass_mod {m : ℕ} [NeZero m] (s : GU.Pair m) (b : ZZ) :
    GU.ofInt m (inClass s b) = s := by
  simp [inClass, GU.ofInt]

private lemma inClass_inj {m : ℕ} [NeZero m] (s : GU.Pair m) :
    Function.Injective (inClass s) := by
  have hm : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  intro a b h
  exact Prod.ext (mul_left_cancel₀ hm (add_left_cancel (congrArg Prod.fst h)))
    (mul_left_cancel₀ hm (add_left_cancel (congrArg Prod.snd h)))

private lemma div_mem_bs {m k : ℕ} [NeZero m] {x : ℤ} (hx : x ∈ bs k) :
    x / (m : ℤ) ∈ bs k := by
  have hm : 0 < (m : ℤ) := by exact_mod_cast NeZero.pos m
  have hk : (k : ℤ) ≤ (k : ℤ) * m := le_mul_of_one_le_right (by positivity) (by omega)
  rw [mem_bs_bounds] at hx ⊢
  refine ⟨(Int.le_ediv_iff_mul_le hm).mpr ?_, Int.ediv_le_of_le_mul hm (hx.2.trans hk)⟩
  rw [neg_mul]
  exact (neg_le_neg hk).trans hx.1

private lemma outside_box {n : ℕ} {z : ℂ} {a : ZZ} (hn : 0 < n) (hz : 1 ≤ ‖z‖)
    (ha : a ∉ box (20*n)) : 3 < ‖z * plane n a‖ := by
  contrapose! ha
  rw [norm_mul] at ha
  have he := (le_mul_of_one_le_left (norm_nonneg _) hz).trans ha
  rw [plane, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)] at he
  have h : ((max a.1.natAbs a.2.natAbs : ℕ) : ℝ) ≤ ‖emb a‖ := by
    simp only [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    exact max_le (by simpa [emb] using Complex.abs_re_le_norm (emb a))
      (by simpa [emb] using Complex.abs_im_le_norm (emb a))
  have : max a.1.natAbs a.2.natAbs ≤ 3*n := by exact_mod_cast h.trans he
  exact mem_box_max.mpr (by omega)

/-- The box of quotients covers all original points; additional terms vanish. -/
private lemma sum_class {n m : ℕ} [NeZero m] {z : ℂ} {A : Leaf m}
    (hn : 0 < n) (hz : 1 ≤ ‖z‖) (hs : ∀ s x, 3 < ‖x‖ → A x s = 0) (s : GU.Pair m) :
    (∑ a ∈ (box (20*n)).filter (fun a => GU.ofInt m a = s), A (z * plane n a) (GU.ofInt m a)) =
      ∑ b ∈ box (20*n), A (z * (m : ℂ) * plane n b + z * plane n (liftPair m s)) s := by
  have hsub : (box (20*n)).filter (fun a => GU.ofInt m a = s) ⊆
      (box (20*n)).image (inClass s) := by
    intro a ha
    obtain ⟨hab, rfl⟩ := mem_filter.mp ha
    obtain ⟨h₁, h₂⟩ := mem_box.mp hab
    refine mem_image.mpr ⟨(a.1 / m, a.2 / m), mem_box.mpr ⟨div_mem_bs h₁, div_mem_bs h₂⟩, ?_⟩
    simp only [inClass, GU.ofInt, ZMod.val_intCast, Int.emod_add_mul_ediv]
  rw [sum_subset hsub, sum_image (inClass_inj s).injOn]
  · refine sum_congr rfl fun b _ => ?_
    rw [inClass_mod]
    congr 1
    simp only [plane, emb, inClass, liftPair, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  · intro a ha hnot
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    exact hs _ _ (outside_box hn hz fun hb => hnot (mem_filter.mpr ⟨hb, inClass_mod s b⟩))

private lemma sample_split {n m : ℕ} [NeZero m] {z : ℂ} {A : Leaf m}
    (hn : 0 < n) (hz : 1 ≤ ‖z‖) (hs : ∀ s x, 3 < ‖x‖ → A x s = 0) :
    (‖z‖ : ℂ)^2 * sample n z A = ((m : ℂ)^2)⁻¹ * ∑ s : GU.Pair m,
      (‖z * (m : ℂ)‖ : ℂ)^2 * grid n (fun x => A (z * (m : ℂ) * x + z * plane n (liftPair m s)) s) := by
  rw [sample, lattice, ← sum_fiberwise _ (GU.ofInt m)]
  simp_rw [sum_class hn hz hs]
  simp only [grid, lattice, ← mul_sum, norm_mul, Complex.norm_natCast, Complex.ofReal_mul,
    Complex.ofReal_natCast, mul_pow]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp

private lemma mix_split (n : ℕ) {m : ℕ} [NeZero m] (A : Leaf m) :
    mixGrid n A = ((m : ℂ)^2)⁻¹ * ∑ s : GU.Pair m, grid n (fun x => A x s) := by
  simp only [mixGrid, grid, lattice, GU.avgPairs, div_eq_inv_mul, ← mul_sum]
  rw [sum_comm, mul_left_comm]

private lemma lift_norm {m : ℕ} [NeZero m] (s : GU.Pair m) :
    ‖emb (liftPair m s)‖ ≤ 2 * (m : ℝ) := by
  unfold emb liftPair
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, mul_one, Int.cast_natCast, Complex.norm_natCast, two_mul]
  exact add_le_add (Nat.cast_le.mpr (ZMod.val_lt _).le) (Nat.cast_le.mpr (ZMod.val_lt _).le)

private lemma grid_diff {n : ℕ} (hn : 0 < n) {f g : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ‖f x - g x‖ ≤ B) : ‖grid n f - grid n g‖ ≤ 1681 * B := by
  have hcard : (box (20*n)).card ≤ 1681 * n^2 := by
    rw [card_box, show 1681 * n^2 = (41*n)^2 by ring]
    apply Nat.pow_le_pow_left
    omega
  unfold grid lattice
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _a ∈ box (20*n), B := norm_sum_le_of_le _ fun a _ => h (plane n a)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm ((n : ℝ)^2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

/-- Even after multiplication by the Jacobian the discarded shift costs a tiny error. -/
private lemma shift_close [Scale] (d : ℕ) (hd : d + 13 ≤ 190000)
    (w u : ℕ → ℂ) (f : ℕ → ℂ → ℂ) {K : ℕ → ℝ}
    (hK : Mild (val K)) (hf : ∀ᶠ i in U, Reg (K i) (K i * (R i : ℝ)^d) (f i))
    (hw : ∀ᶠ i in U, ‖w i‖ ≤ (R i : ℝ)^5)
    (hu : ∀ᶠ i in U, ‖u i‖ ≤ 2 * (R i : ℝ)^3 / N i) :
    Close (fun i => (‖w i‖ : ℂ)^2 * grid (N i) (fun x => f i (w i * x + u i)))
      (fun i => (‖w i‖ : ℂ)^2 * grid (N i) (fun x => f i (w i * x))) := by
  apply (((mild_const 3362).mul hK).mul_tiny
    (tiny_rH_div_nH hd)).mono (vc_nonneg _)
  to_ev
  filter_upwards [N_pos, hf, hw, hu] with i hn hfi hwi hui
  have hk := (norm_nonneg _).trans (hfi.1 0)
  rw [← mul_sub, norm_mul, norm_pow, Complex.norm_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ ‖w i‖^2 * (1681 * (K i * (R i : ℝ)^d * ‖u i‖)) := by
      refine mul_le_mul_of_nonneg_left (grid_diff hn (by positivity) ?_) (sq_nonneg _)
      intro x
      simpa only [add_sub_cancel_left] using hfi.2.1 (w i * x + u i) (w i * x)
    _ ≤ ((R i : ℝ)^5)^2 * (1681 * (K i * (R i : ℝ)^d * (2 * (R i : ℝ)^3 / N i))) := by
      gcongr
    _ = _ := by rw [pow_add]; ring

/-- Spatial sampling with independent residues, from conformal quadrature. -/
theorem quadrature [Scale] (hc : Conform) : Quadrature := by
  intro m _ A z hm ha hz
  obtain ⟨K, hK, hA⟩ := ha
  let w (i : ℕ) := z i * (m i : ℂ)
  let u (i : ℕ) (s : GU.Pair (m i)) := z i * plane (N i) (liftPair (m i) s)
  let shifted (i : ℕ) (s : GU.Pair (m i)) :=
    (‖w i‖ : ℂ)^2 * grid (N i) (fun x => A i (w i * x + u i s) s)
  have hmR : ∀ᶠ i in U, (m i : ℝ) ≤ R i := vle.mp hm.lt_rH.le
  have hw : ∀ᶠ i in U, 1 ≤ ‖w i‖ ∧ ‖w i‖ ≤ (R i : ℝ)^5 := by
    filter_upwards [hz, hmR] with i hi hmi
    have hm1 : 1 ≤ (m i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (m i))
    rw [show w i = z i * (m i : ℂ) from rfl, norm_mul, Complex.norm_natCast]
    refine ⟨one_le_mul_of_one_le_of_one_le hi.1 hm1, ?_⟩
    calc
      _ ≤ (R i : ℝ)^2 * (R i : ℝ) := mul_le_mul hi.2 hmi (by positivity) (sq_nonneg _)
      _ = (R i : ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (hm1.trans hmi) (by decide)
  have hu (s : ∀ i, GU.Pair (m i)) : ∀ᶠ i in U, ‖u i (s i)‖ ≤ 2 * (R i : ℝ)^3 / N i := by
    filter_upwards [hz, hmR] with i hi hmi
    dsimp only [u, plane]
    rw [norm_mul, norm_div, Complex.norm_natCast, ← mul_div_assoc]
    have hl : ‖emb (liftPair (m i) (s i))‖ ≤ 2 * (R i : ℝ) := (lift_norm _).trans (by gcongr)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (mul_le_mul hi.2 hl (norm_nonneg _) (sq_nonneg _)).trans (by ring_nf; exact le_rfl)
  simp_rw [mix_split]
  refine Close.trans (y := fun i => ((m i : ℂ)^2)⁻¹ * ∑ s, shifted i s) (Close.of_ev ?_) ?_
  · filter_upwards [N_pos, hz, hA] with i hn hi hai
    exact sample_split hn hi.1 (fun s => (hai.2 s).2.2)
  refine Close.avg (f := shifted) (g := fun i s => grid (N i) (fun x => A i x s))
    (fun _ => univ) (fun i => ((m i : ℂ)^2)⁻¹) ?_ ?_
  · convert mild_one using 1
    to_ev
    exact .of_forall fun i => by
      rw [norm_inv, norm_pow, Complex.norm_natCast, card_univ, GU.card_pair, Nat.cast_pow,
        inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne (m i))))]
  · intro s _
    have hr := hA.mono fun i hi => hi.2 (s i)
    exact (shift_close 15000 (by decide) w (fun i => u i (s i))
      (fun i x => A i x (s i)) hK hr (hw.mono fun _ hi => hi.2) (hu s)).trans
        (hc w K (fun i x => A i x (s i)) hK hw hr)

end E773.GM
