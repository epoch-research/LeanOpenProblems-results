import Submission.RSMajor

/-! # Weyl tests on the full lattice for wave pairs and radial functions -/
noncomputable section
namespace E773.GM
open Filter

/-- With the residue fixed, the spatial grid divides the Lipschitz constant by `n`. -/
private theorem slow_grid {r n b m : ℕ} {K : ℝ} {A : Leaf m} (hn : 0 < n)
    (h : Band r b K A) : Slow r n b m K (evalGrid n A) := by
  refine ⟨fun a => (h.2 _).1 _, ?_⟩
  intro a a' ha
  unfold evalGrid
  rw [ha]
  refine (mul_le_mul_of_nonneg_right ((h.2 _).2.1 _ _) (Nat.cast_nonneg n)).trans ?_
  rw [plane, plane, ← sub_div, norm_div, Complex.norm_natCast,
    mul_assoc _ (_ / _), div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

/-- The lattice sum uses the full box of radius `20*N`, with normalization `1/N²`. -/
private theorem grid_strong [Scale] {b : ℕ} {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    {A : ∀ i, Leaf (m i)} (P : ℕ → Quad) {u : ℕ → Field2}
    (hm : Mild (vn m)) (hA : Nice b A) (hl : ¬ Tiny (vc fun i => lattice (N i) (u i)))
    (he : ∀ i a, u i a = e ((P i).eval a) * evalGrid (N i) (A i) a) : Strong b P := by
  obtain ⟨K,hK,hAK⟩ := hA
  refine ⟨fun i => 20*N i, m, K, fun i => evalGrid (N i) (A i), hm, hK, ?_, ?_⟩
  · filter_upwards [R_pos, N_pos, hAK] with i hr hn h
    exact ⟨NeZero.pos _, (show N i ≤ 20*N i by omega).trans (Nat.le_mul_of_pos_left _ hr),
      le_rfl, slow_grid hn h⟩
  · have hv : vc (fun i => lattice (N i) (u i)) =
        vc (fun i => quadSum (20*N i) (P i) (evalGrid (N i) (A i))) / nH^2 := by
      to_ev
      filter_upwards with i
      simp only [lattice, quadSum, he, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
        div_eq_inv_mul]
    rw [hv] at hl
    rw [vn_mul, mul_pow]
    exact (SLe.of_not_tiny_div hl).smul ((mild_nat 20).pow 2)

/-- A tensor envelope is a spatial profile with trivial residue. -/
private def waveLeaf (X : Duo) : Leaf 1 := fun z _ => X.1.env z.re * X.2.env z.im

private theorem band_waveLeaf {r b : ℕ} {K L : ℝ} {X : Duo}
    (hf : X.1.Ok r b K) (hg : X.2.Ok r b L) : Band r b (2*K*L) (waveLeaf X) := by
  have hK : 0 ≤ K := zero_le_one.trans hf.1
  have hL : 0 ≤ L := zero_le_one.trans hg.1
  refine ⟨one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hf.1) hg.1, fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro z
    dsimp only [waveLeaf]
    rw [norm_mul]
    exact (mul_le_mul (hf.2.1 _) (hg.2.1 _) (norm_nonneg _) hK).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK (by norm_num)) hL)
  · intro z w
    have hx : ‖X.1.env z.re - X.1.env w.re‖ ≤ K * (r:ℝ)^b * ‖z-w‖ :=
      (hf.2.2.1 _ _).trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (z-w)) (by positivity))
    have hy : ‖X.2.env z.im - X.2.env w.im‖ ≤ L * (r:ℝ)^b * ‖z-w‖ :=
      (hg.2.2.1 _ _).trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (z-w)) (by positivity))
    dsimp only [waveLeaf]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (X.1.env z.re * X.2.env w.im) _).trans ?_
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul]
    calc
      _ ≤ K * (L * (r:ℝ)^b * ‖z-w‖) + (K * (r:ℝ)^b * ‖z-w‖) * L :=
        add_le_add (mul_le_mul (hf.2.1 _) hy (norm_nonneg _) hK)
          (mul_le_mul hx (hg.2.1 _) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  · intro z hz
    dsimp only [waveLeaf]
    rcases lt_or_ge 1 |z.re| with hx | hx
    · rw [hf.2.2.2 _ hx, zero_mul]
    · have hy : 1 < |z.im| := by linarith [Complex.norm_le_abs_re_add_abs_im z]
      rw [hg.2.2.2 _ hy, mul_zero]

/-- Non-tiny mean forces both waves onto major arcs. -/
theorem meanRes [Scale] (hw : Weyl2) : MeanRes := by
  intro X hX hl
  obtain ⟨⟨K,hK,hf⟩,⟨L,hL,hg⟩⟩ := hX
  have hA : Nice (m := fun _ => 1) 510 (fun i => waveLeaf (X i)) := by
    refine ⟨fun i => 2*K i*L i, ((mild_num 2).mul hK).mul hL, ?_⟩
    filter_upwards [hf, hg] with i hi hj
    exact band_waveLeaf hi hj
  have hs : Strong 590 (fun i => quadDuo (X i)) := by
    refine grid_strong _ (mild_nat 1) (hA.mono (by decide)) hl ?_
    intro i a
    simp only [duo, tensor, Wave.fn, quadDuo, Quad.eval, Quad.lead, evalGrid, waveLeaf,
      plane_re, plane_im, zero_mul, add_zero, e_add]
    ring
  obtain ⟨ha,hb,_,hx,hy⟩ := hw 600 (by decide) (by decide) _ hs
  exact ⟨⟨hb.sub ha,hx,hy⟩,ha⟩

/-- The two pure quadratic coefficients of a radial phase are both `α`. -/
theorem radMean [Scale] (hw : Weyl2) : RadMean := by
  intro m _ A α hm hA hl
  let P (i : ℕ) : Quad := ⟨α i, α i, 0, 0, 0⟩
  have hs : Strong 4990 P := by
    refine grid_strong P hm (hA.mono (by decide)) hl ?_
    intro i a
    simp only [radial, P, Quad.eval, Quad.lead, pyU, zero_mul, add_zero, Int.cast_add,
      Int.cast_pow, mul_add]
  exact (hw 5000 (by decide) (by decide) P hs).1

private def leafRed {m q : ℕ} (h : m ∣ q) (A : Leaf m) : Leaf q :=
  fun z s => A z (GU.red h s)

private theorem nice_red [Scale] {m q : ℕ → ℕ} {b : ℕ} {A : ∀ i, Leaf (m i)}
    (h : ∀ i, m i ∣ q i) (hA : Nice b A) : Nice b (fun i => leafRed (h i) (A i)) := by
  obtain ⟨K,hK,hAK⟩ := hA
  exact ⟨K,hK,hAK.mono fun _ hi => ⟨hi.1, fun _ => hi.2 _⟩⟩

/-- Pull back both envelopes to the product modulus and subtract the radial phases. -/
private theorem inn_as_mean (n : ℕ) {m l : ℕ} (A : Leaf m) (B : Leaf l) (α β : ℝ) :
    inn n (radial α (evalGrid n A)) (radial β (evalGrid n B)) =
      lattice n (radial (α-β) (evalGrid n (prodLeaf (leafRed (Nat.dvd_mul_right m l) A)
        (leafRed (Nat.dvd_mul_left l m) B)))) := by
  apply congrArg (lattice n)
  funext a
  simp only [radial, evalGrid, prodLeaf, leafRed, GU.red_ofInt, sub_mul, e_sub, star_mul]
  ring

theorem radRes [Scale] (hw : Weyl2) : RadRes := by
  intro m l _ _ A B α β hm hl hA hB h
  have ha := nice_red (q := fun i => m i * l i) (fun i => Nat.dvd_mul_right _ _) hA
  have hb := nice_red (q := fun i => m i * l i) (fun i => Nat.dvd_mul_left _ _) hB
  simp_rw [inn_as_mean] at h
  exact radMean hw (fun i => m i * l i) _ (fun i => α i - β i)
    (by rw [vn_mul]; exact hm.mul hl) (ha.prod hb) h

end E773.GM
