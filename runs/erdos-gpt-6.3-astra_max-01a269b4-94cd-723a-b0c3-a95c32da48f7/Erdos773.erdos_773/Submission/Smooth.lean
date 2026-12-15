import Submission.WaveData

/-! # Smoothing a packet at the endpoints of its support -/

noncomputable section
open Filter Finset
namespace E773

variable {r n C : ℕ} {K : ℝ}

/-- A wave which vanishes off the real interval gives an exactly supported packet. -/
theorem Wave.Ok.packet {w : Wave} (hw : w.Ok r C K) (hn : 0 < n) :
    Packet r n C K (w.fn n) := by
  obtain ⟨hK, hb, hl, hs⟩ := hw
  refine ⟨hK, w.a, w.b, w.env, hb, hl, ?_⟩
  funext x
  by_cases hx : x ∈ bs n
  · rw [cut_of_mem hx]; rfl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hxn : 1 < |(x : ℝ) / n| := by
    rw [abs_div, abs_of_pos hn', lt_div_iff₀ hn', one_mul]
    exact_mod_cast lt_of_not_ge (mt mem_bs_abs.mpr hx)
  rw [cut_of_notMem hx, Wave.fn, hs _ hxn, mul_zero]

/- The taper has slope at most r, is one on the inner interval, and vanishes
   outside [-1,1]. Multiplication by it does not increase the sup norm. -/
private def taper (r : ℕ) (x : ℝ) : ℝ := min (max (r * (1 - |x|)) 0) 1

private theorem taper_mem (r : ℕ) (x : ℝ) : taper r x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private theorem taper_norm (r : ℕ) (x : ℝ) : ‖(taper r x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (taper_mem r x).1]
  exact (taper_mem r x).2

private theorem taper_err (r : ℕ) (x : ℝ) : ‖1 - (taper r x : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (taper_mem r x).2)]
  exact sub_le_self _ (taper_mem r x).1

private theorem taper_lip (r : ℕ) (x y : ℝ) :
    ‖(taper r x : ℂ) - (taper r y : ℂ)‖ ≤ (r : ℝ) * |x-y| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  unfold taper
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_sub_comm |y| |x|]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (Nat.cast_nonneg _)
  · rw [sub_self, abs_zero]; positivity

private theorem taper_one (hr : 0 < r) {x : ℝ} (hx : |x| ≤ 1 - (r:ℝ)⁻¹) :
    taper r x = 1 := by
  have h : 1 ≤ (r : ℝ) * (1 - |x|) := by
    calc
      _ = (r : ℝ) * (r : ℝ)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  exact min_eq_right (h.trans (le_max_left _ _))

private def tapered (r : ℕ) (a b : ℝ) (F : ℝ → ℂ) : Wave :=
  ⟨a, b, fun x => F x * (taper r x : ℂ)⟩

private theorem tapered_ok (hr : 0 < r) (a b : ℝ) {F : ℝ → ℂ}
    (hK : 1 ≤ K) (hb : ∀ x, ‖F x‖ ≤ K)
    (hl : ∀ x y, ‖F x - F y‖ ≤ K * (r:ℝ)^C * |x-y|) :
    (tapered r a b F).Ok r (C+10) (K*2) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro x
    dsimp only [tapered]
    rw [norm_mul]
    exact (mul_le_mul (hb x) (taper_norm r x) (norm_nonneg _) hK₀).trans (by linarith)
  · intro x y
    dsimp only [tapered]
    have hr₁ : (r : ℝ) ≤ (r : ℝ)^(C+10) := le_self_pow₀ hr' (by omega)
    have hrC : (r : ℝ)^C ≤ (r : ℝ)^(C+10) := pow_le_pow_right₀ hr' (by omega)
    calc
      _ = ‖(F x - F y) * (taper r x : ℂ) + F y * ((taper r x : ℂ) - taper r y)‖ := by
        congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ K * (r:ℝ)^C * |x-y| * 1 + K * (r * |x-y|) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul (hl x y) (taper_norm r x) (norm_nonneg _) (by positivity))
          (mul_le_mul (hb y) (taper_lip r x y) (norm_nonneg _) hK₀)
      _ ≤ K * (r:ℝ)^(C+10) * |x-y| * 1 + K * ((r:ℝ)^(C+10) * |x-y|) := by gcongr
      _ = _ := by ring
  · intro x hx
    have h : (r : ℝ) * (1 - |x|) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hx.le)
    simp [tapered, taper, max_eq_right h]

/-- Keep only the two boundary strips: at most `n/r + 1` integers on either side. -/
private theorem normSq_edge_le {g : Fn} (hr : 0 < r) (hn : 0 < n)
    (hb : ∀ x ∈ bs n, ‖g x‖ ≤ K)
    (hz : ∀ x ∈ bs n, |(x : ℝ) / n| ≤ 1 - (r : ℝ)⁻¹ → g x = 0) :
    Minimize.normSq (bs n) n g ≤ 2 * K^2 * ((r : ℝ)⁻¹ + (n : ℝ)⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let m := ⌊(1 - (r:ℝ)⁻¹) * n⌋₊
  have hm : (m : ℝ) ≤ (1 - (r:ℝ)⁻¹) * n :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr')) hn'.le)
  have hmn : m ≤ n := (Nat.cast_le (α := ℝ)).mp <| hm.trans
    (mul_le_of_le_one_left hn'.le (sub_le_self _ (by positivity)))
  have hcard : ((bs n \ bs m).card : ℝ) ≤ 2 * ((r:ℝ)⁻¹ * n + 1) := by
    rw [card_sdiff_of_subset (bs_mono hmn), Nat.cast_sub (card_le_card (bs_mono hmn)),
      card_bs, card_bs]
    push_cast
    have h : (1 - (r:ℝ)⁻¹) * n < (m:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  rw [Minimize.normSq, inv_mul_le_iff₀ hn']
  calc
    _ = ∑ x ∈ bs n \ bs m, ‖g x‖ ^ 2 := by
      symm
      refine sum_subset sdiff_subset fun x hx hnx => ?_
      have hxm : x ∈ bs m := by
        by_contra h
        exact hnx (mem_sdiff.mpr ⟨hx, h⟩)
      have hxm' : |(x : ℝ)| ≤ m := by exact_mod_cast mem_bs_abs.mp hxm
      have h : |(x : ℝ) / n| ≤ 1 - (r:ℝ)⁻¹ := by
        rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
        exact hxm'.trans hm
      simp [hz x hx h]
    _ ≤ ∑ _x ∈ bs n \ bs m, K^2 := sum_le_sum fun x hx =>
      pow_le_pow_left₀ (norm_nonneg _) (hb x (mem_sdiff.mp hx).1) _
    _ = ((bs n \ bs m).card : ℝ) * K^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((r:ℝ)⁻¹ * n + 1) * K^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = _ := by rw [mul_left_comm (n:ℝ), mul_add (n:ℝ), mul_inv_cancel₀ hn'.ne']; ring

/-- Uniform smoothing, with no dependence on the number of packets to be approximated.
The error in squared norm is bounded by the mass of the boundary strips times `K²`. -/
theorem Packet.smooth {f : Fn} (hf : Packet r n C K f) (hr : 0 < r) (hn : 0 < n) :
    ∃ w : Wave, w.Ok r (C+10) (K*2) ∧
      Minimize.normSq (bs n) n (f - w.fn n) ≤ 2 * K^2 * ((r : ℝ)⁻¹ + (n : ℝ)⁻¹) := by
  obtain ⟨hK, a, b, F, hb, hl, rfl⟩ := hf
  refine ⟨tapered r a b F, tapered_ok hr a b hK hb hl, normSq_edge_le hr hn ?_ ?_⟩
  · intro x hx
    rw [Pi.sub_apply, cut_of_mem hx]
    dsimp only [Wave.fn, tapered]
    rw [← mul_assoc, ← mul_one_sub, norm_mul, norm_mul, norm_e, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (taper_err _ _)).trans (hb _)
  · intro x hx hxi
    rw [Pi.sub_apply, cut_of_mem hx]
    simp [Wave.fn, tapered, taper_one hr hxi]

variable [Scale]

theorem Smooth.pack {C : ℕ} {w : ℕ → Wave} (h : Smooth C w) : Pack C (wave w) := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k, hk, (he.and N_pos).mono fun _ hi => hi.1.packet hi.2⟩

/-- Smooth the endpoints at cost tiny in normalized squared norm. -/
theorem smooth_packet {C : ℕ} (hc : C ≤ 500) {f : Fam} (hf : Pack C f) :
    ∃ w : ℕ → Wave, Smooth (C+10) w ∧ Tiny (sqH (f - wave w)) := by
  have _ := hc -- The endpoint estimate is uniform in the input bandwidth.
  obtain ⟨k, hk, he⟩ := hf
  have hev : ∀ᶠ i in U, ∃ w : Wave, w.Ok (R i) (C+10) (k i * 2) ∧
      Minimize.normSq (bs (N i)) (N i) (f i - w.fn (N i)) ≤
        2 * (k i)^2 * ((R i : ℝ)⁻¹ + (N i : ℝ)⁻¹) := by
    filter_upwards [he, R_pos, N_pos] with i hi hr hn
    exact hi.smooth hr hn
  have : Nonempty Wave := ⟨⟨0, 0, 0⟩⟩
  obtain ⟨w, hw⟩ := ev_ex.mp hev
  refine ⟨w, ⟨fun i => k i * 2, hk.mul (mild_num 2), hw.mono fun _ hi => hi.1⟩, ?_⟩
  exact (((mild_num 2).mul (hk.pow 2)).mul_tiny (tiny_inv_rH.add tiny_inv_nH)).mono
    (sqH_nonneg _) (vle.mpr (hw.mono fun _ hi => hi.2))

end E773
