import Submission.Stage
import Submission.PairCount

/-! # Symmetries, one-slot duals and Hermitian kernels of the cut form -/

noncomputable section
open Filter Finset
namespace E773

private theorem form4_sites (r n T : ℕ) (W : ZZ → ℝ) (f g h v : Fn) :
    form4 r n T W f g h v = ((n : ℂ)^2)⁻¹ *
      ∑ z ∈ sites r T, (W z.1 : ℂ) * term4 f g h v z.1 z.2 := by
  simp only [form4, sites, sum_filter, sum_product, mul_sum, mul_ite, mul_zero]

private theorem star_real (c : ℝ) : star (c : ℂ) = c := Complex.conj_ofReal c

/-! ## The two measure-preserving involutions -/

private def revD (z : ZZ × ZZ) : ZZ × ZZ := ((z.1.1, -z.1.2), z.2)

private theorem revD_revD (z : ZZ × ZZ) : revD (revD z) = z := by simp [revD]

private theorem revD_coords (z : ZZ × ZZ) :
    P1 (revD z).1 (revD z).2 = P2 z.1 z.2 ∧ P2 (revD z).1 (revD z).2 = P1 z.1 z.2 ∧
    P3 (revD z).1 (revD z).2 = P4 z.1 z.2 ∧ P4 (revD z).1 (revD z).2 = P3 z.1 z.2 := by
  simp [revD, P1, P2, P3, P4, sub_eq_add_neg]

private theorem revD_mem {r T : ℕ} (z : ZZ × ZZ) (hz : z ∈ sites r T) : revD z ∈ sites r T := by
  obtain ⟨hz,hc⟩ := mem_filter.mp hz
  obtain ⟨hp,ha⟩ := mem_product.mp hz
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,ha⟩, ?_⟩
  · simpa only [mem_shell, revD, Int.natAbs_neg] using hp
  · obtain ⟨h1,h2,h3,h4⟩ := revD_coords z
    rw [Clean, h1, h2, h3, h4]
    exact ⟨hc.1.symm, hc.2.2.1.symm, hc.2.1.symm, hc.2.2.2.symm⟩

/-- Negating `d` exchanges the first two slots and the last two slots. -/
theorem form4_swap12 (r n T : ℕ) {W : ZZ → ℝ} (hw : SymWeight W) (f g h v : Fn) :
    form4 r n T W g f v h = star (form4 r n T W f g h v) := by
  rw [form4_sites, form4_sites, star_mul, star_inv₀, star_pow, star_natCast, star_sum, mul_comm]
  refine congrArg (· * _) (sum_nbij' revD revD revD_mem revD_mem
    (fun z _ => revD_revD z) (fun z _ => revD_revD z) ?_)
  intro z _
  obtain ⟨h1,h2,h3,h4⟩ := revD_coords z
  have hW : W (revD z).1 = W z.1 := hw _ _
  simp only [term4, h1, h2, h3, h4, hW, star_mul, star_star, star_real]
  ring

private def revAB (z : ZZ × ZZ) : ZZ × ZZ := (z.1, z.2.swap)

private theorem revAB_mem {r T : ℕ} (z : ZZ × ZZ) (hz : z ∈ sites r T) : revAB z ∈ sites r T := by
  obtain ⟨hz,hc⟩ := mem_filter.mp hz
  obtain ⟨hp,ha⟩ := mem_product.mp hz
  have hb := mem_box.mp ha
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_box.mpr hb.symm⟩,
    hc.2.2.2.symm, hc.2.1.symm, hc.2.2.1.symm, hc.1.symm⟩

/-- Swapping `a,b` exchanges slots 1 and 3, and slots 2 and 4. -/
theorem form4_swap13 (r n T : ℕ) (W : ZZ → ℝ) (f g h v : Fn) :
    form4 r n T W h v f g = star (form4 r n T W f g h v) := by
  rw [form4_sites, form4_sites, star_mul, star_inv₀, star_pow, star_natCast, star_sum, mul_comm]
  refine congrArg (· * _) (sum_nbij' revAB revAB revAB_mem revAB_mem
    (fun _ _ => rfl) (fun _ _ => rfl) ?_)
  intro z _
  simp only [term4, revAB, Prod.fst_swap, Prod.snd_swap, P1, P2, P3, P4,
    star_mul, star_star, star_real]
  ring

/-! ## Slicing by a coordinate -/

private def row1 (r T : ℕ) (x : ℤ) : Finset (ZZ × ZZ) :=
  (sites r T).filter fun z => P1 z.1 z.2 = x

/-- Move a supported input out of its fiber; the other coordinates need not be cut down. -/
private theorem slice_sum {K : Type*} [Semiring K] {n : ℕ} (s : Finset (ZZ × ZZ))
    (F : ZZ → ZZ → ℤ) (f : ℤ → K) (hf : ∀ x, x ∉ bs n → f x = 0) (u : ZZ × ZZ → K) :
    (∑ z ∈ s, f (F z.1 z.2) * u z) =
      ∑ x ∈ bs n, f x * ∑ z ∈ s with F z.1 z.2 = x, u z := by
  simp_rw [mul_sum, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_ite_eq]
  split
  · rfl
  · next hx => rw [hf _ hx, zero_mul]

private theorem site_weight_le {r T : ℕ} {W : ZZ → ℝ} {w : ℝ}
    (hw : ∀ p ∈ shell r, |W p| ≤ w) {z : ZZ × ZZ} (hz : z ∈ sites r T) :
    ‖(W z.1 : ℂ)‖ ≤ |w| := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (hw _ (mem_product.mp (mem_filter.mp hz).1).1).trans (le_abs_self _)

/-! ## The dual in the first slot -/

private def coeff1 (W : ZZ → ℝ) (f g h : Fn) (z : ZZ × ZZ) : ℂ :=
  (W z.1 : ℂ) * (star (f (P2 z.1 z.2)) * star (g (P3 z.1 z.2)) * h (P4 z.1 z.2))

private def dualFn (r n T : ℕ) (W : ZZ → ℝ) (f g h : Fn) : Fn :=
  cut n fun x => star ((n : ℂ)⁻¹ * ∑ z ∈ row1 r T x, coeff1 W f g h z)

private theorem dualFn_repr (r n T : ℕ) (W : ZZ → ℝ) (f g h v : Fn) (hv : Supported n v) :
    form4 r n T W v f g h = Minimize.inn (bs n) n v (dualFn r n T W f g h) := by
  have eq (z : ZZ × ZZ) : (W z.1 : ℂ) * term4 v f g h z.1 z.2 =
      v (P1 z.1 z.2) * coeff1 W f g h z := by unfold term4 coeff1; ring
  simp_rw [form4_sites, eq]
  rw [slice_sum _ P1 v hv, dualFn, Minimize.inn_cut_right, Minimize.inn,
    Complex.ofReal_natCast, ← inv_pow, sq, mul_assoc]
  refine congrArg ((n : ℂ)⁻¹ * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [star_star, row1, mul_left_comm]

/-- An elementary normalized L¹ bound, enough since we only need mildness. -/
private theorem sum_abs_le {n : ℕ} (hn : 0 < n) (v : Fn) :
    ∑ x ∈ bs n, ‖v x‖ ≤ (n : ℝ) * (3 + Minimize.normSq (bs n) n v) := by
  calc
    _ ≤ ∑ x ∈ bs n, (1 + ‖v x‖^2) := sum_le_sum fun x _ => by
      nlinarith [sq_nonneg (‖v x‖ - 1)]
    _ = ((bs n).card : ℝ) + n * Minimize.normSq (bs n) n v := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
        Minimize.sum_sq_eq _ (Nat.cast_ne_zero.mpr hn.ne')]
    _ ≤ _ := by
      rw [mul_add, mul_comm _ (3 : ℝ)]
      exact add_le_add (by exact_mod_cast card_bs_le hn) le_rfl

private theorem row1_sum_le {r n T : ℕ} {v : Fn} {k : ℝ} {F : ZZ → ZZ → ℤ}
    (hn : 0 < n) (hv : Supported n v) (hk : 0 ≤ k)
    (hF : ∀ x y, ((fiberPair P1 F r T x y).card : ℝ) ≤ k) (x : ℤ) :
    ∑ z ∈ row1 r T x, ‖v (F z.1 z.2)‖ ≤
      (n : ℝ) * (k * (3 + Minimize.normSq (bs n) n v)) := by
  have hnorm : ∀ y, y ∉ bs n → ‖v y‖ = 0 := fun y hy => by rw [hv y hy, norm_zero]
  calc
    _ = ∑ y ∈ bs n, ‖v y‖ * ((fiberPair P1 F r T x y).card : ℝ) := by
      simpa only [row1, filter_filter, fiberPair, sum_const, nsmul_eq_mul, mul_one] using
        slice_sum (row1 r T x) F (fun y => ‖v y‖) hnorm (fun _ => 1)
    _ ≤ ∑ y ∈ bs n, ‖v y‖ * k := sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hF x y) (norm_nonneg _)
    _ = k * ∑ y ∈ bs n, ‖v y‖ := by rw [← sum_mul, mul_comm]
    _ ≤ _ := by
      rw [mul_left_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (sum_abs_le hn v) hk

private theorem dualFn_bound {r n T : ℕ} {W : ZZ → ℝ} {f g h v : Fn} {w t k : ℝ}
    {F : ZZ → ZZ → ℤ} (hn : 0 < n) (hw : ∀ p ∈ shell r, |W p| ≤ w)
    (hv : Supported n v) (hk : 0 ≤ k) (hF : ∀ x y, ((fiberPair P1 F r T x y).card : ℝ) ≤ k)
    (ht : 0 ≤ t) (hb : ∀ p a, ‖f (P2 p a)‖ * ‖g (P3 p a)‖ * ‖h (P4 p a)‖ ≤ t * ‖v (F p a)‖) :
    Bounded (|w| * t * (k * (3 + Minimize.normSq (bs n) n v))) (dualFn r n T W f g h) := by
  apply Bounded.cut
  intro x
  rw [norm_star, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
  calc
    _ ≤ ∑ z ∈ row1 r T x, |w| * t * ‖v (F z.1 z.2)‖ := by
      refine norm_sum_le_of_le _ ?_
      intro z hz
      rw [coeff1, norm_mul, norm_mul, norm_mul, norm_star, norm_star, mul_assoc |w|]
      exact mul_le_mul (site_weight_le hw (mem_filter.mp hz).1) (hb _ _) (by positivity)
        (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, mul_left_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (row1_sum_le hn hv hk hF x) (mul_nonneg (abs_nonneg _) ht)

/-- Select the potentially unbounded slot, majorizing the other two by their sup bounds. -/
private theorem choose_slot [Scale] {f g h : Fam}
    (hb : (Ltwo f ∧ Bdd g ∧ Bdd h) ∨ (Bdd f ∧ Ltwo g ∧ Bdd h) ∨ (Bdd f ∧ Bdd g ∧ Ltwo h)) :
    ∃ (F : ZZ → ZZ → ℤ) (v : Fam) (t : ℕ → ℝ), (F = P2 ∨ F = P3 ∨ F = P4) ∧
      Ltwo v ∧ Mild (val t) ∧ ∀ᶠ i in U, 0 ≤ t i ∧ ∀ p a,
        ‖f i (P2 p a)‖ * ‖g i (P3 p a)‖ * ‖h i (P4 p a)‖ ≤ t i * ‖v i (F p a)‖ := by
  have two {b c : ℝ} {u w : Fn} (hu : Bounded b u) (hw : Bounded c w) (x y : ℤ) (z : ℂ) :
      ‖u x‖ * ‖w y‖ * ‖z‖ ≤ b * c * ‖z‖ := mul_le_mul_of_nonneg_right
    (mul_le_mul (hu x) (hw y) (norm_nonneg _) hu.nonneg) (norm_nonneg _)
  rcases hb with ⟨hf,⟨_,b,hb,hg⟩,⟨_,c,hc,hh⟩⟩ |
    ⟨⟨_,b,hb,hf⟩,hg,⟨_,c,hc,hh⟩⟩ | ⟨⟨_,b,hb,hf⟩,⟨_,c,hc,hg⟩,hh⟩
  · refine ⟨P2,f,fun i => b i * c i, .inl rfl, hf, hb.mul hc, ?_⟩
    filter_upwards [hg,hh] with i gi hi
    refine ⟨mul_nonneg gi.nonneg hi.nonneg, fun p a => ?_⟩
    rw [mul_assoc, mul_comm ‖f i _‖]
    exact two gi hi _ _ _
  · refine ⟨P3,g,fun i => b i * c i, .inr (.inl rfl), hg, hb.mul hc, ?_⟩
    filter_upwards [hf,hh] with i fi hi
    refine ⟨mul_nonneg fi.nonneg hi.nonneg, fun p a => ?_⟩
    rw [mul_right_comm]
    exact two fi hi _ _ _
  · refine ⟨P4,h,fun i => b i * c i, .inr (.inr rfl), hh, hb.mul hc, ?_⟩
    filter_upwards [hf,hg] with i fi gi
    exact ⟨mul_nonneg fi.nonneg gi.nonneg, fun _ _ => two fi gi _ _ _⟩

/-- Fixing `P1` gives a moderately bounded dual even with an L² input in any other slot. -/
theorem dual_one [Scale] {W : Weights} {f g h : Fam} (hw : BddW W)
    (hb : (Ltwo f ∧ Bdd g ∧ Bdd h) ∨ (Bdd f ∧ Ltwo g ∧ Bdd h) ∨ (Bdd f ∧ Bdd g ∧ Ltwo h)) :
    ∃ u : Fam, Bdd u ∧ ∀ᶠ i in U, ∀ v : Fn, Supported (N i) v →
      form4 (R i) (N i) (extent i) (W i) v (f i) (g i) (h i) =
        Minimize.inn (bs (N i)) (N i) v (u i) := by
  refine ⟨fun i => dualFn (R i) (N i) (extent i) (W i) (f i) (g i) (h i), ?_,
    .of_forall fun i v hv => dualFn_repr _ _ _ _ _ _ _ v hv⟩
  obtain ⟨w,mw,hw⟩ := hw
  obtain ⟨F,v,t,hF,hv,mt,ht⟩ := choose_slot hb
  obtain ⟨k,mk,hk⟩ := pair_counts_six
  refine ⟨supp_cut _, fun i => |w i| * t i * (k i * (3 + Minimize.normSq (bs (N i)) (N i) (v i))),
    (mw.abs.mul mt).mul (mk.mul ((mild_num 3).add hv.2)), ?_⟩
  filter_upwards [N_pos,hw,hv.1,hk,ht] with i hn hw hv hk ht
  obtain ⟨hk,h12,h13,h14,_⟩ := hk
  refine dualFn_bound hn hw hv (zero_le_one.trans hk) ?_ ht.1 ht.2
  rcases hF with rfl|rfl|rfl
  · exact h12
  · exact h13
  · exact h14

/-! ## A Hermitian kernel in the first two slots -/

private def coeff12 (W : ZZ → ℝ) (f : Fn) (z : ZZ × ZZ) : ℂ :=
  (W z.1 : ℂ) * (star (f (P3 z.1 z.2)) * f (P4 z.1 z.2))

/-- The column index `y` is `P1` and the row index `x` is `P2`. -/
private def entry12 (r T : ℕ) (W : ZZ → ℝ) (f : Fn) (x y : ℤ) : ℂ :=
  ∑ z ∈ fiberPair P1 P2 r T y x, coeff12 W f z

private theorem revD_pair {r T : ℕ} {x y : ℤ} (z : ZZ × ZZ)
    (hz : z ∈ fiberPair P1 P2 r T x y) : revD z ∈ fiberPair P1 P2 r T y x := by
  obtain ⟨hz,hx,hy⟩ := mem_filter.mp hz
  obtain ⟨h1,h2,_⟩ := revD_coords z
  exact mem_filter.mpr ⟨revD_mem z hz, h1.trans hy, h2.trans hx⟩

private theorem entry12_star (r T : ℕ) {W : ZZ → ℝ} (hs : SymWeight W) (f : Fn) (x y : ℤ) :
    entry12 r T W f x y = star (entry12 r T W f y x) := by
  rw [entry12, entry12, star_sum]
  refine sum_nbij' revD revD revD_pair revD_pair (fun z _ => revD_revD z)
    (fun z _ => revD_revD z) ?_
  intro z _
  obtain ⟨_,_,h3,h4⟩ := revD_coords z
  have hW : W (revD z).1 = W z.1 := hs _ _
  simp only [coeff12, h3, h4, hW, star_mul, star_star, star_real]
  ring

private theorem entry12_bound {r T : ℕ} {W : ZZ → ℝ} {f : Fn} {w t k : ℝ}
    (hw : ∀ p ∈ shell r, |W p| ≤ w) (hf : Bounded t f)
    (hk : ∀ x y, ((fiberPair P1 P2 r T x y).card : ℝ) ≤ k) (x y : ℤ) :
    ‖entry12 r T W f x y‖ ≤ k * (|w| * (t * t)) := by
  calc
    _ ≤ ∑ _z ∈ fiberPair P1 P2 r T y x, |w| * (t * t) := by
      refine norm_sum_le_of_le _ ?_
      intro z hz
      rw [coeff12, norm_mul, norm_mul, norm_star]
      exact mul_le_mul (site_weight_le hw (mem_filter.mp hz).1)
        (mul_le_mul (hf _) (hf _) (norm_nonneg _) hf.nonneg) (by positivity) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hk y x) (mul_nonneg (abs_nonneg _) (mul_self_nonneg _))

/-- Slice twice using support, so that both sums are over `bs n`. -/
private theorem form4_entries (r n T : ℕ) (W : ZZ → ℝ) (f g h : Fn)
    (hg : Supported n g) (hh : Supported n h) :
    form4 r n T W g h f f = ((n : ℂ)^2)⁻¹ *
      ∑ x ∈ bs n, ∑ y ∈ bs n, entry12 r T W f x y * g y * star (h x) := by
  have eq (z : ZZ × ZZ) : (W z.1 : ℂ) * term4 g h f f z.1 z.2 =
      g (P1 z.1 z.2) * (star (h (P2 z.1 z.2)) * coeff12 W f z) := by
    unfold term4 coeff12; ring
  have hs : ∀ x, x ∉ bs n → star (h x) = 0 := fun x hx => by rw [hh x hx, star_zero]
  simp_rw [form4_sites, eq]
  rw [slice_sum _ P1 g hg]
  refine congrArg (((n : ℂ)^2)⁻¹ * ·) ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [slice_sum _ P2 (fun x => star (h x)) hs, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_filter, entry12, fiberPair]
  ring

private theorem eval_kernel (n : ℕ) (A : ℤ → ℤ → ℂ) (g h : Fn) :
    Minimize.inn (bs n) n (Minimize.applyKernel (bs n) n A g) h =
      ((n : ℂ)^2)⁻¹ * ∑ x ∈ bs n, ∑ y ∈ bs n, A x y * g y * star (h x) := by
  rw [Minimize.inn, Complex.ofReal_natCast, ← inv_pow, sq, mul_assoc]
  refine congrArg ((n : ℂ)⁻¹ * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Minimize.applyKernel, Complex.ofReal_natCast, ← sum_mul, mul_assoc]

private theorem eval_constant (n : ℕ) (a : ℂ) (g h : Fn) :
    ((n : ℂ)^2)⁻¹ * (∑ x ∈ bs n, ∑ y ∈ bs n, a * g y * star (h x)) =
      a * avg n g * star (avg n h) := by
  simp only [avg, star_mul, star_inv₀, star_natCast, star_sum, ← sum_mul, ← mul_sum, ← inv_pow]
  ring

/-- Removing the mean term just subtracts a real constant from every matrix entry. -/
private theorem eval_adjusted (r n T : ℕ) (W : ZZ → ℝ) (f : Fn) (c : ℝ) (g h : Fn)
    (hg : Supported n g) (hh : Supported n h) :
    Minimize.inn (bs n) n (Minimize.applyKernel (bs n) n
      (fun x y => entry12 r T W f x y - ((c * ‖avg n f‖^2 : ℝ) : ℂ)) g) h =
      form4 r n T W g h f f - (c : ℂ) * avg n g * star (avg n h) * ((‖avg n f‖^2 : ℝ) : ℂ) := by
  rw [eval_kernel, form4_entries _ _ _ _ _ _ _ hg hh]
  simp only [sub_mul, sum_sub_distrib, mul_sub]
  rw [eval_constant, Complex.ofReal_mul]
  ring

/-- The centered form with the last two inputs fixed admits a Hermitian kernel
with uniformly mild entries. -/
theorem kernel_form [Scale] {W : Weights} {f : Fam} (hw : BddW W)
    (hs : ∀ᶠ i in U, SymWeight (W i)) (hf : Bdd f) (c : ℝ) :
    ∃ (A : ℕ → ℤ → ℤ → ℂ) (b : ℕ → ℝ), Mild (val b) ∧ ∀ᶠ i in U,
      (∀ x ∈ bs (N i), ∀ y ∈ bs (N i), ‖A i x y‖ ≤ b i ∧ A i x y = star (A i y x)) ∧
      ∀ g h : Fn, Supported (N i) g → Supported (N i) h →
        Minimize.inn (bs (N i)) (N i) (Minimize.applyKernel (bs (N i)) (N i) (A i) g) h =
          form4 (R i) (N i) (extent i) (W i) g h (f i) (f i) -
            (c : ℂ) * avg (N i) g * star (avg (N i) h) * ((‖mean f i‖^2 : ℝ) : ℂ) := by
  obtain ⟨w,mw,hw⟩ := hw
  obtain ⟨t,mt,ht⟩ := hf.2
  obtain ⟨k,mk,hk⟩ := pair_counts_six
  refine ⟨fun i x y => entry12 (R i) (extent i) (W i) (f i) x y - ((c * ‖mean f i‖^2 : ℝ) : ℂ),
    fun i => k i * (|w i| * (t i * t i)) + |c| * ‖mean f i‖^2,
    (mk.mul (mw.abs.mul (mt.mul mt))).add ((mild_const |c|).mul (hf.ltwo.mean.pow 2)), ?_⟩
  filter_upwards [hs,hw,ht,hk] with i hs hw ht hk
  refine ⟨?_, fun g h hg hh => eval_adjusted _ _ _ _ _ c g h hg hh⟩
  intro x _ y _
  constructor
  · refine (norm_sub_le _ _).trans (add_le_add (entry12_bound hw ht hk.2.1 x y) ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖mean f i‖)]
  · rw [star_sub, star_real, entry12_star _ _ hs]

end E773
