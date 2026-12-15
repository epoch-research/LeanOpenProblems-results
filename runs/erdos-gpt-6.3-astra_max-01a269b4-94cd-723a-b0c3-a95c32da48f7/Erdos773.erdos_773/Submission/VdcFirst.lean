import Mathlib

/-! A first derivative test on a mesh of spacing `1/X`, with explicit slack in terms
of a saving parameter `B`. The primitive used for telescoping is `exp(i f) X/f'`.
The second derivative controls variation of its weight, without monotonicity. -/

noncomputable section
namespace E773.Vdc
open Finset
open scoped ComplexConjugate

def E (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma E_sub (x y : ℝ) : E (x-y) = E x * conj (E y) := by
  simp [E, ← Complex.exp_conj, ← Complex.exp_add]
  ring_nf

/-- An everywhere differentiable tower. -/
def Ders (F : ℕ → ℝ → ℝ) : Prop := ∀ i x, HasDerivAt (F i) (F (i+1) x) x

/-- Bounds at levels `k` and `k+1`, through one mesh point past the last sample. -/
def Band (F : ℕ → ℝ → ℝ) (k : ℕ) (x X : ℝ) (N : ℕ) (B L : ℝ) : Prop :=
  ∀ y ∈ Set.Icc x (x + N/X),
    L ≤ |F k y| ∧ |F k y| ≤ B*L ∧ |F (k+1) y| ≤ B*L

lemma Ders.mv {F : ℕ → ℝ → ℝ} (hF : Ders F) (i : ℕ) {a b : ℝ} (h : a ≤ b) :
    ∃ y ∈ Set.Icc a b, F i b - F i a = F (i+1) y * (b-a) := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope (F i) (F (i+1)) h
    (fun t _ => (hF i t).continuousAt.continuousWithinAt) (fun t _ => hF i t)
  exact ⟨y, Set.Ioo_subset_Icc_self hy, ((eq_div_iff (sub_pos.mpr h).ne').mp e).symm⟩

private lemma step_error {u v d a K : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hK : 0 < K) (hu : a ≤ |u|) (hv : a ≤ |v|) (hd : |d| ≤ 1)
    (hd' : |d| ^ 2 ≤ a / K) (hdv : |d - v| ≤ a^2 / K) (huv : |u - v| ≤ a^2 / K) :
    ‖E d / (v : ℂ) - 1 / (u : ℂ) - Complex.I‖ ≤ 3 / K := by
  have hu0 : u ≠ 0 := abs_pos.mp (ha.trans_le hu)
  have hv0 : v ≠ 0 := abs_pos.mp (ha.trans_le hv)
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv0
  have ht := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (d : ℂ)) (by simpa using hd)
  have he : ‖E d - 1 - Complex.I * (d : ℂ)‖ ≤ a/K := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at ht
    exact ht.trans hd'
  have h1 : ‖(E d - 1 - Complex.I * (d : ℂ)) / (v : ℂ)‖ ≤ 1 / K := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (a/K) / a := by gcongr
      _ = _ := by field_simp
  have h2 : ‖Complex.I * ((d-v : ℝ) : ℂ) / (v : ℂ)‖ ≤ 1 / K := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (a^2/K) / a := by gcongr
      _ = a / K := by field_simp
      _ ≤ _ := by gcongr
  have h3 : ‖((u-v : ℝ) : ℂ) / ((u : ℂ) * (v : ℂ))‖ ≤ 1 / K := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (a^2/K) / (a*a) := by gcongr
      _ = _ := by field_simp
  have eq : E d / (v : ℂ) - 1 / (u : ℂ) - Complex.I =
      ((E d - 1 - Complex.I * (d : ℂ)) / (v : ℂ) +
      Complex.I * ((d-v : ℝ) : ℂ) / (v : ℂ)) +
      ((u-v : ℝ) : ℂ) / ((u : ℂ) * (v : ℂ)) := by
    push_cast
    field_simp
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  have hh := norm_add_le ((E d - 1 - Complex.I * (d : ℂ)) / (v : ℂ))
    (Complex.I * ((d-v : ℝ) : ℂ) / (v : ℂ))
  rw [show 3 / K = (1 / K + 1 / K) + 1 / K by ring]
  exact add_le_add (hh.trans (add_le_add h1 h2)) h3

private lemma mesh_error {B X L x y : ℝ} (hB : 10 ≤ B) (hX : 0 < X)
    (hL : B^6 ≤ L) (hLX : B^6 * L ≤ X) (hxy : y = x + 1/X)
    {F : ℕ → ℝ → ℝ} (hF : Ders F)
    (hf : ∀ t ∈ Set.Icc x y, L ≤ |F 1 t| ∧ |F 1 t| ≤ B*L ∧ |F 2 t| ≤ B*L) :
    ‖E (F 0 y) / ((F 1 y/X : ℝ) : ℂ) - E (F 0 x) / ((F 1 x/X : ℝ) : ℂ) -
      E (F 0 x) * Complex.I‖ ≤ 3 / B^4 := by
  have b : 1 ≤ B := by linarith
  have b0 : 0 < B := by linarith
  have l : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hxy' : x ≤ y := hxy ▸ le_add_of_nonneg_right (by positivity)
  have hyx : y - x = 1/X := by rw [hxy, add_sub_cancel_left]
  obtain ⟨z, hz, hd⟩ := hF.mv 0 hxy'
  rw [hyx, mul_one_div] at hd
  have hdiff (w : ℝ) (hw : w ∈ Set.Icc x y) :
      |F 1 w / X - F 1 y / X| ≤ (L/X)^2 / B^4 := by
    obtain ⟨t, ht, he⟩ := hF.mv 1 hw.2
    have ht' := (hf t ⟨hw.1.trans ht.1, ht.2⟩).2.2
    rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos hX, he, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hw.2)]
    calc
      _ ≤ (B*L) * (1/X) / X := by
        have hww : y-w ≤ 1/X := by rw [← hyx]; exact sub_le_sub_left hw.1 _
        gcongr
        exact sub_nonneg.mpr hw.2
      _ ≤ _ := by
        have h5 := (pow_le_pow_right₀ b (show 5 ≤ 6 by decide)).trans hL
        field_simp
        linarith
  have hb6 : 1 ≤ B^6 := one_le_pow₀ b
  have hLX' : L ≤ X := (le_mul_of_one_le_left l.le hb6).trans hLX
  have hd1 : |F 0 y - F 0 x| ≤ B * L / X := by
    rw [hd, abs_div, abs_of_pos hX]
    exact div_le_div_of_nonneg_right (hf z hz).2.1 hX.le
  have he : E (F 0 y) = E (F 0 x) * E (F 0 y - F 0 x) := by
    unfold E
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [he, mul_div_assoc]
  have he' : E (F 0 x) * (E (F 0 y - F 0 x) / ((F 1 y/X : ℝ) : ℂ)) -
      E (F 0 x) / ((F 1 x/X : ℝ) : ℂ) - E (F 0 x) * Complex.I =
      E (F 0 x) * (E (F 0 y - F 0 x) / ((F 1 y/X : ℝ) : ℂ) -
        1 / ((F 1 x/X : ℝ) : ℂ) - Complex.I) := by ring
  rw [he', norm_mul, norm_E, one_mul]
  refine step_error (a := L/X) (by positivity) (div_le_one_of_le₀ hLX' hX.le) (by positivity)
    ?_ ?_ ?_ ?_ ?_ (hdiff x ⟨le_rfl, hxy'⟩)
  · rw [abs_div, abs_of_pos hX]
    exact div_le_div_of_nonneg_right (hf x ⟨le_rfl, hxy'⟩).1 hX.le
  · rw [abs_div, abs_of_pos hX]
    exact div_le_div_of_nonneg_right (hf y ⟨hxy', le_rfl⟩).1 hX.le
  · refine hd1.trans (div_le_one_of_le₀ ?_ hX.le)
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ b (show (6:ℕ) ≠ 0 by decide)) l.le).trans hLX
  · refine (pow_le_pow_left₀ (abs_nonneg _) hd1 2).trans ?_
    field_simp
    linarith
  · rw [hd]
    exact hdiff z hz

/-- First derivative test on a finite interval of the mesh. -/
theorem first {B X L x : ℝ} {N : ℕ} (hB : 10 ≤ B) (hX : 0 < X)
    (hN : (N : ℝ) ≤ 5*X) (hL : B^6 ≤ L) (hLX : B^6 * L ≤ X)
    {F : ℕ → ℝ → ℝ} (hF : Ders F) (hf : Band F 1 x X N B L) :
    ‖∑ n ∈ range N, E (F 0 (x + n/X))‖ ≤ X/B := by
  have b : 1 ≤ B := by linarith
  have b0 : 0 < B := by linarith
  have l : 0 < L := lt_of_lt_of_le (by positivity) hL
  let t := fun n : ℕ => x + n/X
  let f := fun n => E (F 0 (t n))
  let g := fun n => f n / ((F 1 (t n)/X : ℝ) : ℂ)
  have ht (n : ℕ) (hn : n ≤ N) : t n ∈ Set.Icc x (x + N/X) := by
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    dsimp [t]
    gcongr
  have hg (n : ℕ) (hn : n ≤ N) : ‖g n‖ ≤ X / B^4 := by
    have h := (pow_le_pow_right₀ b (show 4 ≤ 6 by decide)).trans (hL.trans (hf _ (ht n hn)).1)
    dsimp [g, f]
    rw [norm_div, norm_E, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hX,
      div_div_eq_mul_div, one_mul]
    gcongr
  have hstep (n : ℕ) (hn : n ∈ range N) :
      ‖(g (n+1) - g n) - f n * Complex.I‖ ≤ 3 / B^4 := by
    have hn' := mem_range.mp hn
    apply mesh_error hB hX hL hLX (x := t n) (y := t (n+1)) _ hF
    · exact fun u hu => hf _ ⟨(ht n hn'.le).1.trans hu.1, hu.2.trans (ht (n+1) hn').2⟩
    · dsimp [t]
      push_cast
      ring
  have hs := norm_sum_le_of_le _ hstep
  rw [sum_sub_distrib, sum_range_sub, ← sum_mul, sum_const, card_range, nsmul_eq_mul] at hs
  have hh := (norm_sub_le (g N - g 0) (g N - g 0 - (∑ n ∈ range N, f n)*Complex.I)).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (hg N le_rfl) (hg 0 (Nat.zero_le _)))) hs)
  rw [sub_sub_cancel, norm_mul, Complex.norm_I, mul_one] at hh
  calc
    _ ≤ _ := hh
    _ ≤ X / B^4 + X / B^4 + (5*X) * (3/B^4) := by gcongr
    _ = X * 17 / B^4 := by ring
    _ ≤ X/B := by
      have h17 : 17 ≤ B^3 := by
        exact (show (17:ℝ) ≤ 10^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hB 3)
      field_simp
      linarith

end E773.Vdc
