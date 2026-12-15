import Submission.VdcAngle
import Submission.VdcHigher

/-! Combining the local derivative tests on a bounded number of blocks. -/

noncomputable section
namespace E773.Vdc
open Finset

private lemma blocks (f : ℝ → ℂ) {X Z : ℝ} {P : ℕ} (hX : 0 < X) (hZ : 0 ≤ Z)
    (h : ∀ x ∈ Set.Icc (-5:ℝ) 5, ∀ m : ℕ, m ≤ P →
      ‖∑ n ∈ range m, f (x + n/X)‖ ≤ Z)
    (l : ℕ) {x : ℝ} {N : ℕ} (hl : -5 ≤ x) (hr : x + N/X ≤ 5) (hn : N ≤ l*P) :
    ‖∑ n ∈ range N, f (x + n/X)‖ ≤ l*Z := by
  induction l generalizing x N with
  | zero =>
    have : N = 0 := by simpa using hn
    simp [this]
  | succ l ih =>
    have hx : x ∈ Set.Icc (-5:ℝ) 5 :=
      ⟨hl, (le_add_of_nonneg_right (by positivity)).trans hr⟩
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    rcases le_total N P with hm|hm
    · exact (h x hx N hm).trans (le_add_of_nonneg_right (by positivity))
    rw [Nat.succ_mul] at hn
    rw [← Nat.add_sub_of_le hm, sum_range_add]
    apply (norm_add_le _ _).trans
    refine add_le_add (h x hx P le_rfl) ?_
    simp_rw [Nat.cast_add, add_div, ← add_assoc]
    apply ih
    · exact hl.trans (le_add_of_nonneg_right (by positivity))
    · rw [add_assoc, ← add_div, Nat.cast_sub hm, add_sub_cancel]
      exact hr
    · omega

private lemma blocks_of_radius (f : ℝ → ℂ) {X Z δ : ℝ} (hd : 0 < δ)
    (hX : 2/δ ≤ X) (hZ : 0 ≤ Z)
    (h : ∀ x ∈ Set.Icc (-5:ℝ) 5, ∀ m : ℕ, (m : ℝ) ≤ δ*X →
      ‖∑ n ∈ range m, f (x + n/X)‖ ≤ Z)
    {x : ℝ} {N : ℕ} (hl : -5 ≤ x) (hr : x + N/X ≤ 5) :
    ‖∑ n ∈ range N, f (x + n/X)‖ ≤ (↑⌈20/δ⌉₊:ℝ)*Z := by
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  let P := ⌊δ*X⌋₊
  have hp : (P : ℝ) ≤ δ*X := Nat.floor_le (by positivity)
  have hp' : δ*X ≤ 2*P := by
    have hh : δ*X < (P:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [(div_le_iff₀ hd).mp hX]
  refine blocks f (P := P) hx hZ (fun y hy m hm => h y hy m ((Nat.cast_le.mpr hm).trans hp))
    _ hl hr ?_
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  calc
    _ ≤ 10*X := (div_le_iff₀ hx).mp (by linarith)
    _ = 20/δ * (δ*X/2) := by field_simp; norm_num
    _ ≤ _ := by
      have hh : δ*X/2 ≤ P := by linarith
      exact mul_le_mul (Nat.le_ceil _) hh (by positivity) (by positivity)

private lemma scaled_test {A D i d : ℕ} (ht : Test i d) (hd : d < D) (hi : A+1 ≤ i)
    {B C X j x : ℝ} {N : ℕ} (hB : 10 ≤ B) (hC : 1 ≤ C) (hCB : C^2 ≤ B)
    (hX : B^D ≤ X) (hN : (N : ℝ) ≤ 5*X) (hj : B^D ≤ |j|) (hJ : B^D * |j| ≤ X^(A+1))
    (hb : ∀ y ∈ Set.Icc x (x + N/X),
      1/C ≤ |angle i y| ∧ |angle i y| ≤ C ∧ |angle (i+1) y| ≤ C) :
    ‖∑ n ∈ range N, E (j * Real.arctan (x + n/X))‖ ≤ X/B := by
  have b : 1 ≤ B := by linarith
  have c : 0 < C := by linarith
  have x1 : 1 ≤ X := (one_le_pow₀ b).trans hX
  have hd' : B^d ≤ B^D := pow_le_pow_right₀ b hd.le
  have hL : B^d ≤ |j|/C := by
    rw [le_div_iff₀ c]
    have hcb : C ≤ B := by nlinarith
    calc
      _ ≤ B^d * B := by gcongr
      _ = B^(d+1) := (pow_succ _ _).symm
      _ ≤ _ := (pow_le_pow_right₀ b hd).trans hj
  have hLX : B^d * (|j|/C) ≤ X^i := by
    calc
      _ ≤ B^D * |j| := mul_le_mul hd' (div_le_self (abs_nonneg _) hC) (by positivity)
        (by positivity)
      _ ≤ _ := hJ.trans (pow_le_pow_right₀ x1 hi)
  let F := fun n y => j * angle n y
  have hF : Ders F := fun n y => (ders_angle n y).const_mul j
  change ‖∑ n ∈ range N, E (F 0 (x + n/X))‖ ≤ X/B
  refine ht hB (hd'.trans hX) hN hL hLX hF ?_
  intro y hy
  dsimp [F]
  rw [abs_mul, abs_mul]
  have hupper : |j| * C ≤ B * (|j| / C) := by
    rw [← mul_div_assoc, le_div_iff₀ c, mul_comm B, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left hCB (abs_nonneg j)
  obtain ⟨h1, h2, h3⟩ := hb y hy
  exact ⟨by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h1 (abs_nonneg j),
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg j)).trans hupper,
    (mul_le_mul_of_nonneg_left h3 (abs_nonneg j)).trans hupper⟩

/-- A high-frequency arctangent sum on an affine grid of mesh `1/X`. The bound
is uniform in the starting point and permits signed real frequencies. -/
theorem angle_mesh (A : ℕ) :
    ∃ (D : ℕ) (K : ℝ), 0 < D ∧ 10 ≤ K ∧
      ∀ {B X j x : ℝ} {N : ℕ}, K ≤ B → B^D ≤ X →
        B^D ≤ |j| → B^D * |j| ≤ X^(A+1) → -5 ≤ x → x + N/X ≤ 5 →
        ‖∑ n ∈ range N, E (j * Real.arctan (x + n/X))‖ ≤ K * (X/B) := by
  obtain ⟨d, ht⟩ := exists_test (A+1) (by omega)
  obtain ⟨d', ht'⟩ := exists_test (A+2) (by omega)
  obtain ⟨C, hC, δ, hd, hd', hb⟩ := compact_bands ders_angle (A+1) (angle_pair A) 5 (by norm_num)
  let D := d+d'+1
  let K := max (max 10 (C^2)) (max (2/δ) (↑⌈20/δ⌉₊:ℝ))
  have hk : 10 ≤ K := le_max_of_le_left (le_max_left _ _)
  have hk' : C^2 ≤ K := le_max_of_le_left (le_max_right _ _)
  have hk'' : 2/δ ≤ K := le_max_of_le_right (le_max_left _ _)
  have hk''' : (↑⌈20/δ⌉₊:ℝ) ≤ K := le_max_of_le_right (le_max_right _ _)
  have hd0 : 0 < D := Nat.succ_pos _
  refine ⟨D, K, hd0, hk, ?_⟩
  intro B X j x N hB hX hj hJ hl hr
  have b : 1 ≤ B := by linarith
  have x1 : 1 ≤ X := (one_le_pow₀ b).trans hX
  have hx : 2/δ ≤ X := (hk''.trans hB).trans ((le_self_pow₀ b hd0.ne').trans hX)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk''' (by positivity : 0 ≤ X/B))
  refine blocks_of_radius (fun t => E (j * Real.arctan t)) hd hx (by positivity) ?_ hl hr
  intro y hy m hm
  obtain ⟨i, hi, hh⟩ := hb y hy
  have hh' : ∀ t ∈ Set.Icc y (y + m/X),
      1/C ≤ |angle i t| ∧ |angle i t| ≤ C ∧ |angle (i+1) t| ≤ C := by
    refine fun t ht => hh t ⟨ht.1, ht.2.trans (add_le_add_right ?_ _)⟩
    exact (div_le_iff₀ (by linarith : 0 < X)).mpr hm
  have hm' : (m:ℝ) ≤ 5*X := hm.trans (by gcongr; linarith)
  rcases hi with hi|hi <;> subst i
  · exact scaled_test ht (by unfold D; omega) le_rfl (hk.trans hB) hC (hk'.trans hB) hX hm'
      hj hJ hh'
  · exact scaled_test ht' (by unfold D; omega) (by omega) (hk.trans hB) hC (hk'.trans hB) hX hm'
      hj hJ hh'

end E773.Vdc
