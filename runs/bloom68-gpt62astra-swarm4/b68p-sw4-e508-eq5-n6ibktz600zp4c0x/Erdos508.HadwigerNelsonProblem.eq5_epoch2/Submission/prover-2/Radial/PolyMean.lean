import Submission.Radial.Defs

/-! Finite orthogonality estimates for a scalar invariant mean. -/
noncomputable section

namespace Radial.PolyMean

open scoped InnerProductSpace
open Finset

variable {G : Type*} {E : Type*} [NormedAddCommGroup E]

lemma bd_const (c : ℝ) : Bd (fun _ : G => c) := ⟨|c|, fun _ => le_rfl⟩

lemma bd_add {f g : G → ℝ} (hf : Bd f) (hg : Bd g) : Bd (fun x => f x + g x) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A+B, fun x => (abs_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

lemma bd_mul_const (r : ℝ) {f : G → ℝ} (hf : Bd f) : Bd (fun x => r * f x) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨|r| * A, fun x => by rw [abs_mul]; gcongr; exact hA x⟩

lemma bd_sum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) (hf : ∀ i, Bd (f i)) :
    Bd (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bd_const (G := G) 0)
  | insert i s hi ih => simpa [sum_insert hi] using bd_add (hf i) ih

lemma avg_sum [AddCommGroup G] (m : IM G) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) (hf : ∀ i, Bd (f i)) :
    m.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m.avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.const 0
  | insert i s hi ih => simp only [sum_insert hi]; rw [m.add _ _ (hf i) (bd_sum _ _ hf), ih]

/-- A uniform norm bound, with no topology imposed on `G`. -/
def VB (F : G → E) : Prop := ∃ A : ℝ, ∀ x, ‖F x‖ ≤ A

lemma vb_const (b : E) : VB (fun _ : G => b) := ⟨‖b‖, fun _ => le_rfl⟩

lemma vb_sum {ι : Type*} (s : Finset ι) (F : ι → G → E) (hF : ∀ i, VB (F i)) :
    VB (fun x => ∑ i ∈ s, F i x) := by
  choose A hA using hF
  exact ⟨∑ i ∈ s, A i, fun x => (norm_sum_le _ _).trans (sum_le_sum fun i _ => hA i x)⟩

variable [InnerProductSpace ℝ E]

lemma bd_inner {F H : G → E} (hF : VB F) (hH : VB H) : Bd (fun x => ⟪F x, H x⟫_ℝ) := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hH
  exact ⟨A*B, fun x => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hA x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hA x)))⟩

/-- Bessel/van der Corput for translates orthogonal under the mean. No exchange of two
means is needed: we expand only finite sums, using positivity of the same scalar mean. -/
theorem zero_of_orthogonal_shifts [AddCommGroup G] (m : IM G) (F : G → E) (A : ℝ) (hA : ∀ t, ‖F t‖ = A)
    (h : ℕ → G) (ho : ∀ i j, i ≠ j → m.avg (fun t => ⟪F (t+h i), F (t+h j)⟫_ℝ) = 0)
    (b : E) : m.avg (fun t => ⟪F t, b⟫_ℝ) = 0 := by
  let T (i : ℕ) (t : G) := F (t + h i)
  have hF : VB F := ⟨A, fun t => (hA t).le⟩
  have hT (i : ℕ) : VB (T i) := ⟨A, fun t => (hA (t + h i)).le⟩
  let S (n : ℕ) (t : G) := ∑ i ∈ range n, T i t
  have hS (n : ℕ) : VB (S n) := vb_sum _ _ hT
  have hgram (i j : ℕ) : m.avg (fun t => ⟪T i t, T j t⟫_ℝ) = if i = j then A^2 else 0 := by
    split_ifs with hij
    · subst j; simpa only [T, real_inner_self_eq_norm_sq, hA] using m.const (A^2)
    · exact ho i j hij
  have hsquare (n : ℕ) : m.avg (fun t => ⟪S n t, S n t⟫_ℝ) = n * A^2 := by
    simp only [S, sum_inner, inner_sum]
    rw [avg_sum m (range n) _ (fun j => bd_sum (range n) _ (fun i => bd_inner (hT i) (hT j)))]
    have row (j : ℕ) := avg_sum m (range n) _ (fun i => bd_inner (hT i) (hT j))
    simp_rw [row, hgram]
    calc
      _ = ∑ _i ∈ range n, A^2 := sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
  have htest (n : ℕ) (y : E) :
      m.avg (fun t => ⟪S n t, y⟫_ℝ) = n * m.avg (fun t => ⟪F t, y⟫_ℝ) := by
    simp only [S, sum_inner]
    rw [avg_sum m (range n) _ (fun i => bd_inner (hT i) (vb_const y))]
    have eq_shift (i : ℕ) : m.avg (fun t => ⟪T i t, y⟫_ℝ) = m.avg (fun t => ⟪F t, y⟫_ℝ) :=
      m.shift (fun t => ⟪F t, y⟫_ℝ) (bd_inner hF (vb_const y)) _
    simp [eq_shift]
  have estimate (n : ℕ) (y : E) :
      2 * (n * m.avg (fun t => ⟪F t, y⟫_ℝ)) ≤ n * A^2 + ‖y‖^2 := by
    have hle (t : G) : 2 * ⟪S n t, y⟫_ℝ ≤ ⟪S n t, S n t⟫_ℝ + ‖y‖^2 := by
      have hpos := sq_nonneg ‖S n t - y‖
      rw [norm_sub_sq_real] at hpos
      rw [real_inner_self_eq_norm_sq]
      linarith
    have hh := m.mono _ _ (bd_mul_const 2 (bd_inner (hS n) (vb_const y)))
      (bd_add (bd_inner (hS n) (hS n)) (bd_const (‖y‖^2))) hle
    rwa [m.smul _ _ (bd_inner (hS n) (vb_const y)), m.add _ _ (bd_inner (hS n) (hS n))
      (bd_const _), m.const, hsquare, htest] at hh
  let L := m.avg (fun t => ⟪F t, b⟫_ℝ)
  change L = 0
  by_contra hL
  let r := (A^2+1)/(2*L)
  have hr : 2*(r*L) = A^2+1 := by dsimp [r]; field_simp
  obtain ⟨n, hn⟩ := exists_nat_gt (‖r • b‖^2)
  have he := estimate n (r • b)
  simp only [real_inner_smul_right, m.smul _ _ (bd_inner hF (vb_const b))] at he
  change 2 * (n * (r * L)) ≤ _ at he
  rw [show (2:ℝ) * (n * (r * L)) = n * (2 * (r * L)) by ring, hr] at he
  linarith

end Radial.PolyMean
