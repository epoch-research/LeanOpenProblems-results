import Submission.HNLocal.Basic

/-! Exact physical coordinates and induced unit graph of the f54 stencil. -/
namespace HNLocal.Stencil
open Complex

abbrev Site := Fin 49
structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def rows : Array Row := #[
  ⟨-54, 0, -18, 0⟩,
  ⟨-54, 0, 18, 0⟩,
  ⟨-39, -3, -3, 1⟩,
  ⟨-39, 3, 3, 1⟩,
  ⟨-36, 0, 0, 0⟩,
  ⟨-30, 0, 0, -2⟩,
  ⟨-21, -3, 15, 1⟩,
  ⟨-21, 3, -15, 1⟩,
  ⟨-18, 0, -18, 0⟩,
  ⟨-18, 0, 18, 0⟩,
  ⟨-15, -3, 15, -1⟩,
  ⟨-15, 3, -15, -1⟩,
  ⟨-12, 0, -18, -2⟩,
  ⟨-12, 0, 18, -2⟩,
  ⟨-6, 0, 0, 2⟩,
  ⟨-3, -3, -3, 1⟩,
  ⟨-3, 3, -33, 1⟩,
  ⟨-3, 3, 3, 1⟩,
  ⟨0, -6, 30, 0⟩,
  ⟨0, 0, -36, 0⟩,
  ⟨3, -3, -3, -1⟩,
  ⟨3, 3, -33, -1⟩,
  ⟨3, 3, 3, -1⟩,
  ⟨6, 0, 0, -2⟩,
  ⟨9, -3, 15, 3⟩,
  ⟨12, 0, -18, 2⟩,
  ⟨12, 0, 18, 2⟩,
  ⟨15, -3, -21, 1⟩,
  ⟨15, -3, 15, 1⟩,
  ⟨15, 3, -15, 1⟩,
  ⟨18, -6, 12, 0⟩,
  ⟨18, 0, -18, 0⟩,
  ⟨18, 0, 18, 0⟩,
  ⟨21, -3, 15, -1⟩,
  ⟨21, 3, -15, -1⟩,
  ⟨24, 0, -18, -2⟩,
  ⟨30, 0, 0, 2⟩,
  ⟨33, -3, -3, 1⟩,
  ⟨33, 3, -33, 1⟩,
  ⟨33, 3, 3, 1⟩,
  ⟨36, 0, 0, 0⟩,
  ⟨45, -3, 15, 3⟩,
  ⟨48, 0, -18, 2⟩,
  ⟨48, 0, 18, 2⟩,
  ⟨51, -3, 15, 1⟩,
  ⟨51, 3, -15, 1⟩,
  ⟨54, 0, -18, 0⟩,
  ⟨54, 0, 18, 0⟩,
  ⟨66, 0, 0, 2⟩]

def row (i : Site) : Row := rows[i.val]'(by exact i.isLt)

noncomputable def Row.pt (r : Row) : ℂ :=
  ⟨(r.a + r.b * Real.sqrt 33) / 36, Real.sqrt 3 * (r.c + r.d * Real.sqrt 33) / 36⟩

noncomputable def point (i : Site) : ℂ := (row i).pt

def Row.sub (r s : Row) : Row := ⟨r.a-s.a,r.b-s.b,r.c-s.c,r.d-s.d⟩
def Row.A (r : Row) : ℤ := r.a^2 + 33*r.b^2 + 3*r.c^2 + 99*r.d^2
def Row.B (r : Row) : ℤ := 2*r.a*r.b + 6*r.c*r.d
def Row.shell (r : Row) := r.A = 1296 ∧ r.B = 0
instance (r : Row) : Decidable r.shell := inferInstanceAs (Decidable (_ ∧ _))
def Rim (i : Site) := (row i).shell
def Edge (i j : Site) := ((row i).sub (row j)).shell
instance (i : Site) : Decidable (Rim i) := inferInstanceAs (Decidable (row i).shell)
instance (i j : Site) : Decidable (Edge i j) := inferInstanceAs (Decidable (Row.shell _))

lemma Row.pt_sub (r s : Row) : (r.sub s).pt = r.pt - s.pt := by
  apply Complex.ext <;> simp [Row.sub, Row.pt] <;> ring

/-- Squared norm numerator, as two exact integer coefficients in Q(√33). -/
theorem Row.norm_formula (r : Row) : 1296 * ‖r.pt‖^2 = (r.A : ℝ) + (r.B : ℝ) * Real.sqrt 33 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Row.pt,Row.A,Row.B,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
  ring_nf
  rw [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)]
  ring

private lemma rad_eq (a b k : ℤ) (h : (a : ℝ) + (b : ℝ) * Real.sqrt 33 = k) : a = k ∧ b = 0 := by
  by_cases hb : b = 0
  · simpa [hb] using h
  · have hirr : Irrational (Real.sqrt 33) := by norm_num
    exfalso
    apply hirr.ne_rational (k-a) b
    apply (eq_div_iff (by exact_mod_cast hb : (b:ℝ) ≠ 0)).2
    push_cast; linarith

theorem Row.shell_iff (r : Row) : r.shell ↔ ‖r.pt‖ = 1 := by
  have h := r.norm_formula
  constructor
  · rintro ⟨ha,hb⟩; rw [ha,hb] at h; norm_num at h; rcases h with h | h <;> linarith [norm_nonneg r.pt]
  · intro he; rw [he] at h
    exact rad_eq r.A r.B 1296 (by norm_num at h ⊢; linarith)

theorem rim_iff (i : Site) : Rim i ↔ ‖point i‖ = 1 := (row i).shell_iff
theorem edge_iff (i j : Site) : Edge i j ↔ dist (point i) (point j) = 1 := by
  rw [Edge,Row.shell_iff,Row.pt_sub,dist_eq_norm,point,point]
theorem edge_symm {i j : Site} (h : Edge i j) : Edge j i :=
  (edge_iff ..).2 ((dist_comm ..).trans ((edge_iff ..).1 h))

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem point_injective : Function.Injective point := by
  have hr : Function.Injective row := by decide +kernel
  intro i j h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [point,Row.pt] at h1 h2
  have h2' : (row i).c + (row i).d * Real.sqrt 33 = (row j).c + (row j).d * Real.sqrt 33 := by
    apply mul_left_cancel₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)).ne'
    linarith
  have h3 := rad_eq ((row i).a-(row j).a) ((row i).b-(row j).b) 0 (by push_cast; linarith)
  have h4 := rad_eq ((row i).c-(row j).c) ((row i).d-(row j).d) 0 (by push_cast; linarith)
  apply hr
  cases hi : row i; cases hj : row j
  simp [hi,hj] at h3 h4
  congr <;> omega

/-- Every site is strictly inside the nondegenerate two-sum annulus. -/
theorem radius (i : Site) : 0 < ‖point i‖ ∧ ‖point i‖ < 2 := by
  have bounds : ∀ j : Site, 0 < (row j).A + 5*(row j).B ∧
      0 < (row j).A + 6*(row j).B ∧ (row j).A + 5*(row j).B < 5184 ∧
      (row j).A + 6*(row j).B < 5184 := by decide +kernel
  have hb : 0 < ((row i).A : ℝ) + 5*(row i).B ∧
      0 < ((row i).A : ℝ) + 6*(row i).B ∧ ((row i).A : ℝ) + 5*(row i).B < 5184 ∧
      ((row i).A : ℝ) + 6*(row i).B < 5184 := by exact_mod_cast bounds i
  have h := (row i).norm_formula
  have h0 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  have h5 : 5 ≤ Real.sqrt 33 := by nlinarith [Real.sqrt_nonneg 33]
  have h6 : Real.sqrt 33 ≤ 6 := by nlinarith
  unfold point
  rcases le_total 0 ((row i).B : ℝ) with hB | hB
  · have h1 := mul_le_mul_of_nonneg_left h5 hB
    have h2 := mul_le_mul_of_nonneg_left h6 hB
    constructor <;> nlinarith [norm_nonneg (row i).pt]
  · have h1 := mul_le_mul_of_nonpos_left h5 hB
    have h2 := mul_le_mul_of_nonpos_left h6 hB
    constructor <;> nlinarith [norm_nonneg (row i).pt]

def rimSites := (List.finRange 49).filter fun i => decide (Rim i)
def edges := (List.finRange 49).flatMap fun i => ((List.finRange 49).filter
  fun j => decide (i < j ∧ Edge i j)).map fun j => (i,j)

theorem rim_count : rimSites.length = 12 := by decide +kernel
theorem edge_count : edges.length = 153 := by decide +kernel

def Row.turn (r s : Row) := r.a-3*r.c = 2*s.a ∧ r.b-3*r.d = 2*s.b ∧
    r.a+r.c = 2*s.c ∧ r.b+r.d = 2*s.d
instance (r s : Row) : Decidable (r.turn s) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private lemma turn_phys {r s : Row} (h : r.turn s) : phase step * r.pt = s.pt := by
  have hω : phase step = (⟨1/2,Real.sqrt 3/2⟩ : ℂ) := by
    apply Complex.ext
    · exact (Complex.exp_ofReal_mul_I_re step).trans Real.cos_pi_div_three
    · exact (Complex.exp_ofReal_mul_I_im step).trans Real.sin_pi_div_three
  rw [hω]; rcases h with ⟨h₁,h₂,h₃,h₄⟩
  have h1 : (r.a:ℝ)-3*r.c = 2*s.a := by exact_mod_cast h₁
  have h2 : (r.b:ℝ)-3*r.d = 2*s.b := by exact_mod_cast h₂
  have h3 : (r.a:ℝ)+r.c = 2*s.c := by exact_mod_cast h₃
  have h4 : (r.b:ℝ)+r.d = 2*s.d := by exact_mod_cast h₄
  apply Complex.ext <;> simp only [Row.pt,Complex.mul_re,Complex.mul_im]
  · ring_nf; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linear_combination h1/72 + Real.sqrt 33 * h2/72
  · linear_combination Real.sqrt 3*h3/72 + Real.sqrt 3*Real.sqrt 33*h4/72

theorem rim_edge_turn {i j : Site} (hi : Rim i) (hj : Rim j) (he : Edge i j) :
    phase step * point i = point j ∨ phase step * point j = point i := by
  have tab : ∀ i j : Site, Rim i → Rim j → Edge i j →
    (row i).turn (row j) ∨ (row j).turn (row i) := by decide +kernel
  exact (tab i j hi hj he).imp turn_phys turn_phys

end HNLocal.Stencil
