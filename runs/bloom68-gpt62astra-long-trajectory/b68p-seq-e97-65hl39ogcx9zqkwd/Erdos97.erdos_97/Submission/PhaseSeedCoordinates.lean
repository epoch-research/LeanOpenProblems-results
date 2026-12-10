import Submission.PhaseBase

/-! Exact Cartesian coordinates for the two native banks, including the
square-root offset of the common intersection of the two unit circles. -/

noncomputable section
namespace Erdos97.Counter.SeedData

/-- Maximum native aperture `u * 1024^7`. -/
def M : ℝ := 1 / 2 ^ 250

def aperture (i : I) : ℝ := u * (z i : ℝ)

lemma M_pos : 0 < M := by unfold M; positivity
lemma M_sq_small : M ^ 2 ≤ 1 / 10000 := by norm_num [M]
lemma u_positive : 0 < u := by unfold u; positivity

set_option exponentiation.threshold 1024

lemma aperture_bounds (i : I) : 0 ≤ aperture i ∧ aperture i ≤ M := by
  have hz : z i ≤ 1024 ^ 7 := Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega)
  have hz' : (z i : ℝ) ≤ (1024 : ℝ) ^ 7 := by exact_mod_cast hz
  refine ⟨mul_nonneg u_positive.le (Nat.cast_nonneg _), ?_⟩
  calc
    aperture i ≤ u * 1024 ^ 7 := mul_le_mul_of_nonneg_left hz' u_positive.le
    _ = M := by norm_num [u, M]

lemma cubic_slack : 60 * M ^ 3 < u * err := by norm_num [M, u, err]
lemma quartic_slack : 100 * M ^ 4 < u ^ 2 * err := by norm_num [M, u, err]

def richX (v : ℝ) : ℝ := 3 / 4 - 15 / 32 * v ^ 2
def richY (v : ℝ) : ℝ := 3 / 4 * v

def bendA (v w : ℝ) : ℝ := (5 / 8) ^ 2 * (v + w) ^ 2
def bendB (v w : ℝ) : ℝ := (3 / 4) ^ 2 * (w - v) ^ 2 / 4

def offset (A B : ℝ) : ℝ := Real.sqrt (1 / (1 + A) - B)
def sag (A B : ℝ) : ℝ := 1 - offset A B

/-- Coordinates after folding the weak bank, i.e. those of `-p_e`. -/
def weakX (v w : ℝ) : ℝ := 1 / 4 + 15 / 32 * (v ^ 2 + w ^ 2) / 2 - sag (bendA v w) (bendB v w)
def weakY (v w : ℝ) : ℝ := (v + w) * (1 / 4 - 5 / 8 * sag (bendA v w) (bendB v w))

structure BendBounds (A B : ℝ) : Prop where
  length_sq : offset A B ^ 2 = 1 / (1 + A) - B
  nonneg : 0 ≤ sag A B
  le_quad : sag A B ≤ 5 * M ^ 2
  approx : |sag A B - (A + B) / 2| ≤ 21 * M ^ 4

/-- Write the radicand as `1-D`. Then `0 ≤ H = 1-sqrt(1-D) ≤ D`
and `2*H = D + H²`. Thus the error in replacing `H` by `(A+B)/2` is quartic. -/
lemma bend_bounds {A B : ℝ} (ha₀ : 0 ≤ A) (ha : A ≤ 4 * M ^ 2)
    (hb₀ : 0 ≤ B) (hb : B ≤ M ^ 2) : BendBounds A B := by
  let D := A / (1 + A) + B
  let L := offset A B
  let H := sag A B
  have hpos : 0 < 1 + A := by linarith only [ha₀]
  have hdiv : A / (1 + A) ≤ A := by
    apply (div_le_iff₀ hpos).mpr
    linarith only [sq_nonneg A]
  have hD₀ : 0 ≤ D := add_nonneg (div_nonneg ha₀ hpos.le) hb₀
  have hD : D ≤ 5 * M ^ 2 := by dsimp [D]; linarith only [hdiv, ha, hb]
  have hrad : 1 / (1 + A) - B = 1 - D := by dsimp [D]; field_simp; ring
  have hsq : L ^ 2 = 1 - D := by
    dsimp [L, offset]
    rw [hrad, Real.sq_sqrt (by linarith only [hD, M_sq_small])]
  have hL₀ : 0 ≤ L := Real.sqrt_nonneg _
  have hL : L ≤ 1 := by nlinarith only [hsq, hD₀, sq_nonneg (L - 1)]
  have hH : H = 1 - L := rfl
  have hH₀ : 0 ≤ H := by linarith only [hH, hL]
  have hHD : H ≤ D := by nlinarith only [hH, hsq, mul_le_mul_of_nonneg_right hL hL₀]
  have hH₂ : 2 * H = D + H ^ 2 := by rw [hH]; nlinarith only [hsq]
  refine ⟨hsq.trans hrad.symm, hH₀, hHD.trans hD, ?_⟩
  have hgap : A - A / (1 + A) = A * (A / (1 + A)) := by field_simp; ring
  have hlow : A + B - D ≤ A ^ 2 := by
    dsimp [D]
    linarith only [hgap, mul_le_mul_of_nonneg_left hdiv ha₀]
  have hhigh : D ≤ A + B := add_le_add_left hdiv B
  have hA₄ := pow_le_pow_left₀ ha₀ ha 2
  have hH₄ := pow_le_pow_left₀ hH₀ (hHD.trans hD) 2
  apply abs_le.mpr
  constructor <;> linarith only [hH₂, hlow, hhigh, hA₄, hH₄, sq_nonneg H, pow_nonneg M_pos.le 4]

lemma bend_for_pair {v w : ℝ} (hv₀ : 0 ≤ v) (hv : v ≤ M) (hw₀ : 0 ≤ w) (hw : w ≤ M) :
    BendBounds (bendA v w) (bendB v w) := by
  have hs : (v + w) ^ 2 ≤ (2 * M) ^ 2 :=
    sq_le_sq' (by linarith only [hv₀, hw₀, M_pos]) (by linarith only [hv, hw])
  have hh : (w - v) ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith) (by linarith)
  unfold bendA bendB
  apply bend_bounds
  · positivity
  · linarith only [hs, sq_nonneg M]
  · positivity
  · linarith only [hh, sq_nonneg M]

end Erdos97.Counter.SeedData
