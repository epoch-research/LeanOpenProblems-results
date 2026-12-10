import Submission.E773.Ensemble
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! Sum-difference layers of a piece and their Plünnecke–Ruzsa growth bound. -/

namespace E773.Piece

open scoped Pointwise

variable {N K : ℕ} (X : Piece N K)

/-- The difference of the `m`-fold and `n`-fold sumsets of the points of `X`.
The zero-fold sumset is the singleton `{0}`. -/
noncomputable def layer (m n : ℕ) : Finset Plane := m • X.pts - n • X.pts

@[simp] lemma layer_one_zero : X.layer 1 0 = X.pts := by simp [layer]

@[simp] lemma layer_one_one : X.layer 1 1 = X.pts - X.pts := by simp [layer]

lemma pts_subset_layer : X.pts ⊆ X.layer 1 0 := by simp

lemma diff_subset_layer : X.pts - X.pts ⊆ X.layer 1 1 := by simp

lemma layer_add (m n a b : ℕ) :
    X.layer m n + X.layer a b = X.layer (m + a) (n + b) := by
  simp only [layer, add_nsmul, sub_add_sub_comm]

/-- At positive scale the time projection lower bound forces the piece to contain a point. -/
lemma pts_nonempty (hN : 0 < N) : X.pts.Nonempty := by
  by_contra h
  simpa [timeCard, Finset.not_nonempty_iff_eq_empty.mp h] using hN.trans_le X.times

/-- The subtraction form of Plünnecke–Ruzsa uses `X.doubling` directly. -/
lemma layer_card_le_of_nonempty (hX : X.pts.Nonempty) (m n : ℕ) :
    (X.layer m n).card ≤ K ^ (m + n) * X.pts.card := by
  have hratio : ((X.pts - X.pts).card : ℚ≥0) / X.pts.card ≤ K := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hX.card_pos)).mpr
    exact_mod_cast X.doubling
  exact_mod_cast calc
    ((X.layer m n).card : ℚ≥0) ≤ _ :=
      Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hX X.pts m n
    _ ≤ (K : ℚ≥0) ^ (m + n) * X.pts.card := by gcongr

/-- Every sum-difference layer of a positive-scale piece has growth exponent `m + n`. -/
lemma layer_card_le (hN : 0 < N) (m n : ℕ) :
    (X.layer m n).card ≤ K ^ (m + n) * X.pts.card :=
  X.layer_card_le_of_nonempty (X.pts_nonempty hN) m n

end E773.Piece
