import Submission.E713.WordCompare
import Submission.E713.WordTest

/-! # The finite word test and asymptotic mediality

Six missing-gate costs come from `Steiner.medialLoss_le`. On the fully
defined part, reconstruct the input from the three colors and initial state
of the word, and apply the two-start comparison. Thus (W2) holds with
constant 1792 in its degree term, uniformly in the finite table and host.
-/
namespace E713
open SimpleGraph Round Shadow Filter
open scoped Classical
noncomputable section

namespace Word
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Steiner V}

/-- Finite (W2), with `d` any upper bound for the vertex degrees. -/
theorem medial_bound (hf : J.Free G) (hs : Cert G D) {d : ℕ} (hd : ∀ a, G.degree a ≤ d) :
    D.medialLoss ≤ 22*D.holes*(Fintype.card V)^2 + 1792*(Fintype.card V)^3*(1+d) := by
  cases isEmpty_or_nonempty V with
  | inl he => simp [Steiner.medialLoss]
  | inr hn =>
    have h := square_bound hs hf hd
    have e : size (Sample V) = (size V)^4 := by simp [size,Sample,Roots]; ring
    rw [prob_hits,e] at h
    have hp := size_pos V
    have hh : (hits (fun p : Sample V ↦ word D p.1 (word D p.1 p.2) ≠ p.2) : ℝ) ≤
        16*(D.holes : ℝ)*size V^2 + 1792*size V^3*(1+(d:ℝ)) := by
      apply ((div_le_iff₀ (pow_pos hp 4)).mp h).trans_eq
      field_simp [hp.ne']
    have hdef : D.definedErrors ≤ 16*D.holes*(Fintype.card V)^2 + 1792*(Fintype.card V)^3*(1+d) :=
      (defined_le_nonreturn D).trans (by exact_mod_cast hh)
    exact D.medialLoss_le.trans ((Nat.add_le_add_left hdef _).trans_eq (by ring))

end Word

/-- A sound, almost-total partial Steiner table in the given hosts is medial
on all but `o(n⁴)` ordered inputs. -/
theorem medial {G : Hosts} {D : Tables} : Avoids G → FineDeg G → Sound G D →
    Small 2 (fun n ↦ (D n).holes) → Small 4 (fun n ↦ (D n).medialLoss) := by
  intro hf hd hs hh ε hε
  have grows := ((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (7168/ε)
  filter_upwards [hh (ε/44) (by positivity),hd (1/4) (by norm_num),eventually_ge_atTop 1,grows]
    with n hholes hdeg hn hbig
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one h₁
  let M := (n:ℝ)^((1:ℝ)/2+1/4)
  have cap (a : Fin n) : (G n).degree a ≤ ⌊M⌋₊ := Nat.le_floor (hdeg a)
  have H := Word.medial_bound (hf n) (D := D n) (fun {_ _ _} ↦ hs n _ _ _) cap
  rw [Fintype.card_fin] at H
  have H' : ((D n).medialLoss : ℝ) ≤ 22*((D n).holes : ℝ)*(n:ℝ)^2 +
      1792*(n:ℝ)^3*(1+(⌊M⌋₊:ℝ)) := by exact_mod_cast H
  have m1 : 1 ≤ M := Real.one_le_rpow h₁ (by norm_num)
  have m0 : 0 ≤ M := zero_le_one.trans m1
  have prod : M*(n:ℝ)^((1:ℝ)/4) = (n:ℝ) := by dsimp [M]; rw [← Real.rpow_add hp]; norm_num
  change 7168/ε ≤ (n:ℝ)^((1:ℝ)/4) at hbig
  have ds : 1792*(1+(⌊M⌋₊:ℝ)) ≤ (ε/2)*n := calc
    _ ≤ 3584*M := by linarith only [Nat.floor_le m0,m1]
    _ ≤ _ := by rw [← prod]; nlinarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hbig) m0]
  apply H'.trans
  nlinarith only [mul_le_mul_of_nonneg_right hholes (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right ds (pow_nonneg hp.le 3)]

end
end E713
