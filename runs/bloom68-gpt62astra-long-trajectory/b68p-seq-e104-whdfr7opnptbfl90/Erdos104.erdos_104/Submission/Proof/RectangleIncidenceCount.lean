import Submission.Proof.RectangleIncidenceGrid
import Submission.Proof.RectangleIncidenceEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform three-list `11/6` from genuine independent rectangle rank

The coefficient field is countable but can vary with all the data. The bound
below uses only upper bounds on the number of slots, number of atoms, and
total degrees. The lists are not required independent or in general position. -/
namespace Audit104.RectangleIncidence
noncomputable section
open Finset
open scoped Classical

private theorem cubic_scale {n : ℕ} (hn : 0 < n) : ∃ m, 0 < m ∧ n ≤ m^3 ∧ m^3 ≤ 8*n := by
  have H : ∃ m : ℕ, n ≤ m^3 := ⟨n,Nat.le_pow (by decide)⟩
  have h := Nat.find_spec H
  cases e : Nat.find H with
  | zero => rw [e] at h; simp at h; omega
  | succ i =>
    refine ⟨i+1,Nat.succ_pos _,e ▸ h,?_⟩
    by_cases hi : i=0
    · subst i; simp; omega
    · have lt : i < Nat.find H := e ▸ Nat.lt_succ_self i
      have hi' := Nat.lt_of_not_ge (Nat.find_min H lt)
      calc (i+1)^3 ≤ (2*i)^3 := Nat.pow_le_pow_left (by omega) 3
           _ = 8*i^3 := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ hi'.le

def countPrice (v A d : ℕ) := (incidencePrice v A d*fiberPrice v A d)^3*8^11

/-- Maximum of explicit prices on the finite range of allowed formats. -/
def formatPrice (V A d : ℕ) := ((range (V+1)) ×ˢ (range (A+1))).sup fun t ↦ countPrice t.1 t.2 d

theorem countPrice_le_format {v a V A : ℕ} (hv : v ≤ V) (ha : a ≤ A) (d : ℕ) :
    countPrice v a d ≤ formatPrice V A d :=
  Finset.le_sup (b := (v,a)) (f := fun t : ℕ × ℕ ↦ countPrice t.1 t.2 d)
    (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hv),mem_range.mpr (Nat.lt_succ_of_le ha)⟩)

variable {k v : Type} [Field k] [Algebra k ℝ] [Countable k] [Fintype v] {S : ℝ → ℝ → ℝ → Prop}

/-- Integer-power version, with no rounding in the statement. -/
theorem Presentation.count_pow_six (P : Presentation k v S) (hp : FinitePairs S) (hr : RankFour k S)
    (d : ℕ) (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d) (X Y Z : Finset ℝ) (n : ℕ)
    (hx : X.card ≤ n) (hy : Y.card ≤ n) (hz : Z.card ≤ n) :
    tripleCount S X Y Z ^ 6 ≤ countPrice (Fintype.card v) P.tests.card d * n^11 := by
  by_cases hn : n=0
  · subst n; have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hz); simp [he,tripleCount]
  obtain ⟨m,hm,hmn,hnm⟩ := cubic_scale (Nat.pos_of_ne_zero hn)
  let V := Fintype.card v; let A := P.tests.card; let I := incidencePrice V A d; let F := fiberPrice V A d
  have eg := (P.caps hp d hd).energy X Y Z
  have gr := P.grid_incidence hp hr d hd hm X Y (hx.trans hmn) (hy.trans hmn)
  have bound : tripleCount S X Y Z ^ 2 ≤ (I*F)*m^11 := eg.trans <| (Nat.mul_le_mul (hz.trans hmn) (Nat.mul_le_mul_right F gr)).trans (by
    change m^3*(I*m^8*F) ≤ I*F*m^11; exact (by ring : m^3*(I*m^8*F) = I*F*m^11).le)
  calc tripleCount S X Y Z ^ 6 = (tripleCount S X Y Z ^ 2)^3 := by ring
       _ ≤ ((I*F)*m^11)^3 := Nat.pow_le_pow_left bound _
       _ = (I*F)^3*(m^3)^11 := by ring
       _ ≤ (I*F)^3*(8*n)^11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm _)
       _ = _ := by change (I*F)^3*(8*n)^11 = ((I*F)^3*8^11)*n^11; rw [mul_pow 8,← mul_assoc]

private theorem real_count {t n C : ℕ} (h : t^6 ≤ C*n^11) :
    (t:ℝ) ≤ ((C+1:ℕ):ℝ) * (n:ℝ)^((11:ℝ)/6) := by
  have hh := h.trans (Nat.mul_le_mul_right (n^11) ((Nat.le_succ C).trans (Nat.le_pow (by decide : 0 < 6))))
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),show (11:ℝ)/6*(6:ℕ) = (11:ℕ) by norm_num,Real.rpow_natCast]
  exact_mod_cast hh

/-- §4 on actual scalar inputs. Uniform over coefficients, over all real
lists (including exceptional and coincident labels), and over every lift
presentation of the given upper format. The geometric hypothesis is **only**
`RankFour k S` on independently fed successful rectangles. -/
theorem Presentation.three_list_count (P : Presentation k v S) (hp : FinitePairs S) (hr : RankFour k S)
    {V A : ℕ} (hV : Fintype.card v ≤ V) (hA : P.tests.card ≤ A) (d : ℕ) (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d)
    (X Y Z : Finset ℝ) (n : ℕ) (hx : X.card ≤ n) (hy : Y.card ≤ n) (hz : Z.card ≤ n) :
    (tripleCount S X Y Z : ℝ) ≤ ((formatPrice V A d+1 : ℕ) : ℝ) * (n : ℝ)^((11:ℝ)/6) := by
  have h := P.count_pow_six hp hr d hd X Y Z n hx hy hz
  exact real_count (t := tripleCount S X Y Z) (n := n) (C := formatPrice V A d)
    (h.trans (Nat.mul_le_mul_right _ (countPrice_le_format hV hA d)))

end
end Audit104.RectangleIncidence
