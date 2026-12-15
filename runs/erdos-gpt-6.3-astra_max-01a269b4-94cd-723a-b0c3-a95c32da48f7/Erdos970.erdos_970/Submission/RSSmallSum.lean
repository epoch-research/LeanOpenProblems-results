import Submission.Base
import Submission.RSmallDef
import Submission.RSSmallBounds

/-!
# Total switched sum for the small-height case

Use the same width estimate for the two signs. In the main term we pay
for their combined length `V*y` and two endpoint errors; in the remainder
we pay a pointwise error for every index up to each upper endpoint.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol.Small
open Real Finset

variable {C z V : ℕ} {R y B E : ℝ} {η U : ℤ}

/-- On one side of zero, `s` restores the sign of the cofactor.
The majorant in the inner estimate depends only on its absolute value. -/
private lemma sum_signed (hB : 0 ≤ B) (hE : 0 ≤ E) (hz : 0 ≤ log z)
    (hw : ∀ l h : ℝ, 0 ≤ l → l ≤ h →
      (∑ m ∈ seg h, mixWt z (alignedSet V η z) m * width l h m) * log z ≤
        0.70*(h-l) + 0.001*z)
    (hi : ∀ m : ℤ, m ≠ 0 → ∀ l h : ℝ, 0 ≤ l → l ≤ h →
      inner R l h η m V z ≤
        B * (mixWt z (alignedSet V η z) m.natAbs * width l h m.natAbs) + E)
    (s : ℕ → ℤ) (hs : ∀ m, (s m).natAbs = m) {l h : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) :
    (∑ m ∈ seg h, inner R l h η (s m) V z) * log z ≤
      B * (0.70*(h-l) + 0.001*z) + h * E * log z := by
  have hi' (m : ℕ) (hm : m ∈ seg h) : inner R l h η (s m) V z ≤
      B * (mixWt z (alignedSet V η z) m * width l h m) + E := by
    have hn : s m ≠ 0 := by
      intro h0
      exact (mem_seg.mp hm).1.ne (by simpa only [h0, Int.natAbs_zero] using hs m)
    simpa only [hs] using hi (s m) hn l h hl hlh
  have hc : ((seg h).card:ℝ) ≤ h := by
    simpa only [seg, Nat.card_Ioc, Nat.sub_zero] using Nat.floor_le (hl.trans hlh)
  apply (mul_le_mul_of_nonneg_right (sum_le_sum hi') hz).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, add_mul, mul_assoc B]
  exact add_le_add (mul_le_mul_of_nonneg_left (hw l h hl hlh) hB)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hE) hz)

/-- Switch the column sum, keeping the main coefficient `B` and the
pointwise error `E` separate. The zero cofactor contributes the block sum. -/
lemma switched (hs : Switching) (a : ℤ) (hR : 1 < R) (p : Params C R y z U V)
    (hw : ∀ (D : Finset ℕ) (l h : ℝ), 0 ≤ l → l ≤ h →
      (∑ m ∈ seg h, mixWt z D m * width l h m) * log z ≤ 0.70*(h-l) + 0.001*z)
    (hi : ∀ η m : ℤ, V.Coprime η.natAbs → m ≠ 0 → ∀ l h : ℝ, 0 ≤ l → l ≤ h →
      inner R l h η m V z ≤
        B * (mixWt z (alignedSet V η z) m.natAbs * width l h m.natAbs) + E)
    (hB : 0 ≤ B) (hE : 0 ≤ E) :
    (∑ r ∈ (block R).filter (exceptional R y z a U V), log r * col (R*y) a r z) * log z ≤
      B * (0.70*((V:ℝ)*y) + 0.002*z) +
        ((∑ r ∈ block R, log r) + (hiP R y U V + hiN R U) * E) * log z := by
  let η := (V:ℤ)*a - U
  have hz : 0 ≤ log z := (log_pos (Nat.one_lt_cast.mpr p.hz)).le
  obtain ⟨hp, hn, hlen⟩ := signed_lengths R U V (zero_le_one.trans p.hy.le)
  have bound := sum_signed hB hE hz (hw (alignedSet V η z))
    (fun m ↦ hi η m (coprime_diff p.hc a))
  have hP := bound (fun m ↦ (m:ℤ)) (by simp) (l := loP R U) (le_max_left _ _) hp
  have hN := bound (fun m ↦ -(m:ℤ)) (by simp) (l := loN R y U V) (le_max_left _ _) hn
  have h := hs R y hR p.hy a U V z p.hv
  apply (mul_le_mul_of_nonneg_right h hz).trans
  rw [add_mul, add_mul]
  apply (add_le_add (add_le_add le_rfl hP) hN).trans
  rw [← hlen]
  exact le_of_eq (by ring)

/-- `z ≤ y ≤ V*y` absorbs the two additive width errors. After cancelling
`V`, the main coefficient is at most `1.005 * 0.702 = 0.70551`. -/
private lemma main_term (hR : 0 < R) (hy : 0 < y) (hv : 0 < V) (hz : (z:ℝ) ≤ y) :
    (1.005*R/V) * (0.70*((V:ℝ)*y) + 0.002*z) ≤ 0.71*(R*y) := by
  have h1 : 1 ≤ (V:ℝ) := Nat.one_le_cast.mpr hv
  have hV := zero_lt_one.trans_le h1
  have hzV : (z:ℝ) ≤ (V:ℝ)*y := hz.trans (le_mul_of_one_le_left hy.le h1)
  calc
    _ ≤ (1.005*R/V) * (0.702*((V:ℝ)*y)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hzV]) (by positivity)
    _ = 0.70551*(R*y) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Evaluate the upper bound with the constants and saving supplied by
`SmallInner`. Both error terms together cost at most `6 * R * log z`. -/
lemma numerical_bound (hR : 2 ≤ R) (hb : ((block R).card:ℝ) * log R ≤ 1.01*R)
    (p : Params C R y z U V) (hV : (V:ℝ) ≤ y^100) (hU : |(U:ℝ)| ≤ R*y^1000)
    (hz : (z:ℝ) ≤ y) (hl : log z ≤ 0.001*y) :
    (1.005*R/V) * (0.70*((V:ℝ)*y) + 0.002*z) +
      ((∑ r ∈ block R, log r) + (hiP R y U V + hiN R U) * (R / (log R)^(C*1000))) * log z ≤
      0.72*(R*y) := by
  have hR1 : 1 < R := by linarith
  have hR0 := zero_lt_one.trans hR1
  have hy := zero_lt_one.trans p.hy
  have hz0 : 0 ≤ log z := (log_pos (Nat.one_lt_cast.mpr p.hz)).le
  calc
    _ ≤ 0.71*(R*y) + (3*R + 3*R) * (0.001*y) :=
      add_le_add (main_term hR0 hy p.hv hz)
        (mul_le_mul (add_le_add (block_sum hR hb) (summed_error hR1 p hV hU)) hl hz0
          (by positivity))
    _ ≤ _ := by linarith only [mul_pos hR0 hy]

end E970.RatCol.Small
