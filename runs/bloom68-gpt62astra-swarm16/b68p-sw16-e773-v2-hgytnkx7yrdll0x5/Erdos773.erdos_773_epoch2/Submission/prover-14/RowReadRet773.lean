import Submission.RowRead773
import Submission.SplitSelect773
import Submission.PowerGap773

/-! # From a frozen set of original rows to the retained coefficients

The denominator and the set of pairs need not have been chosen as sequences. At each
sufficiently large height the conclusion is simultaneous in both and in the two atoms.
The mixed coefficient is only their difference. -/

namespace Erdos773.TrueFour
open Filter Finset RowRead SplitPhase

private theorem readout_room {m l v e e₁ : ℝ} (hm : 2 ≤ m) (hl : m^2 ≤ l)
    (he : v*e ≤ m) (he₁ : v*e₁ ≤ m) : v*(e/l^2*m^2 + e₁/l) ≤ 1 := by
  have hm' : 0 ≤ m := by linarith
  have hl' : 0 < l := lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hl
  have ht : 2*m ≤ l := (show 2*m ≤ m^2 by nlinarith [mul_nonneg hm' (sub_nonneg.mpr hm)]).trans hl
  calc
    _ = (v*e*m^2 + v*e₁*l)/l^2 := by field_simp
    _ ≤ 1 := (div_le_one (sq_pos_of_pos hl')).mpr <| calc
      _ ≤ m*l + m*l := add_le_add (mul_le_mul he hl (sq_nonneg _) hm')
        (mul_le_mul_of_nonneg_right he₁ hl'.le)
      _ = (2*m)*l := by ring
      _ ≤ l^2 := by simpa only [sq] using mul_le_mul_of_nonneg_right ht hl'.le

/-- Supply a dyadically dense set of pairs with the four actual frozen residuals
`q*T,q*X,q*Y,q*Z`. All room and physical precision conversions are automatic for
slow cardinality loss, denominator bound, and row error numerators. -/
theorem eventually_ret_of_rows {M K : ℕ → ℕ} {Q E E₁ : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) (hK : Slow (fun k ↦ M k ^ 1000) (fun k ↦ (K k : ℝ)))
    (hQ : Slow (fun k ↦ M k ^ 1000) Q) (hE : Slow (fun k ↦ M k ^ 1000) E)
    (hE₁ : Slow (fun k ↦ M k ^ 1000) E₁) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ k in atTop, let l : ℝ := ((M k ^ 999 : ℕ) : ℝ); let n : ℝ := ((M k ^ 1000 : ℕ) : ℝ)
      ∀ {q : ℕ} {F : Finset (ℕ × ℕ)} {c d : Coeff}, 0 < q → (q : ℝ) ≤ Q k →
        F ⊆ dyad (M k) ×ˢ dyad (M k) → (M k : ℝ)^2 ≤ (K k : ℝ)*F.card →
        RowHits F q (E k/l^2) (E₁ k/l) c.C d.C (c.D-d.D) c.A d.A c.E d.E →
        SplitSelect.Ret n a c ∧ SplitSelect.Ret n a d ∧ Weyl.Major n 2 b (c.D-d.D) := by
  let N := fun k ↦ M k ^ 1000
  let V := fun k ↦ cost (K k)
  have hN : Tendsto N atTop atTop := hM.atTop_pow (by decide : 0 < 1000)
  have hV : Slow N V := ((Slow.const hN (by norm_num : (1:ℝ) ≤ 1024)).mul hK).pow 8
  have small {B : ℕ → ℝ} (h : Slow N B) : ∀ᶠ k in atTop, B k ≤ (M k : ℝ) := by
    filter_upwards [h.bound (by norm_num : 0 < (1/1000:ℝ))] with k hk
    apply hk.trans_eq
    change ((M k ^ 1000 : ℕ) : ℝ) ^ (1/1000 : ℝ) = (M k : ℝ)
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    norm_num
  filter_upwards [hM.eventually_ge_atTop 2, hK.one_le, hV.pos, hE.pos, hE₁.pos,
    small hV, small (hV.mul hE), small (hV.mul hE₁),
    PowerGap.major_of_approx hN (hQ.mul hV) (hV.mul hE) ha,
    PowerGap.major_of_approx hN (hQ.mul hV) (hV.mul hE₁) ha,
    PowerGap.major_of_approx hN (hQ.mul hV) (hV.mul hE) hb] with k hm hKk hv he he₁ hvM hve hve₁ h2 h1 hmix
  dsimp only
  intro q F c d hq hqQ hF hcard hrows
  let l : ℝ := ((M k ^ 999 : ℕ) : ℝ)
  have hm' : (2:ℝ) ≤ M k := by exact_mod_cast hm
  have hl : (M k:ℝ)^2 ≤ l := by
    simpa only [l,Nat.cast_pow] using pow_le_pow_right₀ (by linarith : 1 ≤ (M k:ℝ)) (by decide : 2 ≤ 999)
  have hp : 0 < l := (sq_pos_of_pos (by linarith)).trans_le hl
  obtain ⟨cC,dC,dd,cA,dA,cE,dE⟩ := readout (Nat.one_le_cast.mp hKk) hq hvM
    (div_nonneg he.le (sq_nonneg l)) (div_nonneg he₁.le hp.le) (readout_room hm' hl hve hve₁) hF hcard hrows
  have hscale : (N k : ℝ) = l*(M k : ℝ) := by
    change ((M k ^ 1000 : ℕ) : ℝ) = ((M k ^ 999 : ℕ) : ℝ)*(M k : ℝ)
    simp only [Nat.cast_pow]; exact pow_succ _ 999
  have hden := mul_le_mul_of_nonneg_right hqQ hv.le
  have top {θ : ℝ} (h : Approx ((q:ℝ)*V k) θ (V k*(E k/l^2)/(M k:ℝ)^2)) :
      Approx (Q k*V k) θ (V k*E k/(N k:ℝ)^2) :=
    h.mono hden (by rw [← mul_div_assoc,div_div,hscale,mul_pow])
  have lin {θ : ℝ} (h : Approx ((q:ℝ)*V k) θ (V k*(E₁ k/l)/(M k:ℝ))) :
      Approx (Q k*V k) θ (V k*E₁ k/(N k:ℝ)^1) :=
    h.mono hden (by rw [← mul_div_assoc,div_div,hscale,pow_one])
  exact ⟨⟨h2 2 _ (top cC),h1 1 _ (lin cA),h1 1 _ (lin cE)⟩,
    ⟨h2 2 _ (top dC),h1 1 _ (lin dA),h1 1 _ (lin dE)⟩,hmix 2 _ (top dd)⟩

end Erdos773.TrueFour
