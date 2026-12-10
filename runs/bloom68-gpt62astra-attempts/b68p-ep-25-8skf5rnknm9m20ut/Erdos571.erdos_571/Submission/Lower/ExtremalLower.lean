import Submission.Lower.Density

namespace BCResearch
open SimpleGraph
noncomputable section

/-- Elementary lower half for every finite rooted template with positive edge and interior
    counts and independent roots, in an edge-list presentation. The power and threshold do
    not depend on `n`. No balance hypothesis is needed for this clean-power statement. -/
theorem clean_power_lower {a b r : ℕ} (T : Template r a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ (t N : ℕ), 0 < t ∧ ∀ n : ℕ, N ≤ n →
      (1 / (8 * 2^a) : ℝ) * (n:ℝ) ^ (2 - (a:ℝ) / b) ≤ (extremalNumber n (T.power t) : ℝ) := by
  classical
  obtain ⟨t, q₀, good⟩ := all_levels_free (ZMod 2) ha T
  refine ⟨t+1, max 2 (q₀^b), by omega, ?_⟩
  intro n hn
  have hn2 := (le_max_left ..).trans hn
  have hnq := (le_max_right ..).trans hn
  let k := (Nat.log (2^b) n)+1
  let q := 2^k
  have hb2 : 1 < (2:ℕ)^b := Nat.one_lt_pow hb.ne' (by decide)
  have hpow : (2^b)^k = q^b := by dsimp [q]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hnq' : n < q^b := hpow ▸ Nat.lt_pow_succ_log_self hb2 n
  have hqb : q^b ≤ 2^b*n := by
    rw [← hpow]; dsimp [k]; rw [pow_succ, Nat.mul_comm]; gcongr
    exact Nat.pow_log_le_self _ (by omega)
  have hq : q₀ < q := by by_contra! hh; have := Nat.pow_le_pow_left hh b; omega
  let E := GaloisField 2 k
  let : Fintype E := Fintype.ofFinite _
  have hE : Fintype.card E = q := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card _ _ (by dsimp [k]; omega)
  obtain ⟨c, hc⟩ := good E (hE ▸ hq)
  let l := n/2
  let u := n-l
  have hparts : l+u = n := by dsimp [l,u]; omega
  have hhost := restricted_density (T.power (t+1)) c hc (l := l) (r := u)
    (hE ▸ (by dsimp [l]; omega)) (hE ▸ (by dsimp [u]; omega))
  rw [hparts, hE] at hhost
  have h₁ : (n:ℝ) ≤ 4 * l := by exact_mod_cast (show n ≤ 4*l by dsimp [l]; omega)
  have h₂ : (n:ℝ) ≤ 2 * u := by exact_mod_cast (show n ≤ 2*u by dsimp [u,l]; omega)
  have hprod : (n:ℝ)^2/8 ≤ (l:ℝ)*u := by
    have := mul_le_mul h₁ h₂ (Nat.cast_nonneg n) (by positivity)
    nlinarith only [this]
  let z := (a:ℝ)/b
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq' : 0 < (q:ℝ) := by change (0:ℝ) < (↑(2^k:ℕ) : ℝ); positivity
  have hqn : (q:ℝ)^b ≤ (2:ℝ)^b*n := by exact_mod_cast hqb
  have cancel (x : ℝ) (hx : 0 ≤ x) : (x^b)^z = x^a := by
    rw [← Real.rpow_natCast_mul hx, show (b:ℝ)*z = (a:ℝ) by dsimp [z]; field_simp, Real.rpow_natCast]
  have hqa : (q:ℝ)^a ≤ 2^a * (n:ℝ)^z := calc
    (q:ℝ)^a = ((q:ℝ)^b)^z := (cancel _ hq'.le).symm
    _ ≤ ((2:ℝ)^b * n)^z := Real.rpow_le_rpow (by positivity) hqn hz
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), cancel _ (by positivity)]
  apply le_trans _ hhost
  rw [show (a:ℝ)/b = z from rfl, Real.rpow_sub hn', Real.rpow_two, le_div_iff₀ (pow_pos hq' _)]
  calc
    _ ≤ (1/((8:ℝ)*2^a)) * ((n:ℝ)^2 / (n:ℝ)^z) * (2^a*(n:ℝ)^z) := by gcongr
    _ = (n:ℝ)^2/8 := by field_simp
    _ ≤ _ := hprod

#print axioms clean_power_lower
end
end BCResearch
