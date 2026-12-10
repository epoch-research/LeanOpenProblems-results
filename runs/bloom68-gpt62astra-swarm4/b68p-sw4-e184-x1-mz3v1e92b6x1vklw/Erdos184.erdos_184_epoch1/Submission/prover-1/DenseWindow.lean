import Submission.SparseInterface
import Submission.FitsOps

/-! # A natural-number power window for applying a polynomial density reduction -/

namespace EG
universe u

/-- Simultaneous integer scale and fractional-power density rounding. -/
theorem eventually_power_window (B : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∃ b : ℕ,
    B ≤ b ∧ b ^ 99 ≤ n ∧ n ≤ b ^ 100 ∧ (b : ℝ)^99 ≤ (n : ℝ) ^ (999 / 1000 : ℝ) := by
  let t := max B (2^200)
  refine ⟨t ^ 100 + 1, fun n hn => ?_⟩
  have hex : ∃ k : ℕ, n ≤ k ^ 100 := ⟨_, Nat.le_self_pow (by decide) n⟩
  let b := Nat.find hex
  have hbn : n ≤ b ^ 100 := Nat.find_spec hex
  have ht : t < b := by
    by_contra! hb
    have h := Nat.pow_le_pow_left hb 100
    omega
  have hbB : B ≤ b := (le_max_left B (2^200)).trans ht.le
  have h2 : (2:ℕ)^200 ≤ b := (le_max_right B (2^200)).trans ht.le
  have hb1 : 1 ≤ b := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans h2
  have hd : b-1 < Nat.find hex := by change b - 1 < b; omega
  have hpred : (b-1)^100 ≤ n := (lt_of_not_ge (Nat.find_min hex hd)).le
  have hbig : b ^ 199 ≤ n ^ 2 := by
    apply Nat.le_of_mul_le_mul_right (c:=b) _ (by omega)
    calc
      b^199 * b = b^200 := (pow_succ _ _).symm
      _ ≤ (2 * (b-1))^200 := Nat.pow_le_pow_left (by omega) _
      _ = 2^200 * ((b-1)^100)^2 := by rw [mul_pow, ← pow_mul]
      _ ≤ b * n^2 := Nat.mul_le_mul h2 (Nat.pow_le_pow_left hpred _)
      _ = n^2 * b := Nat.mul_comm _ _
  have hb99 : b^99 ≤ n := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hb1 (by decide : 99*2 ≤ 199)).trans hbig
  have hreal : (b:ℝ) ^ (199:ℝ) ≤ (n:ℝ) ^ (2:ℝ) := by
    simpa only [Real.rpow_ofNat] using (show (b:ℝ)^199 ≤ (n:ℝ)^2 by exact_mod_cast hbig)
  have hn1 : 1 ≤ (n:ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨b,hbB,hb99,hbn,?_⟩
  calc
    (b:ℝ)^99 = (b:ℝ)^(199*(99/199) : ℝ) := by norm_num
    _ = ((b:ℝ)^(199:ℝ))^(99/199:ℝ) := Real.rpow_mul (by positivity) _ _
    _ ≤ ((n:ℝ)^(2:ℝ))^(99/199:ℝ) := Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    _ = (n:ℝ)^(2*(99/199):ℝ) := (Real.rpow_mul (by positivity) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

open SimpleGraph
open scoped Classical in
/-- Suffices to establish the marked saturation step at a large integral scale `b`. -/
theorem marked_of_window {B A K : ℕ} (hK : 1 ≤ K)
    (f : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (T : Finset V) (b : ℕ),
      B ≤ b → b ^ 99 ≤ Fintype.card V → Fintype.card V ≤ b ^ 100 →
      (∀ v, b ^ 99 ≤ G.degree v) → Fintype.card V ≤ 8 * T.card →
      ∃ (P : SimpleGraph V) (X : Finset V), P ≤ G ∧ X ⊆ T ∧ T.card ≤ K * X.card ∧
        (∀ x ∈ X, ∀ y, G.Adj x y → P.Adj x y) ∧ Fits P (A * Fintype.card V)) :
      ∃ A' : ℕ, MarkedBound.{u} (999/1000:ℝ) A' K := by
  obtain ⟨N, hN⟩ := eventually_power_window B
  refine ⟨max A N, ?_⟩
  intro V _ G T hmin hT
  by_cases h : N ≤ Fintype.card V
  · obtain ⟨b,hB,hlo,hhi,hpow⟩ := hN _ h
    have hbdeg (v : V) : b^99 ≤ G.degree v := by exact_mod_cast hpow.trans (hmin v)
    obtain ⟨P,X,hPG,hXT,hsize,hsat,hfit⟩ := f G T b hB hlo hhi hbdeg hT
    exact ⟨P,X,hPG,hXT,hsize,hsat,hfit.mono (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
  · refine ⟨G,T,le_rfl,Finset.Subset.rfl,by simpa using Nat.mul_le_mul_right T.card hK,
        fun _ _ _ h => h, (Fits.singles G).mono ?_⟩
    calc
      _ ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
      _ ≤ (Fintype.card V)^2 := Nat.choose_le_pow _ _
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ ((le_of_not_ge h).trans (le_max_right _ _))

end EG
