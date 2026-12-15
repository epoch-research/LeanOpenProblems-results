import Submission.Core

/-! Choosing the slot and payment scales in the residue bound. -/
noncomputable section
namespace E821.Band
open Filter

private lemma cubic_eventually (c : ℕ) : ∀ᶠ l : ℕ in atTop, c*l^3 ≤ 2^l := by
  filter_upwards [eventually_ge_atTop c,
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4 one_lt_two).bound zero_lt_one]
    with l hl h
  have h' : (l:ℝ)^4 ≤ 2^l := by
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (l:ℝ)^4),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^l), one_mul] using h
  calc
    _ ≤ l*l^3 := Nat.mul_le_mul_right _ hl
    _ = l^4 := (pow_succ' _ 3).symm
    _ ≤ _ := by exact_mod_cast h'

private lemma choose_lower {l n t : ℕ} (hl : 0 < l) (h : l*t + l ≤ n) :
    t^l ≤ n.choose l := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hl l)
  rw [← mul_pow]
  calc
    _ ≤ (n+1-l)^l := Nat.pow_le_pow_left (by omega) _
    _ ≤ n.descFactorial l := Nat.pow_sub_le_descFactorial _ _
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)

set_option maxHeartbeats 650000 in
/-- The fixed factor `2^M` in the base of the lower bound costs only a
larger threshold on `l`. This allows the second binomial to absorb `2^(2*m)`. -/
private lemma loss_sizes (M D : ℕ) (hM : 2^(D*2) ≤ M) :
    ∀ᶠ l : ℕ in atTop,
      let k : ℕ := 2^l
      let m := M*l
      let x := (k:ℝ)^D
      let s := (2:ℝ)^m
      1 ≤ l ∧ 10 ≤ (k:ℝ) ∧ x^2 ≤ ((l+m).choose l:ℝ) ∧
      ((100*l:ℝ)^l)^2 * s^2 * x^2 * (k:ℝ)^60 ≤ ((k-m).choose l:ℝ) ∧
      s^2 * x^2 * (k:ℝ)^200 * ((k:ℝ)^k)^100 ≤ ((2^(k^2):ℕ):ℝ) := by
  let T := M*2 + D*2 + 60
  filter_upwards [eventually_ge_atTop 10, cubic_eventually (10000*2^T + (M+1)),
    cubic_eventually (M*2+D*2+300)] with l hl hc hb
  let k : ℕ := 2^l
  let m := M*l
  have hk : 10 ≤ k := hl.trans (Nat.lt_two_pow_self (n:=l)).le
  have h1 : l ≤ l^3 := Nat.le_pow (by decide)
  have hm : 2^m = k^M := by dsimp [m,k]; rw [mul_comm, pow_mul]
  have flip (a b : ℕ) : (a^b)^l = (a^l)^b := by rw [← pow_mul, mul_comm, pow_mul]
  refine ⟨by omega, by exact_mod_cast hk, ?_, ?_, ?_⟩
  · have hx : (k^D)^2 ≤ (l+m).choose l := by
      calc
        _ = (2^(D*2))^l := by rw [flip, pow_mul k D]
        _ ≤ M^l := Nat.pow_le_pow_left hM _
        _ ≤ _ := choose_lower (by omega) (by dsimp [m]; rw [mul_comm l M, add_comm])
    exact_mod_cast hx
  · let t := (100*l)^2 * 2^T
    have ht : l*t + l ≤ k-m := by
      have h : l*t + l + m ≤ k := calc
        _ = 10000*2^T*l^3 + (M+1)*l := by dsimp [t,m]; ring
        _ ≤ 10000*2^T*l^3 + (M+1)*l^3 := Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _
        _ ≤ _ := by rw [← add_mul]; exact hc
      omega
    have hc' : ((100*l)^l)^2 * (2^m)^2 * (k^D)^2 * k^60 ≤ (k-m).choose l := by
      refine le_trans (le_of_eq ?_) (choose_lower (by omega) ht)
      dsimp only [t]
      rw [hm, mul_pow _ (2^T), flip, flip 2 T]
      change _ = _ * k^T
      simp only [T, pow_add, pow_mul, mul_assoc]
    exact_mod_cast hc'
  · have hb' : (M*2+D*2+300)*l ≤ k := (Nat.mul_le_mul_left _ h1).trans hb
    have h : (2^m)^2 * (k^D)^2 * k^200 * (k^k)^100 ≤ 2^(k^2) := by
      rw [hm, ← pow_mul, ← pow_mul k D, ← pow_mul k k, ← pow_add, ← pow_add, ← pow_add]
      change (2^l)^_ ≤ _
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ l*((M*2+D*2+300)*k) := by
          apply Nat.mul_le_mul_left
          nlinarith only [Nat.mul_le_mul_left (M*2+D*2+200) (show 1 ≤ k by omega)]
        _ = (M*2+D*2+300)*l*k := by ring
        _ ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hb'
    exact_mod_cast h

set_option maxHeartbeats 1600000 in
private lemma loss_estimate {l m B k : ℕ} {x : ℝ} (hl : 1 ≤ l) (hk : 10 ≤ (k:ℝ))
    (hk4 : (4:ℝ)^l = (k:ℝ)^2) (hx : 1 ≤ x) (hlm : x^2 ≤ ((l+m).choose l:ℝ))
    (hc : ((100*l:ℝ)^l)^2 * ((2:ℝ)^m)^2 * x^2 * (k:ℝ)^60 ≤ ((k-m).choose l:ℝ))
    (hb : ((2:ℝ)^m)^2 * x^2 * (k:ℝ)^200 * ((k:ℝ)^k)^100 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ billBound l m B k k ((k:ℝ)^50) K + unpinBound l m B (k^22) k k ≤
      9 * (1/x) := by
  have hk1 : 1 ≤ (k:ℝ) := by linarith
  have ht : 1 ≤ (k:ℝ)^k := one_le_pow₀ hk1
  have hs : 1 ≤ (2:ℝ)^m := one_le_pow₀ one_le_two
  have hu : 1 ≤ (100*l:ℝ)^l := one_le_pow₀ (by
    have : (1:ℝ) ≤ l := by exact_mod_cast hl
    linarith)
  have hb1 : 1 ≤ (B:ℝ) := le_trans (by grow [hs, hx, hk1, ht]) hb
  have hcp : 0 < ((k-m).choose l:ℝ) := lt_of_lt_of_le (by positivity) hc
  have hcl : ((k-m).choose l:ℝ) ≤ (k.choose l:ℝ) := by
    exact_mod_cast Nat.choose_le_choose l (Nat.sub_le k m)
  have hkp := hcp.trans_le hcl
  have hlmp : 0 < ((l+m).choose l:ℝ) := lt_of_lt_of_le (by positivity) hlm
  let K := (k:ℝ)^2 * (100*l:ℝ)^l * x
  refine ⟨K, by dsimp only [K]; grow [hk1, hu, hx], ?_⟩
  have bill : billBound l m B k k ((k:ℝ)^50) K ≤ 3 * (1/x) := by
    rw [billBound, hk4, mul_add, mul_add]
    have h₁ : (k:ℝ)^2 * ((100*l:ℝ)^l * K⁻¹) ≤ 1/x := by
      dsimp only [K]; grow []
    have h₂ : (k:ℝ)^2 * ((100*l:ℝ)^l * (K*(k:ℝ)^2*(k:ℝ)^50/(k.choose l:ℝ))) ≤
        1/x := by
      dsimp only [K]; grow [hc, hcl, hs, hk1]
    have h₃ : (2:ℝ)^m * (4^k * ((10*(k:ℝ)^50*k)^(k+2) / (B:ℝ)^25)) ≤ 1/x := by
      calc
        _ ≤ (2:ℝ)^m * ((k:ℝ)^k * (((k:ℝ)^52)^(k+2) / (B:ℝ)^25)) := by
          have hh : 10*(k:ℝ)^50*k ≤ (k:ℝ)^52 := by grow [hk]
          gcongr; linarith only [hk]
        _ ≤ _ := by grow [hb, hb1, hs, hx, hk1, ht]
    linarith only [h₁, h₂, h₃]
  have pin : (2:ℝ)^m * (2*((k:ℝ)^2 / (B:ℝ)^201)) ≤ 1/x := by
    have hk2 : 2 ≤ (k:ℝ) := by linarith
    grow [hb, hb1, hs, hx, hk1, ht, hk2]
  have theta : ((2:ℝ)^m)^2 * thetaErr B (k^22) k ≤ (1/x)^2 := by
    have add (j : ℕ) : ((k^j+1:ℕ):ℝ) ≤ (k:ℝ)^(j+1) := by
      push_cast
      rw [pow_succ]
      linarith only [one_le_pow₀ (n:=j) hk1, mul_le_mul_of_nonneg_left hk
        (by positivity : 0 ≤ (k:ℝ)^j)]
    have hk2 : ((k+1:ℕ):ℝ) ≤ (k:ℝ)^2 := by simpa using add 1
    have hf : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    have hf0 := Nat.factorial_pos k
    rw [thetaErr, Nat.cast_mul]
    grow [hb, ht, hf, hk2, add 22]
  have step : Real.sqrt (stepLoss B (k^22) k k l m) ≤ 5 * (1/x) := by
    have h₁ : 1 / ((l+m).choose l:ℝ) ≤ (1/x)^2 := by grow [hlm]
    have h₂ : ((2:ℝ)^m)^2 * (1/((k-m).choose l:ℝ)) ≤ (1/x)^2 := by
      grow [hc, hu, hk1]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [stepLoss, mul_comm 2 m, pow_mul, mul_add (((2:ℝ)^m)^2)]
    simp only [div_eq_mul_inv] at h₁ h₂ theta ⊢
    linarith only [h₁, h₂, theta, sq_nonneg x⁻¹]
  rw [unpinBound]
  linarith only [bill, pin, step]

/-- The payment and unpinning errors save any prescribed power, uniformly
for the allowed range of the exponential weight. -/
theorem loss_scale (A C : ℕ) : ∃ M : ℕ, 1 ≤ M ∧ ∀ᶠ l : ℕ in Filter.atTop,
    let k : ℕ := 2^l
    let n := k^22
    let B : ℕ := 2^(k^2)
    let m := M*l
    ∀ L : ℝ, 1 ≤ L → Real.exp (10*L) ≤ (k:ℝ)^C → ∃ K : ℝ, 1 ≤ K ∧
      residueBound L ((k:ℝ)^50) K l m B n k k ≤ 1/(k:ℝ)^(A+2) := by
  let D := A+C+10
  let M := 2^(D*2)
  refine ⟨M, one_le_pow₀ one_le_two, ?_⟩
  filter_upwards [loss_sizes M D le_rfl] with l h
  intro k n B m L _ hL
  obtain ⟨hl, hk, hlm, hc, hb⟩ := h
  have hk1 : 1 ≤ (k:ℝ) := by linarith only [hk]
  have hk4 : (4:ℝ)^l = (k:ℝ)^2 := by
    dsimp only [k]; push_cast
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  obtain ⟨K, hK, he⟩ := loss_estimate (m:=m) (B:=B) hl hk hk4
    (one_le_pow₀ (n:=D) hk1) hlm hc hb
  refine ⟨K, hK, ?_⟩
  rw [residueBound]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * Real.exp (10*L))).trans ?_
  have hk2 : 2 ≤ (k:ℝ) := by linarith only [hk]
  have hk9 : 9 ≤ (k:ℝ) := by linarith only [hk]
  dsimp only [D]
  grow [hL, hk1, hk2, hk9]

end E821.Band
