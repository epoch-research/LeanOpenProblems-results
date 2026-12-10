import Mathlib

/-! # Choosing the scales in the finite macro-cover inequality

For a fixed macroscopic threshold `γ √n` and a target `ε n` for the number
of exceptional vertices, it is enough to have one sufficiently small tail
coefficient. `δ` is chosen *before* the tail cutoff `R`, and the minimum
order is chosen afterwards. No asymptotic transfer or bounded error term
is left implicit in the statement. -/
namespace Compiler713.Macro
noncomputable section

/-- Uniform arithmetic form for use with any wedge-UI hypothesis. -/
theorem cover_scales (u K : ℕ) (γ ε D : ℝ) (hg : 0 < γ) (he : 0 < ε) (hD : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ b : ℕ, ∀ (Δ tail z : ℕ),
      (Δ : ℝ) ≤ D * Real.sqrt n → (tail : ℝ) ≤ δ * (n:ℝ)^2 →
      let m := ⌈γ * Real.sqrt n⌉₊
      b*z*(m-K)*(m-K-1) ≤ 2*(b*n*(b+K+4)*Δ + (4*(u+K+4)*R*n^2 + 2*Δ*tail)) →
      (z : ℝ) ≤ ε*n := by
  let θ := ε*γ^2/16
  let a := θ/(4*D)
  let δ := θ*a/(4*D)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hd,?_⟩
  intro R
  let k := u+K+4
  let T : ℝ := max 1 (max (2*(K+1:ℝ)/γ) (max ((K+5:ℝ)/a) (8*k*R/(θ*a))))
  refine ⟨⌈T^2⌉₊,?_⟩
  intro n hn
  let x := Real.sqrt n
  have hTx : T ≤ x := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  have h1 : 1 ≤ x := (le_max_left ..).trans hTx
  have hx : 0 < x := by linarith
  have hx2 : x^2 = n := Real.sq_sqrt (by positivity)
  have hn' : 0 < (n:ℝ) := by rw [← hx2]; positivity
  have hG : 2*(K+1:ℝ) ≤ γ*x := by
    simpa [mul_comm] using (div_le_iff₀ hg).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans hTx))
  have hA : (K+5:ℝ) ≤ a*x := by
    simpa [mul_comm] using (div_le_iff₀ ha).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hTx)))
  have hR : 8*(k:ℝ)*R ≤ θ*a*x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (div_le_iff₀ (mul_pos hθ ha)).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hTx)))
  let b := ⌈a*x⌉₊
  let m := ⌈γ*x⌉₊
  have hb : a*x ≤ b := Nat.le_ceil _
  have hbp : 0 < (b:ℝ) := (mul_pos ha hx).trans_le hb
  have hb' : (b:ℝ) < a*x+1 := Nat.ceil_lt_add_one (by positivity)
  have hms : γ*x ≤ m := Nat.le_ceil _
  have hKm : K+1 ≤ m := by exact_mod_cast (show (K:ℝ)+1 ≤ m by linarith)
  have hm0 : γ*x/2 ≤ ((m-K-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ m - K by omega), Nat.cast_sub (show K ≤ m by omega), Nat.cast_one]
    linarith
  have hm1 : γ*x/2 ≤ ((m-K:ℕ):ℝ) := hm0.trans (Nat.cast_le.mpr (Nat.sub_le ..))
  have hbb : ((b+K+4:ℕ):ℝ) ≤ 2*a*x := by push_cast; linarith
  have qa : 4*a*D = θ := by dsimp [a]; field_simp
  have qd : 4*D*δ = θ*a := by dsimp [δ]; field_simp
  refine ⟨b,?_⟩
  intro Δ tail z hΔ ht m₁ high
  change b*z*(m-K)*(m-K-1) ≤ 2*(b*n*(b+K+4)*Δ + (4*k*R*n^2+2*Δ*tail)) at high
  have hi : (b:ℝ)*z*((m-K:ℕ):ℝ)*((m-K-1:ℕ):ℝ) ≤
      2*(b*n*((b+K+4:ℕ):ℝ)*Δ + (4*(k:ℝ)*R*(n:ℝ)^2+2*Δ*(tail:ℝ))) := by exact_mod_cast high
  change (Δ:ℝ) ≤ D*x at hΔ
  have small₁ : 2*(b:ℝ)*n*((b+K+4:ℕ):ℝ)*Δ ≤ θ*b*(n:ℝ)^2 := calc
    _ ≤ 2*(b:ℝ)*n*(2*a*x)*(D*x) := by gcongr
    _ = (4*a*D)*b*n*x^2 := by ring
    _ = _ := by rw [qa,hx2]; ring
  have small₂ : 8*(k:ℝ)*R*(n:ℝ)^2 ≤ θ*b*(n:ℝ)^2 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc 8*(k:ℝ)*R ≤ θ*a*x := hR
         _ ≤ θ*b := by rw [mul_assoc]; gcongr
  have small₃ : 4*(Δ:ℝ)*tail ≤ θ*b*(n:ℝ)^2 := calc
    _ ≤ 4*(D*x)*(δ*(n:ℝ)^2) := by gcongr
    _ = (4*D*δ)*x*(n:ℝ)^2 := by ring
    _ ≤ _ := by rw [qd,mul_assoc θ]; gcongr
  have hi' : (b:ℝ)*z*(γ*x/2)*(γ*x/2) ≤ 3*(θ*b*(n:ℝ)^2) := calc
    _ ≤ (b:ℝ)*z*((m-K:ℕ):ℝ)*((m-K-1:ℕ):ℝ) := by gcongr
    _ ≤ _ := by linarith only [hi,small₁,small₂,small₃]
  by_contra! hz
  have lower := mul_lt_mul_of_pos_right hz (mul_pos hbp (show 0 < (γ*x/2)^2 by positivity))
  have big : 4*(θ*b*(n:ℝ)^2) ≤ (ε*n)*((b:ℝ)*(γ*x/2)^2) := by
    dsimp [θ]; rw [← hx2]; ring_nf; exact le_rfl
  have small : (z:ℝ)*((b:ℝ)*(γ*x/2)^2) ≤ 3*(θ*b*(n:ℝ)^2) := by linarith only [hi']
  have hp : 0 < θ*b*(n:ℝ)^2 := by positivity
  linarith only [big,lower,small,hp]

end
end Compiler713.Macro
