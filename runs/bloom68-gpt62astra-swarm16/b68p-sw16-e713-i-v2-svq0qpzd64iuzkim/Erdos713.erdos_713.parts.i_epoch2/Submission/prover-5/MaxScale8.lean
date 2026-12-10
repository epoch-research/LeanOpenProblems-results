import Submission.DiffuseScale8
/-! # Normalize a finite five-walk concentration estimate at order `n^(7/2)` -/
open SimpleGraph Finset Filter
open scoped Classical
namespace Erdos713.Diffuse

private theorem max_absorb {n : ℕ} {A B D L m X R K P ξ ε : ℝ} (hD0 : 0 ≤ D) (hP : 0 ≤ P)
    (hL0 : 0 ≤ L) (hR0 : 0 ≤ R) (hε : 0 < ε)
    (hm : m ≤ n*D) (hD : D ≤ A * Real.sqrt n) (hL : L ≤ B * Real.sqrt n)
    (hR : R ≤ ξ*n*Real.sqrt n) (hK : K = A^4*P*B) (hK' : ξ*K ≤ ε^2)
    (hs : X^2 ≤ (n:ℝ)^2 * m * P * L * D^3 * R) : X ≤ ε*(n:ℝ)^3 * Real.sqrt n := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hsqrt := Real.sqrt_nonneg (n:ℝ)
  have hsq := Real.sq_sqrt hn
  have hAr : 0 ≤ A * Real.sqrt n := hD0.trans hD
  have hBr : 0 ≤ B * Real.sqrt n := hL0.trans hL
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hD hn)
  have hb := calc
    X^2 ≤ (n:ℝ)^2 * m * P * L * D^3 * R := hs
    _ ≤ n^2*(n*(A*Real.sqrt n))*P*(B*Real.sqrt n)*(A*Real.sqrt n)^3*(ξ*n*Real.sqrt n) := by
      gcongr
    _ = ξ*K*((n:ℝ)^7) := by rw [hK]; linear_combination (norm := ring_nf) (A^4*P*B*ξ*n^4*(Real.sqrt n^4 + Real.sqrt n^2*n+n^2))*hsq
    _ ≤ ε^2*(n:ℝ)^7 := by gcongr
    _ = (ε*(n:ℝ)^3*Real.sqrt n)^2 := by rw [mul_pow,Real.sq_sqrt hn]; ring
  exact (le_abs_self X).trans <| le_of_sq_le_sq (by simpa using hb) (by positivity)

/-- An eventual natural-number cap `R` for every row second moment such that
any `X² ≤ n² m P L D³ R` obeys the target bound, uniformly in the graph and
in the flag masks. This separates all choices of epsilons from the finite walk lemmas. -/
theorem eventually_max_scale (h P : ℕ) {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀{V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj],
      (completeBipartiteGraph (Fin h) (Fin h)).Free J → (J.maxDegree : ℝ) ≤ A * Real.sqrt n →
      ∃ R : ℕ, (∀u, ∑ z, codegree J u z ^ 2 ≤ R) ∧ ∀ {D m L X : ℕ},
        m ≤ n*D → (D:ℝ) ≤ A * Real.sqrt n → (L:ℝ) ≤ B * Real.sqrt n →
        X^2 ≤ n^2 * m * P * L * D^3 * R → (X:ℝ) ≤ ε*(n:ℝ)^3 * Real.sqrt n := by
  let K := A^4*(P:ℝ)*B
  let ξ := ε^2/(K+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξ' : ξ*K ≤ ε^2 := by
    calc
      _ ≤ ξ*(K+1) := by gcongr; linarith
      _ = _ := div_mul_cancel₀ _ (by positivity : K+1 ≠ 0)
  filter_upwards [eventually_co_rows h hA hξ] with n hn V _ J _ hf hd
  let R := ⌊ξ*n*Real.sqrt n⌋₊
  refine ⟨R,?_,?_⟩
  · intro u
    apply Nat.le_floor
    exact_mod_cast hn J hf hd u
  · intro D m L X hm hD hL hs
    apply max_absorb (n:=n) (D:=D) (m:=m) (L:=L) (R:=R) (K:=K) (ξ:=ξ) (P:=P)
      (by positivity) (by positivity) (by positivity) (by positivity) he
      (by exact_mod_cast hm) hD hL (Nat.floor_le (by positivity)) rfl hξ'
    exact_mod_cast hs
end Erdos713.Diffuse
#print axioms Erdos713.Diffuse.eventually_max_scale
