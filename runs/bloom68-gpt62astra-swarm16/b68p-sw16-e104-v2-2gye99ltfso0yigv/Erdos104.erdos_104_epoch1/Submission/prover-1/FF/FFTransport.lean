import Submission.FF.FFWronskian
import Submission.FF.FFSquareReadout
import Submission.SquareTaylor

/-! Transport squares in a finite-dimensional linear family through two field embeddings.
The coefficients of the parameter vector must be constants of the derivation. -/

namespace Erdos104.FFTransport
open MvPolynomial FFWronskian FFSquareReadout SquareTaylor

variable {k F Ω τ : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]

/-- Restricting the parameter variables to the base field lets us apply any
`k`-linear map coefficientwise. -/
theorem exists_linear_template (L : F →ₗ[k] Ω) (p : MvPolynomial τ F) :
    ∃ q : MvPolynomial τ Ω, ∀ x : τ → k,
      MvPolynomial.eval (fun i => algebraMap k Ω (x i)) q =
      L (MvPolynomial.eval (fun i => algebraMap k F (x i)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C (L c),fun _ => by simp⟩
  | add p q hp hq => obtain ⟨p',hp⟩ := hp; obtain ⟨q',hq⟩ := hq; exact ⟨p'+q',fun x => by simp [hp,hq]⟩
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    refine ⟨u*X i,fun x => ?_⟩
    simp only [map_mul,eval_X,hu]
    simpa only [Algebra.smul_def,mul_comm (algebraMap k Ω (x i)),mul_comm (algebraMap k F (x i))]
      using (L.map_smul (x i) (eval (fun j => algebraMap k F (x j)) p)).symm

/-- On squared members of a fixed constant-linear family, the product of two
snapshots of their roots (same sign) is a *single* rational expression in the
constant parameters. This assertion is uniform over all such parameter tuples. -/
theorem exists_square_template [CharZero k] (σ₀ σ₁ : F →ₐ[k] Ω) (D : Derivation k F F)
    (hD : ∀ x, D x = 0 ↔ x ∈ Set.range (algebraMap k F)) (W : Submodule k F) [FiniteDimensional k W]
    (p : MvPolynomial τ F) : ∃ P T : MvPolynomial τ Ω, ∀ (x : τ → k) (g : F), g ∈ W → g ≠ 0 →
      eval (fun i => algebraMap k F (x i)) p = g^2 →
      let f := eval (fun i => algebraMap k Ω (x i)); f T ≠ 0 ∧ f P = σ₀ g * σ₁ g * f T := by
  classical
  let : CharZero Ω := Algebra.charZero_of_charZero k Ω
  let N := Module.finrank k W
  let t := taylorAlgHom σ₀ D
  have hL (j : Fin N) : ∃ L : F →ₗ[k] Ω, ∀ g, L g = PowerSeries.coeff j.val (t g) := by
    exact ⟨((PowerSeries.coeff j.val).restrictScalars k).comp t.toLinearMap, fun _ => rfl⟩
  choose L hL' using hL
  choose q hq using fun j : Fin N => exists_linear_template (L j) p
  obtain ⟨c,hc⟩ := exists_coeff_on_submodule D hD W σ₀ σ₁
  let c' := fun j : Fin N => c j * (j.val.factorial : Ω)
  use bind₁ q (numerator c'), bind₁ q (denominator N)
  intro x g hg h0 hsq
  dsimp only
  let f := eval (fun i => algebraMap k Ω (x i))
  let G := t g
  have hq' (i : Fin N) : f (q i) = PowerSeries.coeff i.val (G^2) := by
    rw [show f (q i) = _ from hq i x, hL', hsq, map_pow]
  have hb : ∑ j : Fin N, c' j * PowerSeries.coeff j.val G = σ₁ g := by
    rw [hc g hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [G,t,c']
    rw [coeff_taylorAlgHom, map_div₀, map_natCast]
    have hn : (j.val.factorial : Ω) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  have hz : PowerSeries.coeff 0 G = σ₀ g := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; apply constantCoeff_taylorAlgHom
  have HH := powerSeries_eval_numerator c' G
  have H' := (powerSeries_readout c' G (hz ▸ (map_ne_zero σ₀).mpr h0)).2
  rw [hb,hz] at HH
  have hr (u : MvPolynomial (Fin N) Ω) : f (bind₁ q u) = eval (fun i : Fin N => PowerSeries.coeff i.val (G^2)) u := by
    change aeval (fun i => algebraMap k Ω (x i)) (bind₁ q u) = _
    rw [aeval_bind₁]
    change eval (fun i => f (q i)) u = _
    rw [_root_.funext hq']
  exact ⟨by change f _ ≠ 0; rwa [hr], by change f _ = _ * f _; rwa [hr,hr]⟩

end Erdos104.FFTransport
