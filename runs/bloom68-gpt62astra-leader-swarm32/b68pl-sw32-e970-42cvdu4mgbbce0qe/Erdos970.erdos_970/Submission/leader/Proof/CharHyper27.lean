import Submission.Proof.CharFour14
import Submission.Proof.Value27

/-! # Uniform hyperbola bounds for the actual one- and three-character factors -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.CharHyper27
noncomputable section
open ArithmeticFunction Hyper27 DirichletCharacter Finset

/-- The real part of the positive-index arithmetic function of a Dirichlet character; at `0`
this is defined to be zero, including at level `1`. -/
def rf {q : ℕ} (χ : DirichletCharacter ℂ q) : AF :=
  toArithmeticFunction (fun k : ℕ ↦ (χ k).re)

/-- At nonprincipal levels, arithmetic-function convention at zero agrees with actual character. -/
theorem rf_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (n : ℕ) : rf χ n = (χ n).re := by
  have hq : q ≠ 1 := by rintro rfl; exact hn (Subsingleton.elim ..)
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
  rcases eq_or_ne n 0 with rfl|h
  · simp [χ.map_zero]
  · simp [rf,toArithmeticFunction,h]

/-- Norm and prefix control, with no Pólya–Vinogradov or analytic continuation. -/
theorem rf_cap {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : |rf χ n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl|h
  · simp
  · simp only [rf,toArithmeticFunction,coe_mk,h,if_false]; exact (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)

private theorem range_zmod (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ n ∈ range q, f n = ∑ x, f x := by
  apply sum_bij (fun (n:ℕ) _ ↦ (n:ZMod q)) (by simp)
  · intro a ha b hb hh
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val hh
  · intro b _; exact ⟨b.val,mem_range.mpr b.val_lt,ZMod.natCast_zmod_val b⟩
  · intros; rfl

theorem rf_prefix {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (N : ℕ) : |S (rf χ) N| ≤ (q:ℝ) := by
  apply prefix_period (rf χ) q (NeZero.pos q) _ _ (rf_cap χ) N
  · intro n; simp [rf_apply χ hn]
  · simp_rw [rf_apply χ hn]
    rw [← Complex.re_sum,range_zmod q χ, MulChar.sum_eq_zero_of_ne_one hn,Complex.zero_re]

private def up (f : AF) : ArithmeticFunction ℂ := ⟨fun n ↦ (f n : ℂ), by simp⟩

@[simp] private lemma up_apply (f : AF) (n : ℕ) : up f n = (f n : ℂ) := rfl

private lemma up_mul (f g : AF) : up (f*g) = up f * up g := by
  ext n; simp only [up_apply,mul_apply,Complex.ofReal_sum,Complex.ofReal_mul]

private lemma up_Z : up Z = ArithmeticFunction.zeta := by
  ext n; by_cases h : n=0 <;> simp [Z, natCoe_apply, h]

private lemma up_rf {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) : up (rf χ) = CharFour14.cf χ := by
  ext n
  rcases eq_or_ne n 0 with rfl|h
  · simp
  · change (↑(rf χ n) : ℂ) = CharFour14.cf χ n
    simp only [rf,CharFour14.cf,toArithmeticFunction,coe_mk,h,if_false]
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (n:ZMod q) with H|H|H <;> simp [H]

private lemma sq_pair {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ^2=1) (hψ : ψ^2=1) : (χ.mul ψ)^2=1 := by
  simp only [DirichletCharacter.mul,mul_pow,← map_pow,hχ,hψ,map_one,one_mul]

/-- Real arithmetic coefficients of `ζ L_χ`. -/
def two {q : ℕ} (χ : DirichletCharacter ℂ q) : AF := rf χ * Z

/-- Real arithmetic coefficients of `ζ L_χ L_ψ L_{χψ}`. -/
def four {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : AF :=
  ((rf χ * rf ψ) * rf (χ.mul ψ)) * Z

/-- The four-factor comparison uses each input's original level at ramified primes. -/
theorem four_eq {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ^2 = 1) (hψ : ψ^2 = 1) : (fun d ↦ (four χ ψ d : ℂ)) = CharFour14.coeff χ ψ := by
  change ⇑(up _) = _
  congr 1
  simp only [four,CharFour14.coeff,DirichletCharacter.zetaMul,up_mul,up_rf χ hχ,up_rf ψ hψ,up_rf _ (sq_pair χ ψ hχ hψ),up_Z,CharFour14.cf]
  ac_rfl

theorem two_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ^2 = 1) :
    (fun d ↦ (two χ d : ℂ)) = χ.zetaMul := by
  change ⇑(up _) = _
  congr 1
  simp only [two,DirichletCharacter.zetaMul,up_mul,up_rf χ hχ,up_Z,CharFour14.cf,mul_comm]

open scoped ComplexOrder

theorem four_pos {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ^2 = 1) (hψ : ψ^2 = 1) : (∀ d, 0 ≤ four χ ψ d) ∧ four χ ψ 1=1 := by
  constructor
  · intro d
    have := CharFour14.coeff_nonneg χ ψ hχ hψ d
    rw [← four_eq χ ψ hχ hψ] at this
    exact Complex.zero_le_real.mp this
  · apply Complex.ofReal_injective
    exact (congrFun (four_eq χ ψ hχ hψ) 1).trans (CharFour14.coeff_one χ ψ)

theorem two_pos {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) : (∀ d, 0 ≤ two χ d) ∧ two χ 1=1 := by
  constructor
  · intro d
    have := zetaMul_nonneg hχ d
    rw [← two_eq χ hχ] at this
    exact Complex.zero_le_real.mp this
  · apply Complex.ofReal_injective
    exact (congrFun (two_eq χ hχ) 1).trans χ.isMultiplicative_zetaMul.map_one

/-- Uniform upper bound for individual main coefficients using the period only. -/
theorem value_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) :
    |value (rf χ)| ≤ 3+Real.log q := value_log _ _ (by exact_mod_cast NeZero.pos q) (rf_cap χ) (rf_prefix χ hn)

def price (q : ℝ) : ℝ := 1+24*q*(26+2*q)^3

theorem two_estimate {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (N : ℕ) (hN : 0<N) :
    |S (two χ) N - N * value (rf χ)| ≤ price q * (N:ℝ)^(7/8:ℝ) := by
  have h := hyper_power [rf χ] (by simp) q (by positivity)
    (by simpa using rf_cap χ) (by simpa using rf_prefix χ hn) N hN
  simpa [two,price] using h

/-- Main coefficient of the fourfold convolution. -/
def main4 {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :=
  value (rf χ) * value (rf ψ) * value (rf (χ.mul ψ))

theorem four_estimate {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hn : χ ≠ 1) (hn' : ψ ≠ 1) (hpair : χ.mul ψ ≠ 1) (N : ℕ) (hN : 0<N) :
    |S (four χ ψ) N - N*main4 χ ψ| ≤ price ((q:ℝ)*r) * (N:ℝ)^(7/8:ℝ) := by
  have : NeZero (q.lcm r) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let L := [rf χ,rf ψ,rf (χ.mul ψ)]
  have hcap : ∀ f∈L,∀ d, |f d| ≤ 1 := by
    dsimp [L]; simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro f hf; rcases hf with rfl|rfl|rfl <;> exact rf_cap _
  have hsum : ∀ f∈L,∀ n, |S f n| ≤ (q:ℝ)*r := by
    dsimp [L]; simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro f hf n; rcases hf with rfl|rfl|rfl
    · exact (rf_prefix χ hn n).trans (by exact_mod_cast Nat.le_mul_of_pos_right q (NeZero.pos r))
    · exact (rf_prefix ψ hn' n).trans (by exact_mod_cast Nat.le_mul_of_pos_left r (NeZero.pos q))
    · exact (rf_prefix _ hpair n).trans (by exact_mod_cast Nat.lcm_le_mul (NeZero.pos q) (NeZero.pos r))
  have h := hyper_power L (by simp [L]) ((q:ℝ)*r) (by positivity) hcap hsum N hN
  simpa only [L,List.prod_cons,List.prod_nil,List.map_cons,List.map_nil,mul_one,price,main4,four,mul_assoc] using h

end
end Erdos970.CharHyper27
