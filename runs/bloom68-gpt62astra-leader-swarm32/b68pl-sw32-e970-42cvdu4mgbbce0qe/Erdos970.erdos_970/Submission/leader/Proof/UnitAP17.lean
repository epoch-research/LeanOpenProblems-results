import FormalConjecturesUtil
import Submission.Proof.ResidueExtra19
/-! Exact finite orthogonality and uniform partial-interval transfer from unrestricted
Dirichlet-character sums to the Möbius function on arbitrary invertible classes. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.UnitAP17
open Finset Filter
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- Orthogonality including nonunits among the observations. The queried residue is a unit. -/
theorem exact_sum {q a:ℕ} [NeZero q] (ha:a.Coprime q) (S:Finset ℕ) (f:ℕ→ℂ) :
    (q.totient:ℂ)*(∑n∈S with n≡a [MOD q], f n) =
      ∑χ:DirichletCharacter ℂ q, χ ((a:ZMod q)⁻¹) * (∑n∈S, χ n*f n) := by
  classical
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  conv_rhs => arg 2; ext χ; rw [mul_sum]; arg 2; ext n; rw [←mul_assoc]
  rw [sum_comm,sum_filter,mul_sum]
  apply sum_congr rfl; intro n _
  rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n:ZMod q)]
  by_cases e:n≡a [MOD q]
  · rw [if_pos e,if_pos ((ZMod.natCast_eq_natCast_iff ..).mpr e).symm]
  · rw [if_neg e,if_neg (fun h=>e ((ZMod.natCast_eq_natCast_iff ..).mp h.symm)),zero_mul,mul_zero]

/-- No factor of `q` or `φ(q)` is paid: an absolute bound on *each* character is preserved. -/
theorem residue_norm {q a:ℕ} [NeZero q] (ha:a.Coprime q) (S:Finset ℕ) (f:ℕ→ℂ) {E:ℝ}
    (est:∀χ:DirichletCharacter ℂ q, ‖∑n∈S,χ n*f n‖ ≤ E) :
    ‖∑n∈S with n≡a [MOD q], f n‖ ≤ E := by
  classical
  have tpos : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply le_of_mul_le_mul_left (a:=(q.totient:ℝ)) _ tpos
  calc _ = ‖(q.totient:ℂ)*(∑n∈S with n≡a [MOD q], f n)‖ := by rw [norm_mul,Complex.norm_natCast]
       _ = _ := congrArg _ (exact_sum ha S f)
       _ ≤ ∑χ:DirichletCharacter ℂ q, ‖χ ((a:ZMod q)⁻¹) * (∑n∈S, χ n*f n)‖ := norm_sum_le ..
       _ ≤ ∑_χ:DirichletCharacter ℂ q, E := by
         apply sum_le_sum; intro χ _; rw [norm_mul]
         exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (est χ)
       _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

theorem mobius_class {q a:ℕ} [NeZero q] (ha:a.Coprime q) (S:Finset ℕ) {E:ℝ}
    (est:∀χ:DirichletCharacter ℂ q, ‖∑n∈S,χ n*(μ n:ℂ)‖≤E) :
    |∑n∈S with n≡a [MOD q], (μ n:ℝ)| ≤ E := by
  have eqe : ((∑n∈S with n≡a [MOD q], (μ n:ℝ) : ℝ):ℂ) = ∑n∈S with n≡a [MOD q], (μ n:ℂ) := by push_cast; rfl
  rw [←Real.norm_eq_abs,←Complex.norm_real,eqe]
  exact residue_norm ha S _ est

/-- Input to the orthogonality transfer, valid through the genuine dyadic endpoint. -/
def CharWindows : Prop := ∀ T A:ℕ,∀ᶠx:ℕ in atTop,∀q:ℕ,0 < q → (q:ℝ) ≤ (Real.log x)^T →
    ∀χ:DirichletCharacter ℂ q, ∀y:ℕ,x≤y → y≤2*x → ‖∑n∈Ioc x y,χ n*(μ n:ℂ)‖ ≤ (x:ℝ)/(Real.log x)^A

private lemma half_slack (A:ℕ) : ∀ᶠx:ℕ in atTop,(x:ℝ)/(Real.log x)^(A+1)+1 ≤ (x:ℝ)/(Real.log x)^A := by
  have l2 := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  have little := ((Real.isLittleO_pow_log_id_atTop (n:=A)).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).def (show 0<(1/2:ℝ) by norm_num)
  filter_upwards [l2,little] with x lx lw
  change (2:ℝ) ≤ Real.log (x:ℝ) at lx
  simp only [Function.comp_apply,id_eq,Real.norm_of_nonneg (by positivity : 0≤Real.log (x:ℝ)^A),
    Real.norm_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at lw
  have h1 : (2:ℝ) ≤ (x:ℝ)/(Real.log x)^A := (le_div_iff₀ (by have := Real.log_natCast_nonneg x; exact pow_pos (by linarith) _)).mpr (by linarith only [lw])
  rw [pow_succ,←div_div]
  have h : (x:ℝ)/(Real.log x)^A/(Real.log x) ≤ (x:ℝ)/(Real.log x)^A/2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) lx
  linarith only [h1,h]

/-- Every invertible progression, even at the extra edge `2*x+1`, at the same chosen power.
The saving of one power in the character premise absorbs the extra one-term endpoint. -/
theorem all_windows (h:CharWindows) (T A:ℕ) : ∀ᶠx:ℕ in atTop, ∀q a y:ℕ,
    0 < q → (q:ℝ) ≤ (Real.log x)^T → a.Coprime q → x≤y → y≤2*x+1 →
      |∑n∈Ioc x y with n≡a [MOD q], (μ n:ℝ)| ≤ (x:ℝ)/(Real.log x)^A := by
  filter_upwards [h T (A+1),half_slack A] with x hx hs
  intro q a y hq hqx ha hy hy'
  let : NeZero q := ⟨hq.ne'⟩
  have bound (z:ℕ) (z1:x≤z) (z2:z≤2*x) := mobius_class ha (Ioc x z) (fun χ=>hx q hq hqx χ z z1 z2)
  by_cases h2 : y≤2*x
  · linarith only [bound y hy h2,hs]
  rw [show y=2*x+1 by omega,sum_filter,sum_Ioc_succ_top (by omega)]
  apply (abs_add_le ..).trans
  apply le_trans (add_le_add _ _) hs
  · rw [←sum_filter]; exact bound (2*x) (by omega) le_rfl
  · split_ifs
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=2*x+1)
    · simp

end
end Erdos970.UnitAP17
