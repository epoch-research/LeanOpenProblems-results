import Submission.Proof.Fiscal11

/-! # Real log-basepoint wrapper for the natural dyadic Möbius mode output -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.RealNat11
noncomputable section
open Erdos970.Fiscal11 Complex Filter Finset
open scoped ArithmeticFunction.Moebius

/-- Natural-prefix interface. It is enough to test up to `2*x`, not `2*x+1`. -/
def NaturalCharacters (f : ℕ → ℝ) : Prop := ∀ K A : ℕ, ∀ᶠ x : ℕ in atTop,
  ∀ q : ℕ, ∀ [NeZero q], (q:ℝ)≤(Real.log x)^K → ∀ χ : DirichletCharacter ℂ q,
    ∀ y : ℕ, x≤y → y≤2*x → ‖∑ n ∈ Ioc x y, χ (n:ZMod q)*(f n:ℂ)‖≤(x:ℝ)/(Real.log x)^A

private theorem one_more {X y : ℕ} (h : X≤y) (hy : y≤2*X+1) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖≤1) {B : ℝ} (hB : ∀ t : ℕ, X≤t → t≤2*X → ‖∑ n ∈ Ioc X t,g n‖≤B) :
    ‖∑ n ∈ Ioc X y, g n‖ ≤ B+1 := by
  rcases le_or_gt y (2*X) with hy'|hy'
  · linarith [hB y h hy']
  have he : y=2*X+1 := by omega
  rw [he,Finset.sum_Ioc_succ_top (by omega)]
  exact (norm_add_le _ _).trans (add_le_add (hB _ (by omega) le_rfl) (hg _))

/-- The normalization `X=e^L` permits `⌊y⌋=2*⌊X⌋+1`; that extra coefficient
only costs one. The increase from `T` to `2T` in the tested conductor range
absorbs any transition from `log X` to `log ⌊X⌋`. -/
theorem NaturalCharacters.to_logPrefixes {f : ℕ → ℝ} (hf : ∀ n, |f n|≤1)
    (h : NaturalCharacters f) : LogPrefixes f := by
  intro T A
  refine ⟨(2:ℝ)^A+A.factorial,by positivity,?_⟩
  have ht : Tendsto (fun L : ℝ ↦ ⌊Real.exp L⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp Real.tendsto_exp_atTop
  have hpos : ∀ᶠ L : ℝ in atTop, ⌈Real.exp 2⌉₊≤⌊Real.exp L⌋₊ := ht.eventually (eventually_ge_atTop _)
  filter_upwards [ht.eventually (h (2*T) A),hpos,eventually_gt_atTop (0:ℝ)] with L hh hL hL0
  let n := ⌊Real.exp L⌋₊
  have hexN : Real.exp 2≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL)
  have hn0 : 0<(n:ℝ) := (Real.exp_pos _).trans_le hexN
  have hn1 : 1≤(n:ℝ) := (Real.one_le_exp_iff.2 (by norm_num)).trans hexN
  have hlowlog : 2≤Real.log n := (Real.le_log_iff_exp_le hn0).mpr hexN
  have hupp := Nat.lt_floor_add_one (Real.exp L)
  change Real.exp L < (n:ℝ)+1 at hupp
  have hnle : (n:ℝ)≤Real.exp L := Nat.floor_le (Real.exp_pos _).le
  have hlogLE : L≤2*Real.log n := by
    have hl := Real.log_le_log (Real.exp_pos L) (by linarith : Real.exp L≤2*(n:ℝ))
    rw [Real.log_mul (by norm_num) hn0.ne',Real.log_exp] at hl
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  intro q inst hq χ y hx hy
  have hq' : (q:ℝ)≤(Real.log n)^(2*T) := by
    rw [pow_mul]
    exact hq.trans <| pow_le_pow_left₀ hL0.le (by nlinarith [sq_nonneg (Real.log n-2)]) T
  let g (k : ℕ) := χ (k:ZMod q)*(f k:ℂ)
  have hg (k:ℕ) : ‖g k‖≤1 := by
    dsimp [g]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans (hf k)
  have hfloor : (⌊y⌋₊:ℝ)≤y := Nat.floor_le ((Real.exp_pos L).le.trans hx)
  have h2n : ⌊y⌋₊≤2*n+1 := by
    have hh : (⌊y⌋₊:ℝ)<2*(n:ℝ)+2 := by linarith
    have hh' : ⌊y⌋₊<2*n+2 := by exact_mod_cast hh
    omega
  have hmain := one_more (Nat.floor_le_floor hx) h2n _ hg (hh q hq' χ)
  change ‖∑ k ∈ indices (Real.exp L) y, g k‖ ≤ _
  apply hmain.trans
  have hlN : 0<Real.log n := by linarith
  have hfirst : (n:ℝ)/(Real.log n)^A≤(2:ℝ)^A*Real.exp L /L^A := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow' := pow_le_pow_left₀ hL0.le hlogLE A
    rw [mul_pow] at hpow'
    exact (mul_le_mul hnle hpow' (by positivity) (by positivity)).trans_eq (by ring)
  have hone : 1≤(A.factorial:ℝ)*Real.exp L/L^A := by
    rw [le_div_iff₀ (by positivity),one_mul,mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ)<A.factorial)).1 (Real.pow_div_factorial_le_exp L hL0.le A)
  calc _ ≤ _ := add_le_add hfirst hone
       _ = _ := by ring

/-- Uniform divisor-slice interface obtained solely from the natural-basepoint
form returned by the Fejér/log-moment smoothing step. -/
theorem mobius_nat_slices (h : NaturalCharacters (fun n ↦ (μ n:ℝ))) (F T A : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ)≤L^T → ∀ X x y b : ℕ, ∀ U : ℝ,
      0<X → X≤x → x≤y → y≤2*X → 0<b → 0≤U → (X:ℝ)≤U*L^F →
      (b:ℝ)*Real.exp (L^(1/10:ℝ))≤(X:ℝ) → ∀ a : ZMod q, IsUnit a →
      |∑ n ∈ Ioc (x/b) (y/b) with ((n:ℕ):ZMod q)=a, (μ n:ℝ)| ≤ (U/((q:ℝ)*L^A))/(b:ℝ) :=
  moebius_slices (h.to_logPrefixes (fun n ↦ by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n))) F T A

/-- Literal common mode for the Fejér and derivative bounds. -/
def mode (f : ℕ → ℂ) (k : ℕ) (L t : ℝ) : ℂ :=
  LSeries (fun n : ℕ ↦ (Complex.log n / (L:ℂ))^k * f n) (1+1/(L:ℂ)+I*(t:ℂ))

def muTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := χ (n:ZMod q)*(μ n:ℂ)

/-- All-character hypothesis at polynomial (`L^K`) ranges of conductors and height,
uniform in the character for the *same* chosen order `k`. -/
def AllModes : Prop := ∀ K A : ℕ, ∃ k : ℕ, ∀ᶠ L : ℝ in atTop,
  ∀ (q : ℕ) [NeZero q], (q:ℝ)≤L^K → ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t|≤L^K →
    ‖mode (muTwist χ) k L t‖ ≤ (L^A)⁻¹

/-- Actual Fejér end-of-window interface, with a natural left endpoint. -/
def ShortNat : Prop := ∀ A : ℕ, ∃ P : ℕ, ∀ k : ℕ, ∀ᶠ x : ℕ in atTop, ∀ f : ℕ → ℂ,
  (∀ n, ‖f n‖≤1) → (∀ t : ℝ, |t|≤(Real.log x)^P → ‖mode f k (Real.log x) t‖≤((Real.log x)^P)⁻¹) →
  ∀ y : ℕ, x≤y → y≤2*x → ‖∑ n ∈ Ioc x y,f n‖ ≤ (x:ℝ)/(Real.log x)^A

/-- All the final orders of quantification: choose the mode range from the smoothing
function *before* choosing the logarithmic moment, and only then take `x→∞`. -/
theorem modes_to_nat (hM : AllModes) (hS : ShortNat) : NaturalCharacters (fun n ↦ (μ n:ℝ)) := by
  intro T A
  obtain ⟨P,hp⟩ := hS A
  obtain ⟨k,hk⟩ := hM (max T P) P
  have ht : Tendsto (fun x : ℕ ↦ Real.log (x:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hp k,ht.eventually hk,ht.eventually (eventually_ge_atTop 1)] with x hs hm hx
  intro q inst hq χ y hxy hy
  have hχ (n) : ‖muTwist χ n‖≤1 := by
    rw [muTwist,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
  have hm' := hm q (hq.trans (pow_le_pow_right₀ hx (le_max_left T P))) χ
  have h := hs (muTwist χ) hχ (fun t ht ↦ hm' t (ht.trans (pow_le_pow_right₀ hx (le_max_right T P)))) y hxy hy
  simpa only [muTwist,Complex.ofReal_intCast] using h

end
end Erdos970.RealNat11
#print axioms Erdos970.RealNat11.mobius_nat_slices
#print axioms Erdos970.RealNat11.modes_to_nat
