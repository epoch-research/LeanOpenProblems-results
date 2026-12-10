import FormalConjecturesUtil
import Submission.Proof.Rate13

/-! # From absolute character sums to unit progressions after divisor rescaling -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Fiscal11
noncomputable section
open Finset Complex Filter
open scoped ArithmeticFunction.Moebius

/-- Orthogonality for arbitrary tagged lists with complex coefficients; the modulus
and character group need no hypotheses beyond nonzero modulus. -/
theorem progression_eq {q : ℕ} [NeZero q] {α : Type*} (S : Finset α)
    (tag : α → ZMod q) (w : α → ℂ) {a : ZMod q} (ha : IsUnit a) :
    (q.totient:ℂ)*(∑ i ∈ S with tag i=a, w i) =
       ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * ∑ i ∈ S, χ (tag i) * w i := by
  classical
  rw [sum_filter,mul_sum]
  calc _ = ∑ i ∈ S, (if a=tag i then (q.totient:ℂ) else 0)*w i := by
         apply sum_congr rfl; intro i hi; by_cases h : a = tag i <;> simp [h,eq_comm]
       _ = ∑ i ∈ S, ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (tag i) * w i := by
         apply sum_congr rfl; intro i hi
         rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
       _ = _ := by rw [sum_comm]; simp only [mul_sum,mul_assoc]

/-- An absolute upper bound for each character twist implies *the same* absolute
bound in a unit progression (not divided by `φ q` again). -/
theorem progression_bound {q : ℕ} [NeZero q] {α : Type*} (S : Finset α)
    (tag : α → ZMod q) (w : α → ℂ) {a : ZMod q} (ha : IsUnit a) {E : ℝ}
    (hE : ∀ χ : DirichletCharacter ℂ q, ‖∑ i ∈ S, χ (tag i)*w i‖≤E) :
    ‖∑ i ∈ S with tag i=a, w i‖≤E := by
  classical
  have hq : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  apply (mul_le_mul_iff_right₀ hq).1
  calc _ = ‖(q.totient:ℂ)*(∑ i ∈ S with tag i=a, w i)‖ := by rw [norm_mul,Complex.norm_natCast]
       _ = _ := congrArg norm (progression_eq _ _ _ ha)
       _ ≤ ∑ _χ : DirichletCharacter ℂ q, E := (norm_sum_le _ _).trans <| sum_le_sum fun χ _ ↦ by
         rw [norm_mul]
         exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hE _)
       _ = _ := by simp [hcard]

/-- A clipped interval of *natural indices* with real endpoints. This represents
`x<n≤y` at all `0≤x≤y` without divisibility assumptions on the endpoints. -/
def indices (x y : ℝ) : Finset ℕ := Ioc ⌊x⌋₊ ⌊y⌋₊

/-- The uniform absolute all-log-power short-interval bound for character twists.
No gain in the interval length below the ambient dyad is assumed here. -/
def CharacterWindows (f : ℕ → ℝ) : Prop :=
  ∀ T A : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(Real.log X)^T →
    ∀ χ : DirichletCharacter ℂ q, ∀ x y : ℝ, X≤x → x≤y → y≤2*X →
      ‖∑ n ∈ indices x y, χ (n:ZMod q)*(f n:ℂ)‖ ≤ X / (Real.log X)^A

/-- Corresponding output in a single prescribed unit progression. -/
def UnitWindows (f : ℕ → ℝ) : Prop :=
  ∀ T A : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(Real.log X)^T →
    ∀ a : ZMod q, IsUnit a → ∀ x y : ℝ, X≤x → x≤y → y≤2*X →
      |∑ n ∈ indices x y with ((n:ℕ):ZMod q)=a, f n| ≤ X / (Real.log X)^A

/-- Finite orthogonality for a varying conductor costs no additional log powers
when the input is an absolute bound uniform over *every* character. -/
theorem CharacterWindows.unitWindows {f : ℕ → ℝ} (h : CharacterWindows f) : UnitWindows f := by
  intro T A
  filter_upwards [h T A] with X hx
  intro q inst hq a ha x y hX hxy hy
  have hh := progression_bound (indices x y) (fun n : ℕ ↦ (n:ZMod q)) (fun n ↦ (f n:ℂ)) ha
    (fun χ ↦ hx q hq χ x y hX hxy hy)
  simpa only [←ofReal_sum,Complex.norm_real, Real.norm_eq_abs] using hh

/-- Rescale the conductor and error budgets by any *fixed* power loss in the
logarithm, as occurs when a divisor up to `x exp(-log(Y)^δ)` is frozen. -/
theorem UnitWindows.of_logLoss {f : ℕ → ℝ} (h : UnitWindows f) {M : ℕ} (hM : 0<M)
    (T A : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ)≤L^T → ∀ X x y : ℝ,
      0<X → 1≤Real.log X → L≤(Real.log X)^M → X≤x → x≤y → y≤2*X →
      ∀ a : ZMod q, IsUnit a → |∑ n ∈ indices x y with ((n:ℕ):ZMod q)=a, f n| ≤ X/L^A := by
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 (h (M*T) (M*A))
  let X₁ := max 2 X₀
  have h₁ : 0<X₁ := (by have h2 : (2:ℝ)≤X₁ := le_max_left ..; linarith)
  filter_upwards [eventually_ge_atTop ((Real.log X₁)^M),eventually_ge_atTop (1:ℝ)] with L hL hL1
  intro q inst hq X x y hX hlog hmul hx hxy hy a ha
  have hle := le_of_pow_le_pow_left₀ hM.ne' (by linarith : 0≤Real.log X) (hL.trans hmul)
  have hX₁ : X₁≤X := (Real.log_le_log_iff h₁ hX).mp hle
  have hpow (t : ℕ) : L^t≤(Real.log X)^(M*t) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hmul t
  have hA := hX₀ X ((le_max_right ..).trans hX₁) q (hq.trans <| hpow T) a ha x y hx hxy hy
  apply hA.trans
  exact div_le_div_of_nonneg_left hX.le (by positivity) (hpow A)

/-- A subinterval contained in a large dyad costs the shortening `L^F`, and a
per-unit-AP relative normalisation costs at most another `L^T`. -/
private theorem relative_scale {L X b q U : ℝ} (hL : 0<L) (hb : 0<b) (hq : 0<q) (hU : 0≤U)
    (F T A : ℕ) (hqx : q≤L^T) (hux : X≤U*L^F) :
    (X/b)/L^(F+T+A)≤ (U/(q*L^A))/b := by
  have hg : X*q≤(U*L^F)*L^T := mul_le_mul hux hqx hq.le (by positivity)
  have hgg := mul_le_mul_of_nonneg_right hg (pow_nonneg hL.le A)
  field_simp [ne_of_gt hb,ne_of_gt hL,ne_of_gt hq]
  simp only [pow_add]; linarith

/-- After freezing an arbitrary positive natural divisor `b`, expenditure of `M`
log-power units per ambient log-power gives the *relative* unit-AP bound
`(U/(q L^A))/b` on the genuine floor-divided intervals. `U` may majorize the actual
length of the window; no erroneous `1/φ(q)` is obtained for free. -/
theorem UnitWindows.divided {f : ℕ → ℝ} (h : UnitWindows f) {M : ℕ} (hM : 0<M)
    (F T A : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ)≤L^T →
      ∀ (X x y b : ℕ) (U : ℝ), 0<X → X≤x → x≤y → y≤2*X → 0<b → 0≤U → (X:ℝ)≤U*L^F →
      1≤Real.log ((X:ℝ)/b) → L≤(Real.log ((X:ℝ)/b))^M →
      ∀ r : ZMod q, IsUnit r →
        |∑ n ∈ Ioc (x/b) (y/b) with ((n:ℕ):ZMod q)=r, f n| ≤ (U/((q:ℝ)*L^A))/(b:ℝ) := by
  filter_upwards [h.of_logLoss hM T (F+T+A),eventually_gt_atTop (0:ℝ)] with L h hL
  intro q inst hq X x y b U hX hx hxy hy hb hU hux hlog hl r hr
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hX' : 0<(X:ℝ) := by exact_mod_cast hX
  have hq' : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hcut := h q hq ((X:ℝ)/b) ((x:ℝ)/b) ((y:ℝ)/b) (div_pos hX' hb') hlog hl
    ((div_le_div_iff_of_pos_right hb').mpr (by exact_mod_cast hx))
    ((div_le_div_iff_of_pos_right hb').mpr (by exact_mod_cast hxy))
    (by rw [←mul_div_assoc]; exact (div_le_div_iff_of_pos_right hb').mpr (by exact_mod_cast hy)) r hr
  have hxdiv : indices ((x:ℝ)/b) ((y:ℝ)/b) = Ioc (x/b) (y/b) := by simp [indices,Nat.floor_div_natCast]
  rw [hxdiv] at hcut
  exact hcut.trans (relative_scale hL hb' hq' hU F T A hq hux)

/-- Easy criterion supplying the log-loss hypothesis of `UnitWindows.divided`. -/
theorem logLoss_of_exp {L X b : ℝ} (hL : 1≤L) (hb : 0<b) {M : ℕ} (hM : 0<M)
    (h : b*Real.exp (L^(1/(M:ℝ))) ≤ X) :
    1≤Real.log (X/b) ∧ L≤(Real.log (X/b))^M := by
  have hL0 : 0<L := by linarith
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hXb : 0<X/b := by have hX := (mul_pos hb (Real.exp_pos _)).trans_le h; positivity
  have hB : L^(1/(M:ℝ))≤Real.log (X/b) := (Real.le_log_iff_exp_le hXb).mpr ((le_div_iff₀ hb).mpr (by simpa only [mul_comm] using h))
  have h1 : 1≤L^(1/(M:ℝ)) := Real.one_le_rpow hL (by positivity)
  refine ⟨h1.trans hB,?_⟩
  have := pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) hB M
  rwa [←Real.rpow_mul_natCast hL0.le,one_div,inv_mul_cancel₀ hM'.ne',Real.rpow_one] at this

/-- Version allowing the parameter `L=log X`, a constant depending on both powers,
and a bound only for anchored prefixes of the dyadic window. This is convenient
for interval test functions in log coordinates; two prefixes suffice. -/
def LogPrefixes (f : ℕ → ℝ) : Prop := ∀ T A : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ᶠ L : ℝ in atTop,
  ∀ (q : ℕ) [NeZero q], (q:ℝ)≤L^T → ∀ χ : DirichletCharacter ℂ q, ∀ y : ℝ,
    Real.exp L≤y → y≤2*Real.exp L →
    ‖∑ n ∈ indices (Real.exp L) y, χ (n:ZMod q)*(f n:ℂ)‖ ≤ C * Real.exp L / L^A

/-- Switching from the log-size to the size and removing the implicit constant
by spending exactly one further log power. -/
theorem LogPrefixes.characterWindows {f : ℕ → ℝ} (h : LogPrefixes f) : CharacterWindows f := by
  intro T A
  obtain ⟨C,hC,he⟩ := h T (A+1)
  have hh := Real.tendsto_log_atTop.eventually he
  filter_upwards [hh,eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*C+1))] with X h hX hlog
  rw [Real.exp_log hX] at h
  intro q inst hq χ x y hxl hxy hy
  have h₁ := h q hq χ x hxl (hxy.trans hy)
  have h₂ := h q hq χ y (hxl.trans hxy) hy
  let g (n : ℕ) := χ (n:ZMod q)*(f n:ℂ)
  have hjoin : (∑ n ∈ indices X x, g n) + ∑ n ∈ indices x y,g n = ∑ n ∈ indices X y,g n := by
    apply sum_Ioc_consecutive _ (Nat.floor_le_floor hxl) (Nat.floor_le_floor hxy)
  have heq : ∑ n ∈ indices x y, g n = (∑ n ∈ indices X y,g n) - ∑ n ∈ indices X x,g n := by rw [←hjoin,add_sub_cancel_left]
  change ‖∑ n ∈ indices x y,g n‖≤_
  rw [heq]
  have hL0 : 0<Real.log X := by linarith
  apply (norm_sub_le ..).trans
  calc _ ≤ C*X/(Real.log X)^(A+1)+ C*X/(Real.log X)^(A+1) := add_le_add h₂ h₁
       _ ≤ _ := by
         rw [pow_succ,←add_div,div_le_div_iff₀ (by positivity) (by positivity)]
         have hX' : 2*C≤Real.log X := by linarith
         have hT := mul_le_mul_of_nonneg_right hX' (show 0≤X*(Real.log X)^A by positivity)
         linarith

/-- The fully loss-accounted conclusion from character prefixes, for the ordinary
(real) Möbius function on the exact floor-divided subinterval needed for convolution. -/
theorem moebius_slices (h : LogPrefixes (fun n ↦ (μ n:ℝ))) (F T A : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ)≤L^T → ∀ X x y b : ℕ, ∀ U : ℝ,
      0<X → X≤x → x≤y → y≤2*X → 0<b → 0≤U → (X:ℝ)≤U*L^F →
      (b:ℝ)*Real.exp (L^(1/10:ℝ))≤(X:ℝ) → ∀ a : ZMod q, IsUnit a →
      |∑ n ∈ Ioc (x/b) (y/b) with ((n:ℕ):ZMod q)=a, (μ n:ℝ)| ≤ (U/((q:ℝ)*L^A))/(b:ℝ) := by
  filter_upwards [h.characterWindows.unitWindows.divided (M:=10) (by decide) F T A,eventually_ge_atTop (1:ℝ)] with L h hL
  intro q inst hq X x y b U hX hx hxy hy hb hU hux hsep r hr
  have hc := logLoss_of_exp (M:=10) hL (by exact_mod_cast hb : 0<(b:ℝ)) (by decide) (by norm_num at hsep ⊢; exact hsep)
  exact h q hq X x y b U hX hx hxy hy hb hU hux hc.1 hc.2 r hr

end
end Erdos970.Fiscal11
#print axioms Erdos970.Fiscal11.moebius_slices
