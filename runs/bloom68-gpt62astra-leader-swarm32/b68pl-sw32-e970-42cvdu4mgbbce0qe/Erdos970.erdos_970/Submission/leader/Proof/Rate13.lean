import Submission.Proof.Mode13

/-! # Uniform logarithmic savings from polynomially many Dirichlet modes

For each prescribed endpoint precision, the required exponent for the frequency
height and the reciprocal test strength is fixed *before* the moment order.
Thresholds and constants, but not these two exponents, may depend on the order.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Fejer13
open Finset Real Filter Topology

lemma sqrt_grid (m : ℕ) {h : ℝ} (hh : 0<h) :
    sqrt ((h⁻¹/4)^2 * (4/((m^2:ℕ):ℝ))) = 1/(2*h*(m:ℝ)) := by
  rw [Nat.cast_pow,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity),sqrt_div (by norm_num),sqrt_sq (Nat.cast_nonneg _)]
  norm_num
  ring

lemma exp_small (r : ℕ) {L : ℝ} (hL : 0 < L) : exp (-(L/2)/4) ≤ (8:ℝ)^r * (r.factorial:ℝ) / L^r := by
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < r.factorial)).mp (pow_div_factorial_le_exp (L/8) (by positivity) r)
  have E : exp (-(L/2)/4) = (exp (L/8))⁻¹ := by rw [← exp_neg]; congr 1; ring
  rw [E,le_div_iff₀ (by positivity)]
  calc
    _ = (exp (L/8))⁻¹ * ((L/8)^r*8^r) := by rw [← mul_pow]; congr 2; ring
    _ ≤ (exp (L/8))⁻¹ * ((exp (L/8)*r.factorial)*8^r) := by gcongr
    _ = _ := by field_simp

/-- A uniform polynomial figure for the required transform height and saving.
The order-dependent constant occurs only in the threshold on the input scale. -/
theorem short_scale (A : ℕ) : ∃ P : ℕ, ∀ k : ℕ, ∀ᶠ L : ℝ in atTop,
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      (∀ t : ℝ, |t| ≤ L^P → ‖logMode f k L t‖ ≤ (L^P)⁻¹) →
      ∀ u v : ℕ, 0<u → u≤v → L ≤ log u → log v ≤ L+1 →
        ‖∑ n ∈ Ioc u v, f n‖ ≤ exp L/L^A := by
  set a := A+1
  refine ⟨5*a+8,?_⟩; intro k
  let B := (8:ℝ)^(a+1)*((a+1).factorial:ℝ)
  let C := momentCost k
  let K := 10*C+4+5*C*B
  filter_upwards [eventually_ge_atTop (8:ℝ), eventually_ge_atTop (4*exp 3*K)] with L hL hLG
  intro f hf hm u v hu huv hlu hlv
  have hl : 0 < L := by linarith
  have hl1 : 1 ≤ L := by linarith
  let X := L^a
  have hx : 0<X := by dsimp [X]; positivity
  have hlx : L ≤ X := by simpa only [pow_one] using pow_le_pow_right₀ hl1 (by dsimp [a]; omega : 1 ≤ a)
  have hx' : 1≤X := hl1.trans hlx
  let M := ⌈X^2*L^3⌉₊
  have hlow : X^2*L^3 ≤ (M:ℝ) := Nat.le_ceil _
  have hx2 : 1≤X^2*L^3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx') (one_le_pow₀ hl1)
  have hmpos : 0 < M := by exact_mod_cast (zero_lt_one.trans_le (hx2.trans hlow) : 0<(M:ℝ))
  have hi : (M:ℝ) ≤ 2*(X^2*L^3) := by linarith [(Nat.ceil_lt_add_one (le_trans zero_le_one hx2) : (M:ℝ)<_)]
  have hN : ((M^2:ℕ):ℝ) ≤ 4*X^4*L^6 := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq (by ring)
  have heq : L^(5*a+8) = X^5*L^8 := by dsimp [X]; rw [pow_add,Nat.mul_comm 5,pow_mul]
  have hp : 0 < L^(5*a+8) := by positivity
  have hN' : NeZero (M^2) := ⟨pow_ne_zero _ hmpos.ne'⟩
  let E := (L^(5*a+8))⁻¹
  have hE : 0 ≤ E := inv_nonneg.mpr hp.le
  have hh : 2*(1/X) ≤ 1 := by rw [mul_one_div,div_le_one hx]; linarith
  have hz : 2*π*((M^2:ℕ):ℝ)/L^2 ≤ L^(5*a+8) := by
    rw [div_le_iff₀ (sq_pos_of_pos hl),heq]
    calc
      _ ≤ 2*4*(4*X^4*L^6) := mul_le_mul (by linarith [pi_lt_four]) hN (Nat.cast_nonneg _) (by norm_num)
      _ = (X^4*L^6)*32 := by ring
      _ ≤ (X^4*L^6)*(X*L^4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hℓ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) hL 4
        nlinarith [mul_le_mul_of_nonneg_right hx' (pow_nonneg hl.le 4)]
      _ = _ := by ring
  have hb := short_finite (N:=M^2) f hf k (by linarith : 4≤L) (one_div_pos.mpr hx) hh hE
    (fun t ht => hm t (ht.trans hz)) u v hu huv hlu hlv
  have hB : 0≤B := by dsimp [B]; positivity
  have hC : 0≤C := (Cpos k).le
  have h1 : momentCost k*(1+2*L)*sqrt ((((1/X/L^2)⁻¹/4)^2)*(4/((M^2:ℕ):ℝ))) ≤ 2*C/X := by
    rw [sqrt_grid _ (by positivity)]
    have hm' : 0<(M:ℝ) := by exact_mod_cast hmpos
    have eq : (momentCost k*(1+2*L))*(1/(2*(1/X/L^2)*(M:ℝ))) = C*((1+2*L)*X*L^2/(2*(M:ℝ))) := by
      dsimp only [C]; field_simp
    rw [eq,show 2*C/X=C*(2/X) by ring]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [div_le_div_iff₀ (by positivity) hx]
    calc _ = (1+2*L)*X^2*L^2 := by ring
         _ ≤ (4*L)*X^2*L^2 := by gcongr; linarith
         _ = 4*(X^2*L^3) := by ring
         _ ≤ _ := by linarith
  have h2 : ((M^2:ℕ):ℝ)*E ≤ 4/X := by
    dsimp only [E]; rw [← div_eq_mul_inv,heq,div_le_div_iff₀ (by positivity) hx]
    calc _ ≤ (4*X^4*L^6)*X := mul_le_mul_of_nonneg_right hN hx.le
         _ = (4*X^5)*L^6 := by ring
         _ ≤ (4*X^5)*L^8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide : 6≤8)) (by positivity)
         _ = _ := by ring
  have ht : exp (-(L/2)/4) ≤ B/(X*L) := by simpa only [X,B,pow_succ] using exp_small (a+1) hl
  have h3 : C*exp (-(L/2)/4)*(1+2*L) ≤ 3*C*B/X := by
    calc _ ≤ C*(B/(X*L))*(3*L) := by gcongr; linarith
         _ = _ := by field_simp
  have hd : exp (1/X-L) ≤ exp (-(L/2)/4) := exp_le_exp.mpr (by linarith [(div_le_one hx).mpr hx'])
  have h4 : 2*(C*(4*(1/X)+exp (1/X-L))) ≤ 2*C*(4+B)/X := by
    have hB' : B/(X*L) ≤ B/X := div_le_div_of_nonneg_left hB hx (by nlinarith [mul_le_mul_of_nonneg_left hl1 hx.le])
    have he' := hd.trans (ht.trans hB')
    calc _ ≤ 2*(C*(4*(1/X)+B/X)) := by gcongr
         _ = _ := by ring
  have herr : dyadError k (M^2) L (1/X) E ≤ K/X := by
    unfold dyadError
    calc _ ≤ (2*C/X+4/X)+(3*C*B/X)+2*C*(4+B)/X := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
         _ = _ := by dsimp only [K]; ring
  apply hb.trans ((mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 4*exp 3*exp L)).trans ?_)
  dsimp only [X,a]
  rw [pow_succ]
  calc _ = (4*exp 3*K)*(exp L/L^A/L) := by ring
       _ ≤ L*(exp L/L^A/L) := mul_le_mul_of_nonneg_right hLG (by positivity)
       _ = _ := by field_simp

/-- Natural-endpoint interface for arbitrary dyadic intervals anchored at `x`.
Applies in particular to a character times the Möbius function. -/
theorem short_nat (A : ℕ) : ∃ P : ℕ, ∀ k : ℕ, ∀ᶠ x : ℕ in atTop,
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      (∀ t : ℝ, |t| ≤ (log x)^P → ‖logMode f k (log x) t‖ ≤ ((log x)^P)⁻¹) →
      ∀ y : ℕ, x≤y → y≤2*x → ‖∑ n ∈ Ioc x y, f n‖ ≤ (x:ℝ)/(log x)^A := by
  obtain ⟨P,hP⟩ := short_scale A
  refine ⟨P,fun k => ?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (hP k),
    eventually_ge_atTop (1:ℕ)] with x hx hx1
  intro f hf hm y hxy hy
  have hx' : 0<(x:ℝ) := by exact_mod_cast hx1
  have hh : log y ≤ log x+1 := by
    have hy' := log_le_log (by exact_mod_cast (hx1.trans hxy : 1≤y) : 0<(y:ℝ)) (Nat.cast_le.mpr hy)
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hx'.ne'] at hy'
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  simpa only [Function.comp_apply,exp_log hx'] using hx f hf hm x y hx1 hxy le_rfl hh

end Fejer13
