import Submission.Proof.SmallAP128Pairs
import Submission.Proof.SmallAP128Uniform

/-! Ordinary, unconditionally centered class and prime-pair sums on exponent
bands. Uniform over EVERY level, not merely except for a bad conductor.
The two-prime gain applies to Cartesian products, not a thin diagonal strip. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter DirichletCharacter
open scoped Classical
noncomputable section

private theorem rest {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) {B : ℝ} (bp : 0 ≤ B) (h : ∀ χ, χ≠1 → ‖f χ‖ ≤ B) : ‖(∑ χ,f χ)-f 1‖  ≤  q.totient*B := by
  rw [Fintype.sum_eq_add_sum_compl 1,add_sub_cancel_left]; have s := norm_sum_le_of_le ({1}ᶜ : Finset (DirichletCharacter ℂ q)) (n:=fun _ => B) fun χ hc => h χ (by simpa using hc)
  apply s.trans; rw [sum_const,nsmul_eq_mul]; apply mul_le_mul_of_nonneg_right _ bp; apply Nat.cast_le.mpr; rw [←card_eq_totient_of_hasEnoughRootsOfUnity ℂ q,Nat.card_eq_fintype_card]; exact card_le_univ _

private theorem one_ortho {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (l u : ℕ) :
    (q.totient:ℂ)*(mass (classBand a l u):ℂ)=∑ χ : DirichletCharacter ℂ q, χ a⁻¹*transform χ (primeBand l u) := by
  simp only [transform,Complex.real_smul,mul_sum]; rw [sum_comm]; simp only [mass,classBand,primeBand,sum_filter,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [show ∀ χ : DirichletCharacter ℂ q, χ a⁻¹*((logWeight p:ℂ)*χ p)=(logWeight p:ℂ)*(χ a⁻¹*χ p) by intro χ; ring,←mul_sum,sum_char_inv_mul_char_eq ℂ ha]
  by_cases e : (p:ZMod q)=a
  · simp [e,mul_comm]
  · simp [e,Ne.symm e]

/-- For one and two ordinary factors the class errors, with φ(q) multiplying
the measured mass, are BOTH `O_ε(φ(q) q^ε)` for the same constant and all
cutoffs. The two-factor main is of degree two, not one, in log N. -/
theorem joint_band_growth {ε : ℝ} (ep : 0 < ε) : ∃ K > (0:ℝ), ∀ q : ℕ, ∀ [NeZero q], ∀ a : ZMod q, IsUnit a → ∀ l u j k : ℕ, q ≤ l → q ≤ j → l ≤ u → j ≤ k →
    let S := primeBand l u; let T := primeBand j k
    |(q.totient:ℝ)*mass (classBand a l u)-mass S|  ≤  K*q.totient*(q:ℝ)^ε ∧
    |(q.totient:ℝ)*pairMass a S T-mass S*mass T|  ≤  K*q.totient*(q:ℝ)^ε := by
  obtain ⟨C,cp,h⟩ := twist_growth (half_pos ep); let K := (1+2*C)^2
  refine ⟨K,by dsimp [K]; positivity,?_⟩; intro q iq a ha l u j k ql qj lu jk
  let S := primeBand l u; let T := primeBand j k; let B := 2*C*(q:ℝ)^(ε/2)
  have bp : 0 ≤ B := by dsimp [B]; positivity
  have raw {l u : ℕ} (lu : l ≤ u) (c : DirichletCharacter ℂ q) (nt : c≠1) : ‖transform c (primeBand l u)‖ ≤ B := by
    rw [band_transform c lu]; apply (norm_sub_le ..).trans; dsimp only [B]; linarith only [h q c nt l,h q c nt u]
  have au : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a,(ZMod.inv_mul_of_unit a ha).symm⟩
  have z := one_ortho ha l u; have P₁ := principal_transform S (fun p hp => primeBand_units ql hp); have P₂ := principal_transform T (fun p hp => primeBand_units qj hp)
  have c₁ := rest (fun c : DirichletCharacter ℂ q => c a⁻¹*transform c S) bp (fun c nt => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (c.norm_le_one _)).trans (raw lu c nt))
  have c₂ := rest (fun c : DirichletCharacter ℂ q => c a⁻¹*transform c S*transform c T) (sq_nonneg B) (fun c nt => by rw [norm_mul,norm_mul,sq]; exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (c.norm_le_one _)).trans (raw lu c nt)) (raw jk c nt) (norm_nonneg _) bp)
  rw [←z,MulChar.one_apply au,P₁,one_mul] at c₁; rw [←pair_projection S T ha,MulChar.one_apply au,one_mul,P₁,P₂] at c₂
  rw [←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at c₁
  rw [←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at c₂
  have qr := Nat.cast_pos (α:=ℝ).mpr (NeZero.pos q); have q1 := Nat.one_le_cast (α:=ℝ).mpr (NeZero.pos q)
  have b₁ : B ≤ K*(q:ℝ)^ε := mul_le_mul (by dsimp [K]; nlinarith only [cp,sq_nonneg C]) (rpow_le_rpow_of_exponent_le q1 (by linarith only [ep])) (by positivity) (by dsimp [K]; positivity)
  have b₂ : B^2 ≤ K*(q:ℝ)^ε := by dsimp only [B]; rw [mul_pow,←rpow_mul_natCast qr.le,show ε/2*(2:ℕ)=ε by push_cast; ring]; gcongr; dsimp [K]; nlinarith only [cp]
  dsimp only; exact ⟨c₁.trans ((mul_le_mul_of_nonneg_left b₁ (Nat.cast_nonneg _)).trans_eq (by ring)),c₂.trans ((mul_le_mul_of_nonneg_left b₂ (Nat.cast_nonneg _)).trans_eq (by ring))⟩

/-- Varying modulus, with small-o error relative to `L^2`, `L=log N`.
The axes may be chosen after the modulus. When their log widths are each
at least a fixed positive multiple of L, ordinary Mertens supplies a main
of order `L^2`; numerical strips of log width `O(1)` do not qualify. -/
theorem pair_band_uniform {a δ : ℝ} (ap : 0 < a) (atwo : a < 2) (dp : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ L^a → ∀ b : ZMod q, IsUnit b → ∀ l u j k : ℕ, q ≤ l → q ≤ j → l ≤ u → j ≤ k →
      let S := primeBand l u; let T := primeBand j k
      |(q.totient:ℝ)*pairMass b S T-mass S*mass T| < δ*L^2 := by
  let e := (2-a)/(2*a); have ep : 0 < e := div_pos (sub_pos.mpr atwo) (by positivity)
  have gap : 0 < 2-(a+a*e) := by dsimp [e]; field_simp; linarith only [atwo,ap]
  obtain ⟨K,kp,h⟩ := joint_band_growth ep
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop gap).eventually_gt_atTop (K/δ)] with L big savings
  intro q iq qr b hb l u j k ql qj lu jk; have m := (h q b hb l u j k ql qj lu jk).2
  have lp := zero_lt_one.trans big; have phi : (q.totient:ℝ) ≤ L^a := (Nat.cast_le.mpr (Nat.totient_le _)).trans qr
  have B : K*q.totient*(q:ℝ)^e ≤ K*L^(a+a*e) := by rw [rpow_add lp, rpow_mul lp.le a e,←mul_assoc]; gcongr
  apply m.trans_lt (B.trans_lt ?_); rw [rpow_sub lp,rpow_two,div_lt_div_iff₀ dp (rpow_pos_of_pos lp _)] at savings; linarith only [savings]

end
end Erdos970.Research.SmallAP128
