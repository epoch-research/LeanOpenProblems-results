import Mathlib

/-!
# Additive phases on idempotents

For positive `m` the solutions of `r² = r` modulo `m` parametrize the ways of
splitting its prime powers between two coprime factors. A simple prime divisor
of `m` contributes a two-term sum, whose phase involves the inverse of `m/p`.
-/

noncomputable section
open Finset
open scoped ArithmeticFunction.sigma

namespace Erdos975

variable {m p q : ℕ}

private def idems (m : ℕ) [NeZero m] :=
  (univ : Finset (ZMod m)).filter (fun x => x*x = x)

/-- The additive Fourier coefficient of the set of idempotents. -/
def idSum (m : ℕ) (h : ℤ) : ℂ :=
  if hm : m ≠ 0 then
    let : NeZero m := ⟨hm⟩
    ∑ x ∈ idems m, ZMod.stdAddChar (x * (h : ZMod m))
  else 0

private lemma idSum_eq (m : ℕ) [NeZero m] (h : ℤ) :
    idSum m h = ∑ x ∈ idems m, ZMod.stdAddChar (x * (h : ZMod m)) := by
  simp only [idSum, dif_pos (NeZero.ne m)]

private lemma idem_gcd [NeZero m] {x y : ZMod m} (hx : x*x = x)
    (h : x.val.gcd m = y.val.gcd m) : x * y = y := by
  have hd : x ∣ y := by
    have h' := Nat.gcd_dvd_left y.val m
    rw [← h] at h'
    have hd' := Nat.cast_dvd_cast (α := ZMod m) h'
    rw [ZMod.natCast_zmod_val, ← ZMod.mul_inv_eq_gcd] at hd'
    exact (dvd_mul_right x x⁻¹).trans hd'
  obtain ⟨u, rfl⟩ := hd
  rw [← mul_assoc, hx]

private lemma idems_card (m : ℕ) [NeZero m] : #(idems m) ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply]
  have hi : Set.InjOn (fun x : ZMod m => x.val.gcd m) ↑(idems m) := by
    intro x hx y hy h
    have he := idem_gcd (mem_filter.mp hx).2 h
    rw [← he, mul_comm, idem_gcd (mem_filter.mp hy).2 h.symm]
  rw [← card_image_of_injOn hi]
  refine card_le_card (image_subset_iff.mpr fun x _ => ?_)
  exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,NeZero.ne m⟩

lemma idSum_le (m : ℕ) (h : ℤ) : ‖idSum m h‖ ≤ σ 0 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [idSum]
  let : NeZero m := ⟨hm⟩
  rw [idSum_eq]
  refine (norm_sum_le _ _).trans ?_
  simpa only [AddChar.norm_apply,sum_const,nsmul_eq_mul,mul_one] using!
    Nat.cast_le (α := ℝ) |>.mpr (idems_card m)

private lemma char_scale (p q : ℕ) [NeZero p] [NeZero q] [NeZero m] (x : ZMod p) (hm : m = p*q) :
    ZMod.stdAddChar ((q : ZMod m) * (x.val : ZMod m)) = ZMod.stdAddChar x := by
  subst m
  have hz := ZMod.stdAddChar_coe (N := p*q) ((q:ℤ)*x.val)
  have hx := ZMod.stdAddChar_coe (N := p) (x.val : ℤ)
  push_cast at hz hx
  rw [ZMod.natCast_zmod_val] at hx
  rw [hz,hx]
  congr 1
  have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp

private lemma char_crt [NeZero p] [NeZero q] (hc : p.Coprime q)
    (z : ZMod (p*q)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar (((ZMod.chineseRemainder hc) z).1 * (q : ZMod p)⁻¹) *
      ZMod.stdAddChar (((ZMod.chineseRemainder hc) z).2 * (p : ZMod q)⁻¹) := by
  let e := ZMod.chineseRemainder hc
  let x := (e z).1 * (q : ZMod p)⁻¹
  let y := (e z).2 * (p : ZMod q)⁻¹
  have he : z = q * (x.val : ZMod (p*q)) + p * y.val := by
    apply e.injective
    simp only [map_add,map_mul,map_natCast]
    ext <;> simp [x,y,mul_left_comm (q : ZMod p),mul_left_comm (p : ZMod q),
      ZMod.coe_mul_inv_eq_one _ hc,ZMod.coe_mul_inv_eq_one _ hc.symm]
  change _ = ZMod.stdAddChar x * ZMod.stdAddChar y
  rw [he,AddChar.map_add_eq_mul,char_scale p q x rfl,char_scale q p y (Nat.mul_comm _ _)]

private lemma idSum_mul [NeZero p] [NeZero q] (hc : p.Coprime q) (h : ℤ) :
    idSum (p*q) h = idSum p (h * ((q : ZMod p)⁻¹).val) *
      idSum q (h * ((p : ZMod q)⁻¹).val) := by
  simp only [idSum_eq,idems,sum_filter]
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  let e := ZMod.chineseRemainder hc
  refine Fintype.sum_equiv e.toEquiv _ _ fun z => ?_
  have he : z*z = z ↔ (e z).1*(e z).1 = (e z).1 ∧ (e z).2*(e z).2 = (e z).2 := by
    rw [← e.injective.eq_iff,map_mul,Prod.ext_iff]
    rfl
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, he]
  rw [char_crt hc, map_mul (ZMod.chineseRemainder hc), map_intCast (ZMod.chineseRemainder hc)]
  simp only [Int.cast_mul, Int.cast_natCast,ZMod.natCast_zmod_val,Prod.fst_mul,Prod.snd_mul,
    Prod.fst_intCast,Prod.snd_intCast, mul_assoc]
  split_ifs <;> simp [e] <;> tauto

private lemma idSum_prime [Fact p.Prime] (h : ℤ) :
    idSum p h = 1 + ZMod.stdAddChar (h : ZMod p) := by
  have he : idems p = {0,1} := by
    ext x
    simp only [idems, mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    rw [← sub_eq_zero, show x*x-x=x*(x-1) by ring, mul_eq_zero, sub_eq_zero]
  rw [idSum_eq,he,sum_pair (zero_ne_one' (ZMod p)),zero_mul,one_mul,AddChar.map_zero_eq_one]

/-- A majorant for the modulus of the normalized two-term sum. The weight
is one for a vanishing argument or for a prime occurring with multiplicity. -/
def bump (p : ℕ) [NeZero p] (x : ZMod p) : ℝ :=
  3 / 4 + (ZMod.stdAddChar x).re / 4

lemma bump_mem (p : ℕ) [NeZero p] (x : ZMod p) : bump p x ∈ Set.Icc (0:ℝ) 1 := by
  have h := (Complex.abs_re_le_norm (ZMod.stdAddChar x)).trans_eq (AddChar.norm_apply ..)
  rw [abs_le] at h
  unfold bump
  constructor <;> linarith

private lemma norm_le_bump (p : ℕ) [NeZero p] (x : ZMod p) :
    ‖1 + ZMod.stdAddChar x‖ ≤ 2 * bump p x := by
  have h : ‖1 + ZMod.stdAddChar x‖ ^ 2 = 2 + 2 * (ZMod.stdAddChar x).re := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,Complex.normSq_eq_norm_sq,
      AddChar.norm_apply,one_mul,Complex.conj_re]
    ring
  unfold bump
  nlinarith [sq_nonneg (‖1 + ZMod.stdAddChar x‖ - 2)]

def liftWeight (p : ℕ) (m h : ℤ) : ℝ :=
  if hp : p.Prime then
    let : Fact p.Prime := ⟨hp⟩
    bump p ((((m / p : ℤ) : ZMod p)⁻¹) * (h : ZMod p))
  else 1

lemma liftWeight_eq (hp : p.Prime) (m h : ℤ) :
    liftWeight p m h = @bump p ⟨hp.ne_zero⟩ ((((m / p : ℤ) : ZMod p)⁻¹) * (h : ZMod p)) := by
  simp only [liftWeight, dif_pos hp]

lemma liftWeight_mem (p : ℕ) (m h : ℤ) : liftWeight p m h ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hp : p.Prime
  · rw [liftWeight_eq hp]
    let : NeZero p := ⟨hp.ne_zero⟩
    exact bump_mem ..
  simp [liftWeight, hp]

private lemma liftWeight_sq (hp : p.Prime) (hs : p^2 ∣ m) (h : ℤ) :
    liftWeight p m h = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,rfl⟩ := hs
  rw [liftWeight_eq hp, sq, mul_assoc, Nat.cast_mul,Int.mul_ediv_cancel_left _
    (Int.natCast_ne_zero.mpr hp.ne_zero),Nat.cast_mul]
  simp [bump]
  norm_num

private lemma idSum_factor (hp : p.Prime) (hc : p.Coprime m) (hm : m ≠ 0) (h : ℤ) :
    ‖idSum (p*m) h‖ ≤ (2 * liftWeight p (p*m : ℕ) h) *
      ‖idSum m (h * ((p : ZMod m)⁻¹).val)‖ := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero m := ⟨hm⟩
  rw [idSum_mul hc, norm_mul, idSum_prime,liftWeight_eq hp,Nat.cast_mul,
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne_zero),
    Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_natCast,mul_comm (h : ZMod p)]
  exact mul_le_mul_of_nonneg_right (norm_le_bump ..) (norm_nonneg _)

private lemma liftWeight_mul (hq : q.Prime) (hqm : q ∣ m) (hm : m ≠ 0)
    (hc : p.Coprime m) (h : ℤ) :
    liftWeight q (p*m : ℕ) h = liftWeight q m (h * ((p : ZMod m)⁻¹).val) := by
  let : NeZero m := ⟨hm⟩
  let : Fact q.Prime := ⟨hq⟩
  have he : ((((p : ZMod m)⁻¹).val : ℕ) : ZMod q) = (p : ZMod q)⁻¹ := by
    have hu := congrArg (ZMod.castHom hqm (ZMod q)) (ZMod.mul_val_inv hc)
    rw [map_mul,map_natCast,map_natCast,map_one] at hu
    exact (ZMod.inv_eq_of_mul_eq_one _ _ _ hu).symm
  have hdv : (q : ℤ) ∣ m := Int.ofNat_dvd.mpr hqm
  rw [liftWeight_eq hq,liftWeight_eq hq,Nat.cast_mul,
    Int.mul_ediv_assoc _ hdv,Int.cast_mul,Int.cast_natCast,Int.cast_mul,
    Int.cast_natCast,he,mul_inv_rev]
  ring_nf

/-- An estimate using any selection of prime factors of `m`. -/
theorem idSum_bound (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ p ∣ m) (h : ℤ) :
    ‖idSum m h‖ ≤ σ 0 m * ∏ p ∈ S, liftWeight p m h := by
  induction S using Finset.induction_on generalizing m h with
  | empty => simpa using idSum_le m h
  | @insert p S hpS ih =>
    obtain ⟨hp,hpm⟩ := hs p (mem_insert_self ..)
    have hS (q) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    rw [prod_insert hpS]
    by_cases h₂ : p^2 ∣ m
    · rw [liftWeight_sq hp h₂,one_mul]
      exact ih hS h
    obtain ⟨a, rfl⟩ := hpm
    have hc : p.Coprime a := hp.coprime_iff_not_dvd.mpr fun ha =>
      h₂ (by rw [sq]; exact Nat.mul_dvd_mul_left p ha)
    have ha : a ≠ 0 := fun he => h₂ (by simp [he])
    have hS' : ∀ q ∈ S, q.Prime ∧ q ∣ a := by
      intro q hq
      obtain ⟨h₀,h₁⟩ := hS q hq
      refine ⟨h₀,(h₀.dvd_mul.mp h₁).resolve_left fun h => hpS ?_⟩
      rwa [← (Nat.prime_dvd_prime_iff_eq h₀ hp).mp h]
    have hi := ih hS' (h * ((p : ZMod a)⁻¹).val)
    have he : (∏ q ∈ S, liftWeight q (p*a : ℕ) h) =
        ∏ q ∈ S, liftWeight q a (h * ((p : ZMod a)⁻¹).val) := by
      exact prod_congr rfl fun q hq => liftWeight_mul (hS' q hq).1 (hS' q hq).2 ha hc h
    refine (idSum_factor hp hc ha h).trans ?_
    refine (mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num)
      (liftWeight_mem _ _ _).1)).trans_eq ?_
    rw [he,ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply,
      hc.card_divisors_mul, ← pow_one p, Nat.divisors_prime_pow hp, card_map, card_range, pow_one]
    push_cast
    ring

end Erdos975
