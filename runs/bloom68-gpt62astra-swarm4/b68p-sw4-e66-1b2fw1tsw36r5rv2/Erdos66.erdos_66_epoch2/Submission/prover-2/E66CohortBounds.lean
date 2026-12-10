import Submission.E66CohortNative

/-! Physical-width consequences of the frozen stage choices. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort
open E66Layout E66SlopeIDs Filter E66DynamicSigns
namespace Factory
variable {q : Requests} (F : Factory q)

theorem signed_root (e : Link) (t : ℕ) :
    let v := F.spec e.bits
    let i := F.ix e.bits (row e) t
    let r := (F.palette e.bits).root (v.flatten i)
    r ≠ 0 ∧ r^2 = (gridSigns F.tape i : ZMod ((F.cohort e.bits).p e.bits)) * (F.denom e t : ZMod ((F.cohort e.bits).p e.bits)) := by
  dsimp only; simpa only [Spec.σ_flat,Spec.A_flat,denom,den] using (F.palette e.bits).root_sq ((F.spec e.bits).flatten (F.ix e.bits (row e) t))

/-- Direct determinant for an actual re-pairing of physical slots. The private
ID witness is manufactured from the moved position, not a caller hypothesis. -/
theorem atom_det {I : Type*} [Fintype I] (b : ℕ) (hb : 0 < b)
    {x y : I → ℕ} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i, x i < (F.spec b).P ∧ y i < (F.spec b).P) (π : Equiv.Perm I)
    (t u : I → ℕ) {i : I} (hi : π i ≠ i) (hk : Fintype.card I ≤ (F.spec b).P) :
    (∏ j, (F.denom (atom b (x j) (y (π j))) (u j) : ZMod (F.prime b))) ≠
      (-1 : ZMod (F.prime b))^Fintype.card I * ∏ j, (F.denom (atom b (x j) (y j)) (t j) : ZMod (F.prime b)) := by
  let c (j k : I) := rowCode b.log2 (x j) (y k)
  let l (j : I) := F.ix b (c j j) (t j)
  let r (j : I) := F.ix b (c j (π j)) (u j)
  have hc j k : c j k < (F.spec b).R := rowCode_lt (hxy j).1 (hxy k).2
  have hid (j k : I) (he : (l j).1 = (r k).1) : (x j,y j) = (x k,y (π k)) := by
    have he' := congrArg Fin.val he
    simp only [l,r,ix,Nat.mod_eq_of_lt (hc ..)] at he'
    exact Prod.ext (rowCode_eq_iff.mp he').2.1 (rowCode_eq_iff.mp he').2.2
  have he := (F.cohort b).determinant b hx hy π l r hid hi hk
  simp only [prime,denom,den,row,atom,Link.xi,Link.yi,Nat.mul_div_cancel _ hb,l,r,c] at he ⊢
  exact he

/-- A fitted slot has at most `C*H` coarse labels, even with a partial last
period. This is a bound for actual site values, not only for full repeats. -/
theorem coarse_lt {s : Slot} (fit : (F.cohort s.bits).need ≤ s.radix) (a : ℕ) :
    F.native.rep s a < (F.cohort s.bits).gap.C * (F.spec s.bits).H := by
  let S := F.cohort s.bits
  have hu := (S.gap.repeat_bounds (F.spec s.bits).h_pos (F.spec s.bits).H_pos fit).2
  exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (F.spec s.bits).h_pos (F.primeFact _).out.pos)).mpr
    ((s.value_lt a).trans_le (by rw [Nat.mul_comm (S.gap.C*_)]; exact hu))

/-- At the physical bottom, reading even the next-round low tag from the site's
OWN stored pad uses only modular reduction. -/
theorem pad_reads {n t : ℕ} {s : Slot} (hb : F.Seen n s.bits) (ht : t ≤ n+1) (hs : s.start = 0)
    (fit : (F.cohort s.bits).need ≤ s.radix) (a : ℕ) :
    F.native.pad s a % 2^(F.tag t) = a % 2^(F.tag t) := by
  have d₁ := F.tag_dvd_guard hb ht
  have d₂ := (F.cohort s.bits).guard_dvd fit
  change (a / 2^s.start % s.radix % F.guard s.bits) % 2^(F.tag t) = _
  rw [hs,pow_zero,Nat.div_one,Nat.mod_mod_of_dvd _ d₁,Slot.radix,Nat.mod_mod_of_dvd _ (d₁.trans d₂)]

private lemma nat_le_half_pow (n : ℕ) : n ≤ 2^(n-n/2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [show n+2-(n+2)/2 = (n-n/2)+1 by omega, pow_succ]
    by_cases h : n=0
    · subst n; decide
    · have : 2 ≤ 2^(n-n/2) := (Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ n-n/2 by omega))
      omega

/-- Large physical primes can pay far integer exponents (two such native
factors pay at least b−1 bits), without a PNT or uniform class assumption. -/
theorem prime_half_at {n b : ℕ} (hb : F.Seen n b) (budget : (F.cohort b).cost ≤ F.birth b) :
    2^(b/2) ≤ F.prime b := by
  let v := F.spec b
  let S := F.cohort b
  let D := S.gap.C*v.h*v.H
  have hd₀ : D ≤ S.need := Nat.le_mul_of_pos_left D (by
    change 0 < max _ (_+1); omega)
  have ht := F.need_le_log_at (F.birth_spec hb).1 budget
  have hd : D ≤ 2^(b-b/2) := (((hd₀.trans ht).trans (Nat.log2_le_self _)).trans (nat_le_half_pow _))
  have fit : S.need ≤ 2^b := (ht.trans (Nat.log2_le_self _)).trans Nat.lt_two_pow_self.le
  have hu := (S.gap.repeat_bounds v.h_pos v.H_pos fit).2
  apply Nat.le_of_mul_le_mul_left (c:=2^(b-b/2)) _ (pow_pos (by decide) _)
  calc
    _ = 2^b := by rw [← pow_add,Nat.sub_add_cancel (Nat.div_le_self ..)]
    _ ≤ D * F.prime b := by change _ ≤ S.gap.C*v.h*v.H*S.p b; simpa only [Stage.p, Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hu
    _ ≤ _ := Nat.mul_le_mul_right _ hd

/-- For the defaults the number of exceptional tags per cell and endpoint is
O(2^(3s/4)), while the palette exponent is 2^(s+floor(s/2)). -/
theorem default_bad_bound (s : ℕ) :
    2*((2*({}:Requests).exponent s).sqrt+1)-1 ≤ 5*2^(s-s/4) := by
  change 2*((2*2^(s+s/2)).sqrt+1)-1 ≤ _
  have hpow : 2*2^(s+s/2) ≤ (2^(s-s/4+1))^2 := by
    rw [← pow_succ',← pow_mul]; apply Nat.pow_le_pow_right (by decide); omega
  have hr := Nat.sqrt_le_sqrt hpow
  rw [Nat.sqrt_eq',pow_succ] at hr
  have h₁ := Nat.one_le_pow (s-s/4) 2 (by decide); omega

end Factory
end E66Cohort
