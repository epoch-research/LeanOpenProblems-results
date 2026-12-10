import Submission.Proof.ClassSmooth126

/-! # The complete unit character sum, including imprimitive frequencies

The primitive sum is evaluated by the elementary divisor indicator. Reduction of units
onto a divisor has equal fibers, each of size at most the number of *integer* lifts.
No field hypothesis (and no cancellation in an incomplete inverse sum) is used.
-/
namespace Erdos970.Research.Short127
open Finset ClassSmooth126 ArithmeticFunction
open scoped Classical
noncomputable section

theorem range_cast (D : ℕ) [NeZero D] (f : ZMod D → ℂ) :
    (∑ i ∈ range D, f i) = ∑ x, f x := by
  apply sum_nbij' (fun i : ℕ => (i : ZMod D)) ZMod.val
  · simp
  · exact fun x _ => mem_range.mpr x.val_lt
  · exact fun i hi => (ZMod.val_natCast D i).trans (Nat.mod_eq_of_lt (mem_range.mp hi))
  · exact fun x _ => ZMod.natCast_zmod_val x
  · simp

/-- Reindexing a mask does not count the nonunits, even at modulus one. -/
theorem masked_sum (D : ℕ) [NeZero D] (f : ZMod D → ℂ) :
    (∑ x : ZMod D, if IsUnit x then f x else 0) = ∑ u : (ZMod D)ˣ, f u := by
  rw [← sum_filter]; apply sum_nbij' (fun x => if h : IsUnit x then h.unit else 1) Units.val
  · simp
  · exact fun u _ => mem_filter.mpr ⟨mem_univ _,u.isUnit⟩
  · intro x hx; simp [(mem_filter.mp hx).2]
  · intro u _; apply Units.ext; simp [u.isUnit]
  · intro x hx; simp [(mem_filter.mp hx).2]

private theorem indicator (D x : ℕ) [NeZero D] :
    (if x.Coprime D then (1:ℂ) else 0) = ∑ d ∈ D.divisors, if d ∣ x then (moebius d:ℂ) else 0 := by
  have he : D.divisors.filter (· ∣ x) = (x.gcd D).divisors := by
    ext d; simp only [mem_filter,Nat.mem_divisors,NeZero.ne D,Nat.gcd_ne_zero_right (NeZero.ne D),
      ne_eq,not_false_eq_true,and_true,Nat.dvd_gcd_iff]; tauto
  rw [← sum_filter,he,← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  split_ifs <;> simp_all [Nat.Coprime]

private theorem complete_wave (n : ℕ) [NeZero n] :
    (∑ i ∈ range n, wave ((i:ℝ)/n)) = if n=1 then 1 else 0 := by
  have hh := AddChar.sum_mulShift (1:ZMod n) (ZMod.isPrimitive_stdAddChar n)
  simp only [mul_one,ZMod.card] at hh
  have hw (i : ℕ) : wave ((i:ℝ)/n) = ZMod.stdAddChar (i:ZMod n) := (by simpa using (char_int (s:=n) (i:ℤ)).symm)
  simp_rw [hw]; rw [range_cast,hh]; by_cases e : n=1
  · subst n; simp [Subsingleton.elim (1:ZMod 1) 0]
  · have : (1:ZMod n) ≠ 0 := by intro z; have := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using z); exact e (Nat.dvd_one.mp this)
    simp [this,e]

private theorem multiples_wave {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    (∑ x ∈ range n with d ∣ x, wave ((x:ℝ)/n)) = if d=n then 1 else 0 := by
  have dp := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  obtain ⟨q,eqn⟩ := hd
  have qp : 0<q := by by_contra! hz; exact NeZero.ne n (by simpa [Nat.eq_zero_of_le_zero hz] using eqn)
  let : NeZero q := ⟨qp.ne'⟩
  have e : (∑ x ∈ range q, wave ((x:ℝ)/q)) = ∑ x ∈ range n with d ∣ x, wave ((x:ℝ)/n) := by
    apply sum_bij (fun x _ => d*x)
    · intro x hx; exact mem_filter.mpr ⟨mem_range.mpr (eqn ▸ Nat.mul_lt_mul_of_pos_left (mem_range.mp hx) dp),dvd_mul_right ..⟩
    · intro x _ y _ he; exact Nat.eq_of_mul_eq_mul_left dp he
    · intro y hy; obtain ⟨h,⟨x,rfl⟩⟩ := mem_filter.mp hy
      exact ⟨x,mem_range.mpr ((Nat.mul_lt_mul_left dp).mp (eqn ▸ mem_range.mp h)),rfl⟩
    · intro x _; congr 1; rw [eqn]; push_cast; field_simp
  rw [← e,complete_wave]; by_cases h : q=1
  · simp [h,eqn]
  · have dn : d≠n := by intro he; have := Nat.eq_of_mul_eq_mul_left dp (show d*1=d*q by simpa only [Nat.mul_one,← eqn] using he); omega
    simp [h,dn]

/-- Exact primitive Ramanujan sum. -/
theorem primitive_mean_sum (D : ℕ) [NeZero D] :
    (∑ u : (ZMod D)ˣ, ZMod.stdAddChar (u:ZMod D)) = (moebius D:ℂ) := by
  rw [← masked_sum,← range_cast]
  have one (i : ℕ) : (if IsUnit (i:ZMod D) then ZMod.stdAddChar (i:ZMod D) else 0) =
      ∑ d ∈ D.divisors, if d ∣ i then (moebius d:ℂ)*wave ((i:ℝ)/D) else 0 := by
    simp only [ZMod.isUnit_iff_coprime]; have ch := char_int (s:=D) (i:ℤ); push_cast at ch; rw [ch]
    calc _ = (if i.Coprime D then (1:ℂ) else 0) * wave ((i:ℝ)/D) := by split_ifs <;> simp
         _ = _ := by rw [indicator,sum_mul]; apply sum_congr rfl; intro d _; split_ifs <;> simp
  simp_rw [one]; rw [sum_comm]; have term (d : ℕ) (hd : d ∈ D.divisors) :
      (∑ i ∈ range D, if d ∣ i then (moebius d:ℂ)*wave ((i:ℝ)/D) else 0) = if d=D then (moebius D:ℂ) else 0 := by
    rw [← sum_filter,← mul_sum,multiples_wave (Nat.dvd_of_mem_divisors hd)]; split_ifs with he <;> simp_all
  rw [sum_congr rfl term]; simp [NeZero.ne D]

end
end Erdos970.Research.Short127
