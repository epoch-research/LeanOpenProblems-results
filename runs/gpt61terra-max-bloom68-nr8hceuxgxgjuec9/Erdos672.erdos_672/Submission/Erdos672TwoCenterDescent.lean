import Submission.Erdos672TwoCenterCurve

/-!
# A kernel-checked piece of the two-isogeny descent

The partner curve `y²=x(x-4)(x-256)` has only square x-coordinates.
This establishes its local squareclass obstruction and rational-to-integral
lifting, but does not by itself classify rational points on the original
curve or establish Erdős 672.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos672TwoCenterDescent
open Erdos672TwoCenterCurve

lemma squarefree_dvd_1024 {d : ℕ} (hs : Squarefree d) (hd : d ∣ 1024) :
    d=1 ∨ d=2 := by
  have hp : d ∣ 2^10 := by norm_num at hd ⊢; exact hd
  have hp' : d ∣ 2 := (hs.dvd_pow_iff_dvd (by decide : (10:ℕ) ≠ 0)).mp hp
  exact (Nat.dvd_prime Nat.prime_two).mp hp'

/-- The class-2 quartic has no rational point of the required form: after
clearing a reduced denominator it violates the mod-3 calculation. -/
theorem partner_no_two_squareclass (t y : ℚ) (ht : t ≠ 0) :
    y^2 ≠ (2*t^2)*((2*t^2-4)*(2*t^2-256)) := by
  intro heq
  let u : ℤ := t.num
  let v : ℤ := t.den
  let U : ℚ := u
  let V : ℚ := v
  have htdef : U/V=t := by dsimp [U,V,u,v]; exact Rat.num_div_den t
  have hu : u ≠ 0 := by dsimp [u]; exact Rat.num_ne_zero.mpr ht
  have hU : U ≠ 0 := by dsimp [U]; exact_mod_cast hu
  have hv : v ≠ 0 := by dsimp [v]; exact_mod_cast t.den_ne_zero
  have hV : V ≠ 0 := by dsimp [V]; exact_mod_cast hv
  have hq : (y/(2*t))^2 = 2*t^4-260*t^2+512 := by
    field_simp
    linear_combination heq
  let K : ℤ := 2*u^4-260*u^2*v^2+512*v^4
  have hcleared : (y/(2*t)*V^2)^2 = (K:ℚ) := by
    calc
      (y/(2*t)*V^2)^2 = (y/(2*t))^2*V^4 := by ring
      _ = (2*t^4-260*t^2+512)*V^4 := by rw [hq]
      _ = (K:ℚ) := by
        dsimp [K,U,V]
        push_cast
        rw [← htdef]
        field_simp
        dsimp [U,V]
        ring
  have hs : IsSquare (K:ℚ) := ⟨y/(2*t)*V^2, by simpa only [pow_two] using hcleared.symm⟩
  obtain ⟨w,hw⟩ := (Rat.isSquare_intCast_iff.mp hs).exists_sq
  have hcop : IsCoprime (u : ZMod 3) (v : ZMod 3) := by
    simpa [u,v] using (Rat.isCoprime_num_den t).map (Int.castRingHom (ZMod 3))
  have hprimitive : (u : ZMod 3) ≠ 0 ∨ (v : ZMod 3) ≠ 0 := by
    by_contra hn
    push_neg at hn
    rw [hn.1, hn.2] at hcop
    norm_num [isCoprime_zero_right] at hcop
  have heqZ : w^2 = 2*u^4-260*u^2*v^2+512*v^4 := by
    dsimp [K] at hw
    exact hw.symm
  have heq3 : (w : ZMod 3)^2 = 2*(u : ZMod 3)^4-
      260*(u : ZMod 3)^2*(v : ZMod 3)^2+512*(v : ZMod 3)^4 := by
    have hh := congrArg (fun a : ℤ => (a : ZMod 3)) heqZ
    push_cast at hh
    exact hh
  exact partner_mod_three (u : ZMod 3) (v : ZMod 3) (w : ZMod 3) hprimitive heq3

/-- For nonzero rational points on the partner, the x-coordinate is a
rational square. No elliptic rank theorem is used. -/
theorem partner_nonzero_x_is_square (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x-4)*(x-256)) : ∃ t : ℚ, x=t^2 := by
  have hy' : y^2=x*(x^2+((-260:ℤ):ℚ)*x+1024) := by
    calc
      y^2 = x*(x-4)*(x-256) := hy
      _ = x*(x^2+((-260:ℤ):ℚ)*x+1024) := by push_cast; ring
  have hxnonneg : 0 ≤ x := by
    by_contra hh
    have hneg : x<0 := by linarith
    have hq : 0 < x^2-260*x+1024 := by nlinarith [sq_nonneg x]
    have hm : x*(x^2-260*x+1024)<0 := mul_neg_of_neg_of_pos hneg hq
    have hy'' : y^2=x*(x^2-260*x+1024) := by
      calc
        y^2 = x*(x-4)*(x-256) := hy
        _ = x*(x^2-260*x+1024) := by ring
    rw [← hy''] at hm
    nlinarith [sq_nonneg y]
  obtain ⟨d,hs,hd,t,ht | ht⟩ :=
    Erdos672CubicDescent.rational_squareclass_divides_constant (-260) 1024 x y hx hy'
  · rcases squarefree_dvd_1024 hs (by simpa using hd) with rfl | rfl
    · exact ⟨t, by simpa using ht⟩
    · have htt : t ≠ 0 := by intro hz; simp [hz] at ht; exact hx ht
      exfalso
      apply (partner_no_two_squareclass t y htt)
      rw [ht] at hy
      simpa only [Nat.cast_ofNat, mul_assoc] using hy
  · rcases squarefree_dvd_1024 hs (by simpa using hd) with rfl | rfl
    · have ht' : x = -(t^2) := by simpa using ht
      have hx0 : x=0 := by nlinarith [sq_nonneg t]
      exact (hx hx0).elim
    · have ht' : x = -(2*t^2) := by simpa using ht
      have hx0 : x=0 := by nlinarith [sq_nonneg t]
      exact (hx hx0).elim

#print axioms squarefree_dvd_1024
#print axioms partner_no_two_squareclass
#print axioms partner_nonzero_x_is_square
end Erdos672TwoCenterDescent
