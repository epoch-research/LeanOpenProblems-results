import Submission.Erdos672TwoCenterDescent64

/-!
# Arithmetic squareclass obstructions for the original curve

These are explicit covering equations and modular obstructions. They do not
by themselves provide the isogeny rank formula or point classification.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos672TwoCenterClassDescent
open Erdos672TwoCenterDescent64

theorem primitive_quartic_obstructions (u v w : ℤ) (hc : IsCoprime u v) :
    w^2 ≠ 3*u^4+130*u^2*v^2+1323*v^4 ∧
    w^2 ≠ -3*u^4+130*u^2*v^2-1323*v^4 ∧
    w^2 ≠ 21*u^4+130*u^2*v^2+189*v^4 ∧
    w^2 ≠ -21*u^4+130*u^2*v^2-189*v^4 := by
  obtain ⟨h1,h2,h3,h4⟩ := forbidden (u : ZMod 64) (v : ZMod 64) (odd_at64 u v hc)
  constructor
  · intro heq
    apply h1
    have hh := congrArg (fun a : ℤ => (a : ZMod 64)) heq
    push_cast at hh
    rw [← hh]
    exact sq_mem (w : ZMod 64)
  constructor
  · intro heq
    apply h2
    have hh := congrArg (fun a : ℤ => (a : ZMod 64)) heq
    push_cast at hh
    rw [← hh]
    exact sq_mem (w : ZMod 64)
  constructor
  · intro heq
    apply h3
    have hh := congrArg (fun a : ℤ => (a : ZMod 64)) heq
    push_cast at hh
    rw [← hh]
    exact sq_mem (w : ZMod 64)
  · intro heq
    apply h4
    have hh := congrArg (fun a : ℤ => (a : ZMod 64)) heq
    push_cast at hh
    rw [← hh]
    exact sq_mem (w : ZMod 64)

/-- Clear denominators in an arbitrary rational isogeny covering. -/
theorem rational_quartic_cover (δ C : ℤ) (hδ : δ ≠ 0) (hC : δ*C=3969)
    (t y : ℚ) (ht : t ≠ 0)
    (heq : y^2=((δ:ℚ)*t^2)*(((δ:ℚ)*t^2)^2+130*((δ:ℚ)*t^2)+3969)) :
    ∃ u v w : ℤ, IsCoprime u v ∧ w^2=δ*u^4+130*u^2*v^2+C*v^4 := by
  let u : ℤ := t.num
  let v : ℤ := t.den
  let U : ℚ := u
  let V : ℚ := v
  have htdef : U/V=t := by dsimp [U,V,u,v]; exact Rat.num_div_den t
  have hδQ : (δ:ℚ) ≠ 0 := by exact_mod_cast hδ
  have hdQ : (δ:ℚ)*(C:ℚ)=3969 := by exact_mod_cast hC
  have hu : u ≠ 0 := by dsimp [u]; exact Rat.num_ne_zero.mpr ht
  have hU : U ≠ 0 := by dsimp [U]; exact_mod_cast hu
  have hv : v ≠ 0 := by dsimp [v]; exact_mod_cast t.den_ne_zero
  have hV : V ≠ 0 := by dsimp [V]; exact_mod_cast hv
  have hq : (y/((δ:ℚ)*t))^2 = (δ:ℚ)*t^4+130*t^2+(C:ℚ) := by
    field_simp
    linear_combination heq - (δ:ℚ)*t^2*hdQ
  let K : ℤ := δ*u^4+130*u^2*v^2+C*v^4
  have hcleared : (y/((δ:ℚ)*t)*V^2)^2 = (K:ℚ) := by
    calc
      (y/((δ:ℚ)*t)*V^2)^2 = (y/((δ:ℚ)*t))^2*V^4 := by ring
      _ = ((δ:ℚ)*t^4+130*t^2+(C:ℚ))*V^4 := by rw [hq]
      _ = (K:ℚ) := by
        dsimp [K,U,V]
        push_cast
        rw [← htdef]
        field_simp
        dsimp [U,V]
        ring
  have hs : IsSquare (K:ℚ) :=
    ⟨y/((δ:ℚ)*t)*V^2, by simpa only [pow_two] using hcleared.symm⟩
  obtain ⟨w,hw⟩ := (Rat.isSquare_intCast_iff.mp hs).exists_sq
  refine ⟨u,v,w,?_,?_⟩
  · simpa [u,v] using Rat.isCoprime_num_den t
  · dsimp [K] at hw; exact hw.symm

/-- All four 3-divisible signed squareclasses are excluded. -/
theorem original_forbidden_squareclasses (δ : ℤ)
    (hδ : δ=3 ∨ δ= -3 ∨ δ=21 ∨ δ= -21) (t y : ℚ) (ht : t ≠ 0) :
    y^2 ≠ ((δ:ℚ)*t^2)*(((δ:ℚ)*t^2)^2+130*((δ:ℚ)*t^2)+3969) := by
  intro heq
  rcases hδ with rfl | rfl | rfl | rfl
  · obtain ⟨u,v,w,hcop,hw⟩ := rational_quartic_cover 3 1323 (by norm_num) (by norm_num) t y ht heq
    exact (primitive_quartic_obstructions u v w hcop).1 hw
  · obtain ⟨u,v,w,hcop,hw⟩ := rational_quartic_cover (-3) (-1323) (by norm_num) (by norm_num) t y ht heq
    apply (primitive_quartic_obstructions u v w hcop).2.1
    nlinarith [hw]
  · obtain ⟨u,v,w,hcop,hw⟩ := rational_quartic_cover 21 189 (by norm_num) (by norm_num) t y ht heq
    exact (primitive_quartic_obstructions u v w hcop).2.2.1 hw
  · obtain ⟨u,v,w,hcop,hw⟩ := rational_quartic_cover (-21) (-189) (by norm_num) (by norm_num) t y ht heq
    apply (primitive_quartic_obstructions u v w hcop).2.2.2
    nlinarith [hw]

/-- The only squarefree divisors of `3^4*7^2` are `1,3,7,21`. -/
lemma squarefree_dvd_3969 {d : ℕ} (hs : Squarefree d) (hd : d ∣ 3969) :
    d=1 ∨ d=3 ∨ d=7 ∨ d=21 := by
  have hp : d ∣ 21^4 := dvd_trans hd (by norm_num)
  have hp' : d ∣ 21 := (hs.dvd_pow_iff_dvd (by decide : (4:ℕ) ≠ 0)).mp hp
  have hle : d ≤ 21 := Nat.le_of_dvd (by decide) hp'
  interval_cases d <;> norm_num at hp' <;> norm_num

/-- Every nonzero rational point on the original curve has one of the four
squareclasses `1,-1,7,-7`. This is the arithmetic half of the descent; no
claim is made here that the four classes exhaust the points. -/
theorem original_nonzero_x_squareclasses (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x+49)*(x+81)) :
    (∃ t : ℚ, x=t^2) ∨ (∃ t : ℚ, x= -(t^2)) ∨
    (∃ t : ℚ, x=7*t^2) ∨ (∃ t : ℚ, x= -(7*t^2)) := by
  have hy' : y^2=x*(x^2+130*x+3969) := by
    calc
      y^2=x*(x+49)*(x+81) := hy
      _ = x*(x^2+130*x+3969) := by ring
  obtain ⟨d,hs,hd,t,ht⟩ :=
    Erdos672CubicDescent.rational_squareclass_divides_constant 130 3969 x y hx
      (by simpa using hy')
  have ht0 : t ≠ 0 := by
    intro ht0
    rcases ht with hh | hh <;> simp [ht0] at hh <;> exact hx hh
  have hnot (δ : ℤ) (hδ : δ=3 ∨ δ= -3 ∨ δ=21 ∨ δ= -21) :
      x ≠ (δ:ℚ)*t^2 := by
    intro hxδ
    apply original_forbidden_squareclasses δ hδ t y ht0
    rw [← hxδ]
    exact hy'
  have hds := squarefree_dvd_3969 hs (by simpa using hd)
  rcases hds with rfl | rfl | rfl | rfl
  · rcases ht with hp | hn
    · left; exact ⟨t, by simpa using hp⟩
    · right; left; exact ⟨t, by simpa using hn⟩
  · rcases ht with hp | hn
    · exfalso; apply hnot 3 (by norm_num); simpa using hp
    · exfalso; apply hnot (-3) (by norm_num); simpa [Int.cast_neg, neg_mul] using hn
  · rcases ht with hp | hn
    · right; right; left; exact ⟨t, by simpa using hp⟩
    · right; right; right; exact ⟨t, by simpa using hn⟩
  · rcases ht with hp | hn
    · exfalso; apply hnot 21 (by norm_num); simpa using hp
    · exfalso; apply hnot (-21) (by norm_num); simpa [Int.cast_neg, neg_mul] using hn

#print axioms primitive_quartic_obstructions
#print axioms rational_quartic_cover
#print axioms original_forbidden_squareclasses
#print axioms squarefree_dvd_3969
#print axioms original_nonzero_x_squareclasses
end Erdos672TwoCenterClassDescent
