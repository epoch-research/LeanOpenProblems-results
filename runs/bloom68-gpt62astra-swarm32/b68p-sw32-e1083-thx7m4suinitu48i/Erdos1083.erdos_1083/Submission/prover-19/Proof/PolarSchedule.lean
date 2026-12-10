import FormalConjecturesUtil

/-! # Integral degree schedules for a two-sided polar incidence cut

Cut with degrees `B^u`, `B^v` successively on supports of dimension `h,j`; a trace
has codimension at least `cx,cy` on the corresponding support. A common shrink
by `B^L` fits budgets `a,b` if the cuts reduce the populations by sufficient
powers while spending at most `(a+b-1)*L` in the number of strict leaves.
-/

namespace Polar24

/-- The integer cut exponents can be multiplied by any common large scale
without changing their relative budget. A zero exponent means a skipped pass. -/
structure Schedule (a b h j cx cy : ℕ) where
  u : ℕ
  v : ℕ
  L : ℕ
  pos : 0 < L
  red : a * L ≤ h * u + cy * v
  blue : b * L ≤ cx * u + j * v
  cells : h * u + j * v ≤ (a+b-1) * L

/-- Numerical support regimes used for the simultaneous cuts. No strict slack
is required at these inequalities; the exponent epsilon in the recurrence supplies it. -/
inductive Regime (a b h j cx cy : ℕ) : Prop where
  | balanced (X : h ≤ (a+b-1)*cx) (Y : j ≤ (a+b-1)*cy)
  | criticalLeft (X : h ≤ (a+b)*cx) (Y : j ≤ (a+b-2)*cy) (ab : a ≤ b)
  | criticalRight (X : h ≤ (a+b-2)*cx) (Y : j ≤ (a+b)*cy) (ab : b ≤ a)
  | oneRed (one : a = 1) (Y : j ≤ (a+b-1)*cy)
  | oneBlue (one : b = 1) (X : h ≤ (a+b-1)*cx)

private theorem feasible_int {a b h j cx cy : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcx : 0 < cx) (hcy : 0 < cy) (hd : cx ≤ h) (jd : cy ≤ j)
    (reg : (h ≤ (a+b-1)*cx ∧ j ≤ (a+b-1)*cy) ∨
      (h ≤ (a+b)*cx ∧ j ≤ (a+b-2)*cy ∧ a ≤ b) ∨
      (h ≤ (a+b-2)*cx ∧ j ≤ (a+b)*cy ∧ b ≤ a) ∨
      (a=1 ∧ j ≤ (a+b-1)*cy) ∨ (b=1 ∧ h ≤ (a+b-1)*cx)) :
    ∃ (u v L : ℤ), 0 ≤ u ∧ 0 ≤ v ∧ 0 < L ∧ a*L ≤ h*u + cy*v ∧ b*L ≤ cx*u+j*v ∧
      h*u+j*v ≤ (a+b-1)*L := by
  have hh := hcx.trans_le hd
  have hj := hcy.trans_le jd
  by_cases hle : b*h ≤ cx*a
  · refine ⟨a,0,h,by omega,le_rfl,hh,by nlinarith,by simpa using hle,?_⟩
    nlinarith [mul_nonneg (show 0 ≤ b-1 by omega) hh.le]
  by_cases jle : a*j ≤ cy*b
  · refine ⟨0,b,j,le_rfl,by omega,hj,by simpa using jle,by nlinarith,?_⟩
    nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) hj.le]
  let u := a*j-cy*b
  let v := b*h-cx*a
  let L := h*j-cx*cy
  have hu : 0 < u := sub_pos.mpr (lt_of_not_ge jle)
  have hv : 0 < v := sub_pos.mpr (lt_of_not_ge hle)
  have req : h*u + cy*v = a*L := by unfold u v L; ring
  have beq : cx*u + j*v = b*L := by unfold u v L; ring
  have hL : 0 < L := by
    have := (mul_pos hh hu).trans_le (le_add_of_nonneg_right (mul_nonneg hcy.le hv.le))
    rw [req] at this; exact pos_of_mul_pos_right this (by omega)
  refine ⟨u,v,L,hu.le,hv.le,hL,req.ge,beq.ge,?_⟩
  suffices hsum : L ≤ cx*u+cy*v by nlinarith [req, beq]
  have crit (A B H J C D : ℤ) (ha' : 1 ≤ A) (hC : 0 < C) (dc : C ≤ H) (dj : D ≤ J)
      (hX : H ≤ (A+B)*C) (hY : J ≤ (A+B-2)*D) (ab : A ≤ B) (hD : 0 < D) :
      H*J-C*D ≤ C*(A*J-D*B)+D*(B*H-C*A) := by
    rcases le_total J (B*D) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr dc) (sub_nonneg.mpr h),
        mul_nonneg (mul_nonneg (show 0 ≤ A-1 by omega) hC.le) (sub_nonneg.mpr dj)]
    · have hbar : 0 ≤ B*((A+B-1)*D-J) - (A-1)*D := by
        nlinarith [mul_nonneg (show 0 ≤ B by omega) (sub_nonneg.mpr hY),
          mul_nonneg (show 0 ≤ B-(A-1) by omega) hD.le]
      nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr h), mul_nonneg hC.le hbar]
  rcases reg with ⟨X,Y⟩ | ⟨X,Y,ab⟩ | ⟨X,Y,ab⟩ | ⟨one,Y⟩ | ⟨one,X⟩
  · apply le_of_mul_le_mul_left (a := a+b) _ (by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr X) hu.le, mul_nonneg (sub_nonneg.mpr Y) hv.le]
  · exact crit a b h j cx cy ha hcx hd jd X Y ab hcy
  · dsimp [L,u,v]
    nlinarith only [crit b a j h cy cx hb hcy jd hd (by simpa only [add_comm b a] using Y) (by simpa only [add_comm b a] using X) ab hcx]
  · subst a; simp at Y jle; nlinarith
  · subst b; simp at X hle; nlinarith

/-- An integral schedule exists in each of the balanced, one-critical, and
unit-budget regimes. It uses only the relevant support/codimension ratios. -/
theorem schedule_of_regime {a b h j cx cy : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcx : 0 < cx) (hcy : 0 < cy) (hd : cx ≤ h) (jd : cy ≤ j)
    (reg : Regime a b h j cx cy) : Nonempty (Schedule a b h j cx cy) := by
  have reg' : ((h : ℤ) ≤ (a+b-1)*cx ∧ (j:ℤ) ≤ (a+b-1)*cy) ∨
      ((h:ℤ) ≤ (a+b)*cx ∧ (j:ℤ) ≤ (a+b-2)*cy ∧ (a:ℤ) ≤ b) ∨
      ((h:ℤ) ≤ (a+b-2)*cx ∧ (j:ℤ) ≤ (a+b)*cy ∧ (b:ℤ) ≤ a) ∨
      ((a:ℤ)=1 ∧ (j:ℤ) ≤ (a+b-1)*cy) ∨ ((b:ℤ)=1 ∧ (h:ℤ) ≤ (a+b-1)*cx) := by
    have t1 : 1 ≤ a+b := by omega
    have t2 : 2 ≤ a+b := by omega
    cases reg with
    | balanced X Y => left; constructor <;> zify [t1] at * <;> assumption
    | criticalLeft X Y ab => right; left; refine ⟨?_,?_,?_⟩ <;> zify [t2] at * <;> assumption
    | criticalRight X Y ab => right; right; left; refine ⟨?_,?_,?_⟩ <;> zify [t2] at * <;> assumption
    | oneRed X Y => right; right; right; left; constructor <;> zify [t1] at * <;> assumption
    | oneBlue X Y => right; right; right; right; constructor <;> zify [t1] at * <;> assumption
  obtain ⟨u,v,L,hu,hv,hL,hr,hb',hc⟩ := feasible_int (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hcx) (by exact_mod_cast hcy) (by exact_mod_cast hd) (by exact_mod_cast jd) reg'
  refine ⟨⟨u.toNat,v.toNat,L.toNat,by omega,?_,?_,?_⟩⟩
  · zify; simpa only [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv, Int.toNat_of_nonneg hL.le] using hr
  · zify; simpa only [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv, Int.toNat_of_nonneg hL.le] using hb'
  · zify [show 1 ≤ a+b by omega]; simpa only [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv, Int.toNat_of_nonneg hL.le] using hc

end Polar24
