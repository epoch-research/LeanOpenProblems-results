import Submission.E66ProfilePolicy

/-! Finite price of the literal target code. Only the two macro quotients and
raw bits are taken out of `Atlas.cost`; `residual` contains every other factor. -/
set_option autoImplicit false
noncomputable section
namespace E66DeckPrice
open E66Cohort E66Layout E66ProfilePhysical Finset
open scoped Classical
variable {q : Requests}

private abbrev wrap (A : Atlas) (u : A.slots) := A.P.guard u.val.bits * (native A.P.toNative u.val).cap
private abbrev glyph (g M : ℕ) := ((g*g*(6*3*3)^2+1)^2)^(16*M)

/-- Exactly the wide tag, guarded slots (including partial repeats), glyphs,
and both decks of collision flags. -/
def residual (A : Atlas) (F : Factory q) :=
  A.M * (∏ u : A.slots, (wrap A u)^2) * (∏ e : A.stable, glyph (F.colors e.val.bits) A.M) *
    (2^(16*A.M))^((Predicate.protect A.P A.l).card+(Predicate.protect A.P A.r).card)

theorem cost_split (A : Atlas) (F : Factory q) (L : ℕ) :
    A.cost F L = (L/(A.P.layout A.l).period+1)*(L/2^A.topBits+1)*2^A.raw.card*residual A F := by
  unfold Atlas.cost residual wrap glyph
  rw [pow_add]; ring

private theorem glyph_price {g M m b : ℕ} (hg : 0<g) (color : g^(64*M*m) ≤ 2^(2*b)) :
    (glyph g M)^m ≤ 2^(384*M*m+2*b) := by
  have hbase : g*g*(6*3*3)^2+1 ≤ 2^12*g^2 := by nlinarith [Nat.one_le_pow 2 g hg]
  calc
    (glyph g M)^m = (g*g*(6*3*3)^2+1)^(32*M*m) := by simp only [glyph,←pow_mul]; congr 1; ring
    _ ≤ (2^12*g^2)^(32*M*m) := Nat.pow_le_pow_left hbase _
    _ = 2^(384*M*m) * g^(64*M*m) := by rw [mul_pow,←pow_mul,←pow_mul]; congr 2 <;> ring
    _ ≤ 2^(384*M*m) * 2^(2*b) := Nat.mul_le_mul_left _ color
    _ = _ := (pow_add ..).symm

/-- The fitted guard times the literal header cap is bounded by twice the
stage cost (one need not bound the two factors at unrelated stages). -/
theorem wrapper_price (F : Factory q) (u : Slot) (fit : (F.cohort u.bits).need ≤ u.radix) :
    F.guard u.bits * (native F.native u).cap ≤ 2*(F.cohort u.bits).cost := by
  let b := u.bits
  let v := F.spec b
  let S := F.cohort b
  let B := (S.gap.C*v.H+1)*(v.h+1)
  have h := (S.gap.repeat_bounds v.h_pos v.H_pos fit).2
  have hdiv : u.radix/(v.h*F.prime b) ≤ S.gap.C*v.H := Nat.div_le_of_le_mul h
  have hbase : B ≤ S.wrappers := Nat.le_self_pow (Nat.mul_ne_zero (by decide) v.P_pos.ne') _
  have hc : S.wrappers ≤ S.cost := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  change v.h * (2*(u.radix/(v.h*F.prime b)+1)) ≤ 2*S.cost
  calc
    _ ≤ 2*((S.gap.C*v.H+1)*(v.h+1)) := by nlinarith [Nat.mul_le_mul_left v.h hdiv]
    _ ≤ _ := Nat.mul_le_mul_left 2 (hbase.trans hc)

/-- A power test for the finite residual. The color charge sums *actual*
widths, not the largest width times the number of links. -/
theorem finite_price (A : Atlas) (F : Factory q) {m D : ℕ}
    (reg : (A.P.layout A.l).Regular) (hM : A.M ≤ D)
    (hl : (A.P.layout A.l).links.card ≤ D) (hr : (A.P.layout A.r).links.card ≤ D)
    (hw : ∀ u : A.slots, A.P.guard u.val.bits * (native A.P.toNative u.val).cap ≤ 2*D)
    (hc : ∀ e : A.stable, (F.colors e.val.bits)^(64*A.M*m) ≤ 2^(2*e.val.bits)) :
    (residual A F)^m ≤ 2^(512*m*D^2+2*bitsum A.stable) := by
  have hs := card_le_card (A.slots_in (L:=A.P.layout A.l) (fun _ => A.stable_left))
  rw [reg.slots_card] at hs
  have hs' : A.slots.card ≤ 2*D := hs.trans (Nat.mul_le_mul_left 2 hl)
  have he : A.stable.card ≤ D := (card_le_card (t:= (A.P.layout A.l).links) (fun _ => A.stable_left)).trans hl
  have hp (i : ℕ) : (Predicate.protect A.P i).card ≤ (A.P.layout i).links.card := card_filter_le ..
  have hf : (Predicate.protect A.P A.l).card + (Predicate.protect A.P A.r).card ≤ 2*D := by
    have := (hp A.l).trans hl; have := (hp A.r).trans hr; omega
  have htag : A.M^m ≤ 2^(D^2*m) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left ((hM.trans (Nat.le_self_pow (by decide : 2≠0) D)).trans Nat.lt_two_pow_self.le) _
  have hwrap : (∏ u : A.slots, (wrap A u)^2)^m ≤ 2^(8*m*D^2) := by
    rw [←prod_pow]
    calc
      _ ≤ (2^(4*D*m))^A.slots.card := by
        simpa only [card_univ,Fintype.card_coe] using prod_le_pow_card univ (fun u : A.slots => ((wrap A u)^2)^m) _ (fun u _ => by
          calc ((wrap A u)^2)^m ≤ ((2^(2*D))^2)^m := Nat.pow_le_pow_left (Nat.pow_le_pow_left ((hw u).trans Nat.lt_two_pow_self.le) _) _
               _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring)
      _ ≤ (2^(4*D*m))^(2*D) := Nat.pow_le_pow_right (by positivity) hs'
      _ = _ := by rw [←pow_mul]; congr 1; ring
  have hrow : (∏ e : A.stable, glyph (F.colors e.val.bits) A.M)^m ≤
      2^(384*m*D^2+2*bitsum A.stable) := by
    rw [←prod_pow]
    calc
      _ ≤ ∏ e : A.stable, 2^(384*A.M*m+2*e.val.bits) := prod_le_prod' (fun e _ =>
        glyph_price ((Nat.zero_le _).trans_lt (F.color_lt e.val 0 0)) (hc e))
      _ = 2^(384*A.M*m*A.stable.card+2*bitsum A.stable) := by
        rw [prod_pow_eq_pow_sum]; congr 1
        simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,←mul_sum,sum_coe_sort,bitsum,Nat.cast_id]
        ring
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide); apply Nat.add_le_add_right
        calc 384*A.M*m*A.stable.card ≤ 384*D*m*D := by gcongr
             _ = _ := by ring
  have hflag : ((2^(16*A.M))^((Predicate.protect A.P A.l).card+(Predicate.protect A.P A.r).card))^m ≤ 2^(32*m*D^2) := by
    rw [←pow_mul,←pow_mul]; apply Nat.pow_le_pow_right (by decide)
    calc _ ≤ 16*D*((2*D)*m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) (Nat.mul_le_mul_right _ hf)
         _ = _ := by ring
  rw [residual,mul_pow,mul_pow,mul_pow]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul htag hwrap) hrow) hflag).trans ?_
  simp only [←pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith only

end E66DeckPrice
