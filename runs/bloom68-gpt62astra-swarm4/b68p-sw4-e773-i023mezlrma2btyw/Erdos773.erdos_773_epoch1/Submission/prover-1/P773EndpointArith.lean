import Submission.P773Records
import Submission.P773Select
import Submission.P773PeakEnergy

/-!
# Signed native records: horizontal arithmetic and reciprocal-grid endpoints

The loss for a fixed nonzero horizontal comes from two elementary divisor
counts, not the time interval or the number of Gaussian prime labels.
All coordinates used in `NativeMarked` are those of the actual rounded peaks.
-/
namespace P773EndpointArith
noncomputable section
set_option exponentiation.threshold 1024
open Finset P773Records P773Native

/- ## A divisor code for a positive-quadrant sum of two squares

For a primitive representation use the slope `m/n` modulo the norm, a root
of `-1`. Relative to one fixed root it has a plus and a minus congruence at
complementary coprime divisors. Restoring the content `g` of a nonprimitive
representation multiplies **both** divisors by `g`; their gcd recovers `g`.
-/

private def anchor (q : ℕ) : ℕ := by
  classical
  exact if h : ∃ z : ℕ, q ∣ z^2+1 then h.choose else 0

private lemma anchor_spec {q x : ℕ} (hx : q ∣ x^2+1) : q ∣ (anchor q)^2+1 := by
  simp only [anchor, dif_pos (show ∃ z : ℕ, q ∣ z^2+1 from ⟨x,hx⟩)]
  exact (show ∃ z : ℕ, q ∣ z^2+1 from ⟨x,hx⟩).choose_spec

private def Split (q x d e : ℕ) : Prop :=
  q=d*e ∧ d.Coprime e ∧ (x:ℤ) ≡ (anchor q:ℤ) [ZMOD (d:ℤ)] ∧
    (x:ℤ) ≡ -(anchor q:ℤ) [ZMOD (e:ℤ)]

private lemma exists_split {q x : ℕ} (hx : q ∣ x^2+1) : ∃ d e : ℕ, Split q x d e := by
  let z := anchor q
  have hz : q ∣ z^2+1 := anchor_spec hx
  have h0 : (q:ℤ) ∣ ((x:ℤ)-z)*(x+z) := by
    have hx' : (q:ℤ) ∣ (x:ℤ)^2+1 := by exact_mod_cast hx
    have hz' : (q:ℤ) ∣ (z:ℤ)^2+1 := by exact_mod_cast hz
    rw [show ((x:ℤ)-z)*(x+z) = ((x:ℤ)^2+1)-(z^2+1) by ring]
    exact dvd_sub hx' hz'
  have h := Int.natCast_dvd.mp h0
  rw [Int.natAbs_mul] at h
  obtain ⟨d,e,hd,he,hq⟩ := exists_dvd_and_dvd_of_dvd_mul h
  have hd' := Int.natCast_dvd.mpr hd
  have he' := Int.natCast_dvd.mpr he
  refine ⟨d,e,hq,?_,(Int.modEq_iff_dvd.mpr hd').symm,?_⟩
  · by_contra hco
    obtain ⟨p,hp,hpd,hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hco
    have hpq : p ∣ q := hq ▸ dvd_mul_of_dvd_left hpd e
    have hpz : ¬ p ∣ z := by
      intro hdz
      have := (Nat.dvd_add_right (dvd_pow hdz (by decide : 2≠0))).mp (hpq.trans hz)
      exact hp.not_dvd_one this
    have h2z : p ∣ 2*z := by
      have h1 := (Int.ofNat_dvd.mpr hpd).trans hd'
      have h2 := (Int.ofNat_dvd.mpr hpe).trans he'
      have h3 : (p:ℤ) ∣ 2*(z:ℤ) := by
        rw [show 2*(z:ℤ) = (x+z)-((x:ℤ)-z) by ring]
        exact dvd_sub h2 h1
      exact_mod_cast h3
    have hp2 := ((Nat.dvd_prime Nat.prime_two).mp ((hp.dvd_mul.mp h2z).resolve_right hpz)).resolve_left hp.ne_one
    subst p
    have h4 : 4 ∣ z^2+1 := (hq ▸ Nat.mul_dvd_mul hpd hpe : 2*2 ∣ q).trans hz
    have hZ := (ZMod.natCast_eq_zero_iff (z^2+1) 4).mpr h4
    push_cast at hZ
    exact (by decide : ∀ v : ZMod 4, v^2+1 ≠ 0) _ hZ
  · apply Int.modEq_iff_dvd.mpr
    rw [show -(anchor q:ℤ)-x = -((x:ℤ)+z) by dsimp [z]; ring]
    exact dvd_neg.mpr he'

private lemma Split.unique {q x y d e : ℕ} (sx : Split q x d e) (sy : Split q y d e)
    (hx : x<q) (hy : y<q) : x=y := by
  apply Nat.ModEq.eq_of_lt_of_lt _ hx hy
  apply Int.natCast_modEq_iff.mp
  rw [sx.1,Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using sx.2.1)).mp
    ⟨sx.2.2.1.trans sy.2.2.1.symm, sx.2.2.2.trans sy.2.2.2.symm⟩

private def slope (q : ℕ) (a : ℕ × ℕ) : ℕ :=
  ((a.1:ZMod q)*(a.2:ZMod q)⁻¹).val

private lemma slope_spec {q : ℕ} (hq : 0<q) (a : ℕ × ℕ) (hc : a.1.Coprime a.2)
    (hn : hypLength a=q) : slope q a < q ∧ q ∣ (slope q a)^2+1 ∧
      (slope q a : ZMod q)*a.2 = a.1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hco : a.2.Coprime q := by
    rw [←hn,hypLength,sq a.2,Nat.coprime_add_mul_right_right]; exact hc.symm.pow_right _
  have hinv := ZMod.coe_mul_inv_eq_one _ hco
  have hn' : (a.1:ZMod q)^2+(a.2:ZMod q)^2=0 := by
    rw [←Nat.cast_pow,←Nat.cast_pow,←Nat.cast_add]; change (hypLength a:ZMod q)=0
    rw [hn,ZMod.natCast_self]
  refine ⟨ZMod.val_lt _,?_,?_⟩
  · apply (ZMod.natCast_eq_zero_iff _ q).mp
    simp only [slope,Nat.cast_add,Nat.cast_pow,Nat.cast_one,ZMod.natCast_zmod_val]
    calc
      _ = ((a.1:ZMod q)^2+(a.2:ZMod q)^2)*((a.2:ZMod q)⁻¹)^2 := by
        rw [add_mul,←mul_pow _ ((a.2:ZMod q)⁻¹),←mul_pow,hinv]; ring
      _ = 0 := by rw [hn',zero_mul]
  · simp only [slope,ZMod.natCast_zmod_val,mul_assoc,mul_comm ((a.2:ZMod q)⁻¹),hinv,mul_one]

private lemma slope_injective {q : ℕ} {a b : ℕ × ℕ} (ha : hypLength a=q) (hb : hypLength b=q)
    (hpa : 0<a.1) (hpb : 0<b.1)
    (sa : (slope q a : ZMod q)*a.2=a.1) (sb : (slope q b : ZMod q)*b.2=b.1)
    (he : slope q a=slope q b) : a=b := by
  have hmod : a.1*b.2 ≡ b.1*a.2 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_mul,←sa,←sb,he]; ring
  unfold hypLength at ha hb
  have cross (x y : ℕ) (hx : x^2≤q) (hy : y^2<q) : x*y<q := by nlinarith [sq_nonneg ((x:ℤ)-y)]
  have eq := hmod.eq_of_lt_of_lt (cross _ _ (by omega)
    (by nlinarith [Nat.mul_pos hpb hpb])) (cross _ _ (by omega) (by nlinarith [Nat.mul_pos hpa hpa]))
  have eq2 := congrArg (fun n : ℕ => n^2) eq
  have ha' : a.1^2*q = b.1^2*q := by linear_combination (a.1^2)*(-hb)+(b.1^2)*ha+eq2
  have hq : 0<q := by nlinarith [Nat.mul_pos hpa hpa]
  have hm := Nat.eq_of_mul_eq_mul_right hq ha'
  exact Prod.ext (by nlinarith) (by nlinarith)

private def Encodes (p : ℕ × ℕ) (D E : ℕ) : Prop :=
  ∃ (g : ℕ) (a : ℕ × ℕ) (d e : ℕ), 0<g ∧ 0<a.1 ∧ a.1.Coprime a.2 ∧
    p=(g*a.1,g*a.2) ∧ D=g*d ∧ E=g*e ∧ Split (hypLength a) (slope (hypLength a) a) d e

private lemma encode {p : ℕ × ℕ} (hp : 0<p.1) :
    ∃ D E, D*E=hypLength p ∧ Encodes p D E := by
  let g := p.1.gcd p.2
  let a : ℕ × ℕ := (p.1/g,p.2/g)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hp
  have hx : g*a.1=p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hy : g*a.2=p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hpa : 0<a.1 := Nat.pos_of_mul_pos_left (hx ▸ hp)
  have hq : 0<hypLength a := by unfold hypLength; positivity
  have hco : a.1.Coprime a.2 := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨d,e,s⟩ := exists_split (slope_spec hq a hco rfl).2.1
  refine ⟨g*d,g*e,?_,g,a,d,e,hg,hpa,hco,Prod.ext hx.symm hy.symm,rfl,rfl,s⟩
  calc (g*d)*(g*e) = g^2*(d*e) := by ring
       _ = hypLength p := by rw [←s.1]; unfold hypLength; rw [←hx,←hy]; ring

private lemma encodes_inj {p p' : ℕ × ℕ} {D E : ℕ} (h : Encodes p D E) (h' : Encodes p' D E) :
    p=p' := by
  obtain ⟨g,a,d,e,hg,ha,hc,rfl,hD,hE,s⟩ := h
  obtain ⟨g',b,d',e',hg',hb,hc',rfl,hD',hE',s'⟩ := h'
  have hgg : g=g' := by
    calc g = D.gcd E := by rw [hD,hE,Nat.gcd_mul_left,s.2.1.gcd_eq_one,Nat.mul_one]
         _ = g' := by rw [hD',hE',Nat.gcd_mul_left,s'.2.1.gcd_eq_one,Nat.mul_one]
  subst g'
  have hdd := Nat.mul_left_cancel hg (hD.symm.trans hD')
  have hee := Nat.mul_left_cancel hg (hE.symm.trans hE')
  subst d'; subst e'
  have hnorm : hypLength b=hypLength a := s'.1.trans s.1.symm
  rw [hnorm] at s'
  have hq : 0<hypLength a := by unfold hypLength; positivity
  have A := slope_spec hq a hc rfl
  have B := slope_spec hq b hc' hnorm
  have := slope_injective rfl hnorm ha hb A.2.2 B.2.2 (s.unique s' A.1 B.1)
  subst b; rfl

/-- Positive-quadrant norm fiber: at most `τ(q)` ordered pairs, even for
nonprimitive parameters. In particular there is no extra fiber assumption on a
projected direction set and no use of Gaussian factorization. -/
theorem quadrant_fiber_le_divisors {q : ℕ} (S : Finset (ℕ × ℕ))
    (ok : ∀ p ∈ S, 0<p.1 ∧ hypLength p=q) : S.card ≤ q.divisors.card := by
  let key (p : ℕ × ℕ) := if h : 0<p.1 then (encode h).choose else 0
  have cert (p) (hp : p∈S) : ∃ E, key p * E=q ∧ Encodes p (key p) E := by
    obtain ⟨hx,hn⟩ := ok p hp
    dsimp only [key]; rw [dif_pos hx,←hn]
    exact (encode hx).choose_spec
  have pos (p) (hp : p∈S) : 0<q := by
    obtain ⟨hx,hn⟩ := ok p hp; rw [←hn,hypLength]; positivity
  apply card_le_card_of_injOn key
  · intro p hp; obtain ⟨E,hE,_⟩ := cert p hp
    exact Nat.mem_divisors.mpr ⟨⟨E,hE.symm⟩,(pos p hp).ne'⟩
  · intro p hp b hb he
    obtain ⟨E,hE,c⟩ := cert p hp; obtain ⟨F,hF,c'⟩ := cert b hb
    have hpD : 0<key p := Nat.pos_of_mul_pos_right (hE ▸ pos p hp)
    rw [←he] at c' hF
    have hEF := Nat.mul_left_cancel hpD (hE.trans hF.symm)
    subst F; exact encodes_inj c c'

/-- Both coordinates strictly positive, as in the chart parameters. -/
theorem hyp_fiber_le_divisors {q : ℕ} (S : Finset (ℕ × ℕ))
    (ok : ∀ p ∈ S, 0<p.1 ∧ 0<p.2 ∧ hypLength p=q) : S.card ≤ q.divisors.card :=
  quadrant_fiber_le_divisors S fun a ha => ⟨(ok a ha).1,(ok a ha).2.2⟩

private def quarter (i : Fin 4) (a : ℕ × ℕ) : ℤ × ℤ :=
  if i=0 then (a.1,a.2) else if i=1 then (-(a.2:ℤ),a.1)
  else if i=2 then (-(a.1:ℤ),-(a.2:ℤ)) else (a.2,-(a.1:ℤ))

private lemma quarter_norm (i : Fin 4) (a : ℕ × ℕ) :
    (quarter i a).1^2+(quarter i a).2^2=(hypLength a:ℤ) := by
  unfold quarter; split_ifs <;> simp [hypLength,add_comm]

private lemma quarter_covers (v : ℤ × ℤ) (hv : v≠(0,0)) :
    ∃ (i : Fin 4) (a : ℕ × ℕ), 0<a.1 ∧ quarter i a=v := by
  obtain ⟨x,y⟩ := v
  have ab (z : ℤ) (hz : 0≤z) : (z.natAbs:ℤ)=z := by rw [Int.natCast_natAbs,abs_of_nonneg hz]
  have an (z : ℤ) (hz : z≤0) : -(z.natAbs:ℤ)=z := by rw [Int.natCast_natAbs,abs_of_nonpos hz,neg_neg]
  by_cases hx : 0<x
  · by_cases hy : 0≤y
    · exact ⟨0,(x.natAbs,y.natAbs),Int.natAbs_pos.mpr hx.ne',Prod.ext (ab _ hx.le) (ab _ hy)⟩
    · exact ⟨3,(y.natAbs,x.natAbs),Int.natAbs_pos.mpr (by omega),Prod.ext (ab _ hx.le) (an _ (by omega))⟩
  · by_cases hy : 0<y
    · exact ⟨1,(y.natAbs,x.natAbs),Int.natAbs_pos.mpr hy.ne',Prod.ext (an _ (by omega)) (ab _ hy.le)⟩
    · by_cases h : x=0
      · subst x; have hn : y≠0 := fun he => hv (Prod.ext rfl he)
        exact ⟨3,(y.natAbs,0),Int.natAbs_pos.mpr hn,Prod.ext rfl (an _ (by omega))⟩
      · exact ⟨2,(x.natAbs,y.natAbs),Int.natAbs_pos.mpr h,Prod.ext (an _ (by omega)) (an _ (by omega))⟩

/-- The classical elementary upper bound `r₂(q) ≤ 4τ(q)`, for any finite set
of signed ordered representations. Includes both axes and all nonprimitive
representations; `q>0` is essential because `Nat.divisors 0 = ∅`. -/
theorem r2_le_four_divisors {q : ℕ} (hq : 0<q) (S : Finset (ℤ × ℤ))
    (ok : ∀ v ∈ S, v.1^2+v.2^2=(q:ℤ)) : S.card ≤ 4*q.divisors.card := by
  have cov (v : ℤ × ℤ) (hv : v ∈ S) := quarter_covers v (by
    rintro rfl; have h := ok (0,0) hv; simp at h; omega)
  choose! i a ha hi using cov
  let A := S.image a
  have hA := quadrant_fiber_le_divisors (q:=q) A (by
    intro z hz; obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    refine ⟨ha v hv,?_⟩
    exact_mod_cast (quarter_norm (i v) (a v)).symm.trans ((hi v hv).symm ▸ ok v hv))
  have hc := card_le_card_of_injOn (s:=S) (t:=(univ : Finset (Fin 4)) ×ˢ A)
    (fun v => (i v,a v)) (fun v hv => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hv⟩) (by
      intro v hv u hu he
      obtain ⟨h1,h2⟩ : i v=i u ∧ a v=a u := Prod.mk.inj he
      rw [←hi v hv,←hi u hu,h1,h2])
  calc S.card ≤ 4*A.card := by simpa only [card_product,card_univ,Fintype.card_fin] using hc
       _ ≤ _ := Nat.mul_le_mul_left _ hA

/-- In the double-private-prime shell this gives four even *without* fixing
one representative per ordered prime label. Sign, rotation and coordinate sort
are harmless after projection to positive coordinates of norm `p*p'`. -/
theorem hyp_fiber_prime_pair {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hne : p≠p')
    (S : Finset (ℕ × ℕ)) (ok : ∀ a ∈ S, 0<a.1 ∧ 0<a.2 ∧ hypLength a=p*p') : S.card ≤ 4 := by
  apply (hyp_fiber_le_divisors S ok).trans
  rw [Nat.Coprime.card_divisors_mul ((Nat.coprime_primes hp hp').mpr hne),hp.divisors,hp'.divisors]
  simp [Ne.symm hp.ne_one,Ne.symm hp'.ne_one]

/-- No coprimality, size, or parity restriction. -/
def Ordered (a : ℕ × ℕ) : Prop := 0<a.2 ∧ a.2<a.1

private def factorLeg : Bool → (ℕ × ℕ) → ℕ × ℕ
  | true, a => (a.1,2*a.2)
  | false, a => (a.1-a.2,a.1+a.2)

private lemma factorLeg_spec (b : Bool) {a : ℕ × ℕ} (ha : Ordered a) :
    0<(factorLeg b a).1 ∧ 0<(factorLeg b a).2 ∧
    (factorLeg b a).1*(factorLeg b a).2=legLength b a := by
  obtain ⟨hy,hxy⟩ := ha
  cases b <;> simp only [factorLeg,legLength,ite_true,Bool.false_eq_true,ite_false]
  · refine ⟨by omega,by omega,?_⟩
    zify [hxy.le,Nat.pow_le_pow_left hxy.le 2]; ring
  · exact ⟨by omega,by omega,by ring⟩

/-- At fixed positive difference leg `m-n` determines `m+n`; at fixed
product leg `m` determines `2*n`. -/
theorem leg_fiber_le_divisors (b : Bool) {j : ℕ} (S : Finset (ℕ × ℕ))
    (ok : ∀ p ∈ S, Ordered p ∧ legLength b p=j) : S.card ≤ j.divisors.card := by
  have eqn (a) (ha : a ∈ S) := (factorLeg_spec b (ok a ha).1).2.2.trans (ok a ha).2
  apply card_le_card_of_injOn (fun p => (factorLeg b p).1)
  · intro p hp
    have ⟨h,h',_⟩ := factorLeg_spec b (ok p hp).1
    exact Nat.mem_divisors.mpr ⟨⟨_,(eqn p hp).symm⟩,(eqn p hp ▸ Nat.mul_pos h h').ne'⟩
  · intro p hp p' hp' he
    change (factorLeg b p).1=(factorLeg b p').1 at he
    have h := (eqn p hp).trans (eqn p' hp').symm
    rw [←he] at h
    have he' := Nat.mul_left_cancel (factorLeg_spec b (ok p hp).1).1 h
    have hxy := (ok p hp).1.2; have hxy' := (ok p' hp').1.2
    cases b <;> simp only [factorLeg] at he he' <;> exact Prod.ext (by omega) (by omega)

/-- `none` is the hypotenuse, `some false` the difference leg, `some true`
the product leg. The letter `u` or `v` used by the producer need not be fixed. -/
def roleLength : Option Bool → (ℕ × ℕ) → ℕ
  | none => hypLength
  | some b => legLength b

theorem role_pos (w : Option Bool) {a : ℕ × ℕ} (ha : Ordered a) : 0<roleLength w a := by
  cases w with
  | none => change 0<a.1^2+a.2^2; have := ha.1; positivity
  | some b =>
    change 0<legLength b a
    have ⟨h,h',he⟩ := factorLeg_spec b ha; exact he ▸ Nat.mul_pos h h'

theorem role_le_hyp (w : Option Bool) (a : ℕ × ℕ) : roleLength w a ≤ hypLength a := by
  rcases w with _ | b
  · rfl
  · cases b <;> simp only [roleLength,legLength,hypLength,ite_true,Bool.false_eq_true,ite_false]
    · omega
    · nlinarith [sq_nonneg ((a.1:ℤ)-a.2)]

theorem role_fiber (w : Option Bool) {j : ℕ} (S : Finset (ℕ × ℕ))
    (ok : ∀ a ∈ S, Ordered a ∧ roleLength w a=j) : S.card ≤ j.divisors.card := by
  cases w with
  | none => exact hyp_fiber_le_divisors S (fun a ha => ⟨(ok a ha).1.1.trans (ok a ha).1.2,(ok a ha).1.1,(ok a ha).2⟩)
  | some b => exact leg_fiber_le_divisors b S ok

/-- The native signed horizontal, not reduced modulo the vertical grid. -/
def horizontal (w : Option Bool) (r : SignedRecord) : ℤ := (roleLength w r.2:ℤ)*r.1

/-- A fixed signed `h` has at most `τ(|h|)^2` records. We first pay for a
length `j ∣ |h|`, then for its parameter pair. Its signed time is unique, so
there is no sign or time-interval loss. This includes `h=0` (empty fiber). -/
theorem horizontal_fiber (w : Option Bool) (R : Finset SignedRecord)
    (ok : ∀ r ∈ R, r.1≠0 ∧ Ordered r.2) (h : ℤ) :
    (R.filter (fun r => horizontal w r=h)).card ≤ h.natAbs.divisors.card^2 := by
  let F := R.filter fun r => horizontal w r=h
  have cert (r : SignedRecord) (hr : r∈F) : roleLength w r.2 ∈ h.natAbs.divisors := by
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    rw [←he,horizontal,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right ..,Nat.mul_ne_zero (role_pos w (ok r hr).2).ne'
      (Int.natAbs_ne_zero.mpr (ok r hr).1)⟩
  rw [sq]
  apply card_le_mul_card_image_of_maps_to cert
  intro j hj
  let B := F.filter fun r => roleLength w r.2=j
  have spec (r : SignedRecord) (hr : r∈B) : Ordered r.2 ∧ roleLength w r.2=j ∧ (j:ℤ)*r.1=h := by
    obtain ⟨hf,he⟩ := mem_filter.mp hr
    have ⟨hr',he'⟩ := mem_filter.mp hf
    exact ⟨(ok r hr').2,he,he ▸ he'⟩
  have hjp := Nat.pos_of_mem_divisors hj
  have hi : (B.image Prod.snd).card=B.card := by
    apply card_image_of_injOn; intro a ha b hb he
    exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast hjp.ne' : (j:ℤ)≠0)
      ((spec a ha).2.2.trans (spec b hb).2.2.symm)) he
  calc B.card = _ := hi.symm
       _ ≤ j.divisors.card := role_fiber w _ (by
         intro a ha; obtain ⟨r,hr,rfl⟩ := mem_image.mp ha; exact ⟨(spec r hr).1,(spec r hr).2.1⟩)
       _ ≤ _ := card_le_card (Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hj).2 (Nat.mem_divisors.mp hj).1)

/-- Only the positivity/order of the two direction parameters and membership
in the producer's *actual* finite signed time set. -/
def Valid (N : ℕ) (r : SignedRecord) : Prop := Ordered r.2 ∧ r.1 ∈ times N (hypLength r.2)

/-- Elementary divisor-loss input, inclusive of the upper endpoint. -/
def DivisorBudget (D K : ℕ) : Prop := ∀ a : ℕ, 0<a → a≤D → a.divisors.card≤K

theorem DivisorBudget.mono {D D' K K' : ℕ} (b : DivisorBudget D K) (h : D'≤D) (h' : K≤K') :
    DivisorBudget D' K' := fun a ha ha' => (b a ha (ha'.trans h)).trans h'

theorem Valid.time {N : ℕ} {r : SignedRecord} (v : Valid N r) :
    r.1≠0 ∧ |r.1|≤((2*N/hypLength r.2:ℕ):ℤ) := by
  obtain ⟨hb,hn⟩ := mem_sdiff.mp v.2
  exact ⟨fun he => hn (mem_singleton.mpr he), abs_le.mpr (mem_Icc.mp hb)⟩

theorem Valid.box {N : ℕ} {r : SignedRecord} (v : Valid N r) (w : Option Bool) :
    |horizontal w r|≤2*(N:ℤ) := by
  rw [horizontal,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  calc _ ≤ (hypLength r.2:ℤ)*((2*N/hypLength r.2:ℕ):ℤ) :=
          mul_le_mul (by exact_mod_cast role_le_hyp w r.2) v.time.2 (abs_nonneg _) (Nat.cast_nonneg _)
       _ ≤ _ := by exact_mod_cast Nat.mul_div_le (2*N) (hypLength r.2)

/-- Uniform cap in the literal format needed by BSG. It needs divisors only
through `2*N`, even though the ambient chart can have much larger modulus. -/
theorem horizontal_cap {N K : ℕ} (R : Finset SignedRecord) (valid : ∀ r ∈ R, Valid N r)
    (budget : DivisorBudget (2*N) K) (w : Option Bool) (h : ℤ) :
    (R.filter (fun r => horizontal w r=h)).card ≤ K^2 := by
  rcases (R.filter (fun r => horizontal w r=h)).eq_empty_or_nonempty with he | ⟨r,hr⟩
  · simp [he]
  obtain ⟨hr,eq⟩ := mem_filter.mp hr
  have v := valid r hr
  have hpos : 0<h.natAbs := by
    rw [←eq,horizontal,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_pos (role_pos w v.1) (Int.natAbs_pos.mpr v.time.1)
  have hb : h.natAbs ≤ 2*N := by
    have : (h.natAbs:ℤ) ≤ 2*(N:ℤ) := by rw [Int.natCast_natAbs,←eq]; exact v.box w
    exact_mod_cast this
  exact (horizontal_fiber w R (fun z hz => ⟨(valid z hz).time.1,(valid z hz).1⟩) h).trans
    (Nat.pow_le_pow_left (budget _ hpos hb) 2)

/-- Cardinal upper bound comes for free from just one horizontal map. -/
theorem records_upper {N K : ℕ} (R : Finset SignedRecord) (valid : ∀ r ∈ R, Valid N r)
    (budget : DivisorBudget (2*N) K) : R.card ≤ K^2*(4*N+1) := by
  have h := card_le_mul_card_image_of_maps_to (t := MidpointCombGram773.box (2*N))
    (f := horizontal none) (fun r hr => mem_Icc.mpr (abs_le.mp (by exact_mod_cast (valid r hr).box none)))
    (K^2) (fun h _ => horizontal_cap R valid budget none h)
  apply h.trans_eq
  congr 1; rw [MidpointCombGram773.box,Int.card_Icc]; omega

/-- The *same* ordinate function is supplied for every role. Rounding takes
place **after multiplying** by its length; the horizontal stays signed. -/
def endpoint (L : ℕ) (w : Option Bool) (θ : SignedRecord → ℝ) (r : SignedRecord) : ℤ × ZMod L :=
  (horizontal w r, P773PeakEnergy.grid L ((roleLength w r.2:ℝ)*θ r))

/-- Real representative used both by the BSG graph and by the peak tests. -/
def point (L : ℕ) (w : Option Bool) (θ : SignedRecord → ℝ) : SignedRecord → Point :=
  P773Select.gridLift L ∘ endpoint L w θ

/-- Oriented error with the sign convention of `P773Records.NativeMarked`. -/
theorem point_near {L : ℕ} [NeZero L] (w : Option Bool) (θ : SignedRecord → ℝ) (r : SignedRecord) :
    P773Glue.ZNear ((point L w θ r).2 - (roleLength w r.2:ℝ)*θ r) (1/(2*(L:ℝ))) := by
  let y := (roleLength w r.2:ℝ)*θ r
  let v := ((P773PeakEnergy.grid L y).val:ℝ)/L
  obtain ⟨k,hk⟩ := P773PeakEnergy.grid_near (L:=L) y
  refine ⟨-k,?_⟩
  change |v-y-((-k:ℤ):ℝ)| ≤ _
  rw [Int.cast_neg,show v-y- -(k:ℝ) = -(y-(v+k)) by ring,abs_neg]
  exact hk

theorem joint_mark {L : ℕ} [NeZero L] (b : Bool) (θ : SignedRecord → ℝ) {r : SignedRecord}
    {X Y : Finset Point} (hx : point L none θ r ∈ X) (hy : point L (some b) θ r ∈ Y)
    {δ : ℝ} (w : 1/(2*(L:ℝ)) ≤ δ) : NativeMarked b X Y δ r := by
  exact ⟨_,hx,_,hy,mul_comm ..,mul_comm ..,θ r,(point_near none θ r).mono w,(point_near (some b) θ r).mono w⟩

/-- Raw real peak, with no grid or periodic-representative restriction on `θ`. -/
def High (N : ℕ) (f : ℤ → ℂ) (w : Option Bool) (r : SignedRecord) (θ β : ℝ) : Prop :=
  β ≤ av N f (horizontal w r) ((roleLength w r.2:ℝ)*θ)

/-- Real ambiguity height on the actual lifted endpoint image. -/
theorem image_peak {N L : ℕ} [NeZero L] (hN : 0<N) (w : Option Bool) (θ : SignedRecord → ℝ)
    (f : ℤ → ℂ) (hf : slot N f) (R : Finset SignedRecord) {β : ℝ} (mesh : 24*(N:ℝ)≤β*L)
    (high : ∀ r ∈ R, High N f w r (θ r) β) :
    ∀ p ∈ R.image (point L w θ), β/2 ≤ av N f p.1 p.2 := by
  intro p hp; obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
  exact P773PeakEnergy.rounded_peak hN f hf _ _ β mesh (high r hr)

/-- The all-subsets `f106 → f104` raw input, on precisely the endpoint labels
whose real lifts make the marks. There is no assumption of high energy. -/
theorem raw_peak_bound {N L : ℕ} [NeZero L] (hN : 0<N) (hL : 2*N<L) (w : Option Bool)
    (θ : SignedRecord → ℝ) (f : ℤ → ℂ) (hf : slot N f) (R : Finset SignedRecord)
    {β : ℝ} (hβ : 0≤β) (mesh : 24*(N:ℝ)≤β*L) (high : ∀ r ∈ R, High N f w r (θ r) β) :
    P773Select.PeakBound N L (β/2) (R.image (endpoint L w θ)) := by
  intro S hS
  apply P773PeakEnergy.peak_energy (b:=β/2) hL f hf S (by positivity)
  intro p hp; obtain ⟨r,hr,rfl⟩ := mem_image.mp (hS hp)
  exact P773PeakEnergy.rounded_peak (L:=L) hN f hf _ _ β mesh (high r hr)

/-- Sharper integer-coefficient route to the same selector. Letting `H` be
the reciprocal of the **unrounded** height, lifting costs `2*1296*H^4*L`.
The same `K` bounding the divisors bounds both record-horizontal caps by `K²`. -/
theorem endpoint_role {N K H J L : ℕ} [NeZero L] (hN : 0<N) (hH : 0<H)
    (mesh : 24*H*N≤L) (cap : K^2≤J) (coeff : 2*(1296*H^4*L)≤J*N)
    (R : Finset SignedRecord) (valid : ∀ r ∈ R, Valid N r) (budget : DivisorBudget (2*N) K)
    (w : Option Bool) (θ : SignedRecord → ℝ) (f : ℤ → ℂ) (hf : slot N f)
    (high : ∀ r ∈ R, High N f w r (θ r) (1/(H:ℝ))) : P773Select.Role R (point L w θ) N J := by
  apply P773Select.Role.of_gridEnergy (e:=endpoint L w θ) (NeZero.pos L)
    (fun r hr => (valid r hr).box w) (fun h => (horizontal_cap R valid budget w h).trans cap) coeff
  exact P773PeakEnergy.rounded_energy_on hN hH mesh f hf R (horizontal w) _ high

/-- Gate threshold `K⁻⁹⁶` needs a mesh scaled by its *reciprocal*, not by `K`. -/
def gateGrid (N K : ℕ) := 24*K^96*N

/-- `62208*(K^96)^5 ≤ K^481` when `K ≥ 65536`. -/
def selectLoss (K : ℕ) := K^481

def graphLoss (K : ℕ) := (selectLoss K)^300

private theorem grid_pos {N K : ℕ} (hN : 0<N) (hK : 0<K) : 0<gateGrid N K := by
  unfold gateGrid; positivity

private theorem gate_mesh {N K : ℕ} (hK : 0<K) : 24*(N:ℝ) ≤ 1/(K:ℝ)^96*(gateGrid N K:ℝ) := by
  have hk : 0<(K:ℝ) := by exact_mod_cast hK
  unfold gateGrid; push_cast; apply le_of_eq; field_simp

private theorem gate_coeff {N K : ℕ} (hK : 65536≤K) :
    2*(1296*(K^96)^4*gateGrid N K) ≤ selectLoss K*N := by
  calc _ = 62208*((K^96)^4*K^96)*N := by unfold gateGrid; ring
       _ = 62208*K^480*N := by rw [←pow_succ,←pow_mul]
       _ ≤ K*K^480*N := by gcongr; omega
       _ = _ := by rw [selectLoss,pow_succ' K 480]

/-- Joint data for the two real graphs on the same surviving records. In
particular `peak₀/peak₁` concern the original slot functions, not graph
surrogates. `joint` uses exactly the original (possibly record-dependent) `θ`.
-/
structure Selected (N K : ℕ) (b : Bool) (R : Finset SignedRecord) (f g : ℤ → ℂ)
    (θ : SignedRecord → ℝ) (Q : Finset SignedRecord) (X Y : Finset Point) : Prop where
  sub : Q ⊆ R
  first : X ⊆ R.image (point (gateGrid N K) none θ)
  second : Y ⊆ R.image (point (gateGrid N K) (some b) θ)
  joint : ∀ r ∈ Q, point (gateGrid N K) none θ r ∈ X ∧ point (gateGrid N K) (some b) θ r ∈ Y
  dense : N ≤ (selectLoss K)^22*Q.card
  graph₀ : GraphOK X N (graphLoss K)
  graph₁ : GraphOK Y N (graphLoss K)
  marked : ∀ r ∈ Q, NativeMarked b X Y (1/(gateGrid N K:ℝ)) r
  peak₀ : ∀ p ∈ X, 1/(2*(K:ℝ)^96) ≤ av N f p.1 p.2
  peak₁ : ∀ p ∈ Y, 1/(2*(K:ℝ)^96) ≤ av N g p.1 p.2

/-- Raw gate query; `b` chooses which of the *two* legs is the second role.
It suffices to drop the unused strict high from the gate's triple peak. -/
def Query (N K : ℕ) (b : Bool) (f g : ℤ → ℂ) (r : SignedRecord) : Prop :=
  ∃ θ : ℝ, High N f none r θ (1/(K:ℝ)^96) ∧ High N g (some b) r θ (1/(K:ℝ)^96)

/-- Checked BSG-to-record handshake from unrounded native queries. No positive
time restriction, grid assumption, input `#R` upper bound, energy assumption,
or direction/horizontal fiber hypothesis is needed. -/
theorem select_native {N K : ℕ} (hN : 0<N) (hK : 65536≤K) (b : Bool)
    (R : Finset SignedRecord) (valid : ∀ r ∈ R, Valid N r) (budget : DivisorBudget (2*N) K)
    (dense : N≤K^12*R.card) (f g : ℤ → ℂ) (hf : slot N f) (hg : slot N g)
    (query : ∀ r ∈ R, Query N K b f g r) :
    ∃ θ Q X Y, Selected N K b R f g θ Q X Y := by
  have hk : 0<K := by omega
  have hp : ∀ {a : ℕ}, a≤481 → K^a≤ selectLoss K := fun ha => Nat.pow_le_pow_right hk ha
  have hJ : 2≤ selectLoss K := (by omega : 2≤K).trans (Nat.le_self_pow (by decide : 481≠0) _)
  have hL := grid_pos hN hk
  have : NeZero (gateGrid N K) := ⟨hL.ne'⟩
  change ∀ r ∈ R, ∃ θ : ℝ, _ ∧ _ at query
  choose! θ peaks using query
  have role (w : Option Bool) (u : ℤ → ℂ) (hu : slot N u)
      (hi : ∀ r ∈ R, High N u w r (θ r) (1/(K:ℝ)^96)) :
      P773Select.Role R (point (gateGrid N K) w θ) N (selectLoss K) :=
    endpoint_role hN (pow_pos hk 96) (le_refl (gateGrid N K)) (hp (by decide)) (gate_coeff hK)
      R valid budget w θ u hu (by simpa only [Nat.cast_pow] using hi)
  have upper : R.card ≤ selectLoss K*N := calc
    _ ≤ K^2*(4*N+1) := records_upper R valid budget
    _ ≤ K^2*(K*N) := Nat.mul_le_mul_left _ (by nlinarith only [hN, Nat.mul_le_mul_right N hK])
    _ = K^3*N := by rw [pow_succ K 2,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (hp (by decide))
  obtain ⟨Q,hQ,X,hX,Y,hY,joint,hd,gX,gY⟩ := P773Select.select_two hJ
    (dense.trans (Nat.mul_le_mul_right _ (hp (by decide)))) upper
    (role none f hf (fun r hr => (peaks r hr).1)) (role (some b) g hg (fun r hr => (peaks r hr).2))
  have liftPeak (w : Option Bool) (u : ℤ → ℂ) (hu : slot N u)
      (hi : ∀ r ∈ R, High N u w r (θ r) (1/(K:ℝ)^96)) := image_peak hN w θ u hu R (gate_mesh hk) hi
  have hwidth : 1/(2*(gateGrid N K:ℝ)) ≤ 1/(gateGrid N K:ℝ) := by
    apply one_div_le_one_div_of_le (Nat.cast_pos.mpr hL); linarith [(Nat.cast_nonneg (gateGrid N K) : (0:ℝ) ≤ _)]
  refine ⟨θ,Q,X,Y,hQ,hX,hY,joint,hd,gX,gY,fun r hr => joint_mark b θ (joint r hr).1 (joint r hr).2 hwidth,?_,?_⟩
  · intro p h; simpa only [div_div,mul_comm ((K:ℝ)^96) 2] using liftPeak none f hf (fun r hr => (peaks r hr).1) p (hX h)
  · intro p h; simpa only [div_div,mul_comm ((K:ℝ)^96) 2] using liftPeak (some b) g hg (fun r hr => (peaks r hr).2) p (hY h)

/-- Comparable shell height, with the `16` from `P773Gate.Family.heights`. -/
def Heights (P : ℕ) (r : SignedRecord) : Prop := P^2≤hypLength r.2 ∧ hypLength r.2≤16*P^2

theorem Valid.shell_box {N P : ℕ} (hP : 0<P) {r : SignedRecord} (v : Valid N r) (s : Heights P r) :
    SignedInBox (4*P) (2*N/P^2) r := by
  refine ⟨v.time.1,v.time.2.trans (by exact_mod_cast Nat.div_le_div_left s.1 (pow_pos hP 2)),
    v.1.1,v.1.2,?_⟩
  have hi : r.2.1^2+r.2.2^2≤16*P^2 := s.2
  nlinarith

/-- This fit holds with natural division and needs no asymptotic estimate. -/
theorem shell_fit (P N : ℕ) : (2*N/P^2)*(4*P)^2 ≤ 32*N := calc
  _ = 16*((2*N/P^2)*P^2) := by ring
  _ ≤ _ := by linarith only [Nat.div_mul_le_self (2*N) (P^2)]

/-- Plug the joint selection into the native signed-record chart. The allowed
parameter box grows from `4P` to `8P` as required by the product-leg change
of variables. Graphs and their real peaks stay the same, and it is only in the
polar family that the *same* time-sign reflection is applied to both graphs. -/
theorem Selected.toPolar {P N K : ℕ} (hP : 0<P) (hN : 0<N) (hK : 65536≤K)
    {b : Bool} {R : Finset SignedRecord} {f g : ℤ → ℂ} {θ Q X Y}
    (sel : Selected N K b R f g θ Q X Y) (valid : ∀ r ∈ R, Valid N r) (hs : ∀ r ∈ R, Heights P r) :
    ∃ o : Bool, PolarFamily (orientGraph o X) (orientGraph o Y) (8*P) N (2*N/P^2) (graphLoss K) 1584 := by
  have hk : 0<K := by omega
  have hKJ : K≤ selectLoss K := Nat.le_self_pow (by decide : 481≠0) _
  have hJB : selectLoss K ≤ graphLoss K := Nat.le_self_pow (by decide : 300≠0) _
  have hB : 32≤graphLoss K := (by omega : 32≤K).trans (hKJ.trans hJB)
  have hcoef : 32*(selectLoss K)^22 ≤ graphLoss K := calc
    _ ≤ selectLoss K*(selectLoss K)^22 := Nat.mul_le_mul_right _ ((by omega : 32≤K).trans hKJ)
    _ = (selectLoss K)^23 := (pow_succ' _ 22).symm
    _ ≤ _ := Nat.pow_le_pow_right (hk.trans_le hKJ) (by decide : 23≤300)
  have den : (2*N/P^2)*(4*P)^2 ≤ graphLoss K*Q.card := calc
    _ ≤ 32*N := shell_fit _ _
    _ ≤ 32*((selectLoss K)^22*Q.card) := Nat.mul_le_mul_left _ sel.dense
    _ ≤ _ := by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ hcoef
  have hL := grid_pos hN hk
  have : NeZero (gateGrid N K) := ⟨hL.ne'⟩
  have fit : N ≤ gateGrid N K := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (pow_pos hk 96))
  have hw : 1/(2*(gateGrid N K:ℝ)) ≤ (graphLoss K:ℝ)/N := by
    apply div_le_div₀ (by exact_mod_cast (Nat.zero_le (graphLoss K))) (by exact_mod_cast (by omega : 1≤graphLoss K))
      (by exact_mod_cast hN)
    have hf : (N:ℝ) ≤ (gateGrid N K:ℝ) := by exact_mod_cast fit
    linarith [(Nat.cast_nonneg (gateGrid N K) : (0:ℝ) ≤ _)]
  have pf := native_records_to_polar b hN (by omega : 2≤graphLoss K)
    ((shell_fit P N).trans (Nat.mul_le_mul_right _ hB)) (fun r hr => (valid r (sel.sub hr)).shell_box hP (hs r (sel.sub hr)))
    den sel.graph₀ sel.graph₁ (fun r hr => joint_mark b θ (sel.joint r hr).1 (sel.joint r hr).2 hw)
  simpa only [show 2*(4*P)=8*P by omega] using pf

/-- End-to-end polar version. Keep `Selected` for the peak information on the
*unreflected* graphs that will be used after `strip_orient_card`. -/
theorem shell_polar {P N K : ℕ} (hP : 0<P) (hN : 0<N) (hK : 65536≤K) (b : Bool)
    (R : Finset SignedRecord) (valid : ∀ r ∈ R, Valid N r) (hs : ∀ r ∈ R, Heights P r)
    (budget : DivisorBudget (2*N) K) (dense : N≤K^12*R.card) (f g : ℤ → ℂ)
    (hf : slot N f) (hg : slot N g) (query : ∀ r ∈ R, Query N K b f g r) :
    ∃ θ Q X Y, Selected N K b R f g θ Q X Y ∧ ∃ o : Bool,
      PolarFamily (orientGraph o X) (orientGraph o Y) (8*P) N (2*N/P^2) (graphLoss K) 1584 := by
  obtain ⟨θ,Q,X,Y,sel⟩ := select_native hN hK b R valid budget dense f g hf hg query
  exact ⟨θ,Q,X,Y,sel,sel.toPolar hP hN hK valid hs⟩

/-- The native direction map on the projected, sorted direction set. -/
def nativeDirs (a : ℕ × ℕ) : Dirs := ⟨hypLength a,legLength false a,legLength true a⟩

/-- Literal `Family.fiber` input on the *projected* direction set. Indexing
by the underlying sorted pairs (rather than by all their preimages) matters.
At the shell one can take `D=16*P²`; the supplied budget can be larger. -/
theorem direction_caps {D K : ℕ} (E : Finset (ℕ × ℕ)) (ord : ∀ a ∈ E, Ordered a)
    (top : ∀ a ∈ E, hypLength a≤D) (divs : DivisorBudget D K) :
    ∀ s ∈ ({Dirs.q,Dirs.u,Dirs.v} : Set (Dirs → ℕ)), ∀ j : ℕ,
      (E.filter fun a => s (nativeDirs a)=j).card ≤ K := by
  have role (w : Option Bool) (j : ℕ) : (E.filter fun a => roleLength w a=j).card ≤ K := by
    let F := E.filter fun a => roleLength w a=j
    rcases F.eq_empty_or_nonempty with he | ⟨a,ha⟩
    · change F.card≤K; simp [he]
    have h := mem_filter.mp ha
    have pos : 0<j := h.2 ▸ role_pos w (ord a h.1)
    have ub : j≤D := h.2 ▸ (role_le_hyp w a).trans (top a h.1)
    exact (role_fiber w F (fun z hz => ⟨ord z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)).trans (divs j pos ub)
  intro s hs j
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
  rcases hs with rfl|rfl|rfl
  · exact role none j
  · exact role (some false) j
  · exact role (some true) j

/-- No rounding-to-zero of the time scale on the actual shells. -/
theorem shell_time_eq {P : ℕ} (hP : 0<P) : 2*P^32/P^2 = 2*P^30 := by
  rw [show 2*P^32 = (2*P^30)*P^2 by rw [mul_assoc,←pow_add], Nat.mul_div_cancel _ (pow_pos hP 2)]

theorem graphLoss_eq (K : ℕ) : graphLoss K = K^144300 := by
  simp only [graphLoss,selectLoss,←pow_mul,Nat.reduceMul]

/-- All remaining scale comparisons used by `polarFamily_to_strips`, for
*any* exponent from that downstream theorem. Only one separation is needed:
`(graphLoss K)^C ≤ P`. The divisor input up to `2N` covers the larger `8P`
polar box as well. -/
theorem shell_strip_scales {P N K C : ℕ} (hn : N=P^32) (hK : 65536≤K) (hC : 0<C)
    (sep : (graphLoss K)^C≤P) :
    (graphLoss K)^C≤8*P ∧ (graphLoss K)^C*(8*P)^16≤N ∧
    2*N/P^2≤((8*P)^2)^64 ∧ N≤graphLoss K*(2*N/P^2)*(8*P)^2 ∧ (8*P)^2≤2*N := by
  subst N
  have hkB : K≤graphLoss K := (Nat.le_self_pow (by decide : 481≠0) K).trans
    (Nat.le_self_pow (by decide : 300≠0) (selectLoss K))
  have hP : 65536≤P := hK.trans (hkB.trans ((Nat.le_self_pow hC.ne' _).trans sep))
  have hp : 0<P := by omega
  have hp8 : P≤8*P := by omega
  have hb : 0<graphLoss K := (by omega : 0<K).trans_le hkB
  rw [shell_time_eq hp]
  refine ⟨sep.trans hp8,?_,?_,?_,?_⟩
  · rw [mul_pow]
    have hconst : 8^16 ≤ P^3 := (by decide : 8^16 ≤ 65536^3).trans (Nat.pow_le_pow_left hP _)
    calc _ ≤ P*(P^3*P^16) := Nat.mul_le_mul sep (Nat.mul_le_mul_right _ hconst)
         _ = P^20 := by ring
         _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
  · calc 2*P^30 ≤ P*P^30 := Nat.mul_le_mul_right _ (by omega)
         _ = P^31 := (pow_succ' P 30).symm
         _ ≤ P^(2*64) := Nat.pow_le_pow_right hp (by decide)
         _ ≤ (8*P)^(2*64) := Nat.pow_le_pow_left hp8 _
         _ = _ := pow_mul ..
  · calc P^32 = P^30*P^2 := pow_add P 30 2
         _ ≤ _ := Nat.mul_le_mul ((by omega : P^30≤2*P^30).trans (Nat.le_mul_of_pos_left _ hb))
           (Nat.pow_le_pow_left hp8 2)
  · calc (8*P)^2 = 64*P^2 := by ring
         _ ≤ P*P^2 := Nat.mul_le_mul_right _ (by omega)
         _ = P^3 := (pow_succ' P 2).symm
         _ ≤ P^32 := Nat.pow_le_pow_right hp (by decide)
         _ ≤ _ := by omega

end
end P773EndpointArith
