import Submission.SphericalSectionRank

/-!
# Real motion lines for points on the unit sphere

In a scalar-one chart a motion is a real quaternion `q` with `q.re = 1`.
It sends a unit pure quaternion `a` to `b` iff `q*a=b*q`. For `b≠-a`
this is exactly the affine packet used by `SphericalSectionRank`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Quaternion BigOperators Polynomial

namespace Erdos1083.SphericalMotion

open Erdos1083.SphericalSection
abbrev Vec := Fin 3 → ℝ

/-- Pure quaternion associated with a physical vector. -/
def pureVec : Vec →ₗ[ℝ] A where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Three imaginary coordinates. -/
def vec : A →ₗ[ℝ] Vec where
  toFun q := ![q.imI,q.imJ,q.imK]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

@[simp] theorem vec_pure (v : Vec) : vec (pureVec v) = v := by ext i; fin_cases i <;> rfl
@[simp] theorem pure_vec (q : A) (h : q.re = 0) : pureVec (vec q) = q := by
  refine Quaternion.ext _ _ ?_ rfl rfl rfl; exact h.symm
@[simp] theorem pure_re (v : Vec) : (pureVec v).re = 0 := rfl

def dot (x y : Vec) : ℝ := ∑ i, x i * y i

def rden (a b : A) : ℝ := (1-b*a).re

def baseQ (a b : A) : A := (rden a b)⁻¹ • (1-b*a)
def dirQ (a b : A) : A := (rden a b)⁻¹ • (a+b)

def realPacket (a b : A) (t : ℝ) : A := baseQ a b + t • dirQ a b

theorem lift_realPacket (a b : A) (t : ℝ) : lift (realPacket a b t) = packet a b (t:ℂ) := by
  simp only [realPacket, baseQ, dirQ, packet, map_add]
  ext <;> simp [den,rden, add_mul,mul_add,mul_assoc,mul_comm]

@[simp] theorem base_re {a b : A} (hn : rden a b ≠ 0) : (baseQ a b).re = 1 := by
  change (rden a b)⁻¹ * rden a b = 1; exact inv_mul_cancel₀ hn
@[simp] theorem dir_re {a b : A} (ha : Good a) (hb : Good b) : (dirQ a b).re = 0 := by
  change (rden a b)⁻¹ * (a.re+b.re) = 0; simp [ha.1,hb.1]

private theorem rden_ne {a b : A} (ha : Good a) (hb : Good b) (h : b ≠ -a) : rden a b ≠ 0 :=
  (denom_pos ha hb h).ne'

private theorem raw_intertwines {a b : A} (ha : Good a) (hb : Good b) :
    (1-b*a)*a = b*(1-b*a) := by
  rw [sub_mul, one_mul, mul_sub, mul_one, mul_assoc b a a, ← mul_assoc b b a, ha.sq, hb.sq,
    mul_neg_one b, neg_one_mul a, sub_neg_eq_add, sub_neg_eq_add, add_comm]

private theorem times_source {a b : A} (ha : Good a) : (1-b*a)*a = a+b := by
  rw [sub_mul, one_mul, mul_assoc, ha.sq, mul_neg_one, sub_neg_eq_add]

private theorem dir_intertwines {a b : A} (ha : Good a) (hb : Good b) :
    (a+b)*a = b*(a+b) := by rw [add_mul,mul_add,ha.sq,hb.sq,add_comm]

private theorem q_smul_mul (s : ℝ) (u v : A) : (s • u)*v = s • (u*v) := by
  rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul, mul_assoc]

private theorem q_mul_smul (u : A) (s : ℝ) (v : A) : u*(s • v) = s • (u*v) := by
  rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul, ← mul_assoc, ← Quaternion.coe_commutes s u, mul_assoc]

theorem match_realPacket {a b : A} (ha : Good a) (hb : Good b) (t : ℝ) :
    realPacket a b t * a = b * realPacket a b t := by
  rw [realPacket, add_mul, mul_add]
  simp only [baseQ,dirQ,q_smul_mul,q_mul_smul,raw_intertwines ha hb,dir_intertwines ha hb]

private theorem anticommutator {a : A} (ha : a.re=0) (p : A) :
    p*a+a*p = 2*((p.re : A)*a + ((p*a).re : A)) := by
  rw [two_mul]; ext <;> simp [ha] <;> ring

/-- Centralizer of a unit pure quaternion, with explicit coefficients. -/
theorem commuting_eq {a w : A} (ha : Good a) (hc : w*a=a*w) :
    w = (w.re : A) - (((w*a).re : ℝ) : A)*a := by
  have H := anticommutator ha.1 w
  rw [← hc, ← two_mul] at H
  have H' := mul_left_cancel₀ (show (2:A) ≠ 0 by intro hh; have := congrArg (fun x : A => x.re) hh; change (2:ℝ)=0 at this; norm_num at this) H
  have H'' := congrArg (fun p : A => - (p*a)) H'
  simpa only [mul_assoc, ha.sq, mul_neg_one, neg_neg, add_mul, neg_add_rev,
    sub_eq_add_neg, add_comm] using H''

/-- Exact fiber of a scalar-one quaternion motion. -/
theorem matches_iff {a b q : A} (ha : Good a) (hb : Good b) (hn : b ≠ -a) (hq : q.re = 1) :
    q*a=b*q ↔ ∃ t : ℝ, q = realPacket a b t := by
  constructor
  · intro H
    let u : A := 1-b*a
    have u0 : u ≠ 0 := by intro e; exact rden_ne ha hb hn (congrArg (fun q : A=>q.re) e)
    have huu : u*a=b*u := raw_intertwines ha hb
    let w := u⁻¹*q
    have hw : q=u*w := by simp [w,u0]
    have hwc : w*a=a*w := by
      apply mul_left_cancel₀ u0
      rw [←mul_assoc, ←hw, ←mul_assoc, huu, mul_assoc, ←hw,H]
    have hd := commuting_eq ha hwc
    have hq' : q = w.re • (1-b*a) - (w*a).re • (a+b) := by
      calc
        q = u*((w.re:A)-(((w*a).re:ℝ):A)*a) := hw.trans (congrArg (u*·) hd)
        _ = _ := by
          rw [mul_sub, Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul, q_mul_smul]
          rw [show u*a=a+b from times_source ha]
    have hs' := congrArg (fun q : A => q.re) hq'
    have hs : w.re * rden a b = 1 := by simpa [rden,hq,ha.1,hb.1] using hs'.symm
    have hd0 := rden_ne ha hb hn
    have hwr : w.re = (rden a b)⁻¹ := by field_simp [hd0]; exact hs
    refine ⟨-(w*a).re * rden a b, ?_⟩
    rw [hq', realPacket, baseQ, dirQ, hwr, smul_smul, mul_assoc (-(w*a).re), mul_inv_cancel₀ hd0,
      mul_one, neg_smul, sub_eq_add_neg]
  · rintro ⟨t,rfl⟩; exact match_realPacket ha hb t

/-- Quaternion conjugation by a fixed parameter, as a real linear map. -/
def action (q : A) : A →ₗ[ℝ] A where
  toFun p := q*p*q⁻¹
  map_add' p r := by simp [add_mul,mul_add]
  map_smul' t p := by simp only [RingHom.id_apply, q_mul_smul, q_smul_mul]

private theorem re_swap (a b : A) : (a*b).re = (b*a).re := by simp [mul_comm]

theorem action_re {q : A} (hq : q ≠ 0) (a : A) : (action q a).re = a.re := by
  change (q*a*q⁻¹).re = a.re
  rw [re_swap, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

theorem action_good {q a : A} (hq : q ≠ 0) (ha : Good a) : Good (action q a) := by
  refine ⟨(action_re hq a).trans ha.1, ?_⟩
  change Quaternion.normSq (q*a*q⁻¹) = 1
  simp [ha.2, Quaternion.normSq_ne_zero.mpr hq]

private theorem q1_ne {q : A} (hq : q.re=1) : q ≠ 0 := by intro h; simp [h] at hq

theorem action_eq_iff {q a b : A} (hq : q ≠ 0) : action q a = b ↔ q*a=b*q :=
  (isUnit_iff_ne_zero.mpr hq).mul_inv_eq_iff_eq_mul

/-- Image of source direction `a` under `I+Ad(q)`, expressed in three
coordinates. This is invertible for scalar-one `q`. -/
def tangentMap (q : A) : Vec →ₗ[ℝ] Vec :=
  vec.comp ((LinearMap.id (R:=ℝ) (M:=A) + action q).comp pureVec)

theorem tangentMap_bijective {q : A} (hq : q.re=1) : Function.Bijective (tangentMap q) := by
  suffices h : Function.Injective (tangentMap q) from ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro x hx
  let p := pureVec x
  have hp0 : p.re = 0 := rfl
  change vec (p + action q p) = 0 at hx
  have hA : (p + action q p).re = 0 := by simp [action_re (q1_ne hq), hp0]
  have hsum : p + action q p = 0 := by rw [←pure_vec _ hA, hx, map_zero]
  have hc : p*q + q*p = 0 := by simpa [action,add_mul,mul_assoc,q1_ne hq] using congrArg (·*q) hsum
  have hanti := anticommutator hp0 q
  rw [add_comm _ (p*q), hc, hq, Quaternion.coe_one,one_mul] at hanti
  have hh := congrArg vec hanti
  rw [two_mul, map_add, map_add] at hh
  simp only [p,vec_pure,map_zero] at hh
  have hz : ∀ r : ℝ, vec (r:A)=0 := fun _ => by ext i; fin_cases i <;> rfl
  simp only [hz,add_zero] at hh
  have hi (i : Fin 3) := congrFun hh i
  ext i; have H : 0 = x i+x i := hi i; change x i=0; linarith

private theorem sum_decompose (x : Vec) : ∑ i, x i • (Pi.single i 1 : Vec) = x := by
  ext j; simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]

def normalMap (n : Vec) : Vec →ₗ[ℝ] ℝ where
  toFun x := ∑ i, n i*x i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t _ := by simp [Finset.mul_sum, mul_left_comm]

/-- Every nonzero normal testing *packet directions* at one motion is a nonzero
great-circle normal on its matched source sites. Used on sign-partition walls. -/
theorem tangent_normal {q : A} (hq : q.re = 1) {n : Vec} (hn : n ≠ 0) :
    ∃ w : Vec, w ≠ 0 ∧ ∀ a b : A, Good a → Good b → b ≠ -a → q*a=b*q →
      dot n (vec (dirQ a b)) = 0 → dot w (vec a) = 0 := by
  let F : Vec →ₗ[ℝ] ℝ := (normalMap n).comp (tangentMap q)
  let w : Vec := fun i => F (Pi.single i 1)
  have hF (x : Vec) : dot w x = F x := by
    conv_rhs => rw [←sum_decompose x]
    simp [dot,w,mul_comm]
  refine ⟨w, ?_, ?_⟩
  · intro h
    apply hn; ext i
    obtain ⟨x,hx⟩ := (tangentMap_bijective hq).2 (Pi.single i 1)
    have h0 : dot w x = 0 := by simp [dot,h]
    rw [hF] at h0
    simpa [F,hx,normalMap,Pi.single_apply] using h0
  · intro a b ha hb hab H htest
    rw [hF]
    have hb' := (action_eq_iff (q1_ne hq)).mpr H
    have hs : tangentMap q (vec a) = vec (a+b) := by simp [tangentMap,pure_vec _ ha.1,hb']
    change normalMap n (tangentMap q (vec a)) = 0
    rw [hs]
    change normalMap n (vec ((rden a b)⁻¹ • (a+b))) = 0 at htest
    simp only [map_smul,smul_eq_mul,mul_eq_zero,inv_eq_zero, rden_ne ha hb hab,false_or] at htest
    exact htest

/-- Distinct non-antipodal pure unit quaternions do not commute. -/
theorem not_commuting {a c : A} (ha : Good a) (hc : Good c) (hne : c ≠ a) (hop : c ≠ -a) : c*a ≠ a*c := by
  intro H
  let r : ℝ := -(c*a).re
  have hr : c = (r:A)*a := by
    calc
      c = (c.re:A) - (((c*a).re:ℝ):A)*a := commuting_eq ha H
      _ = _ := by rw [hc.1,Quaternion.coe_zero,zero_sub,show (r:A) = -(↑(c*a).re : A) from Quaternion.coe_neg (c*a).re,neg_mul]
  have hs := congrArg Quaternion.normSq hr
  rw [map_mul, Quaternion.normSq_coe,ha.2,hc.2, mul_one] at hs
  have hsq : (r-1)*(r+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hsq with hp | hm
  · rw [show r=1 by linarith, Quaternion.coe_one,one_mul] at hr; exact hne hr
  · rw [show r= -1 by linarith, Quaternion.coe_neg, Quaternion.coe_one,neg_one_mul a] at hr; exact hop hr

private theorem two_commuters_scalar {a c w : A} (ha : Good a) (hc : Good c) (hne : c≠a) (hop : c≠-a)
    (ha' : w*a=a*w) (hc' : w*c=c*w) : w = (w.re:A) := by
  let r : ℝ := (w*a).re
  have he : w = (w.re:A) - (r:A)*a := commuting_eq ha ha'
  have hx : ((w.re:A) - (r:A)*a)*c = c*((w.re:A)-(r:A)*a) := congrArg (·*c) he.symm |>.trans (hc'.trans (congrArg (c*·) he))
  rw [sub_mul,mul_sub,Quaternion.coe_commutes w.re,←mul_assoc c,←Quaternion.coe_commutes r c,
    mul_assoc,mul_assoc] at hx
  have h := sub_right_inj.mp hx
  by_cases hr : r=0
  · simpa [hr] using he
  · have hq : (r:A) ≠ 0 := by intro H; apply hr; simpa using congrArg (fun z : A=>z.re) H
    exact False.elim (not_commuting ha hc hne hop (mul_left_cancel₀ hq h).symm)

/-- In the scalar-one chart two non-antipodal nontrivially distinct matched
source sites determine at most one motion point. -/
theorem eq_of_two_matches {a b c d p q : A} (ha : Good a) (hc : Good c) (hne : c≠a) (hop : c≠-a)
    (hp : p.re=1) (hq : q.re=1) (H₁ : p*a=b*p) (H₂ : p*c=d*p) (J₁ : q*a=b*q) (J₂ : q*c=d*q) : p=q := by
  let w := p⁻¹*q
  have H : p*w=q := by simp [w,q1_ne hp]
  have commutes (x y : A) (h1 : p*x=y*p) (h2 : q*x=y*q) : w*x=x*w := by
    apply mul_left_cancel₀ (q1_ne hp)
    rw [←mul_assoc,H,←mul_assoc,h1,mul_assoc,H,h2]
  have hw := two_commuters_scalar ha hc hne hop (commutes a b H₁ J₁) (commutes c d H₂ J₂)
  rw [hw] at H
  have hre := congrArg (fun x : A=>x.re) H
  simp [hp,hq] at hre
  simpa [hre] using H

theorem normSq_sub_good {a c : A} (ha : Good a) (hc : Good c) :
    Quaternion.normSq (a-c) = 2+2*(a*c).re := by
  have A := ha.2; have C := hc.2
  simp only [Quaternion.normSq_def', ha.1,hc.1] at A C
  simp [Quaternion.normSq_def',ha.1,hc.1]; nlinarith

private theorem perp_anti (a c : A) (ha : Good a) (hc : Good c) :
    (c+(((c*a).re : ℝ):A)*a)*a + a*(c+(((c*a).re : ℝ):A)*a)=0 := by
  have H := anticommutator ha.1 c
  rw [hc.1,Quaternion.coe_zero,zero_mul,zero_add] at H
  rw [add_mul,mul_add,mul_assoc,←mul_assoc a,←Quaternion.coe_commutes (c*a).re a,
    mul_assoc,ha.sq,mul_neg_one]
  have HH : c*a+a*c-2*(((c*a).re:ℝ):A)=0 := sub_eq_zero.mpr H
  rw [two_mul] at HH; abel_nf at HH ⊢; exact HH

private theorem perp_sq (a c : A) (ha : Good a) (hc : Good c) :
    (c+(((c*a).re : ℝ):A)*a)*(c+(((c*a).re : ℝ):A)*a) = -1 + ((((c*a).re)^2 : ℝ):A) := by
  let s : ℝ := (c*a).re
  have H := anticommutator ha.1 c
  rw [hc.1,Quaternion.coe_zero,zero_mul,zero_add] at H
  change (c+(s:A)*a)*(c+(s:A)*a) = -1 + ((s^2:ℝ):A)
  have H2 : (s:A)*(c*a)+(s:A)*(a*c) = (s:A)*(2*(s:A)) := by rw [← mul_add,H]
  rw [Quaternion.coe_pow]
  rw [mul_add,add_mul,add_mul, hc.sq,←mul_assoc c,←Quaternion.coe_commutes s c]
  have H3 : (s:A)*a*((s:A)*a) = -((s:A)*(s:A)) := by
    rw [mul_assoc,←mul_assoc a,←Quaternion.coe_commutes s a,mul_assoc,ha.sq,mul_neg_one,mul_neg]
  rw [mul_assoc (s:A) a c,mul_assoc (s:A) c a,H3,pow_two]
  rw [two_mul,mul_add] at H2
  calc
    _ = -1 + ((s:A)*(c*a)+(s:A)*(a*c)) - (s:A)*(s:A) := by abel
    _ = _ := by rw [H2]; abel

private theorem comm_and_match {a c e : A} (ha : Good a) (hc : Good c) (he : Good e) (hr : (c*a).re = (e*a).re) :
    ∃ t : A, t ≠ 0 ∧ t*a=a*t ∧ t*c=e*t := by
  let z : A := (((c*a).re:ℝ):A)*a
  let u := c+z
  let v := e+z
  have hu : u*a= -(a*u) := eq_neg_iff_add_eq_zero.mpr (perp_anti a c ha hc)
  have hv : v*a= -(a*v) := eq_neg_iff_add_eq_zero.mpr (by simpa only [v,z,hr] using perp_anti a e ha he)
  have H : u*u=v*v := by
    dsimp only [u,v,z]
    rw [perp_sq a c ha hc, hr,←perp_sq a e ha he]
  have finish (t : A) (ht : t*a=a*t) (huv : t*u=v*t) : t*c=e*t := by
    have hz : t*z=z*t := by dsimp only [z]; rw [←mul_assoc,←Quaternion.coe_commutes (c*a).re t, mul_assoc, ht,mul_assoc]
    rw [show c=u-z by simp [u], show e=v-z by simp [v], mul_sub,sub_mul,huv,hz]
  by_cases hu0 : u = 0
  · have hv0 : v = 0 := by simpa [hu0] using H.symm
    exact ⟨1,one_ne_zero,by simp,finish 1 (by simp) (by simp [hu0,hv0])⟩
  by_cases hplus : v+u = 0
  · have hvu : v = -u := eq_neg_of_add_eq_zero_left hplus
    have ha0 : a≠0 := by intro hh; have H := ha.2; simp [hh] at H
    exact ⟨a,ha0,rfl,finish a rfl (by rw [hvu,neg_mul,hu,neg_neg])⟩
  · let t := (v+u)*u
    have h1 : t*a=a*t := by
      change (v+u)*u*a=a*((v+u)*u)
      rw [mul_assoc,hu,mul_neg,←mul_assoc,add_mul,hu,hv,←neg_add,neg_mul,neg_neg,←mul_add,mul_assoc]
    have h2 : t*u=v*t := by
      change (v+u)*u*u=v*((v+u)*u)
      simp only [add_mul,mul_add,mul_assoc]
      have HH := congrArg (·*u) H
      rw [mul_assoc,mul_assoc] at HH
      rw [HH,add_comm]
    exact ⟨t,mul_ne_zero hplus hu0,h1,finish t h1 h2⟩

/-- For any ordered pair of congruent nonzero chords there exists a genuine
projective quaternion sending both source sites to their partners; no generic
position or nonparallelism of the two sources is required here. -/
theorem exists_two_matches {a b c d : A} (ha : Good a) (hb : Good b) (hc : Good c) (hd : Good d)
    (hop : b ≠ -a) (H : Quaternion.normSq (a-c) = Quaternion.normSq (b-d)) :
    ∃ q : A, q ≠ 0 ∧ q*a = b*q ∧ q*c=d*q := by
  let s : A := 1-b*a
  have hs : s≠0 := by intro e; exact rden_ne ha hb hop (congrArg (fun z : A=>z.re) e)
  have hs1 : s*a=b*s := raw_intertwines ha hb
  let e := action s⁻¹ d
  have he := action_good (inv_ne_zero hs) hd
  have h2 : s*e=d*s := by simp [e,action,←mul_assoc,hs]
  have h3 : action s (a*e) = b*d := by
    change s*(a*e)*s⁻¹ = b*d
    rw [←mul_assoc s, hs1,mul_assoc b s e,h2,←mul_assoc b d s,mul_assoc,mul_inv_cancel₀ hs,mul_one]
  have hr : (c*a).re=(e*a).re := by
    have h4 := congrArg (fun z : A=>z.re) h3
    rw [action_re hs] at h4
    rw [re_swap c,re_swap e,h4]
    rw [normSq_sub_good ha hc, normSq_sub_good hb hd] at H
    linarith
  obtain ⟨t,ht,h1,h2'⟩ := comm_and_match ha hc (show Good e from he) hr
  refine ⟨s*t,mul_ne_zero hs ht,?_,?_⟩
  · rw [mul_assoc,h1,←mul_assoc,hs1,mul_assoc]
  · rw [mul_assoc,h2',←mul_assoc,h2,mul_assoc]

/-- Scalar-one affine chart. -/
def chart (x : Vec) : A := 1+pureVec x

@[simp] theorem chart_re (x : Vec) : (chart x).re=1 := by simp [chart]
@[simp] theorem vec_chart (x : Vec) : vec (chart x)=x := by
  rw [chart,map_add,vec_pure,show vec 1=0 by ext i; fin_cases i <;> rfl,zero_add]

private theorem eq_of_vec_re {p q : A} (hr : p.re=q.re) (hv : vec p=vec q) : p=q :=
  Quaternion.ext _ _ hr (congrFun hv 0) (congrFun hv 1) (congrFun hv 2)

theorem chart_vec {q : A} (hq : q.re=1) : chart (vec q)=q := eq_of_vec_re (by simp [hq]) (by simp)

theorem match_chart_iff {x : Vec} {a b : A} (ha : Good a) (hb : Good b) (hop : b≠-a) :
    chart x*a=b*chart x ↔ ∃ t : ℝ, x=vec (baseQ a b) + t • vec (dirQ a b) := by
  rw [matches_iff ha hb hop (chart_re _)]
  refine exists_congr fun t => ⟨fun h => ?_,fun h => ?_⟩
  · simpa [realPacket] using congrArg vec h
  · apply eq_of_vec_re <;> simp [h,realPacket,base_re (rden_ne ha hb hop),dir_re ha hb]

private def lmul (a : A) : A →ₗ[ℝ] A where
  toFun x := a*x
  map_add' _ _ := mul_add ..
  map_smul' r x := q_mul_smul a r x

private def rmul (a : A) : A →ₗ[ℝ] A where
  toFun x := x*a
  map_add' _ _ := add_mul ..
  map_smul' r x := q_smul_mul r x a

private def realPart : A →ₗ[ℝ] ℝ := QuaternionAlgebra.reₗ (-1:ℝ) 0 (-1)

/-- A common target rotation puts **every** designated motion into our finite
scalar chart and leaves every source-target pair nonantipodal. Uses just
finite-subspace avoidance, not genericity of the input configurations. -/
theorem exists_common_chart (S T G : Finset A) (hST : ∀a∈S,∀b∈T,b≠-a) (hG : ∀q∈G,q≠0) :
    ∃ h : A, h ≠ 0 ∧ (∀ q ∈ G, (h*q).re ≠ 0) ∧ (∀ a ∈ S, ∀ b ∈ T, action h b ≠ -a) := by
  classical
  let F : (Unit ⊕ G ⊕ S × T) → Submodule ℝ A := fun i => match i with
    | .inl _ => ⊥
    | .inr (.inl q) => (realPart.comp (rmul q.1)).ker
    | .inr (.inr (a,b)) => (rmul b.1+lmul a.1).ker
  have hf (i) : F i ≠ ⊤ := by
    rcases i with _ | q | ⟨a,b⟩
    · exact bot_ne_top
    · intro H
      have hh : q.val⁻¹ ∈ F (.inr (.inl q)) := by rw [H]; trivial
      change (q.val⁻¹*q.val).re = 0 at hh
      simp [hG _ q.2] at hh
    · intro H
      have hh : (1:A) ∈ F (.inr (.inr (a,b))) := by rw [H]; trivial
      change 1*b.1+a.1*1=0 at hh
      rw [one_mul,mul_one] at hh
      exact hST _ a.2 _ b.2 (eq_neg_of_add_eq_zero_left hh)
  obtain ⟨h,hh⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F hf
  have h0 : h ≠ 0 := fun H => hh (.inl ()) (by simp [H,F])
  refine ⟨h,h0,fun q hq => hh (.inr (.inl ⟨q,hq⟩)),?_⟩
  intro a ha b hb H
  apply hh (.inr (.inr (⟨a,ha⟩,⟨b,hb⟩)))
  change h*b+a*h=0
  rw [(action_eq_iff h0).mp H,neg_mul,neg_add_cancel]

def normalize (p : A) : A := p.re⁻¹ • p

@[simp] theorem normalize_re {p : A} (hr : p.re≠0) : (normalize p).re=1 := by
  change p.re⁻¹*p.re=1; exact inv_mul_cancel₀ hr

theorem normalize_match {p a b : A} (h : p*a=b*p) : (normalize p)*a=b*(normalize p) := by
  rw [normalize,q_smul_mul,q_mul_smul,h]

/-- Pre-rotating the target converts a pair match into a scalar-one parameter
in the prescribed chart. -/
theorem shifted_match {h p a b : A} (hh : h≠0) (H : p*a=b*p) :
    normalize (h*p)*a = action h b * normalize (h*p) := by
  apply normalize_match
  rw [mul_assoc,H]
  change h*(b*p)=(h*b*h⁻¹)*(h*p)
  rw [mul_assoc (h*b), inv_mul_cancel_left₀ hh, mul_assoc]

end Erdos1083.SphericalMotion
