import Submission.RadiusPair

/-! # A two-coordinate field chart with a swap for the chord correspondence -/
noncomputable section
open Polynomial
namespace Erdos104.RadiusPair

/-- Ring maps out of `K(√d)`, allowing a nonstandard embedding of the ground field. -/
private def quadLift {S T : Type*} [CommRing S] [CommRing T] {d:S} (f:S→+*T) (x:T) (h:x^2=f d) :
    QuadraticAlgebra S d 0 →+* T where
  toFun z := f z.re + f z.im*x
  map_zero' := by simp
  map_one' := by change f 1 + f 0*x=1; simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    simp [← h]; ring

private lemma not_sq_ext {S : Type*} [Field S] [CharZero S] {d e : S}
    (he : ∀ a:S, a^2≠e) (hde : ∀a:S, a^2≠d*e) (a : QuadraticAlgebra S d 0) :
    a^2 ≠ algebraMap S _ e := by
  intro h
  have hre : a.re^2+d*a.im^2=e := by simpa [sq,mul_assoc] using congrArg QuadraticAlgebra.re h
  have him : a.re*a.im+a.im*a.re=0 := by simpa [sq] using congrArg QuadraticAlgebra.im h
  by_cases h0 : a.im=0
  · exact he _ (by simpa [h0] using hre)
  · have h1 : a.re=0 := by apply mul_right_cancel₀ h0; linear_combination him/2
    apply hde (d*a.im); rw [h1] at hre; linear_combination d*hre

private lemma trasc_of_ne_scalar {E K : Type*} [Field E] [Field K] [IsAlgClosed E] [Algebra E K] {t:K}
    (h : ∀e:E, algebraMap E K e≠t) : Transcendental E t := by
  intro hint
  let J := IntermediateField.adjoin E {t}
  have : Algebra.IsAlgebraic E J := IntermediateField.isAlgebraic_adjoin_simple hint.isIntegral
  have he := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic J
  have ht : t∈J := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  rw [he] at ht
  obtain ⟨a,ha⟩ := ht
  exact h a ha

abbrev Tfield := RatFunc ℂ
def kC (z:ℂ) : Tfield := algebraMap ℂ Tfield z
abbrev t₀ : Tfield := RatFunc.X

structure Site where
  R : ℂ
  p : ℂ
  P : ℂ
  nzR : R ≠ 0
  nzp : p ≠ 0
  off : p*P ≠ R

namespace Site
variable (s : Site)

def a := A (kC s.R) (kC s.p) (kC s.P) t₀
def b := B (kC s.R) (kC s.p) (kC s.P) t₀
def c := C₀ (kC s.R) (kC s.p) (kC s.P) t₀
def d := delta (kC s.R) (kC s.p) (kC s.P) t₀
def sc := kC (s.R*(s.p*s.P-s.R))

private abbrev π₀ := algebraMap ℂ[X] Tfield
private lemma pi_C (z:ℂ) : π₀ (C z) = kC z := RatFunc.algebraMap_C z
lemma d_eq : s.d = π₀ (Delta s.R s.p s.P) := by
  unfold d Delta; rw [map_delta,pi_C,pi_C,pi_C,RatFunc.algebraMap_X]
lemma d_nonsq (r : Tfield) : r^2 ≠ s.d := by rw [d_eq]; exact delta_nonsquare s.nzp s.off _
lemma sc_ne : s.sc ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ Tfield).injective).mpr
    (mul_ne_zero s.nzR (sub_ne_zero.mpr s.off))
lemma a_ne : s.a ≠ 0 := by
  have he : s.a = π₀ (A (C s.R) (C s.p) (C s.P) X) := by rw [a,map_A,pi_C,pi_C,pi_C,RatFunc.algebraMap_X]
  rw [he,map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)]
  intro H; have hz := congrArg (evalRingHom s.p) H
  rw [map_A] at hz; simp only [coe_evalRingHom,eval_C,eval_X,A_self,map_zero,neg_eq_zero,sq_eq_zero_iff,sub_eq_zero] at hz
  exact s.off hz

lemma discr : s.b^2-4*s.a*s.c=s.sc^2*s.d := by
  unfold a b c sc d; rw [disc_factor]; simp [kC]

abbrev Ext := QuadraticAlgebra Tfield s.d 0
instance fact : Fact (∀ r : Tfield, r^2 ≠ s.d+0*r) := ⟨by simpa using s.d_nonsq⟩
abbrev j := algebraMap Tfield s.Ext
abbrev ω : s.Ext := QuadraticAlgebra.omega

def t : s.Ext := ⟨-s.b/(2*s.a),s.sc/(2*s.a)⟩

lemma t_word : 2*(s.j s.a)*s.t + s.j s.b = s.j s.sc*s.ω := by
  rw [show (2:s.Ext)=s.j 2 from (map_ofNat ..).symm]
  ext <;> simp [t, QuadraticAlgebra.algebraMap_eq] <;> field_simp [s.a_ne] <;> ring
lemma t_im : s.t.im ≠ 0 := div_ne_zero s.sc_ne (mul_ne_zero (by norm_num) s.a_ne)

lemma t_tr : Transcendental ℂ s.t := by
  apply trasc_of_ne_scalar; intro z he; exact s.t_im (show s.t.im=0 by rw [← he]; rfl)

private def ev := (aeval s.t : ℂ[X] →ₐ[ℂ] s.Ext).toRingHom

def φ := RatFunc.liftRingHom s.ev (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp s.t_tr))

lemma phi_X : s.φ t₀=s.t := by
  rw [t₀,← RatFunc.algebraMap_X,φ,RatFunc.liftRingHom_algebraMap]; exact aeval_X _
lemma phi_C (z:ℂ) : s.φ (kC z)=s.j (kC z) := by
  rw [← pi_C,φ,RatFunc.liftRingHom_algebraMap]; exact aeval_C _ _

lemma t_hit : F (s.j (kC s.R)) (s.j (kC s.p)) (s.j (kC s.P)) s.t (s.j t₀) = 0 := by
  have hw : s.ω*s.ω = s.j s.d := by simp [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have he := congrArg (fun u : s.Ext => u*u) s.t_word
  have hD := congrArg s.j s.discr
  simp only [map_sub,map_mul,map_pow,map_ofNat] at hD
  have hh : (s.j s.a) * (s.j s.a*s.t^2 + s.j s.b*s.t + s.j s.c)=0 := by
    linear_combination (he + (s.j s.sc)^2*hw - hD)/4
  have ha : s.j s.a ≠ 0 := (map_ne_zero_iff _ s.j.injective).mpr s.a_ne
  simpa only [a,b,c,map_A,map_B,map_C₀,F] using (mul_eq_zero.mp hh).resolve_left ha

private def ω' := (2*(s.φ s.a)*(s.j t₀) +s.φ s.b)/(s.φ s.sc)
private lemma ω'_sq : s.ω'^2 = s.φ s.d := by
  have hh : s.φ s.a*(s.j t₀)^2+s.φ s.b*(s.j t₀)+s.φ s.c=0 := by
    simpa only [a,b,c,map_A,map_B,map_C₀,phi_C,phi_X,F] using (F_swap _ _ _ (s.j t₀) s.t).trans s.t_hit
  have hD := congrArg s.φ s.discr
  simp only [map_sub,map_mul,map_pow,map_ofNat] at hD
  have hn : s.φ s.sc ≠ 0 := (map_ne_zero_iff _ s.φ.injective).mpr s.sc_ne
  rw [ω',div_pow,div_eq_iff (pow_ne_zero _ hn)]
  linear_combination hD + 4*s.φ s.a*hh

/-- The two coordinates can be exchanged while staying in the same field. -/
def swap : s.Ext →+* s.Ext := quadLift s.φ s.ω' s.ω'_sq
@[simp] lemma swap_j (z : Tfield) : s.swap (s.j z)=s.φ z := by simp [swap,quadLift,QuadraticAlgebra.algebraMap_eq]
lemma swap_ω : s.swap s.ω = s.ω' := by simp [swap,quadLift,ω]
lemma swap_t : s.swap s.t = s.j t₀ := by
  have h := congrArg s.swap s.t_word
  simp only [map_mul,map_add,map_ofNat,swap_j,swap_ω] at h
  have hn : s.φ s.sc ≠ 0 := (map_ne_zero_iff _ s.φ.injective).mpr s.sc_ne
  have ha : s.φ s.a ≠ 0 := (map_ne_zero_iff _ s.φ.injective).mpr s.a_ne
  dsimp [ω'] at h; rw [mul_div_cancel₀ _ hn] at h
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:s.Ext)≠0) ha)
  linear_combination h

lemma no_sq_over_ext (e : Tfield) (he : ∀a:Tfield, a^2≠e) (hde : ∀a:Tfield, a^2≠s.d*e) (a:s.Ext) :
    a^2≠s.j e := not_sq_ext he hde a

end Site
end Erdos104.RadiusPair
