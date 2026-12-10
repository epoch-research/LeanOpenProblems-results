import Mathlib

/-! Finite complex three-ruler variance obstruction. -/
namespace Erdos101.PacketGap
noncomputable section
open Finset
open scoped Classical

structure Law (E : Type*) [Fintype E] where
  weight : E → ℝ
  nonneg : ∀ e, 0 ≤ weight e
  total : ∑ e, weight e = 1

namespace Law
variable {E : Type*} [Fintype E] (P : Law E)
def avg (x : E → ℝ) : ℝ := ∑ e, P.weight e * x e

def Mass (B : E → Prop) : ℝ := P.avg fun e => if B e then 1 else 0

lemma avg_mono {x y : E → ℝ} (h : ∀ e, x e ≤ y e) : P.avg x ≤ P.avg y :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (P.nonneg e)
lemma avg_nonneg {x : E → ℝ} (h : ∀ e, 0 ≤ x e) : 0 ≤ P.avg x :=
  sum_nonneg fun e _ => mul_nonneg (P.nonneg e) (h e)
@[simp] lemma avg_const (c : ℝ) : P.avg (fun _ => c) = c := by simp [avg,←sum_mul,P.total]
lemma avg_add (x y : E → ℝ) : P.avg (fun e => x e + y e) = P.avg x + P.avg y := by
  simp [avg, mul_add, sum_add_distrib]
lemma avg_sub (x y : E → ℝ) : P.avg (fun e => x e - y e) = P.avg x - P.avg y := by
  simp [avg, mul_sub, sum_sub_distrib]
lemma avg_smul (t : ℝ) (x : E → ℝ) : P.avg (fun e => t * x e) = t * P.avg x := by
  simp [avg,mul_left_comm,mul_sum]
lemma mass_nonneg (B : E → Prop) : 0 ≤ P.Mass B := P.avg_nonneg (fun e => by split <;> norm_num)
lemma mass_mono {A B : E → Prop} (h : ∀ e, A e → B e) : P.Mass A ≤ P.Mass B := by
  apply P.avg_mono
  intro e
  by_cases ha : A e <;> by_cases hb : B e <;> simp_all
lemma mass_or (A B : E → Prop) : P.Mass (fun e => A e ∨ B e) ≤ P.Mass A + P.Mass B := by
  unfold Mass
  rw [←avg_add]
  apply P.avg_mono
  intro e; by_cases h : A e <;> by_cases h' : B e <;> simp [h,h']
lemma mass_and (A B : E → Prop) : P.Mass (fun e => A e ∧ B e) = P.avg
    (fun e => (if A e then 1 else 0) * (if B e then 1 else 0)) := by
  unfold Mass
  congr 1; ext e; by_cases h : A e <;> by_cases h' : B e <;> simp [h,h']

variable {S : Type*}
/-- Bounded product test error.  The tests are unweighted functions of just the indicated
single observed sites. Total variation distance of the pair table from its marginal product
implies this estimate with its `l¹` norm as `δ`. -/
def NearProd (p : Fin 3 → E → S) (δ : ℝ) : Prop :=
  ∀ (i j : Fin 3), i ≠ j → ∀ (f g : S → ℝ) A B, (∀ s, |f s| ≤ A) → (∀ s, |g s| ≤ B) →
    |P.avg (fun e => f (p i e) * g (p j e)) - P.avg (fun e => f (p i e)) * P.avg (fun e => g (p j e))| ≤ δ * A * B

lemma mass_pair_bound {p : Fin 3 → E → S} {δ h : ℝ} (near : P.NearProd p δ)
    (i j : Fin 3) (hij : i ≠ j) (A B : S → Prop)
    (ha : P.Mass (fun e => A (p i e)) ≤ h) (hb : P.Mass (fun e => B (p j e)) ≤ h) :
    P.Mass (fun e => A (p i e) ∧ B (p j e)) ≤ h^2+δ := by
  have oneB (F : S → Prop) : ∀ s, |(if F s then (1:ℝ) else 0)| ≤ 1 := by
    intro s; split <;> norm_num
  have hz := near i j hij _ _ 1 1 (oneB A) (oneB B)
  simp only [mul_one] at hz
  rw [P.mass_and]
  have hprod := mul_le_mul ha hb (P.mass_nonneg _) ((P.mass_nonneg _).trans ha)
  unfold Mass at hprod
  nlinarith only [(abs_le.mp hz).2,hprod]

def varR (x : E → ℝ) := P.avg (fun e => (x e)^2) - (P.avg x)^2

lemma varR_centered (x : E → ℝ) : P.avg (fun e => (x e - P.avg x)^2) = P.varR x := by
  rw [show (fun e => (x e-P.avg x)^2) = fun e => ((x e)^2-(2*P.avg x)*(x e)) + (P.avg x)^2 by ext e;ring]
  rw [P.avg_add,P.avg_sub,P.avg_smul,P.avg_const]
  unfold varR; ring

lemma varR_three (x y z : E → ℝ) {B : ℝ}
    (hxy : |P.avg (fun e => x e*y e)-P.avg x*P.avg y|≤B)
    (hxz : |P.avg (fun e => x e*z e)-P.avg x*P.avg z|≤B)
    (hyz : |P.avg (fun e => y e*z e)-P.avg y*P.avg z|≤B) :
    P.varR x + P.varR y + P.varR z ≤ P.avg (fun e => (x e + y e + z e)^2) + 6*B := by
  rw [show (fun e => (x e+y e+z e)^2) = fun e => ((x e)^2+(y e)^2+(z e)^2) + 2*(x e*y e+x e*z e+y e*z e) by ext e; ring]
  simp only [P.avg_add,P.avg_smul,varR]
  nlinarith only [(abs_le.mp hxy).1,(abs_le.mp hxz).1,(abs_le.mp hyz).1,sq_nonneg (P.avg x+P.avg y+P.avg z)]

def center (x : E → ℂ) : ℂ := ⟨P.avg fun e => (x e).re, P.avg fun e => (x e).im⟩

def varC (x : E → ℂ) : ℝ := P.avg fun e => ‖x e - P.center x‖^2

lemma varC_parts (x : E → ℂ) : P.varC x = P.varR (fun e => (x e).re) + P.varR (fun e => (x e).im) := by
  unfold varC
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,center,←sq]
  rw [P.avg_add,P.varR_centered,P.varR_centered]

lemma varC_three {p : Fin 3 → E → S} {δ M : ℝ} (near : P.NearProd p δ)
    (f : Fin 3 → S → ℂ) (hf : ∀ i s, ‖f i s‖ ≤ M) :
    P.varC (f 0 ∘ p 0) + P.varC (f 1 ∘ p 1) + P.varC (f 2 ∘ p 2) ≤
      P.avg (fun e => ‖f 0 (p 0 e) + f 1 (p 1 e) + f 2 (p 2 e)‖^2) + 12*(δ*M*M) := by
  have h (r : ℂ → ℝ) (hr : ∀ z, |r z| ≤ ‖z‖) := P.varR_three (fun e => r (f 0 (p 0 e)))
    (fun e => r (f 1 (p 1 e))) (fun e => r (f 2 (p 2 e)))
    (near 0 1 (by decide) (r ∘ f 0) (r ∘ f 1) M M (fun s => (hr _).trans (hf 0 s)) (fun s => (hr _).trans (hf 1 s)))
    (near 0 2 (by decide) (r ∘ f 0) (r ∘ f 2) M M (fun s => (hr _).trans (hf 0 s)) (fun s => (hr _).trans (hf 2 s)))
    (near 1 2 (by decide) (r ∘ f 1) (r ∘ f 2) M M (fun s => (hr _).trans (hf 1 s)) (fun s => (hr _).trans (hf 2 s)))
  simp only [varC_parts, Function.comp_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im,←sq, P.avg_add]
  linarith only [h Complex.re Complex.abs_re_le_norm,h Complex.im Complex.abs_im_le_norm]

lemma tail_three {p : Fin 3 → E → S} {δ h : ℝ} (near : P.NearProd p δ) (L : S → Prop)
    (A : E → Prop) (hcover : ∀ e, A e → ∀ i j, i ≠ j → L (p i e) ∨ L (p j e))
    (hsmall : ∀ i, P.Mass (fun e => L (p i e)) ≤ h) : P.Mass A ≤ 3*(h^2+δ) := by
  let B (i j : Fin 3) (e : E) := L (p i e) ∧ L (p j e)
  have hst (i j : Fin 3) (hij : i ≠ j) : P.Mass (B i j) ≤ h^2+δ :=
    P.mass_pair_bound near i j hij L L (hsmall i) (hsmall j)
  have hsub : P.Mass A ≤ P.Mass (fun e => B 0 1 e ∨ B 0 2 e ∨ B 1 2 e) := by
    apply P.mass_mono
    intro e he; unfold B
    have h01 := hcover e he 0 1 (by decide)
    have h02 := hcover e he 0 2 (by decide)
    have h12 := hcover e he 1 2 (by decide)
    tauto
  linarith only [hsub, P.mass_or (B 0 1) (fun e => B 0 2 e ∨ B 1 2 e), P.mass_or (B 0 2) (B 1 2),
    hst 0 1 (by decide), hst 0 2 (by decide), hst 1 2 (by decide)]

lemma trunc_bound (A : E → Prop) (f : E → ℂ) (C η : ℝ)
    (h : ∀ e, ‖f e‖ ≤ C) (h' : ∀ e, ¬A e → ‖f e‖ ≤ η) :
    P.avg (fun e => ‖f e‖^2) ≤ η^2 + C^2 * P.Mass A := by
  unfold Mass
  rw [←P.avg_smul, ←P.avg_const (η^2), ←P.avg_add]
  apply P.avg_mono
  intro e
  by_cases ha : A e
  · simp only [if_pos ha, mul_one]; nlinarith only [sq_nonneg η, pow_le_pow_left₀ (norm_nonneg _) (h e) 2]
  · simpa [ha] using pow_le_pow_left₀ (norm_nonneg _) (h' e ha) 2

lemma dispersion (A O : E → Prop) (x y : E → ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hfar : ∀ e, O e → ¬ A e → d < ‖x e-P.center x‖ ∨ d < ‖y e-P.center y‖) :
    d^2 * P.Mass O ≤ d^2 * P.Mass A + P.varC x + P.varC y := by
  unfold Mass varC
  rw [←P.avg_smul, ←P.avg_smul, ←P.avg_add, ←P.avg_add]
  apply P.avg_mono
  intro e
  by_cases ho : O e <;> by_cases ha : A e <;> simp only [ho, ha, if_pos, if_false, mul_zero,mul_one]
  · nlinarith only [sq_nonneg ‖x e-P.center x‖, sq_nonneg ‖y e-P.center y‖]
  · rcases hfar e ho ha with h|h
    · nlinarith only [pow_le_pow_left₀ hd h.le 2,sq_nonneg ‖y e-P.center y‖]
    · nlinarith only [pow_le_pow_left₀ hd h.le 2,sq_nonneg ‖x e-P.center x‖]
  all_goals positivity

end Law

def big (T : ℝ) (m b : ℂ) := T < ‖m‖ ∨ T < ‖b‖

def sym (τ : Fin 3 → ℂ) : Fin 3 → ℂ := ![τ 1-τ 2, τ 2-τ 0, τ 0-τ 1]

lemma sym_abs_le (τ : Fin 3 → ℂ) {K : ℝ} (ht : ∀ i, ‖τ i‖≤K) (i : Fin 3) : ‖sym τ i‖≤2*K := by
  fin_cases i <;> dsimp [sym] <;> apply (norm_sub_le ..).trans <;> linarith [ht 0, ht 1, ht 2]
lemma sym_abs_ge (τ : Fin 3 → ℂ) {K : ℝ} (ht : ∀ i j, i≠j → 1 ≤ K*‖τ i-τ j‖) (i : Fin 3) : 1 ≤ K*‖sym τ i‖ := by
  fin_cases i <;> first | exact ht 1 2 (by decide) | exact ht 2 0 (by decide) | exact ht 0 1 (by decide)

def clip (M : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ M then z else 0
@[simp] lemma clip_pos {z : ℂ} {M : ℝ} (h : ‖z‖≤ M) : clip M z=z := if_pos h
lemma clip_le {M : ℝ} (h : 0≤M) (z : ℂ) : ‖clip M z‖ ≤ M := by unfold clip; split <;> simp_all

/-- If two transverse observations are small, their generating line parameters cannot be huge. -/
lemma not_big_of_two {C : ℝ} (hC : 1 ≤ C) {m b t u : ℂ} (ht : ‖t‖ ≤ C)
    (hs : 1 ≤ C*‖t-u‖) (hp : ‖m*t+b‖≤2*C) (hq : ‖m*u+b‖≤2*C) : ¬big (10*C^3) m b := by
  have h1 := norm_sub_le (m*t+b) (m*u+b)
  rw [show m*t+b-(m*u+b)=m*(t-u) by ring,norm_mul] at h1
  have hnm : ‖m‖ ≤ 4*C^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hs (norm_nonneg m),
      mul_le_mul_of_nonneg_left (h1.trans (add_le_add hp hq)) (show 0 ≤ C by linarith)]
  have hnb := norm_sub_le (m*t+b) (m*t)
  rw [add_sub_cancel_left, norm_mul] at hnb
  have him := mul_le_mul hnm ht (norm_nonneg t) (by positivity)
  have hc' : C ≤ C^3 := by nlinarith [sq_nonneg (C-1),mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hC)]
  unfold big
  push Not
  constructor <;> nlinarith only [hnm,hnb,hp,him,hc',mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hC)]

lemma not_big_obs {m b t : ℂ} {R C:ℝ} (h : ¬big R m b) (ht : ‖t‖≤C) (hC : 1≤C) :
    ‖m*t+b‖≤2*C*R := by
  unfold big at h; push Not at h
  have hR := (norm_nonneg _).trans h.1
  have h1 := norm_add_le (m*t) b
  rw [norm_mul] at h1
  nlinarith only [h1,h.2,mul_le_mul h.1 ht (norm_nonneg _) hR, mul_le_mul_of_nonneg_right hC hR]

lemma narrow_sum {m b : ℂ} (t τ : Fin 3 → ℂ) {C ε T : ℝ} (hC : 0 ≤ C)
    (hT : ‖m‖ ≤ T) (ht : ∀ i, ‖τ i‖≤C) (hε : ∀ i, ‖t i-τ i‖≤ε) :
    ‖sym τ 0*(m*t 0+b) + sym τ 1*(m*t 1+b) + sym τ 2*(m*t 2+b)‖ ≤ 6*C*T*ε := by
  let d := fun i => sym τ i*(t i-τ i)
  have hd (i : Fin 3) : ‖d i‖ ≤ (2*C)*ε := by
    dsimp [d]; rw [norm_mul]
    exact mul_le_mul (sym_abs_le τ ht i) (hε i) (norm_nonneg _) (by positivity)
  have ht' : 0 ≤ T := (norm_nonneg _).trans hT
  rw [show sym τ 0*(m*t 0+b) + sym τ 1*(m*t 1+b) + sym τ 2*(m*t 2+b)=m*(d 0+d 1+d 2) by dsimp [d,sym]; ring,norm_mul]
  have hsum := (norm_add_le (d 0+d 1) (d 2)).trans (add_le_add_left (norm_add_le _ _) _)
  exact (mul_le_mul hT (hsum.trans (add_le_add (add_le_add (hd 0) (hd 1)) (hd 2))) (norm_nonneg _) ht').trans_eq (by ring)

def recoverM (τ : Fin 3 → ℂ) (u v : ℂ) := (u/(sym τ 0) - v/(sym τ 1))/(τ 0-τ 1)
def recoverB (τ : Fin 3 → ℂ) (u v : ℂ) := u/(sym τ 0) - recoverM τ u v * τ 0

lemma recovery (t τ : Fin 3 → ℂ) {C ε T d : ℝ} (hC : 1 ≤ C)
    (ht : ∀ i, ‖τ i‖≤C) (hsep : ∀ i j, i≠j → 1 ≤ C*‖τ i-τ j‖)
    (hε : ∀ i, ‖t i-τ i‖ ≤ ε) {m b u v : ℂ} (hm : ‖m‖≤T) (hd : 0 ≤ d)
    (hu : ‖sym τ 0*(m*t 0+b)-u‖ ≤ d) (hv : ‖sym τ 1*(m*t 1+b)-v‖ ≤ d)
    (hscale : 6*C^2*(C*d+T*ε) ≤ 1) :
    ¬big (1/2) (m-recoverM τ u v) (b-recoverB τ u v) := by
  have hC' : 0 ≤ C := by linarith
  have hT := (norm_nonneg _).trans hm
  have heps := (norm_nonneg _).trans (hε 0)
  let H := C*d+T*ε
  have hH : 0 ≤ H := by positivity
  have aux (i : Fin 3) (x : ℂ) (hx : ‖sym τ i*(m*t i+b)-x‖≤d) : ‖m*τ i+b - x/sym τ i‖ ≤ H := by
    have hsi := sym_abs_ge τ hsep i
    have hni : sym τ i ≠ 0 := by intro he; norm_num [he] at hsi
    have hi : ‖(sym τ i*(m*t i+b)-x)/sym τ i‖ ≤ C*d := by
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hni)]
      nlinarith only [hx,mul_le_mul_of_nonneg_left hsi hd]
    have heq : m*τ i+b-x/sym τ i = (sym τ i*(m*t i+b)-x)/sym τ i - m*(t i-τ i) := by field_simp;ring
    rw [heq]; apply (norm_sub_le ..).trans
    rw [norm_mul]; exact add_le_add hi (mul_le_mul hm (hε i) (norm_nonneg _) hT)
  let m' := recoverM τ u v
  let b' := recoverB τ u v
  have hsep' := hsep 0 1 (by decide)
  have hn' : τ 0-τ 1 ≠ 0 := by intro he; norm_num [he] at hsep'
  have hm0 : (m-m')*(τ 0-τ 1) = (m*τ 0+b - u/sym τ 0) - (m*τ 1+b - v/sym τ 1) := by
    dsimp [m',recoverM]; field_simp; ring
  have hm' : ‖m-m'‖ ≤ 2*C*H := by
    have h := ((norm_sub_le ..).trans (add_le_add (aux _ _ hu) (aux _ _ hv)))
    rw [← hm0,norm_mul] at h
    nlinarith only [mul_le_mul_of_nonneg_left h hC',mul_le_mul_of_nonneg_left hsep' (norm_nonneg (m-m'))]
  have hb0 : b-b' = (m*τ 0+b-u/sym τ 0)-(m-m')*τ 0 := by dsimp [m',b',recoverB]; ring
  have hb' : ‖b-b'‖ ≤ H + (2*C*H)*C := by
    rw [hb0]; apply (norm_sub_le ..).trans; rw [norm_mul]
    exact add_le_add (aux _ _ hu) (mul_le_mul hm' (ht 0) (norm_nonneg _) (by positivity))
  change 6*C^2*H ≤ 1 at hscale
  change ¬big _ (m-m') (b-b')
  have hi : 1 ≤ C^2 := by nlinarith [sq_nonneg (C-1)]
  have hp : C ≤ C^2 := by nlinarith [mul_nonneg hC' (sub_nonneg.mpr hC)]
  unfold big; push Not
  constructor <;> nlinarith only [hm',hb',hscale,mul_le_mul_of_nonneg_right hi hH,mul_le_mul_of_nonneg_right hp hH]

variable {E : Type*} [Fintype E] (P : Law E)

def Obs (t : Fin 3 → E → ℂ) (m b : E → ℂ) (i : Fin 3) (e : E) : ℂ × ℂ := (t i e,m e*t i e+b e)

set_option maxHeartbeats 800000 in
/-- Normalized three-packet bound; `big 1` is the complement of the closed unit polydisc
in the generating `(m,b)` space. The last two real parameters cut off a small variance. -/
lemma normalized_bound {C δ ε h d : ℝ} (hC : 1≤C) (hd : 0≤d)
    (t : Fin 3 → E → ℂ) (m b : E → ℂ) (τ : Fin 3 → ℂ)
    (ht : ∀ i e, ‖t i e‖ ≤ C) (hsep : ∀ i j, i ≠ j → ∀ e, 1 ≤ C*‖t i e-t j e‖)
    (ht' : ∀ i, ‖τ i‖ ≤ C) (hsep' : ∀ i j, i ≠ j → 1 ≤ C*‖τ i-τ j‖)
    (herr : ∀ i e, ‖t i e-τ i‖ ≤ ε) (near : P.NearProd (Obs t m b) δ)
    (hut : P.Mass (fun e => big 1 (m e) (b e)) ≤ h)
    (hspread : ∀ μ ν : ℂ, h ≤ P.Mass (fun e => big (1/2) (m e-μ) (b e-ν)))
    (hscale : 6*C^2*(C*d+(10*C^3)*ε) ≤ 1) :
    let T := 10*C^3
    let M := 4*C^2*T
    let β := 3*(h^2+δ)
    d^2*h ≤ (d^2+(3*M)^2)*β + (6*C*T*ε)^2 + 12*M^2*δ := by
  dsimp only
  let T := 10*C^3
  let M := 4*C^2*T
  let β := 3*(h^2+δ)
  have hc : 0 ≤ C := by linarith
  have hT : 0 ≤ T := by positivity
  have hM : 0 ≤ M := by positivity
  let A e := big T (m e) (b e)
  let p := Obs t m b
  let L (p : ℂ × ℂ) := 2*C<‖p.2‖
  have hA : P.Mass A ≤ β := by
    apply P.tail_three near L
    · intro e ha i j hij; by_contra! hn
      obtain ⟨hi,hj⟩ := hn
      exact not_big_of_two hC (ht i e) (hsep i j hij e) (not_lt.mp hi) (not_lt.mp hj) ha
    · intro i
      apply (P.mass_mono ?_).trans hut
      intro e he; by_contra hh
      have hbound := not_big_obs hh (ht i e) hC
      dsimp [L,Obs] at he; linarith
  let f (i : Fin 3) (q : ℂ × ℂ) := clip M (sym τ i * q.2)
  let U (i : Fin 3) := f i ∘ p i
  have hF (i) (q) : ‖f i q‖≤M := clip_le hM _
  have hU (i e) : ‖U i e‖ ≤ M := hF i (p i e)
  have openU (i e) (ha : ¬A e) : U i e = sym τ i * (m e*t i e + b e) := by
    apply clip_pos
    rw [norm_mul]
    exact (mul_le_mul (sym_abs_le τ ht' i) (not_big_obs ha (ht i e) hC) (norm_nonneg _) (by positivity)).trans_eq (by dsimp [M]; ring)
  let S e := U 0 e + U 1 e + U 2 e
  have hsum : P.avg (fun e => ‖S e‖^2) ≤ (6*C*T*ε)^2 + (3*M)^2 * β := by
    refine (P.trunc_bound A S (3*M) (6*C*T*ε) ?_ ?_).trans ?_
    · intro e
      have h3 := (norm_add_le (U 0 e + U 1 e) (U 2 e)).trans (add_le_add_left (norm_add_le _ _) _)
      change ‖S e‖ ≤ _ at h3
      linarith only [h3,hU 0 e,hU 1 e,hU 2 e]
    · intro e ha
      dsimp only [S]
      simp only [openU _ _ ha]
      exact narrow_sum (fun i => t i e) τ hc (le_of_not_gt (fun he => ha (Or.inl he))) ht' (fun i => herr i e)
    · gcongr
  let μ := recoverM τ (P.center (U 0)) (P.center (U 1))
  let ν := recoverB τ (P.center (U 0)) (P.center (U 1))
  let O e := big (1/2) (m e-μ) (b e-ν)
  have h0 := mul_le_mul_of_nonneg_left (hspread μ ν) (sq_nonneg d)
  have h1 : d^2 * P.Mass O ≤ d^2*P.Mass A + P.varC (U 0) + P.varC (U 1) := by
    apply P.dispersion A O (U 0) (U 1) hd
    intro e ho ha; by_contra! hh
    rw [openU 0 _ ha, openU 1 _ ha] at hh
    exact recovery (fun i => t i e) τ hC ht' hsep' (fun i => herr i e)
      (le_of_not_gt (fun he => ha (Or.inl he))) hd hh.1 hh.2 hscale ho
  have h2 : P.varC (U 0)+P.varC (U 1)+P.varC (U 2) ≤ P.avg (fun e => ‖S e‖^2) + 12*(δ*M*M) :=
    P.varC_three near f hF
  have h3 : 0 ≤ P.varC (U 2) := P.avg_nonneg fun _ => sq_nonneg _
  change d^2*h ≤ d^2*P.Mass O at h0
  change d^2*h ≤ (d^2+(3*M)^2)*β+(6*C*T*ε)^2+12*M^2*δ
  nlinarith only [h0,h1,h2,h3,hsum,mul_le_mul_of_nonneg_left hA (sq_nonneg d)]

private lemma parameters (C : ℝ) (hC : 1 ≤ C) :
    let T := 10*C^3
    let M := 4*C^2*T
    ∃ h d : ℝ, 0<h ∧ h<1/2 ∧ 0≤d ∧ 6*C^2*(C*d+T*h)≤1 ∧
      (d^2+(3*M)^2)*(3*(h^2+h^2))+(6*C*T*h)^2+12*M^2*h^2 < d^2*h := by
  intro T M
  have hc : 0 < C := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  let d := 1/(12*C^3)
  let K := 6*(d^2+(3*M)^2)+(6*C*T)^2+12*M^2
  have hd : 0 < d := by positivity
  have hK : 0 < K := by positivity
  obtain ⟨h,hp,hapr⟩ := exists_between (show 0 < min (1/2:ℝ) (min (d^2/K) (1/(12*C^2*T))) by positivity)
  obtain ⟨hh,hdk,hsc⟩ := lt_min_iff.mp hapr |>.imp_right lt_min_iff.mp
  have hdk' := mul_lt_mul_of_pos_right ((lt_div_iff₀ hK).mp hdk) hp
  have hsc' := (lt_div_iff₀ (show 0 < 12*C^2*T by positivity)).mp hsc
  have hconst : 12*C^2*C*d = 1 := by dsimp [d]; field_simp
  exact ⟨h,d,hp,hh,hd.le,by nlinarith only [hconst,hsc'],by dsimp [K] at hdk'; nlinarith only [hdk']⟩

/-- Uniform, entirely finite replacement for the compactness/independence argument on three
narrow packets over `ℂ`.  Here the scene has been centered and scaled to unit concentration
radius for mass `1-h`: radius `1` covers that mass, but no half-radius ball covers more.
The three slots need bounded and separated slopes. The conclusion gives fixed positive
`h,ε,δ` depending only on that bound, not on the scene, the probability weights or its size. -/
theorem gap_normalized (C : ℝ) (hC : 1 ≤ C) : ∃ h ε δ : ℝ, (0<h ∧ h<1/2 ∧ 0<ε ∧ 0<δ) ∧
    ∀ (E : Type*) [Fintype E] (P : Law E) (t : Fin 3 → E → ℂ) (m b : E → ℂ) (τ : Fin 3 → ℂ),
    (∀ i e, ‖t i e‖ ≤ C) → (∀ i j, i≠j → ∀ e, 1 ≤ C*‖t i e - t j e‖) →
    (∀ i, ‖τ i‖ ≤ C) → (∀ i j, i≠j → 1 ≤ C*‖τ i-τ j‖) →
    (∀ i e, ‖t i e-τ i‖≤ε) → P.NearProd (Obs t m b) δ →
    P.Mass (fun e => big 1 (m e) (b e)) ≤ h →
    (∀ μ ν : ℂ, h ≤ P.Mass (fun e => big (1/2) (m e-μ) (b e-ν))) → False := by
  obtain ⟨h,d,hp,hhalf,hd,hscale,hlt⟩ := parameters C hC
  refine ⟨h,h,h^2,⟨hp,hhalf,hp,sq_pos_of_pos hp⟩,?_⟩
  intro E _ P t m b τ ht hs ht' hs' herr near hut hspread
  exact (not_le.mpr hlt) (normalized_bound P hC hd t m b τ ht hs ht' hs' herr near hut hspread hscale)

namespace Law
lemma quantile {V : Type*} [MetricSpace V] [Nonempty E] (X : E → V) {h : ℝ}
    (hh : 0 ≤ h) (hh' : h < 1) (hatom : ∀ x, h < P.Mass (fun e => X e ≠ x)) :
    ∃ (R : ℝ) (u : V), 0<R ∧ P.Mass (fun e => R < dist (X e) u) ≤ h ∧
      ∀ v, h ≤ P.Mass (fun e => R/2 < dist (X e) v) := by
  let D (p : E×E) := if X p.1 = X p.2 then (1:ℝ) else dist (X p.1) (X p.2)
  obtain ⟨a,_,hmin⟩ := exists_min_image univ D univ_nonempty
  have ha : 0 < D a := by dsimp [D]; split <;> simp_all only [dist_pos,zero_lt_one]; assumption
  obtain ⟨k,hk,-⟩ := exists_mem_Ico_zpow (show 0 < D a/4 by positivity) (show (1:ℝ)<2 by norm_num)
  let B (j : ℤ) := ∃ v, P.Mass (fun e => (2:ℝ)^j < dist (X e) v) ≤ h
  have hlow : ∃ k₀, ∀ j, B j → k₀ ≤ j := by
    refine ⟨k,fun j ⟨v,hv⟩ => ?_⟩
    by_contra! hj
    have hrad : (2:ℝ)^j < D a /4 := (zpow_lt_zpow_right₀ (by norm_num) hj).trans_le hk
    obtain ⟨e₀,he₀⟩ : ∃ e, dist (X e) v ≤ (2:ℝ)^j := by
      by_contra! he
      have h1 : P.Mass (fun e => (2:ℝ)^j < dist (X e) v) = 1 := by simp [Mass,he]
      linarith
    apply (hatom (X e₀)).not_ge ((P.mass_mono (B := fun e => (2:ℝ)^j < dist (X e) v) ?_).trans hv)
    intro e he
    by_contra! he'
    have h1 := hmin (e,e₀) (mem_univ _)
    simp [D,he] at h1
    have htri := dist_triangle_right (X e) (X e₀) v
    linarith
  obtain ⟨a₁,_,hmax⟩ := exists_max_image univ (fun e => dist (X e) (X a.1)) univ_nonempty
  obtain ⟨k₁,-,hk₁⟩ := exists_mem_Ico_zpow (show 0 < dist (X a₁) (X a.1)+1 by positivity) (show (1:ℝ)<2 by norm_num)
  have hup : ∃ j, B j := by
    refine ⟨k₁+1,X a.1,?_⟩
    have he (e) : ¬ (2:ℝ)^(k₁+1) < dist (X e) (X a.1) := by linarith only [hk₁,hmax e (mem_univ _)]
    simpa [Mass,he] using hh
  obtain ⟨k₀,⟨u,hu⟩,hleast⟩ := Int.exists_least_of_bdd hlow hup
  refine ⟨2^k₀,u, by positivity, hu, fun v => ?_⟩
  by_contra! hv
  have hprev : B (k₀-1) := ⟨v,by simpa [zpow_sub₀ (by norm_num : (2:ℝ)≠0)] using hv.le⟩
  have := hleast _ hprev; omega

lemma map_near {S W : Type*} {p : Fin 3 → E → S} {δ : ℝ}
    (h : P.NearProd p δ) (f : Fin 3 → S → W) : P.NearProd (fun i e => f i (p i e)) δ :=
  fun i j hij a b A B ha hb => h i j hij (a ∘ f i) (b ∘ f j) A B
    (fun s => ha (f i s)) (fun s => hb (f j s))
end Law

/-- A sufficiently product-like law in three narrow complex slope packets must concentrate
more than half its mass at *one exact point* in the generating `(m,b)` space.  Constants
are uniform over all finite laws and all positions and scales of their supports. -/
theorem three_packet (C : ℝ) (hC : 1 ≤ C) : ∃ ε δ : ℝ, 0<ε ∧ 0<δ ∧
    ∀ (E : Type*) [Fintype E] [Nonempty E] (P : Law E) (t : Fin 3 → E → ℂ) (m b : E → ℂ) (τ : Fin 3 → ℂ),
    (∀ i e, ‖t i e‖ ≤ C) → (∀ i j, i≠j → ∀ e, 1 ≤ C*‖t i e - t j e‖) →
    (∀ i, ‖τ i‖ ≤ C) → (∀ i j, i≠j → 1 ≤ C*‖τ i-τ j‖) →
    (∀ i e, ‖t i e-τ i‖≤ε) → P.NearProd (Obs t m b) δ →
    ∃ μ ν : ℂ, P.Mass (fun e => m e≠μ ∨ b e≠ν) < 1/2 := by
  obtain ⟨h,ε,δ,⟨hh,hhalf,hε,hδ⟩,hg⟩ := gap_normalized C hC
  refine ⟨ε,δ,hε,hδ,?_⟩
  intro E _ _ P t m b τ ht hs ht' hs' herr near
  by_contra! hnon
  let X (e : E) := (m e,b e)
  have hatom (x : ℂ × ℂ) : h<P.Mass (fun e => X e ≠ x) := by
    refine hhalf.trans_le ((hnon x.1 x.2).trans (P.mass_mono ?_))
    rintro e he hx
    simp [X,Prod.ext_iff] at hx
    tauto
  obtain ⟨R,⟨μ,ν⟩,hR,hut,hspread⟩ := P.quantile X hh.le (by linarith) hatom
  let mr (e : E) := (m e-μ)/(R:ℂ)
  let br (e : E) := (b e-ν)/(R:ℂ)
  let f (_ : Fin 3) (q : ℂ × ℂ) := (q.1,(q.2-μ*q.1-ν)/(R:ℂ))
  have hnear : P.NearProd (Obs t mr br) δ := by
    convert P.map_near near f using 1
    ext i e
    · rfl
    · dsimp [Obs,f,mr,br]; ring
  apply hg E P t mr br τ ht hs ht' hs' herr hnear
  · apply (P.mass_mono ?_).trans hut
    intro e he
    simpa [X, mr, br, big, Prod.dist_eq,dist_eq_norm,Complex.norm_div,Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR,lt_div_iff₀ hR,lt_max_iff] using he
  · intro u v
    apply (hspread ((R:ℂ)*u+μ,(R:ℂ)*v+ν)).trans (P.mass_mono ?_)
    intro e he
    have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have h1 : mr e-u = (m e - ((R:ℂ)*u+μ))/(R:ℂ) := by dsimp [mr]; field_simp; ring
    have h2 : br e-v = (b e - ((R:ℂ)*v+ν))/(R:ℂ) := by dsimp [br]; field_simp; ring
    simpa [X,big,h1,h2,Prod.dist_eq,dist_eq_norm,Complex.norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hR,lt_div_iff₀ hR,lt_max_iff,show 2⁻¹*R=R/2 by ring] using he

end
end Erdos101.PacketGap

