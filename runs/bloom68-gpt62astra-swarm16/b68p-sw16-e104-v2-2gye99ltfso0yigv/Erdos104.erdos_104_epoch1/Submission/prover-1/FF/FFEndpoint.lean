import Submission.FF.FFPresentation
import Submission.FF.FFTransport
import Submission.FF.FFGlobalDeriv

/-! A single separated, finite polynomial template detects the product of the
two observed discriminants on bounded-height endpoint pairs on a fixed curve. -/

namespace Erdos104.FFEndpoint
open MvPolynomial TauCeti FFHeight FFPresentation FFGlobalDeriv FFTransport

/-- Discriminant in the split coordinates of two sites. -/
def delta {R : Type*} [CommRing R] (a b : R × R) : R :=
  let d := (a.1-b.1)*(a.2-b.2); d*(d-4)

/-- Homogenize separately in two triples of point coordinates. -/
def cleared {R : Type*} [CommRing R] (a b : Fin 3 → R) : R :=
  let u := a 0 * b 2 - b 0 * a 2
  let v := a 1 * b 2 - b 1 * a 2
  let t := a 2 * b 2
  (u*v) * (u*v - 4 * t^2)

def project {F : Type*} [Field F] (a : Fin 3 → F) : F × F := (a 0/a 2, a 1/a 2)

lemma cleared_eq {F : Type*} [Field F] {a b : Fin 3 → F} (ha : a 2 ≠ 0) (hb : b 2 ≠ 0) :
    cleared a b = (a 2 * b 2)^4 * delta (project a) (project b) := by
  dsimp [cleared,delta,project]; field_simp

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]

lemma cleared_mem (A : Divisor k F) (a b : Fin 3 → riemannRochSpace A) :
    cleared (fun i => (a i : F)) (fun i => (b i : F)) ∈
      riemannRochSpace (((A+A)+(A+A))+((A+A)+(A+A))) := by
  let x (j : Fin 3) := (a j : F)*(b 2:F)-(b j:F)*(a 2:F)
  have hx (j : Fin 3) : x j ∈ riemannRochSpace (A+A) :=
    Submodule.sub_mem _ (mul_rr (a j).2 (b 2).2) (mul_rr (b j).2 (a 2).2)
  have hu := mul_rr (hx 0) (hx 1)
  have ht := mul_rr (a 2).2 (b 2).2
  have ht' := mul_rr ht ht
  have h4 : 4 * (((a 2 : F)*(b 2 : F))^2) ∈ riemannRochSpace ((A+A)+(A+A)) := by
    rw [pow_two, show (4 : F) = ((4:ℕ):F) from rfl, ← nsmul_eq_mul]
    exact (riemannRochSpace _).nsmul_mem ht' 4
  exact mul_rr hu ((riemannRochSpace ((A+A)+(A+A))).sub_mem hu h4)

variable (hF : IsFunctionField k F)
include hF

/-- Polynomial readout for homogeneous endpoint sections in one Riemann--Roch space.
The tuple length and polynomial pair are independent of the inputs, including their
particular homogeneous representatives. -/
theorem frame_template [IsAlgClosed k] [CharZero k] (σ₀ σ₁ : F →ₐ[k] Ω) (A : Divisor k F) :
    ∃ m : ℕ, ∃ code : (Fin 3 → riemannRochSpace A) → Fin m → Ω,
    ∃ P Q : MvPolynomial (Fin m ⊕ Fin m) Ω, ∀ (a b : Fin 3 → riemannRochSpace A),
      (a 2 : F) ≠ 0 → (b 2 : F) ≠ 0 → ∀ r : F, r ≠ 0 →
      delta (project fun j => (a j : F)) (project fun j => (b j : F)) = r^2 →
      let ev := eval (Sum.elim (code a) (code b)); ev Q ≠ 0 ∧ ev P = σ₀ r * σ₁ r * ev Q := by
  classical
  let V := riemannRochSpace A
  let : FiniteDimensional k V := finiteDimensional_riemannRochSpace hF _
  let d := Module.finrank k V
  let s := Module.finBasis k V
  let m := Fintype.card (Fin 3 × Fin d)
  let e := Fintype.equivFin (Fin 3 × Fin d)
  let enc (a : Fin 3 → V) (i : Fin m) : k := (s.repr (a (e.symm i).1)) (e.symm i).2
  let st (tag : Fin m → (Fin m ⊕ Fin m)) (j : Fin 3) : MvPolynomial (Fin m ⊕ Fin m) F :=
    ∑ l : Fin d, X (tag (e (j,l))) * C (s l : F)
  let code (a : Fin 3 → V) (i : Fin m) := algebraMap k Ω (enc a i)
  have hst (x : Fin m ⊕ Fin m → k) (tag : Fin m → (Fin m ⊕ Fin m)) (a : Fin 3 → V)
      (hh : ∀ i, x (tag i) = enc a i) (j : Fin 3) :
      eval (fun i => algebraMap k F (x i)) (st tag j) = (a j : F) := by
    simp only [st,map_sum,map_mul,eval_X,eval_C,hh,enc,e.symm_apply_apply]
    simpa only [map_sum,map_smul,Submodule.subtype_apply,Algebra.smul_def] using congrArg V.subtype (s.sum_repr (a j))
  let pol := cleared (st Sum.inl) (st Sum.inr)
  let den := st Sum.inl 2 * st Sum.inr 2
  let W := riemannRochSpace ((A+A)+(A+A))
  let : FiniteDimensional k W := finiteDimensional_riemannRochSpace hF _
  obtain ⟨D,hD⟩ := exists_nonzero_derivation hF
  obtain ⟨P,T,ht⟩ := exists_square_template σ₀ σ₁ D (derivation_apply_eq_zero_iff_mem_range hF hD) W pol
  obtain ⟨q₀,hq₀⟩ := exists_linear_template σ₀.toLinearMap den
  obtain ⟨q₁,hq₁⟩ := exists_linear_template σ₁.toLinearMap den
  refine ⟨m,code,P,(q₀*q₁)^2 * T,fun a b ha hb r hr he => ?_⟩
  let x := Sum.elim (enc a) (enc b)
  let q := (a 2 : F)*(b 2 : F)
  let u := q^2 * r
  let evF := eval (fun i => algebraMap k F (x i))
  let evΩ := eval (fun i => algebraMap k Ω (x i))
  have hcode : Sum.elim (code a) (code b) = (fun i => algebraMap k Ω (x i)) := by
    funext i; cases i <;> rfl
  have la := hst x Sum.inl a (fun _ => rfl)
  have lb := hst x Sum.inr b (fun _ => rfl)
  have HD : evF den = q := by change eval _ (_*_) = _; rw [map_mul,la,lb]
  have HA : evF pol = cleared (fun i => (a i : F)) (fun i => (b i : F)) := by
    simp only [evF,pol,cleared,map_mul,map_sub,map_ofNat,map_pow,la,lb]
  have hu : evF pol = u^2 := by
    rw [HA,cleared_eq ha hb,he]; dsimp [u,q]; ring
  have hwu : u ∈ W := sqrt_rr (by rw [← hu,HA]; apply cleared_mem)
  have hq : q ≠ 0 := mul_ne_zero ha hb
  obtain ⟨hT,hP⟩ := ht x u hwu (mul_ne_zero (pow_ne_zero _ hq) hr) hu
  have hq₀' : evΩ q₀ = σ₀ q := (hq₀ x).trans (congrArg σ₀ HD)
  have hq₁' : evΩ q₁ = σ₁ q := (hq₁ x).trans (congrArg σ₁ HD)
  rw [hcode]
  change evΩ _ ≠ 0 ∧ evΩ _ = _ * _ * evΩ _
  rw [map_mul,map_pow,map_mul,hq₀',hq₁']
  refine ⟨mul_ne_zero (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).mpr hq) ((map_ne_zero _).mpr hq))) hT, ?_⟩
  change evΩ P = _ at hP
  rw [hP]; simp only [u,evΩ,map_mul,map_pow]; ring

omit hF in
/-- Two observed positions stored explicitly at the beginning of each code. -/
def views (σ₀ σ₁ : F →ₐ[k] Ω) (a : F × F) : Fin 4 → Ω :=
  ![σ₀ a.1,σ₀ a.2,σ₁ a.1,σ₁ a.2]

omit hF in
/-- The split-coordinate height condition for a site. -/
def within (k : Type*) [Field k] [Algebra k F] (H : ℕ) (a : F × F) : Prop :=
  height k a.1 ≤ H ∧ height k a.2 ≤ H

/-- Bounded-height endpoints have a single finite label per site and a single
rational readout for the product of the two values of any nonzero discriminant
root. Only the first four slots of a label are needed to read the planes. -/
theorem exists_pair_template [IsAlgClosed k] [CharZero k] (σ₀ σ₁ : F →ₐ[k] Ω) (H : ℕ) :
    ∃ m : ℕ, ∃ code : F × F → Fin (4+m) → Ω,
    ∃ P Q : MvPolynomial (Fin (4+m) ⊕ Fin (4+m)) Ω,
      (∀ (a : F × F) (j : Fin 4), code a (Fin.castAdd m j) = views σ₀ σ₁ a j) ∧
      ∀ a b : F × F, within k H a → within k H b → delta a b ≠ 0 → IsSquare (delta a b) →
        let ev := eval (Sum.elim (code a) (code b)); ev Q ≠ 0 ∧
        (ev P)^2 = σ₀ (delta a b) * σ₁ (delta a b) * (ev Q)^2 := by
  classical
  obtain ⟨A,hA⟩ := exists_coord_frame hF H
  have hex (a : {p : F × F // within k H p}) : ∃ s : Fin 3 → riemannRochSpace A,
      (s 2 : F) ≠ 0 ∧ project (fun i => (s i : F)) = a.val := by
    obtain ⟨x,y,q,nq,hx,hy⟩ := hA _ _ a.property.1 a.property.2
    exact ⟨![x,y,q],nq,Prod.ext hx.symm hy.symm⟩
  choose sec hsec using hex
  let s (a : F × F) : Fin 3 → riemannRochSpace A := if h : within k H a then sec ⟨a,h⟩ else 0
  have hs (a : F × F) (h : within k H a) : (s a 2 : F) ≠ 0 ∧ project (fun i => (s a i : F)) = a := by
    simpa only [s,dif_pos h] using hsec ⟨a,h⟩
  obtain ⟨m,c,P,Q,h⟩ := frame_template hF σ₀ σ₁ A
  let code (a : F × F) := Fin.append (views σ₀ σ₁ a) (c (s a))
  let tag : Fin m ⊕ Fin m → Fin (4+m) ⊕ Fin (4+m) := Sum.map (Fin.natAdd 4) (Fin.natAdd 4)
  refine ⟨m,code,rename tag P,rename tag Q,fun _ _ => Fin.addCases_left _, fun a b ha hb h0 hsq => ?_⟩
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hr' : r ≠ 0 := fun hz => h0 (by simp [hr,hz])
  have v := h (s a) (s b) (hs a ha).1 (hs b hb).1 r hr' (by rw [(hs a ha).2,(hs b hb).2,hr])
  dsimp only at v ⊢
  have hc : Sum.elim (code a) (code b) ∘ tag = Sum.elim (c (s a)) (c (s b)) := by
    funext i; cases i <;> simp [code,tag,Fin.append_right]
  rw [eval_rename,eval_rename,hc]
  refine ⟨v.1,?_⟩
  rw [v.2,hr,map_pow,map_pow]; ring

omit hF in
/-- Discriminant polynomial in the chosen two plane slots of paired unary codes. -/
noncomputable def discAt (m : ℕ) (j l : Fin 4) : MvPolynomial (Fin (4+m) ⊕ Fin (4+m)) Ω :=
  delta (X (Sum.inl (Fin.castAdd m j)), X (Sum.inl (Fin.castAdd m l)))
    (X (Sum.inr (Fin.castAdd m j)), X (Sum.inr (Fin.castAdd m l)))

omit hF in
theorem eval_discAt {m : ℕ} (a b : Fin (4+m) → Ω) (i j : Fin 4) :
    eval (Sum.elim a b) (discAt m i j) =
      delta (a (Fin.castAdd m i),a (Fin.castAdd m j)) (b (Fin.castAdd m i),b (Fin.castAdd m j)) := by
  simp only [discAt,delta,map_mul,map_sub,eval_X,Sum.elim_inl,Sum.elim_inr,map_ofNat]

/-- Purely polynomial version: the denominator is nonzero and the polynomial
relation of the two plane discriminants vanishes at every marked compatible pair.
This is in the format needed for product/rectangle extraction. -/
theorem exists_pair_relation [IsAlgClosed k] [CharZero k] (σ₀ σ₁ : F →ₐ[k] Ω) (H : ℕ) :
    ∃ m : ℕ, ∃ code : F × F → Fin (4+m) → Ω,
    ∃ P Q : MvPolynomial (Fin (4+m) ⊕ Fin (4+m)) Ω,
      (∀ a j, code a (Fin.castAdd m j) = views σ₀ σ₁ a j) ∧
      ∀ a b, within k H a → within k H b → delta a b ≠ 0 → IsSquare (delta a b) →
        let ev := eval (Sum.elim (code a) (code b)); ev Q ≠ 0 ∧
        ev (P^2-discAt m 0 1 * discAt m 2 3 * Q^2) = 0 := by
  obtain ⟨m,c,P,Q,hc,h⟩ := exists_pair_template hF σ₀ σ₁ H
  refine ⟨m,c,P,Q,hc,fun a b ha hb h0 hsq => ?_⟩
  obtain ⟨hq,hp⟩ := h a b ha hb h0 hsq
  refine ⟨hq,?_⟩
  simp only [map_sub,map_pow,map_mul,eval_discAt,hc,sub_eq_zero]
  dsimp only [views,Matrix.cons_val] at *
  rw [hp]; simp only [delta,map_mul,map_sub,map_ofNat]

end Erdos104.FFEndpoint

#print axioms Erdos104.FFEndpoint.exists_pair_relation
