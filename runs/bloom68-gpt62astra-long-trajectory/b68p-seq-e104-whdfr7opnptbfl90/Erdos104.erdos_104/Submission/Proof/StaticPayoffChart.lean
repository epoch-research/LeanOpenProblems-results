import Submission.Proof.StaticPayoffGraph

/-! # Horizontal / function / vertical chart

A pivot chooses a rational graph over the auxiliary complex plane. Its
numerator and denominator have completely arbitrary complex coefficients;
the finite-to-finite test excludes poles and does not fill in a vertical
fiber at a common zero. No field of definition is synchronized across pivots.
-/
namespace StaticPayoff
noncomputable section
open Finset Polynomial MesoPack MateGate PacketBlock PacketBlock.Velocity
open Audit104.VelocityReflect.Format
open scoped Classical

/-- Nonconstant as a rational graph. No squarefree or reduced form is needed. -/
def Nonconstant (P Q : ℂ[X]) := ∀ y : ℂ, P ≠ C y * Q

def chartRow (P Q : ℂ[X]) (x y : ℂ) := Q.eval x ≠ 0 ∧ P.eval x = y*Q.eval x

/-- Both fibers in the continuum, not just on the finite auxiliary lists. -/
theorem chart_both {P Q : ℂ[X]} (hf : Nonconstant P Q) :
    BothFinite (fun a b ↦ chartRow P Q (cx a) (cx b)) := by
  constructor
  · intro a; apply (Set.finite_singleton (pt (P.eval (cx a)/Q.eval (cx a)))).subset
    intro b h; obtain ⟨nz,eq⟩ := h; rw [div_eq_iff nz |>.mpr eq,pt_cx]; rfl
  · intro b; apply ((finite_setOfPred_isRoot (sub_ne_zero.mpr (hf (cx b)))).image pt).subset
    intro a h; refine ⟨cx a,?_,pt_cx _⟩
    change (P - C (cx b)*Q).IsRoot (cx a)
    simpa only [IsRoot,eval_sub,eval_mul,eval_C,sub_eq_zero] using h.2

private theorem poly_degree (P : ℂ[X]) (i : Fin 6) {d : ℕ} (hd : P.natDegree ≤ d) :
    CDeg d (fun r ↦ P.eval (r i)) := by
  simp_rw [eval_eq_sum_range]
  apply CDeg.sum; intro j hj
  have v := (CDeg.const (P.coeff j) 0).mul ((CDeg.var i).pow₁ j)
  exact v.weaken (by have := mem_range.mp hj; omega)

/-- Four real zero tests suffice, of degree at most `d+1`. -/
theorem chart_format {d : ℕ} (P Q : ℂ[X]) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    ∃ f : Formula, f.atoms ≤ 4 ∧ f.deg ≤ d+1 ∧ ∀ x y, chartRow P Q x y ↔ ∃ h a v u : ℂ, f.Holds ![x,y,h,a,v,u] := by
  have q := poly_degree Q 0 hq; have p := poly_degree P 0 hp
  have z := ((Presents.complex_eq q (.const 0 d)).neg.widen le_rfl (Nat.le_succ d)).both
    (Presents.complex_eq (p.weaken (Nat.le_succ d)) (q.mul (.var 1)))
  obtain ⟨f,ha,hd,he⟩ := z
  refine ⟨f,ha,hd,?_⟩; intro x y; constructor
  · rintro ⟨nz,eq⟩; exact ⟨0,0,0,0,(he _).mpr ⟨nz,eq.trans (mul_comm ..)⟩⟩
  · rintro ⟨h,a,v,u,yes⟩; obtain ⟨nz,eq⟩ := (he _).mp yes; exact ⟨nz,eq.trans (mul_comm ..)⟩

/-- Mask a constant pivot before blocking: the Boolean choice costs no
extra test and does not have to vary definably with the pivot. -/
theorem screened_format {d : ℕ} (P Q : ℂ[X]) (dp : P.natDegree ≤ d) (dq : Q.natDegree ≤ d) :
    ∃ f : Formula, f.atoms ≤ 4 ∧ f.deg ≤ d+1 ∧ ∀ x y,
      (Nonconstant P Q ∧ chartRow P Q x y) ↔ ∃ h a v u : ℂ, f.Holds ![x,y,h,a,v,u] := by
  by_cases hc : Nonconstant P Q
  · simpa only [hc,true_and] using chart_format _ _ dp dq
  · exact ⟨.not .yes,Nat.zero_le _,Nat.zero_le _,by simp [hc,Formula.Holds]⟩

theorem screened_finite (P Q : ℂ[X]) : BothFinite (fun x y ↦ Nonconstant P Q ∧ chartRow P Q (cx x) (cx y)) := by
  by_cases hc : Nonconstant P Q
  · simpa only [hc,true_and] using chart_both hc
  · simp [BothFinite,hc]

/-- Exact saved integer power for injective ordinate and abscissa alphabets.
Site-injectivity of the *auxiliary readings* is not needed in this version. -/
theorem chart_power {T : Table} (M : Layout T) (hn : 0 < T.pins.card) {d : ℕ} (X Y : ℂ → ℂ)
    (hx : Set.InjOn X T.pins) (hy : Set.InjOn Y T.pins) (P Q : ℂ → ℂ[X])
    (dp : ∀ c, (P c).natDegree ≤ d) (dq : ∀ c, (Q c).natDegree ≤ d) (nc : ∀ c, Nonconstant (P c) (Q c))
    (S : Finset ℂ) (hs : S ⊆ T.sites) (ok : ∀ z ∈ S, chartRow (P (M.pivot z)) (Q (M.pivot z)) (X (M.left z)) (Y (M.right z))) :
    S.card^H ≤ (graphPrice (4*(d+1)))^H*T.pins.card^(2*H-14) := by
  choose f ha hd he using fun c ↦ chart_format _ _ (dp c) (dq c)
  exact label_power (v := Fin 6 × Bool) (by decide) M hn (pt ∘ X) (pt ∘ Y)
    ((Function.LeftInverse.injective cx_pt).comp_injOn hx) ((Function.LeftInverse.injective cx_pt).comp_injOn hy)
    _ (fun c ↦ present _ (f c) (he c)) (fun c ↦ (tests_bound _).trans (Nat.mul_le_mul (ha c) (hd c)))
    (fun c ↦ chart_both (nc c)) S hs ok

end
end StaticPayoff
