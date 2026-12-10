import Submission.HeightFork9

/-! SieveGlue9. -/

namespace Erdos101.SieveGlue9
noncomputable section
open Erdos101.HeightContact9 Erdos101.CurvePlace9 TauCeti TauCeti.AlgebraicGeometry Finset Matrix
open scoped Classical WithZero Matrix
variable {k F A k₀ : Type*} [Field k] [Field F] [Algebra k F]

def SieveEstimate (k F A : Type*) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (_ : IsFunctionField k F) (_ : IsIntegrallyClosedIn k F) (t : F), Transcendental k t →
    ∀ (x y : A → F) (S : Finset A), S.Nonempty → ∀ (P : Finset (Place k F))
      (cost : A → Place k F → A → ℕ) (err : Place k F → ℕ) (D_t : Divisor k F) (DX : A → Divisor k F),
    (∀ i, (![t,1] : Fin 2 → F) i ∈ riemannRochSpace D_t) →
    (∀ q∈S, ∀ i, (![x q,y q,1] : Fin 3 → F) i ∈ riemannRochSpace (DX q)) →
    0 ≤ D_t → (∀ q∈S, 0 ≤ DX q) → ∀ T H C r : ℕ, 0 < r →
    Divisor.degree D_t ≤ (T:ℤ) → (∀ q∈S, Divisor.degree (DX q) ≤ (H:ℤ)) →
    (∑ v∈P, v.degree*err v) ≤ C*(H+1) →
    (∀ a∈S, ∀ v∈P, ∃ j:Fin 3, v.valuation ((![x a,y a,1] : Fin 3 → F) j) = WithZero.exp ((DX a).coeff v)) →
    (∀ q∈S, ∀ a∈S, ∀ v∈P, ∀ i j:Fin 3, let X := fun z : A ↦ (![x z,y z,1] : Fin 3 → F);
      v.valuation (X q i*X a j-X q j*X a i) ≤ WithZero.exp ((DX q).coeff v+(DX a).coeff v-(↑(cost q v a-err v):ℤ))) →
    (∀ q∈S, ∀ v∈P, cost q v q = 0) → Set.InjOn (fun q ↦ (x q,y q)) S →
    (∀ q∈S, ∀ v∈P, r^2 * (S.filter fun a ↦ 0 < cost q v a).card ≤ S.card) →
    (∀ Q : MvPolynomial (Fin 2) F, Q ≠ 0 → Q.totalDegree ≤ 2*((T+1)*r) → r*(S.filter fun q ↦ MvPolynomial.eval ![x q,y q] Q = 0).card ≤ S.card) →
    r * (∑ q∈S, ∑ v∈P, ∑ a∈S, v.degree * cost q v a) ≤ (4*(T+1)^2+4*C+4)*(H+1)*S.card^2

variable [Fintype A] [DecidableEq A] [Nonempty A] [Field k₀] [Infinite k₀] [Algebra k₀ k] [Algebra k₀ F] [IsScalarTower k₀ k F]
    {d : ℕ} [Nonempty (Fin d)] [Nontrivial (Fin d)]

def CurveSmall (x : A → Fin d → F) (deg r : ℕ) : Prop := ∀ w : Fin 3 → k₀, let Q := Projection9.proj w ∘ x
    (∀ a, Q a 0 ≠ 0) → Function.Injective (fun a => (Q a 1/Q a 0, Q a 2/Q a 0)) →
    (∀ j : Fin 3 → A, LinearIndependent F (affine ∘ (Q ∘ j)) ↔ LinearIndependent F (x ∘ j)) →
    ∀ f : MvPolynomial (Fin 2) F, f ≠ 0 → f.totalDegree ≤ deg →
      r * (univ.filter fun a => MvPolynomial.eval ![Q a 1/Q a 0,Q a 2/Q a 0] f = 0).card ≤ Fintype.card A

theorem upper (si : SieveEstimate k F A) (hF : IsFunctionField k F) (hc : IsIntegrallyClosedIn k F)
    (x : A → Fin d → F) (hx : ∀ a, x a ≠ 0) (hp : ∀ a b, a ≠ b → wedge (x a) (x b) ≠ 0)
    (U V : Place k F → Matrix (Fin d) (Fin d) F) (hu : ∀ p, V p * U p = 1)
    (t : F) (ht : Transcendental k t) (Dt : Divisor k F) (hDt : 0 ≤ Dt)
    (hT : ∀ i, (![t,1] : Fin 2 → F) i ∈ riemannRochSpace Dt)
    (T H C r : ℕ) (hr : 0 < r) (hTT : Divisor.degree Dt ≤ T) (hH : ∀ a, height hF (x a) ≤ H)
    (P : Finset (Place k F)) (hΔ : (∑ p ∈ P, p.degree * frameErr U V p) ≤ C*(H+1))
    (hhyp : ∀ p ∈ P, ∀ y : Fin d → F, y ≠ 0 →
      r^2 * (univ.filter fun a : A => p.valuation (y ⬝ᵥ (U p *ᵥ x a)) < vht p y * vht p (U p *ᵥ x a)).card ≤ Fintype.card A)
    (hgeo : CurveSmall (k₀:=k₀) x (2*((T+1)*r)) r) :
    r * (∑ a, ∑ b, ∑ p ∈ P, p.degree * frameCost x U a p b) ≤ (4*(T+1)^2+4*C+4)*(H+1)*(Fintype.card A)^2 := by
  classical
  obtain ⟨w,h0,ea,h3,hD,hm⟩ := sieve_catalog (k₀:=k₀) hF x hx hp U V hu
  let Q := Projection9.proj w ∘ x
  have hh : ∀ q ∈ (univ : Finset A), ∀ p ∈ P,
      r^2 * (univ.filter fun a => 0 < frameCost x U q p a).card ≤ (univ : Finset A).card := by
    intro q hq p hv
    have he := hhit_of_hyperplanes (X:=fun a => U p *ᵥ x a) p univ (r^2)
      (fun a _ => HeightFork9.frame_ne (hu p) (hx a)) (fun y hy => (hhyp p hv y hy).trans_eq card_univ.symm) q hq
    convert he using 2; congr 1; ext a
    simp only [mem_filter,mem_univ,true_and]
    by_cases h : a=q <;> simp [frameCost,h]
  have e := si hF hc t ht (fun a => Q a 1 / Q a 0) (fun a => Q a 2 / Q a 0) univ univ_nonempty P
    (frameCost x U) (frameErr U V) Dt (fun a => budget hF (Q a)) hT (fun a _ => (hD a).2.2.1) hDt (fun a _ => (hD a).1)
    T H C r hr hTT (fun a _ => ((hD a).2.1).le.trans (hH a)) hΔ (fun a _ p _ => (hD a).2.2.2 p)
    (fun q _ a _ p _ i j => hm q p a i j) (fun q _ p _ => by simp [frameCost]) ea.injOn hh
    (fun f f0 fd => (hgeo w h0 ea h3 f f0 fd).trans_eq card_univ.symm)
  simpa only [card_univ,sum_comm (s:=P) (t:=univ)] using e
end
end Erdos101.SieveGlue9
