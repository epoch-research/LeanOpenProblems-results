import Submission.AlgPrime
import Submission.AlgDimension

/-! Present the incidence equations in a polynomial ring. On each finite chart,
a different coordinate for each pair of query rows has an inverse difference.
The elimination polynomial is fixed independently of the ambient field. -/
namespace E571.Alg
open Function Set MvPolynomial
noncomputable section

abbrev Off (E : Type*) := {p : E × E // p.1 ≠ p.2}

variable (R : Type) [Field R] {C H Z E S : Type}
  [Fintype C] [Fintype H] [Fintype Z] [DecidableEq Z] [Fintype E] [Fintype S] {d : ℕ}

private theorem chart_relation (hd : Fintype.card E < d)
    (hc : Fintype.card C < Fintype.card H * Fintype.card E + Fintype.card S)
    (q : E → Z → C) (y : E → H → C) (w : S → C) (k : Off E → Z) :
    ∃ p : MvPolynomial (S ⊕ H × (Z → Fin d)) R, p ≠ 0 ∧
    ∀ (K : Type*) [Field K] [Algebra R K] (v : C → K) (θ : H × (Z → Fin d) → K),
      (∀ a : Off E, v (q a.1.1 (k a)) ≠ v (q a.1.2 (k a))) →
      (∀ e h, ∑ j, θ (h,j) * mon (fun z => v (q e z)) j = v (y e h)) →
      aeval (Sum.elim (v ∘ w) θ) p = 0 := by
  classical
  let I := H × (Z → Fin d)
  let A := MvPolynomial (C ⊕ I ⊕ Off E) R
  let vc (c : C) : A := X (.inl c)
  let tc (i : I) : A := X (.inr (.inl i))
  let ic (a : Off E) : A := X (.inr (.inr a))
  let lhs (eh : E × H) : A := (∑ j, tc (eh.2,j) * mon (fun z => vc (q eh.1 z)) j) - vc (y eh.1 eh.2)
  let sep (a : Off E) : A := (vc (q a.1.1 (k a)) - vc (q a.1.2 (k a))) * ic a - 1
  let B := Ideal.span (range lhs ∪ range sep)
  let x := Sum.elim (vc ∘ w) tc
  obtain ⟨p,hp,hBp⟩ := eliminate (R := R) B x (by
    intro K _ _ f hf
    have h₁ (e h) : f (lhs (e,h)) = 0 :=
      hf (Ideal.subset_span (Or.inl (mem_range_self (e,h))))
    have h₂ (a) : f (sep a) = 0 := hf (Ideal.subset_span (Or.inr (mem_range_self a)))
    have hi : Injective (fun e z => f (vc (q e z))) := by
      intro e e' he
      by_contra hn
      let a : Off E := ⟨(e,e'),hn⟩
      have hh := congrFun he (k a)
      have := h₂ a
      simp [sep, a, hh] at this
    have hdep := query_dependence (R := R) hd hc (f ∘ vc) (f ∘ tc) q y w hi (by
      intro e h
      simpa [lhs, mon, sub_eq_zero, Function.comp_def] using h₁ e h)
    convert hdep using 2
    funext t; cases t <;> rfl)
  refine ⟨p,hp,?_⟩
  intro K _ _ v θ hn he
  let invd (a : Off E) : K := (v (q a.1.1 (k a)) - v (q a.1.2 (k a)))⁻¹
  let f : A →ₐ[R] K := aeval (Sum.elim v (Sum.elim θ invd))
  have fvc (c : C) : f (vc c) = v c := aeval_X (Sum.elim v (Sum.elim θ invd)) (.inl c)
  have ftc (i : I) : f (tc i) = θ i := aeval_X (Sum.elim v (Sum.elim θ invd)) (.inr (.inl i))
  have fic (a : Off E) : f (ic a) = invd a := aeval_X (Sum.elim v (Sum.elim θ invd)) (.inr (.inr a))
  have hker : B ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro t (⟨⟨e,h⟩,rfl⟩|⟨a,rfl⟩)
    · change f (lhs (e,h)) = 0
      simpa [lhs, mon, fvc, ftc, sub_eq_zero] using he e h
    · change f (sep a) = 0
      simp [sep, fvc, fic, invd, sub_ne_zero.mpr (hn a)]
  have hh : f (aeval x p) = 0 := hker hBp
  rw [comp_aeval_apply] at hh
  have hfx : (fun i => f (x i)) = Sum.elim (v ∘ w) θ := by
    funext t; cases t with
    | inl s => exact fvc (w s)
    | inr i => exact ftc i
  rwa [hfx] at hh

/-- A single nonzero polynomial works for any choices of query and output
indices and for *any* designation of a scalar for each member of `S`. -/
theorem incidence_relation (hd : Fintype.card E < d)
    (hc : Fintype.card C < Fintype.card H * Fintype.card E + Fintype.card S) :
    ∃ p : MvPolynomial (S ⊕ H × (Z → Fin d)) R, p ≠ 0 ∧
    ∀ (K : Type*) [Field K] [Algebra R K] (v : C → K) (θ : H × (Z → Fin d) → K)
      (q : E → Z → C) (y : E → H → C) (w : S → C),
      Injective (fun e z => v (q e z)) →
      (∀ e h, ∑ j, θ (h,j) * mon (fun z => v (q e z)) j = v (y e h)) →
      aeval (Sum.elim (v ∘ w) θ) p = 0 := by
  classical
  let Ch := (E → Z → C) × (E → H → C) × (S → C) × (Off E → Z)
  have hp (c : Ch) := chart_relation R hd hc c.1 c.2.1 c.2.2.1 c.2.2.2
  choose p hn h using hp
  refine ⟨∏ c, p c, Finset.prod_ne_zero_iff.mpr (fun c _ => hn c), ?_⟩
  intro K _ _ v θ q y w hi he
  have hsep (a : Off E) : ∃ z, v (q a.1.1 z) ≠ v (q a.1.2 z) := by
    by_contra! hh
    exact a.2 (hi (funext hh))
  choose k hk using hsep
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ((q,y,w,k) : Ch)) (h (q,y,w,k) K v θ hk he)

end
end E571.Alg
