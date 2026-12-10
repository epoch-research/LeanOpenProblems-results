import Submission.CurveTrisecant

/-! Algebraic-function-field form of the trisecant lemma with no supplied derivations.
The three mutually incident generic positions are recorded by their coordinates over an
algebraically closed field of characteristic zero. -/

noncomputable section
namespace Erdos104.CurveTrisecant
open IntermediateField Matrix
open scoped Matrix

variable {k E : Type*} [Field k] [Field E] [Algebra k E] [CharZero k] [IsAlgClosed k]

omit [CharZero k] [IsAlgClosed k] in
private theorem single_deriv (t : E) (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ E] :
    ∃ D : Derivation k E E, D t = 1 := by
  let f : Unit → E := fun _ ↦ t
  have hf : AlgebraicIndependent k f := (algebraicIndependent_singleton_iff ()).mpr ht
  have hfr : Set.range f = {t} := by ext; simp [f]
  have : Algebra.IsSeparable (adjoin k (Set.range f)) E := hfr ▸ inferInstanceAs (Algebra.IsSeparable k⟮t⟯ E)
  obtain ⟨d,hd⟩ := ParamDeriv.partials hf
  exact ⟨d (), (hd () ()).trans (if_pos rfl)⟩

/-- On a separable function field of transcendence degree one over algebraically closed `k`,
differentiation in a parameter has precisely `k` as its field of constants. -/
theorem deriv_constants (t : E) (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ E]
    {D : Derivation k E E} (hD : D t ≠ 0) {x : E} (dx : D x=0) :
    ∃ r : k, algebraMap k E r = x := by
  have ha : IsAlgebraic k x := by
    by_contra hx
    have hax : IsAlgebraic k⟮t⟯ x := (Algebra.IsSeparable.isSeparable k⟮t⟯ x).isIntegral.isAlgebraic
    have ht' : IsAlgebraic k⟮x⟯ t := isAlgebraic_adjoin_iff.mpr
      (by simpa using IsAlgebraic.adjoin_singleton ht hx (isAlgebraic_adjoin_iff.mp hax))
    exact hD <| zero_of_sep D dx (minpoly.irreducible ht'.isIntegral).separable
  exact ha.isIntegral.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)

omit [CharZero k] [IsAlgClosed k] in
private theorem compat (B : IntermediateField k E) (t : B) [Algebra.IsSeparable k⟮t⟯ B]
    (D : Derivation k B B) (e : Derivation k E E) (ht : e t = (D t : E)) :
    ∀ x : B, e x = (D x : E) := by
  let F := e.compAlgebraMap B - (Algebra.linearMap B E).compDer D
  have hF : F t = 0 := sub_eq_zero.mpr ht
  exact fun x ↦ sub_eq_zero.mp (zero_of_sep F hF (Algebra.IsSeparable.isSeparable k⟮t⟯ x))

omit [CharZero k] [IsAlgClosed k] in
private theorem kills (B : IntermediateField k E) (t : B) [Algebra.IsSeparable k⟮t⟯ B]
    (e : Derivation k E E) (ht : e t=0) : ∀ x : B, e x =0 :=
  fun x ↦ zero_of_sep (e.compAlgebraMap B) ht (Algebra.IsSeparable.isSeparable k⟮t⟯ x)

/-- Trisecant lemma for three generic affine space-curve points. One surface field `E` carries
independent parameters `t` and `u`; the first and second coordinate fields `B,C` are separable
over their respective rational parameter fields. A third proper point on the common secant
is algebraic over a single parameter `q`. If `B` actually moves and `C` is not a line, then
there is an affine plane over the original base field containing the three generic points.
The derivations, the projective tangent normalization and the constant plane are all constructed. -/
theorem trisecant (B C : IntermediateField k E) (t : B) (u : C)
    [Algebra.IsSeparable k⟮t⟯ B] [Algebra.IsSeparable k⟮u⟯ C]
    (h : AlgebraicIndependent k ![(t:E),(u:E)])
    (b : V B) (c : V C) (q s : E) (hs : s ≠ 0) (hs' : 1-s ≠ 0)
    (hb : ∃ i, ¬ ∃ r : k, algebraMap k B r = b i)
    (hc : ¬ ∃ (p r : V k) (v : C), ∀ i, c i = algebraMap k C (p i) + algebraMap k C (r i)*v)
    (ha : ∀ i, IsSeparable k⟮q⟯ ((1-s)*(b i : E)+s*(c i : E))) :
    ∃ (P : V k) (H : k), P ≠ 0 ∧ (algebraMap k C ∘ P) ⬝ᵥ c = algebraMap k C H ∧
      (algebraMap k E ∘ P) ⬝ᵥ (B.val ∘ b) = algebraMap k E H ∧
      (algebraMap k E ∘ P) ⬝ᵥ ((1-s) • (B.val ∘ b) + s • (C.val ∘ c)) = algebraMap k E H := by
  obtain ⟨p,hp⟩ := ParamDeriv.freePartials h
  let d := p 0; let e := p 1
  have edt : e (t:E) = 0 := (hp 1 0).trans (if_neg (by decide))
  have edu : e (u:E) = 1 := (hp 1 1).trans (if_pos rfl)
  have ddt : d (t:E) = 1 := (hp 0 0).trans (if_pos rfl)
  have ddu : d (u:E) = 0 := (hp 0 1).trans (if_neg (by decide))
  have trt : Transcendental k t := fun hh ↦ h.transcendental 0 (hh.algHom B.val)
  have tru : Transcendental k u := fun hh ↦ h.transcendental 1 (hh.algHom C.val)
  obtain ⟨dt,hdt⟩ := single_deriv t trt
  obtain ⟨du,hdu⟩ := single_deriv u tru
  have dB := compat B t dt d (by rw [hdt,ddt]; rfl)
  have eC := compat C u du e (by rw [hdu,edu]; rfl)
  have eB := kills B t e edt
  have dC := kills C u d ddu
  obtain ⟨i,bi⟩ := hb
  refine common_plane C.val du (fun _ dx ↦ deriv_constants u tru (hdu ▸ one_ne_zero) dx) d e eC
    (B.val ∘ b) c s hs hs' ?_ (funext (fun j ↦ dC (c j))) (funext (fun j ↦ eB (b j))) ?_ hc
    (cross_of_sep d e ha)
  · intro hz
    have hbi : d (b i)=0 := congrFun hz i
    rw [dB _] at hbi
    exact bi (deriv_constants t trt (hdt ▸ one_ne_zero) (by exact_mod_cast hbi))
  · funext j
    change e (d (b j))=0
    rw [dB]; exact eB _

end Erdos104.CurveTrisecant
