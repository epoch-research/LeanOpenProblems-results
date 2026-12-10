import Submission.GenericTrisecant

/-! Trisecant coplanarity from rank-one carrier coordinates in an arbitrary field. -/

noncomputable section
namespace Erdos104.CurveTrisecant
open IntermediateField Matrix
open scoped Matrix

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

private abbrev UCurve (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E] (t : E) :=
  (algebraicClosure k⟮t⟯ E).restrictScalars k

private def param (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E] (t : E) : UCurve k t :=
  ⟨t, (algebraicClosure k⟮t⟯ E).algebraMap_mem (AdjoinSimple.gen k t)⟩

private theorem isAlg_in_closure (t : E) : Algebra.IsAlgebraic k⟮param k t⟯ (UCurve k t) := by
  let B := UCurve k t
  let f : k⟮param k t⟯ ≃ₐ[k] k⟮t⟯ := (k⟮param k t⟯.equivMap B.val).trans
    (equivOfEq (lift_adjoin_simple k B (param k t)))
  constructor
  intro x
  have h : IsAlgebraic k⟮t⟯ (x : E) := mem_algebraicClosure_iff.mp x.2
  exact h.of_ringHom_of_comp_eq f B.val f.surjective B.val.injective (RingHom.ext (fun _ ↦ rfl))

/-- Coplanarity with no need to provide any separate curve fields or the ambient transcendence
degree. Each point has coordinates algebraic over its own scalar parameter. -/
theorem unary_trisecant [CharZero k] [IsAlgClosed k] (a b c : V E) (q t u s : E)
    (h : AlgebraicIndependent k ![t,u]) (hs : s ≠ 0) (hs' : 1-s ≠ 0)
    (he : a = (1-s) • b + s • c)
    (ht : ∀ i, IsAlgebraic k⟮t⟯ (b i)) (hu : ∀ i, IsAlgebraic k⟮u⟯ (c i))
    (hq : ∀ i, IsAlgebraic k⟮q⟯ (a i)) (hb : ∃ i, Transcendental k (b i))
    (hc : ¬ ∃ (p r : V k) (v : E), ∀ i, c i = algebraMap k E (p i) + algebraMap k E (r i)*v) :
    ∃ (P : V k) (H : k), P ≠ 0 ∧ ∀ x ∈ [a,b,c], (algebraMap k E ∘ P) ⬝ᵥ x = algebraMap k E H := by
  let B := UCurve k t; let C := UCurve k u
  let b' (i : Fin 3) : B := ⟨b i,mem_algebraicClosure_iff.mpr (ht i)⟩
  let c' (i : Fin 3) : C := ⟨c i,mem_algebraicClosure_iff.mpr (hu i)⟩
  have := isAlg_in_closure (k:=k) t
  have := isAlg_in_closure (k:=k) u
  obtain ⟨i,hi⟩ := hb
  have hb' : ¬ ∃ r : k, algebraMap k B r = b' i := by
    rintro ⟨r,hr⟩
    have e : algebraMap k E r = b i := congrArg B.val hr
    exact hi (e ▸ isAlgebraic_algebraMap (A:=E) r)
  have hc' : ¬ ∃ (p r : V k) (v : C), ∀ i, c' i = algebraMap k C (p i) + algebraMap k C (r i)*v := by
    rintro ⟨p,r,v,hv⟩
    exact hc ⟨p,r,v,fun j ↦ congrArg Subtype.val (hv j)⟩
  have ha' (i : Fin 3) : IsSeparable k⟮q⟯ ((1-s)*(b' i : E)+s*(c' i : E)) := by
    have ha := hq i; rw [he] at ha
    exact (minpoly.irreducible ha.isIntegral).separable
  obtain ⟨P,H,hP,hC,hB,hA⟩ := trisecant B C (param k t) (param k u) h b' c' q s hs hs' ⟨i,hb'⟩ hc' ha'
  refine ⟨P,H,hP,?_⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · rw [he]; exact hA
  · exact hB
  · simpa [vec3_dotProduct] using congrArg C.val hC

end Erdos104.CurveTrisecant
