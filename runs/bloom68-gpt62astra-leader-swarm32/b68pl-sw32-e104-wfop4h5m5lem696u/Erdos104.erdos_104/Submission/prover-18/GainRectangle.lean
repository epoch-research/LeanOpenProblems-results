import Submission.GainDerivative
import Submission.RankRect

/-! # Dense high gauge pairs give a complete polynomial square rectangle

All arities and the rank exponent are absolute. The ground field of constants can be
external to the finite samples: no jointly bounded field degree or field generators are
needed for sites or gauges. -/

namespace Erdos104.GainDerivative

open Finset MvPolynomial

variable {α β k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Incidence data needed for the extraction on one oriented pair of roles. -/
structure Good (k : Type*) [Field k] [Algebra k K] (p q : Site K) : Prop where
  g_ne : p.g ≠ 0
  j_ne : q.g ≠ 0
  high : ∀ c : k, algebraMap k K c ≠ (p.z-q.z)*(p.w-q.w)
  gain : ∃ t : k, t ≠ 0 ∧ let u := p.g/q.g * algebraMap k K t
                    (p.z-q.z)*(p.w-q.w) = 2-u-u⁻¹

/-- Map the three coordinates of a site. -/
def Site.map {F L : Type*} (φ : F → L) (p : Site F) : Site L := ⟨φ p.z,φ p.w,φ p.g⟩

lemma reflect_good {F : Type*} [Field F] [Algebra k F] (φ : F →ₐ[k] K) {p q : Site F}
    (h : Good k (p.map φ) (q.map φ)) : Good k p q := by
  refine ⟨fun hp ↦ h.g_ne (by simp [Site.map,hp]), fun hq ↦ h.j_ne (by simp [Site.map,hq]), ?_, ?_⟩
  · intro c hc
    apply h.high c
    simpa [Site.map] using congrArg φ hc
  · obtain ⟨t,ht,hu⟩ := h.gain
    refine ⟨t,ht,φ.injective ?_⟩
    dsimp only at hu ⊢
    simpa [Site.map, map_ofNat] using hu

lemma residual_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : Fin 5 → R) :
    residual (φ ∘ a) (φ ∘ b) = φ (residual a b) := by
  simp [residual, velocity, chord, logGap,map_ofNat]

/-- Generate records back in the *original* field. Their first two coordinates are the actual
sites, even when no single derivation of the ambient field was ever specified. -/
theorem five_records [CharZero k] [IsAlgClosed k] (p : α → Site K) (q : β → Site K)
    (X : Finset α) (Y : Finset β) :
    ∃ a : α → Fin 5 → K, ∃ b : β → Fin 5 → K,
     (∀ i ∈ X, a i 0 = (p i).z ∧ a i 1 = (p i).w) ∧
     (∀ j ∈ Y, b j 0 = (q j).z ∧ b j 1 = (q j).w) ∧
     ∀ i ∈ X, ∀ j ∈ Y, Good k (p i) (q j) →
       residual (a i) (b j) = 0 ∧ logGap (a i) (b j) ≠ 0 := by
  classical
  let s : Finset K := (X.biUnion fun i ↦ {(p i).z,(p i).w,(p i).g}) ∪
    (Y.biUnion fun j ↦ {(q j).z,(q j).w,(q j).g})
  obtain ⟨F,hF,D,hD⟩ := on_finite (k:=k) s
  let r (x : K) : F := if h : x ∈ F then ⟨x,h⟩ else 0
  have hr {x : K} (hx : x ∈ s) : (r x : K) = x := by
    have h : x ∈ F := hF hx
    simp [r,h]
  have hp (i : α) (hi : i ∈ X) : ((p i).map r).map F.val = p i := by
    have hs {x : K} (hx : x ∈ ({(p i).z,(p i).w,(p i).g} : Finset K)) : x ∈ s :=
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)
    change Site.mk (r (p i).z : K) (r (p i).w : K) (r (p i).g : K)=p i
    rw [show (r (p i).z : K)=(p i).z from hr (hs (by simp)),
      show (r (p i).w : K)=(p i).w from hr (hs (by simp)),
      show (r (p i).g : K)=(p i).g from hr (hs (by simp))]
  have hq (j : β) (hj : j ∈ Y) : ((q j).map r).map F.val = q j := by
    have hs {x : K} (hx : x ∈ ({(q j).z,(q j).w,(q j).g} : Finset K)) : x ∈ s :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hx⟩)
    change Site.mk (r (q j).z : K) (r (q j).w : K) (r (q j).g : K)=q j
    rw [show (r (q j).z : K)=(q j).z from hr (hs (by simp)),
      show (r (q j).w : K)=(q j).w from hr (hs (by simp)),
      show (r (q j).g : K)=(q j).g from hr (hs (by simp))]
  refine ⟨fun i ↦ F.val ∘ record D ((p i).map r),fun j ↦ F.val ∘ record D ((q j).map r),
    fun i hi ↦ ⟨congrArg Site.z (hp i hi),congrArg Site.w (hp i hi)⟩,
    fun j hj ↦ ⟨congrArg Site.z (hq j hj),congrArg Site.w (hq j hj)⟩,?_⟩
  intro i hi j hj good
  rw [← hp i hi, ← hq j hj] at good
  have g := reflect_good F.val good
  obtain ⟨t,ht,he⟩ := g.gain
  obtain ⟨hz,hg⟩ := true_certificate D hD _ _ g.g_ne g.j_ne
    (mul_ne_zero (div_ne_zero g.g_ne g.j_ne) ((map_ne_zero_iff _ (algebraMap k F).injective).mpr ht))
    (t:=t) rfl he g.high
  constructor
  · exact (residual_map F.val.toRingHom _ _).trans (by rw [hz,map_zero])
  · intro h
    apply hg
    apply F.val.injective
    simpa [logGap] using h

/-- Universal separated polynomial, with left monomials over the right coefficient ring. -/
noncomputable def template : MvPolynomial (Fin 5) (MvPolynomial (Fin 5) ℤ) :=
  residual MvPolynomial.X (fun i ↦ MvPolynomial.C (MvPolynomial.X i))

/-- An absolute exponent, independent even of the motion field. -/
noncomputable def rank : ℕ := template.support.card

noncomputable def rightEval (b : Fin 5 → K) : MvPolynomial (Fin 5) K :=
  MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) b) template

lemma eval_rightEval (a b : Fin 5 → K) : MvPolynomial.eval a (rightEval b) = residual a b := by
  simp [rightEval,template,residual,chord,velocity,logGap]

/-- Final finite extraction. A positive fraction of the original marks still lie in
`X' × Y'`, where the residual vanishes everywhere, including all unmarked pairs.
The denominator need be nonzero only on actual marks. -/
theorem true_rectangle [CharZero k] [IsAlgClosed k] (p : α → Site K) (q : β → Site K)
    (E : α → β → Prop) (X : Finset α) (Y : Finset β) (hX : X.Nonempty) (hY : Y.Nonempty)
    (d : ℕ) (hd : 0 < d) (hden : X.card*Y.card ≤ d*RankRect.edges E X Y)
    (hgood : ∀ i ∈ X, ∀ j ∈ Y, E i j → Good k (p i) (q j)) :
    ∃ a : α → Fin 5 → K, ∃ b : β → Fin 5 → K, ∃ X' ⊆ X, ∃ Y' ⊆ Y,
     X.card ≤ (2*d*(4*d)^rank)*X'.card ∧ Y.card ≤ (4*d)*Y'.card ∧
     (∀ i ∈ X', a i 0 = (p i).z ∧ a i 1 = (p i).w) ∧
     (∀ j ∈ Y', b j 0 = (q j).z ∧ b j 1 = (q j).w) ∧
     (∀ i ∈ X', ∀ j ∈ Y', residual (a i) (b j) = 0) ∧
     (∀ i ∈ X', ∀ j ∈ Y', E i j → logGap (a i) (b j) ≠ 0) ∧
     X'.card*Y'.card ≤ (4*d)*RankRect.edges E X' Y' := by
  obtain ⟨a,b,ha,hb,hr⟩ := five_records (k:=k) p q X Y
  obtain ⟨X',hX',Y',hY',hcx,hcy,hall,hedge⟩ :=
    RankRect.extract_polynomial E a (fun j (_ : Unit) ↦ rightEval (b j))
      template.support X Y hX hY (fun j _ _ ↦ MvPolynomial.support_map_subset _ _)
      d hd hden (fun i hi j hj he _ ↦ (eval_rightEval _ _).trans (hr i hi j hj (hgood i hi j hj he)).1)
  refine ⟨a,b,X',hX',Y',hY',hcx,hcy,fun i hi ↦ ha i (hX' hi),fun j hj ↦ hb j (hY' hj),
    fun i hi j hj ↦ (eval_rightEval _ _).symm.trans (hall i hi j hj ()),?_,hedge⟩
  intro i hi j hj he
  exact (hr i (hX' hi) j (hY' hj) (hgood i (hX' hi) j (hY' hj) he)).2

end Erdos104.GainDerivative
