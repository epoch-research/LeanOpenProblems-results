import Submission.GermSeeds

/-! # Descent of the joint other site to a real unary value

For degree at most two, two distinct maps out of the unary site-field already exhaust
all scalar-preserving embeddings. A nontrivial joint flip thus comes from the unique
unary flip; involutions need not fix the constants pointwise to preserve that flip.
-/

namespace Erdos104.UnaryFlip
open SevenDegree StaticSeeds

variable {F K U S L : Type*} [Field F] [Field K] [Field U] [Field S] [Field L]

section Two
variable [Algebra F U] [FiniteDimensional F U] [Algebra F L]

private theorem two_homs (h : Module.finrank F U ≤ 2) {f g j : U →ₐ[F] L}
    (hfg : f ≠ g) (hfj : f ≠ j) : g = j := by
  classical
  let : Fintype (U →ₐ[F] L) := minpoly.AlgHom.fintype F U L
  have hN := (card_algHom_le_finrank F U L).trans h
  rw [Nat.card_eq_fintype_card] at hN
  by_contra hgj
  have hh := (Finset.two_lt_card_iff (s := Finset.univ)).mpr
    ⟨f,g,j,Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _,hfg,hfj,hgj⟩
  exact (not_lt_of_ge hN) (by simpa using hh)

/-- Nontrivial base-changed pair of images gives the unique nonidentity unary
automorphism. No normality or finiteness is required of the *joint* field `L`. -/
theorem unary_of_two_maps [CharZero F] (h : Module.finrank F U ≤ 2) (f g : U →ₐ[F] L) (hfg : f ≠ g) :
    ∃ χ : Gal(U/F), χ ≠ 1 ∧ ∀ x, g x = f (χ x) := by
  classical
  let : Fintype (U →ₐ[F] L) := minpoly.AlgHom.fintype F U L
  have hN := card_algHom_le_finrank F U L
  rw [Nat.card_eq_fintype_card] at hN
  have h2 : 1 < Fintype.card (U →ₐ[F] L) := Fintype.one_lt_card_iff_nontrivial.mpr ⟨f,g,hfg⟩
  have hQ : Module.finrank F U = 2 := by omega
  have : Algebra.IsQuadraticExtension F U := ⟨hQ⟩
  have ha := (IsGalois.card_aut_eq_finrank F U).trans hQ
  let : Fintype Gal(U/F) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at ha
  have : Nontrivial Gal(U/F) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨χ,hχ⟩ := exists_ne (1 : Gal(U/F))
  have hχ' : f ≠ f.comp χ.toAlgHom := fun eq ↦ hχ (AlgEquiv.ext fun x ↦
    (f.injective (DFunLike.congr_fun eq x)).symm)
  have he := two_homs h hfg hχ'
  exact ⟨χ,hχ,DFunLike.congr_fun he⟩

end Two

variable [Algebra F K] [Algebra S L]

/-- Restriction between possibly unequal ambient and scalar fields. -/
structure Square (F K S L : Type*) [Field F] [Field K] [Field S] [Field L]
    [Algebra F K] [Algebra S L] where
  base : F →+* S
  amb : K →+* L
  comm (x : F) : amb (algebraMap F K x) = algebraMap S L (base x)

theorem adjoin_closed (F : Type*) [Field F] [Algebra F K] (h : K →+* L) (A : Set K) (P : IntermediateField S L)
    (ha : ∀ x ∈ A, h x ∈ P) (hF : ∀ x : F, h (algebraMap F K x) ∈ P) :
    ∀ x ∈ IntermediateField.adjoin F A, h x ∈ P := by
  have ht : (IntermediateField.adjoin F A).toSubfield ≤ P.toSubfield.comap h := by
    rw [IntermediateField.adjoin_toSubfield,Subfield.closure_le]
    rintro _ (⟨x,rfl⟩|ha')
    · exact hF x
    · exact ha _ ha'
  exact fun _ hx ↦ ht hx

/-- Restrict any ring homomorphism to a preserving pair of intermediate fields. -/
def carry (h : K →+* L) (A : IntermediateField F K) (P : IntermediateField S L) (hh : ∀ x ∈ A, h x ∈ P) : A →+* P where
  toFun x := ⟨h x,hh x x.2⟩
  map_zero' := Subtype.ext (map_zero h)
  map_one' := Subtype.ext (map_one h)
  map_add' x y := Subtype.ext (map_add h x.1 y.1)
  map_mul' x y := Subtype.ext (map_mul h x.1 y.1)

/-- The whole unary site-field, mapped into the true joint site-field. -/
noncomputable def siteMap (M : Square F K S L) (p : K × K) : fieldOf F p →+* fieldOf S (onPt M.amb p) := by
  let P := fieldOf S (onPt M.amb p)
  apply carry M.amb _ P
  apply adjoin_closed
  · rintro x (h|h)
    · subst x; exact (fieldPt S (onPt M.amb p)).1.2
    · obtain rfl := Set.mem_singleton_iff.mp h; exact (fieldPt S (onPt M.amb p)).2.2
  · intro x; rw [M.comm]; exact P.algebraMap_mem _

/-- The two coordinates generate the whole site field, even if they are equal or
already lie in the scalar field. -/
theorem moved {p : K × K} (χ : Gal(fieldOf F p/F)) (hχ : χ ≠ 1) :
    onPt χ.toRingHom (fieldPt F p) ≠ fieldPt F p := by
  intro he
  have ht : χ.toAlgHom = AlgHom.id F _ := by
    apply IntermediateField.adjoin_algHom_ext
    rintro x (hx|hx)
    · subst x; exact congrArg Prod.fst he
    · obtain rfl := Set.mem_singleton_iff.mp hx; exact congrArg Prod.snd he
  exact hχ (AlgEquiv.ext fun x ↦ DFunLike.congr_fun ht x)

/-- The nontrivial joint flip restricts to the same nontrivial flip on the unary
site-field: the conjugate is representable as a unary coordinate, not just a function
of the joint mark. The conclusion commutes on *all* unary site-field elements. -/
theorem change_base [CharZero F] (M : Square F K S L) (p : K × K) (h : QuadraticAtMost F p)
    (χ : Gal(fieldOf S (onPt M.amb p)/S)) (hχ : χ ≠ 1) :
    ∃ σ : Gal(fieldOf F p/F), σ ≠ 1 ∧ ∀ x, χ (siteMap M p x) = siteMap M p (σ x) := by
  let P := fieldOf S (onPt M.amb p)
  let : Algebra F P := ((algebraMap S P).comp M.base).toAlgebra
  let u : fieldOf F p →ₐ[F] P := {siteMap M p with commutes' x := Subtype.ext (M.comm x)}
  let v : fieldOf F p →ₐ[F] P := {
    χ.toRingHom.comp u.toRingHom with
    commutes' x := by
      change χ (u (algebraMap F _ x)) = _
      rw [u.commutes]; exact χ.commutes (M.base x) }
  have hne : u ≠ v := by
    intro he
    apply moved χ hχ
    exact (congrArg (fun g : fieldOf F p →ₐ[F] P ↦ onPt g.toRingHom (fieldPt F p)) he).symm
  have : FiniteDimensional F (fieldOf F p) := h.1
  exact unary_of_two_maps h.2 u v hne

/-- Semilinear actual real structure: conjugation may move the constants. -/
structure StarOver (F K : Type*) [Field F] [Field K] [Algebra F K] where
  base : F →+* F
  amb : K →+* K
  baseInv : Function.Involutive base
  ambInv : Function.Involutive amb
  comm (x : F) : amb (algebraMap F K x) = algebraMap F K (base x)

namespace StarOver
variable (t : StarOver F K)

/-- Stability of the unary seed site-field under conjugation, swapping the two
coordinates of each real split point. -/
theorem stable_pair (p : K × K) (hp : t.amb p.1 = p.2) : ∀ x ∈ fieldOf F p, t.amb x ∈ fieldOf F p := by
  apply adjoin_closed
  · rintro x (h|h)
    · subst x; rw [hp]; exact (fieldPt F p).2.2
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [← hp,t.ambInv]; exact (fieldPt F p).1.2
  · intro x; rw [t.comm]; exact IntermediateField.algebraMap_mem ..

/-- Stability for the common fourteen-seed field uses only actual reality of each seed,
not a real closedness assumption on the ground field. -/
theorem stable_seed (b c : Fin 7 → K × K) (hb : ∀ i, t.amb (b i).1 = (b i).2)
    (hc : ∀ i, t.amb (c i).1 = (c i).2) : ∀ x ∈ seedField F b c, t.amb x ∈ seedField F b c := by
  apply adjoin_closed
  · rintro x ((⟨i,rfl⟩|⟨i,rfl⟩)|(⟨i,rfl⟩|⟨i,rfl⟩))
    · rw [hb]; exact (seeds_mem F b c i).1.2
    · change t.amb (b i).2 ∈ _; rw [← hb i,t.ambInv]; exact (seeds_mem F b c i).1.1
    · rw [hc]; exact (seeds_mem F b c i).2.2
    · change t.amb (c i).2 ∈ _; rw [← hc i,t.ambInv]; exact (seeds_mem F b c i).2.1
  · intro x; rw [t.comm]; exact IntermediateField.algebraMap_mem ..

/-- Pass to a stable intermediate scalar field. -/
def asBase (A : IntermediateField F K) (h : ∀ x ∈ A, t.amb x ∈ A) : StarOver A K where
  base := carry t.amb A A h
  amb := t.amb
  baseInv x := Subtype.ext (t.ambInv x)
  ambInv := t.ambInv
  comm _ := rfl

/-- Restrict the ambient conjugation to a stable intermediate extension. -/
def within (A : IntermediateField F K) (h : ∀ x ∈ A, t.amb x ∈ A) : StarOver F A where
  base := t.base
  amb := carry t.amb A A h
  baseInv := t.baseInv
  ambInv x := Subtype.ext (t.ambInv x)
  comm x := Subtype.ext (t.comm x)

/-- A nontrivial quadratic flip commutes with the real structure. This is proved by
a conjugation of embeddings and the two-map bound, even on nonreal scalar fields. -/
theorem flip_comm [FiniteDimensional F K] (h : Module.finrank F K ≤ 2) (σ : Gal(K/F)) (hσ : σ ≠ 1) (x : K) :
    σ (t.amb x) = t.amb (σ x) := by
  let g : K →ₐ[F] K := {
    t.amb.comp (σ.toRingHom.comp t.amb) with
    commutes' a := by
      change t.amb (σ (t.amb (algebraMap F K a))) = _
      rw [t.comm,σ.commutes,t.comm,t.baseInv] }
  have hσ' : AlgHom.id F K ≠ σ.toAlgHom := fun eq ↦ hσ (AlgEquiv.ext fun y ↦
    (DFunLike.congr_fun eq y).symm)
  have hg : AlgHom.id F K ≠ g := by
    intro eq; apply hσ; ext y
    have H : t.amb y = t.amb (σ (t.amb (t.amb y))) := DFunLike.congr_fun eq (t.amb y)
    rw [t.ambInv] at H; exact t.amb.injective H.symm
  have eq := two_homs h hσ' hg
  have H : σ (t.amb x) = t.amb (σ (t.amb (t.amb x))) := DFunLike.congr_fun eq (t.amb x)
  rwa [t.ambInv] at H

end StarOver

/-- Other split site, in its original unary ambient field. -/
noncomputable def other (p : K × K) (σ : Gal(fieldOf F p/F)) : K × K :=
  onPt (algebraMap (fieldOf F p) K) (onPt σ.toRingHom (fieldPt F p))

/-- The alternate tuple remains a real split point and BOTH strict coordinate
inequalities hold, as needed for the nonzero split correction denominator. -/
theorem real_other (t : StarOver F K) (p : K × K) (hp : t.amb p.1 = p.2) (h : QuadraticAtMost F p)
    (σ : Gal(fieldOf F p/F)) (hσ : σ ≠ 1) :
    t.amb (other p σ).1 = (other p σ).2 ∧ (other p σ).1 ≠ p.1 ∧ (other p σ).2 ≠ p.2 := by
  let τ := t.within _ (t.stable_pair p hp)
  let z := (fieldPt F p).1
  let w := (fieldPt F p).2
  have hzw : τ.amb z = w := Subtype.ext hp
  have : FiniteDimensional F (fieldOf F p) := h.1
  have hw : t.amb (other p σ).1 = (other p σ).2 := by
    change (τ.amb (σ z) : K) = (σ w : K)
    rw [← τ.flip_comm h.2 σ hσ,hzw]
  have hz : (other p σ).1 ≠ p.1 := by
    intro he
    have hh : other p σ = p := Prod.ext he (hw.symm.trans ((congrArg t.amb he).trans hp))
    exact moved σ hσ ((onPt_injective (algebraMap (fieldOf F p) K)) hh)
  exact ⟨hw,hz,fun he ↦ hz (t.amb.injective (hw.trans (he.trans hp.symm)))⟩

/-- Ring maps commute on the *site tuple*, in the orientation used by the half-sum
and square-product arguments. -/
theorem other_transport (M : Square F K S L) (p : K × K) (σ : Gal(fieldOf F p/F))
    (χ : Gal(fieldOf S (onPt M.amb p)/S)) (h : ∀ x, χ (siteMap M p x) = siteMap M p (σ x)) :
    onPt M.amb (other p σ) = other (onPt M.amb p) χ :=
  Prod.ext (congrArg Subtype.val (h (fieldPt F p).1)).symm (congrArg Subtype.val (h (fieldPt F p).2)).symm

section Germ
open Filter GermSeeds
variable {I J : Type*}

/-- The coefficient embeddings at the unary and marked scales form a commuting square. -/
noncomputable def germSquare (V : Ultrafilter J) (π : J → I) (f : F →+* K) (b c : Fin 7 → I → K × K) :
    Square (seed (V.map π) f b c) (G (V.map π) K)
      (seed V f (fun j ↦ b j ∘ π) (fun j ↦ c j ∘ π)) (G V K) := by
  let _ := (rowHom (V.map π) f).toAlgebra
  let _ := (rowHom V f).toAlgebra
  exact ⟨carry (pull V π) _ _ (fun _ h ↦ pull_seed V π f b c h),pull V π,fun _ ↦ rfl⟩

/-- Actual conjugation lifted from the ordinary coordinate fields. -/
noncomputable def germStar (U : Ultrafilter I) (t : StarOver F K) :
    letI := (rowHom U (algebraMap F K)).toAlgebra
    StarOver (G U F) (G U K) := by
  let _ := (rowHom U (algebraMap F K)).toAlgebra
  refine ⟨rowHom U t.base,rowHom U t.amb,?_,?_,?_⟩
  · intro x; induction x using Germ.inductionOn with
    | _ g => exact Germ.coe_eq.mpr (Eventually.of_forall (fun i ↦ t.baseInv (g i)))
  · intro x; induction x using Germ.inductionOn with
    | _ g => exact Germ.coe_eq.mpr (Eventually.of_forall (fun i ↦ t.ambInv (g i)))
  · intro x; induction x using Germ.inductionOn with
    | _ g => exact Germ.coe_eq.mpr (Eventually.of_forall (fun i ↦ t.comm (g i)))

theorem germ_real (U : Ultrafilter I) (t : StarOver F K) (p : I → K × K)
    (hp : ∀ᶠ i in U, t.amb (p i).1 = (p i).2) : (rowHom U t.amb) (pt U p).1 = (pt U p).2 :=
  Germ.coe_eq.mpr hp

/-- End-to-end from actual real split seed/site/witness rosters at the *unary* index
scale. For ANY nontrivial flip in the actual joint site field, its image tuple is unary,
real, and has both coordinates different from the true moving site. The quadratic test
is performed over genuine fields of germs at *each* scale; no uniform rational recipe is
required for arbitrary row roots. -/
theorem actual [CharZero F] (V : Ultrafilter J) (π : J → I) (t : StarOver F K)
    (b c : Fin 7 → I → K × K) (p : I → K × K) (a : Fin 7 → I → F × F) (q : Fin 7 → I → K × K)
    (h : ∀ᶠ i in V.map π, Shape SevenFiber.Circle (p i) (fun j ↦ onPt (algebraMap F K) (a j i)) (c · i) (q · i))
    (hreal : ∀ᶠ i in V.map π, t.amb (p i).1 = (p i).2 ∧
      ∀ j, t.amb (b j i).1 = (b j i).2 ∧ t.amb (c j i).1 = (c j i).2) :
    let f := algebraMap F K
    let Su := seed (V.map π) f b c
    let Sj := seed V f (fun j ↦ b j ∘ π) (fun j ↦ c j ∘ π)
    let x := pt (V.map π) p
    let y := pt V (p ∘ π)
    QuadraticAtMost Su x ∧ QuadraticAtMost Sj y ∧ ∀ χ : Gal(fieldOf Sj y/Sj), χ ≠ 1 →
      ∃ σ : Gal(fieldOf Su x/Su), σ ≠ 1 ∧ onPt (pull V π) (other x σ) = other y χ ∧
        (rowHom (V.map π) t.amb) (other x σ).1 = (other x σ).2 ∧
        (other x σ).1 ≠ x.1 ∧ (other x σ).2 ≠ x.2 := by
  let f := algebraMap F K
  let U := V.map π
  let _ := (rowHom U f).toAlgebra
  let Su := seed U f b c
  let M := germSquare V π f b c
  let x := pt U p
  have := germCharZero (k := F) U
  let τ := germStar U t
  have hr := τ.stable_seed (pt U ∘ b) (pt U ∘ c)
    (fun j ↦ germ_real U t (b j) (hreal.mono fun _ hi ↦ (hi.2 j).1))
    (fun j ↦ germ_real U t (c j) (hreal.mono fun _ hi ↦ (hi.2 j).2))
  let τ' : StarOver Su (G U K) := τ.asBase _ hr
  obtain ⟨hx,hy⟩ := unary_joint_split V π f b c p a q h
  refine ⟨hx,hy,fun χ hχ ↦ ?_⟩
  obtain ⟨σ,hσ,hmap⟩ := change_base M x hx χ hχ
  exact ⟨σ,hσ,other_transport M x σ χ hmap,real_other τ' x (germ_real U t p (hreal.mono fun _ hi ↦ hi.1)) hx σ hσ⟩

end Germ
end Erdos104.UnaryFlip
