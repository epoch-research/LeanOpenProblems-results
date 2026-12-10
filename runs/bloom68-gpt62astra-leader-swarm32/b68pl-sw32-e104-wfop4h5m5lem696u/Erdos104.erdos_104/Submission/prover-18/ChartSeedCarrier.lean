import Submission.SeedCarrier

/-! # Interface using the alternate presentations of the unary and joint seed fields

The fields used to run finite degree and quadratic Galois arguments can be built
from explicit ultraproducts of coefficient fields, not subfields of the ambient
germ fields. The images of the two sets of scalars suffice. No element (e.g.
a square root) is recovered by a sequence of unbounded-degree rational recipes.
-/

namespace Erdos104.ChartSeedCarrier
noncomputable section
open Filter RaggedScalars StaticMarked IntermediateField Polynomial
open scoped Erdos104.RaggedScalars

/-- Needed orientation for the coefficient bridge: pointwise coefficient embeddings
have image in the row-static subfield. The converse, and any equality of
algebra structures, are unnecessary. -/
theorem row_coeff {I k L : Type*} [Field k] [Field L] (U : Ultrafilter I) (f : k →+* L)
    (g : UField U k →+* UField U L) (hg : ∀ s : I→k, g (row U s) = row U (f ∘ s)) :
    ∀ x, g x ∈ small U (fun _ ↦ f.fieldRange) := by
  intro x
  induction x using Germ.inductionOn with
  | h s => exact ⟨fun i ↦ ⟨f (s i),s i,rfl⟩,(hg s).symm⟩

/-- With a fixed coefficient inclusion this is actually equality. It permits
    transport of a carrier through an automorphism of the *unary seed-site
    field*: the entire ambient germ field need not carry that automorphism. -/
theorem row_coeff_eq {I k L : Type*} [Field k] [Field L] (U : Ultrafilter I) (f : k →+* L)
    (g : UField U k →+* UField U L) (hg : ∀ s : I→k, g (row U s) = row U (f ∘ s)) :
    g.fieldRange = small U (fun _ ↦ f.fieldRange) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact row_coeff U f g hg x
  · rintro z ⟨a,ha⟩
    choose r hr using fun i ↦ RingHom.mem_fieldRange.mp (a i).property
    refine ⟨row U r,?_⟩
    rw [hg,←ha]
    exact congrArg (row U) (funext hr)

private def onPair {k T : Type*} [Field k] [Field T] (g : k→+*T) (P : k[X][X]) (z w:T) : T :=
  P.eval₂ (eval₂RingHom g z) w

private theorem onPair_map {k M T : Type*} [Field k] [Field M] [Field T] (g : k→+*T)
    (f : T→+*M) (P:k[X][X]) (z w:T) : f (onPair g P z w) = onPair (f.comp g) P (f z) (f w) := by
  unfold onPair
  rw [hom_eval₂]
  congr 1
  apply RingHom.ext
  exact fun q ↦ hom_eval₂ _ _ _ _

/-- Any unary quadratic automorphism preserving the seed field preserves the
carrier equation at a point; no automorphism of all unary observations needed. -/
theorem flip_eval {M F : Type*} [Field M] [Field F] [Algebra F M] (O : Subfield M)
    (B : IntermediateField F M) (h : O ≤ (algebraMap F M).fieldRange) (σ : Gal(B/F))
    (P : O[X][X]) (z w : B) (hz : evalPair P z.1 w.1 = 0) :
    evalPair P (σ z).1 (σ w).1 = 0 := by
  let b : O→+*F := (algebraMap F M).rangeRestrictFieldEquiv.symm.toRingHom.comp (Subfield.inclusion h)
  have hb : (algebraMap F M).comp b = O.subtype := by
    apply RingHom.ext
    intro a
    exact (algebraMap F M).rangeRestrictFieldEquiv_apply_symm_apply _
  let g : O→+*B := (algebraMap F B).comp b
  have he (f:B→ₐ[F]M) : f (onPair g P z w) = evalPair P (f z) (f w) := by
    change f.toRingHom _ = _
    rw [onPair_map]
    have hfg : f.toRingHom.comp g = O.subtype := by
      ext a
      change f (algebraMap F B (b a)) = _
      exact (f.commutes _).trans (congrFun (congrArg DFunLike.coe hb) a)
    rw [hfg]
    rfl
  have H0 : onPair g P z w = 0 := (map_eq_zero_iff _ B.val.injective).mp <| (he B.val).trans hz
  exact (he (B.val.comp σ.toAlgHom)).symm.trans (by simp only [H0,map_zero])

/-- Unary types numbered 0 (site), 1 (alternate ordinate), 2 (corrected alternate). -/
def menu {T : Type*} [Field T] (z w z' w' : T) (i:Fin 3) : T := ![w,w',w'+4/(z-z')] i

private theorem menu_map {T R : Type*} [Field T] [Field R] (f : T→+*R) (z w z' w' : T) (i:Fin 3) :
    f (menu z w z' w' i) = menu (f z) (f w) (f z') (f w') i := by
  fin_cases i <;> simp [menu,map_div₀,map_ofNat]

/-- The *same* branch vanishes at the unary quadratic partner. The two signs
in the corrected denominator are therefore automatically opposite. -/
theorem flip_menu {M F : Type*} [Field M] [Field F] [Algebra F M] (O : Subfield M)
    (B : IntermediateField F M) (h : O ≤ (algebraMap F M).fieldRange) (σ : Gal(B/F))
    (P : O[X][X]) (z w z' w' : B) (e₁:σ z=z') (e₂:σ w=w') (e₃:σ z'=z) (e₄:σ w'=w)
    (hr : evalPair P z.1 w.1 = 0 ∨ evalPair P z.1 w'.1 = 0 ∨
          evalPair P z.1 (w'.1+4/(z.1-z'.1)) = 0) :
    ∃ i:Fin 3, evalPair P z.1 (menu z.1 w.1 z'.1 w'.1 i) = 0 ∧
      evalPair P z'.1 (menu z'.1 w'.1 z.1 w.1 i) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i:Fin 3, evalPair P z.1 (menu z.1 w.1 z'.1 w'.1 i) = 0 := by
    rcases hr with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  refine ⟨i,hi,?_⟩
  have hv : (menu z w z' w' i).1 = _ := menu_map B.val.toRingHom z w z' w' i
  change (menu z w z' w' i).1 = menu z.1 w.1 z'.1 w'.1 i at hv
  have hv' : (menu z' w' z w i).1 = menu z'.1 w'.1 z.1 w.1 i := menu_map B.val.toRingHom z' w' z w i
  have eqm : σ (menu z w z' w' i) = menu z' w' z w i := by
    calc σ (menu z w z' w' i) = menu (σ z) (σ w) (σ z') (σ w') i := menu_map σ.toRingEquiv.toRingHom z w z' w' i
         _ = _ := by rw [e₁,e₂,e₃,e₄]
  rw [←hv] at hi
  rw [←hv']
  have hout := flip_eval O B h σ P z (menu z w z' w' i) hi
  rw [eqm,e₁] at hout
  exact hout

private theorem sq_fixed {T F : Type*} [Field F] [Field T] [Algebra F T]
    [FiniteDimensional F T] (h : Module.finrank F T ≤ 2) (σ : Gal(T/F)) (x : T) : σ (σ x) = x := by
  have hc := (AlgEquiv.card_le (F:=F) (K:=T)).trans h
  have hp := Fintype.card_pos (α:=Gal(T/F))
  have hs : σ ^ Fintype.card Gal(T/F) = 1 := pow_card_eq_one
  have h₂ : σ * σ = 1 := by
    rcases (show Fintype.card Gal(T/F) = 1 ∨ Fintype.card Gal(T/F) = 2 by omega) with h₁|h₂
    · simp only [h₁,pow_one] at hs
      rw [hs,one_mul]
    · simpa only [h₂,pow_two] using hs
  exact (congrArg (fun f:Gal(T/F) ↦ f x) h₂)

/-- Simultaneous monotonicity in the coefficient presentation and in the
added seed roster (the ground fields need not inhabit the same Lean type). -/
private theorem coeffs {k k' L : Type*} [Field k] [Field k'] [Field L] [Algebra k L] [Algebra k' L]
    {s t : Set L} (hst : s ⊆ t) (hx : Set.range (algebraMap k L) ⊆ Set.range (algebraMap k' L)) :
    (adjoin k s).toSubfield ≤ (adjoin k' t).toSubfield := by
  simp only [adjoin_toSubfield]
  exact Subfield.closure_mono (Set.union_subset_union hx hst)

variable {I E L : Type} [Field L] (V : Ultrafilter E) (p : E → I) (c : I → Subfield L)
local notation "U" => V.map p
local notation "O" => small (V.map p) c
local notation "S" => small V (c ∘ p)
local notation "M" => UField (V.map p) L
local notation "J" => UField V L
local notation "j" => lift V p

private theorem unary_base {k : Type} [Field k] [Algebra k M] (h : ∀ a:k, algebraMap k M a ∈ O)
    (s : Set M) : (adjoin k s).toSubfield ≤ (adjoin O (Set.range (fun x:s ↦ x.val))).toSubfield :=
  coeffs (fun x hx ↦ ⟨⟨x,hx⟩,rfl⟩) (fun _ ⟨a,ha⟩ ↦ ⟨⟨_,h a⟩,ha⟩)

private theorem unary_site {k : Type} [Field k] [Algebra k M] (h : ∀ a:k, algebraMap k M a ∈ O)
    (s : Set M) (z w : M) : (adjoin (adjoin k s) ({z,w} : Set M)).toSubfield ≤
      (SeedCarrier.site (F:=O) (fun x:s ↦ x.val) z w).toSubfield :=
  coeffs (Set.Subset.rfl) (fun _ ⟨a,ha⟩ ↦ ⟨⟨_,unary_base V p c h s a.property⟩,ha⟩)

private theorem joint_base {F : Type} [Field F] [Algebra F J] (h : ∀ a:F, algebraMap F J a ∈ S)
    {s : Set M} {t : Set J} (ht : t ⊆ j '' s) : (adjoin F t).toSubfield ≤
      (adjoin S (Set.range (fun x:s ↦ j x.val))).toSubfield := by
  apply coeffs _ (fun _ ⟨a,ha⟩ ↦ ⟨⟨_,h a⟩,ha⟩)
  rintro y hy
  obtain ⟨x,hx,hxy⟩ := ht hy
  exact ⟨⟨x,hx⟩,hxy⟩

private theorem joint_site {F : Type} [Field F] [Algebra F J] (h : ∀ a:F, algebraMap F J a ∈ S)
    {s : Set M} {t : Set J} (ht : t ⊆ j '' s) (z w : M) :
    (adjoin (adjoin F t) ({j z,j w} : Set J)).toSubfield ≤
    (SeedCarrier.site (F:=S) (fun x:s ↦ j x.val) (j z) (j w)).toSubfield :=
  coeffs (Set.Subset.rfl) (fun _ ⟨a,ha⟩ ↦ ⟨⟨_,joint_base V p c h ht a.property⟩,ha⟩)

section Main
variable [∀ i,IsAlgClosed (c i)] [CharZero L]

theorem single {F : Type} [Field F] [Algebra F J] (h : ∀a:F,algebraMap F J a∈S)
    (s : Set M) (hs:s.Finite) (t : Set J) (ht:t ⊆ j '' s)
    (α β : ∀ e,c (p e)) (z₀ : I→L) (w : M) (hm : ∀ᶠ i in (U:Filter I),z₀ i∉c i)
    (ha : ∀ f : I→L, ¬∀ᶠ e in (V:Filter E),(α e:L)=f (p e))
    (u : adjoin (adjoin F t) ({j (row U z₀),j w} : Set J))
    (hu : (u.1 : J)^2 = disc (row V (fun e↦(α e:L))) (row V (fun e↦(β e:L))) (j (row U z₀)) (j w)) :
    ∃ P : O[X][X], Irreducible P ∧ P.natDegree ≤ 1 ∧
      evalPair P (row V (fun e↦(α e:L))) (row V (fun e↦(β e:L))) = 0 ∧ evalPair P (row U z₀) w = 0 := by
  let _ : Finite s := hs.to_subtype
  exact SeedCarrier.single V p c (fun x:s ↦ x.val) (fun x:s ↦ j x.val) (fun _ ↦ rfl) α β z₀ w hm ha
    ⟨u.1,joint_site V p c h ht (row U z₀) w u.property⟩ hu

theorem product {k F : Type} [Field k] [Field F] [Algebra k M] [Algebra F J]
    (hk : ∀ a:k,algebraMap k M a∈O) (h : ∀a:F,algebraMap F J a∈S)
    (s : Set M) (hs:s.Finite) (t : Set J) (ht:t ⊆ j '' s)
    (α β : ∀ e,c (p e)) (z₀ : I→L) (w : M) (hm : ∀ᶠ i in (U:Filter I),z₀ i∉c i)
    (ha : ∀ f : I→L, ¬∀ᶠ e in (V:Filter E),(α e:L)=f (p e))
    (z' w' : adjoin (adjoin k s) ({row U z₀,w} : Set M)) (hn : row U z₀ ≠ z'.1) (u : adjoin F t)
    (hu : let a:=row V (fun e↦(α e:L)); let b:=row V (fun e↦(β e:L));
      (u.1 : J)^2 = disc a b (j (row U z₀)) (j w) * disc a b (j z'.1) (j w'.1)) :
    ∃ P : O[X][X], Irreducible P ∧ P.natDegree ≤ 3 ∧
      evalPair P (row V (fun e↦(α e:L))) (row V (fun e↦(β e:L))) = 0 ∧
      (evalPair P (row U z₀) w = 0 ∨ evalPair P (row U z₀) w'.1 = 0 ∨
       evalPair P (row U z₀) (w'.1 + 4/(row U z₀-z'.1)) = 0) := by
  let _ : Finite s := hs.to_subtype
  have hz := unary_site V p c hk s (row U z₀) w
  exact SeedCarrier.product V p c (fun x:s ↦ x.val) (fun x:s ↦ j x.val) (fun _ ↦ rfl) α β z₀ w hm ha
    ⟨z'.1,hz z'.property⟩ ⟨w'.1,hz w'.property⟩ hn ⟨u.1,joint_base V p c h ht u.property⟩ hu

/-- Canonical product-branch endpoint with the SAME branch equation at both
unary conjugate evaluations. Its hypotheses use the fields of seven-seed
witnesses; no extra involutivity/degree transport is needed. -/
theorem paired {k F : Type} [Field k] [Field F] [Algebra k M] [Algebra F J]
    (hk : (algebraMap k M).fieldRange = O) (h : ∀a:F,algebraMap F J a∈S)
    (s : Set M) (hs:s.Finite) (t : Set J) (ht:t ⊆ j '' s)
    (α β : ∀ e,c (p e)) (z₀ : I→L) (w : M) (hm : ∀ᶠ i in (U:Filter I),z₀ i∉c i)
    (ha : ∀ f : I→L, ¬∀ᶠ e in (V:Filter E),(α e:L)=f (p e))
    (x y : adjoin (adjoin k s) ({row U z₀,w} : Set M)) (he₁:x.1=row U z₀) (he₂:y.1=w)
    (σ : Gal((adjoin (adjoin k s) ({row U z₀,w} : Set M)) / (adjoin k s)))
    (quad : let A := adjoin (adjoin k s) ({row U z₀,w} : Set M);
      FiniteDimensional (adjoin k s) A ∧ Module.finrank (adjoin k s) A ≤ 2)
    (hn : row U z₀ ≠ (σ x).1) (u : adjoin F t)
    (hu : let a:=row V (fun e↦(α e:L)); let b:=row V (fun e↦(β e:L));
      (u.1 : J)^2 = disc a b (j (row U z₀)) (j w) * disc a b (j (σ x).1) (j (σ y).1)) :
    ∃ P : O[X][X], Irreducible P ∧ P.natDegree ≤ 3 ∧
      evalPair P (row V (fun e↦(α e:L))) (row V (fun e↦(β e:L))) = 0 ∧
      ∃ i:Fin 3, evalPair P (row U z₀) (menu (row U z₀) w (σ x).1 (σ y).1 i) = 0 ∧
        evalPair P (σ x).1 (menu (σ x).1 (σ y).1 (row U z₀) w i) = 0 := by
  let k₁ := adjoin k s
  let A := adjoin k₁ ({row U z₀,w}:Set M)
  obtain ⟨P,hP,hd,h₁,h₂⟩ := product V p c (fun a:k ↦ (hk ▸ RingHom.mem_fieldRange_self (algebraMap k M) a))
    h s hs t ht α β z₀ w hm ha (σ x) (σ y) hn u hu
  let _ : FiniteDimensional k₁ A := quad.1
  have H : O ≤ (algebraMap k₁ M).fieldRange := by
    rw [←hk]
    rintro _ ⟨a,rfl⟩
    exact ⟨algebraMap k k₁ a,rfl⟩
  refine ⟨P,hP,hd,h₁,?_⟩
  simpa only [he₁,he₂] using flip_menu O A H σ P x y (σ x) (σ y) rfl rfl
    (sq_fixed quad.2 σ x) (sq_fixed quad.2 σ y) (by simpa only [he₁,he₂] using h₂)

end Main
end
end Erdos104.ChartSeedCarrier
