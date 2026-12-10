import Submission.DistanceEstimateImports
import Submission.SimultaneousNormalization
import Submission.LightCayley

/-! # Shifted Dimension and its supporting estimates -/

section File_ExceptionalCover
/-  # Finite covers by exceptional motion matches for the retained-pair estimate -/
noncomputable section
namespace Erdos1083.ExceptionalCover
variable {X γ : Type*}
def Hits (act : γ → X → X) (g : γ) (p : X × X) : Prop := act g p.1 = p.2
def matchLabels (P : Finset X) (act : γ → X → X) (g : γ) : Finset (X × X) := by
  classical exact (P ×ˢ P).filter (Hits act g)
def mass (A B : Finset X) (f : X → X) : ℕ := by classical exact (A.filter fun x => f x ∈ B).card
@[simp] theorem mem_matchLabels (P : Finset X) (act : γ → X → X) (g : γ) (p : X × X) :
    p ∈ matchLabels P act g ↔ p ∈ P ×ˢ P ∧ Hits act g p := by
  classical exact Finset.mem_filter
@[simp] theorem card_matchLabels (P : Finset X) (act : γ → X → X) (g : γ) :
    (matchLabels P act g).card = mass P P (act g) := by
  classical
  unfold mass
  have he : matchLabels P act g = (P.filter fun x => act g x ∈ P).image (fun x => (x, act g x)) := by
    ext ⟨x,y⟩
    simp only [mem_matchLabels, Finset.mem_product, Hits, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,rfl⟩; exact ⟨x,⟨hx,hy⟩,rfl,rfl⟩
    · rintro ⟨_,⟨hx,hy⟩,rfl,rfl⟩; exact ⟨⟨hx,hy⟩,rfl⟩
  rw [he, Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
def unhit (P : Finset X) (act : γ → X → X) (High : γ → Prop) (p : X × X) : Finset (X × X) := by
  classical exact (P ×ˢ P).filter (fun q => ¬ ∃ g, High g ∧ Hits act g p ∧ Hits act g q)
@[simp] theorem mem_unhit (P : Finset X) (act : γ → X → X) (High : γ → Prop) (p q : X × X) :
    q ∈ unhit P act High p ↔ q ∈ P ×ˢ P ∧ ¬ ∃ g, High g ∧ Hits act g p ∧ Hits act g q := by
  classical exact Finset.mem_filter
theorem exists_cover (P : Finset X) (act : γ → X → X) (High : γ → Prop) :
    ∃ G : Finset γ, (∀ g ∈ G, High g) ∧ ∀ p ∈ P ×ˢ P, ∀ q ∈ P ×ˢ P,
      q ∈ unhit P act High p ∨ ∃ g ∈ G, p ∈ matchLabels P act g ∧ q ∈ matchLabels P act g := by
  classical
  let S := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun t => ∃ g, High g ∧ Hits act g t.1 ∧ Hits act g t.2
  have h (t : S) : ∃ g, High g ∧ Hits act g t.val.1 ∧ Hits act g t.val.2 := (Finset.mem_filter.mp t.property).2
  let f (t : S) := (h t).choose
  have hf (t : S) : High (f t) ∧ Hits act (f t) t.val.1 ∧ Hits act (f t) t.val.2 := (h t).choose_spec
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro g hg
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hg
    exact (hf t).1
  intro p hp q hq
  by_cases hh : ∃ g, High g ∧ Hits act g p ∧ Hits act g q
  · let t : S := ⟨(p,q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hh⟩⟩
    exact Or.inr ⟨f t, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (mem_matchLabels _ _ _ _).mpr ⟨hp,(hf t).2.1⟩, (mem_matchLabels _ _ _ _).mpr ⟨hq,(hf t).2.2⟩⟩
  · exact Or.inl ((mem_unhit _ _ _ _ _).mpr ⟨hq,hh⟩)
theorem exists_cover_of_moment (P : Finset X) (act : γ → X → X) (High : γ → Prop) (B : ℝ)
    (hM : ∀ G : Finset γ, (∀ g ∈ G, High g) → (∑ g ∈ G, (mass P P (act g) : ℝ)^2) ≤ B) :
    ∃ G : Finset γ, (∀ g ∈ G, High g) ∧ (∑ g ∈ G, ((matchLabels P act g).card : ℝ)^2) ≤ B ∧
      ∀ p ∈ P ×ˢ P, ∀ q ∈ P ×ˢ P, q ∈ unhit P act High p ∨
        ∃ g ∈ G, p ∈ matchLabels P act g ∧ q ∈ matchLabels P act g := by
  obtain ⟨G, hg, hc⟩ := exists_cover P act High
  exact ⟨G,hg,by simpa only [card_matchLabels] using hM G hg,hc⟩
def highAt (P : Finset X) (act : γ → X → X) (T : ℝ) (g : γ) : Prop := T ≤ (mass P P (act g) : ℝ)
theorem low_le_floor (P : Finset X) (act : γ → X → X) (T : ℝ) (g : γ) (h : ¬ highAt P act T g) :
    mass P P (act g) ≤ ⌊T⌋₊ := Nat.le_floor (le_of_not_ge h)
theorem cover_at (P : Finset X) (act : γ → X → X) (T B : ℝ)
    (hm : ∀ G : Finset γ, (∑ g ∈ G with T ≤ (mass P P (act g) : ℝ), (mass P P (act g) : ℝ)^2) ≤ B) :
    ∃ G : Finset γ, (∀ g ∈ G, highAt P act T g) ∧ (∑ g ∈ G, ((matchLabels P act g).card : ℝ)^2) ≤ B ∧
      ∀ p ∈ P ×ˢ P, ∀ q ∈ P ×ˢ P, q ∈ unhit P act (highAt P act T) p ∨
        ∃ g ∈ G, p ∈ matchLabels P act g ∧ q ∈ matchLabels P act g := by
  apply exists_cover_of_moment
  intro G hG
  have h : G.filter (fun g => T ≤ (mass P P (act g) : ℝ)) = G := Finset.filter_true_of_mem hG
  simpa only [h] using hm G
theorem card_le_of_unhit {P : Finset X} {act : γ → X → X} {High : γ → Prop} {p : X × X}
    {Z : Finset (X × X)} {T : ℕ} (hZ : Z ⊆ unhit P act High p)
    (hlow : ∀ g, ¬ High g → mass P P (act g) ≤ T)
    (hm : ∃ g, Hits act g p ∧ ∀ q ∈ Z, Hits act g q) : Z.card ≤ T := by
  obtain ⟨g,hg,hq⟩ := hm
  by_cases hn : Z.Nonempty
  · obtain ⟨r,hr⟩ := hn
    have hnon := ((mem_unhit _ _ _ _ _).mp (hZ hr)).2
    have hg' : ¬ High g := fun h => hnon ⟨g,h,hg,hq r hr⟩
    calc
      _ ≤ (matchLabels P act g).card := Finset.card_le_card fun q h => (mem_matchLabels _ _ _ _).mpr
            ⟨((mem_unhit _ _ _ _ _).mp (hZ h)).1,hq q h⟩
      _ = _ := card_matchLabels _ _ _
      _ ≤ _ := hlow g hg'
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
end Erdos1083.ExceptionalCover
end
end File_ExceptionalCover

section File_ChartOwnership
/-  # Specialization of shifted, framed sample ideals to the intrinsic source-target coordinates -/
noncomputable section
namespace Erdos1083.ChartOwnership
open MvPolynomial Matrix
open scoped Matrix
variable {ι E k : Type*} [Fintype ι] [Field E] [Field k] [Algebra k E]
def frame {L : Type*} [Field L] [Algebra E L] (U : Matrix ι ι E) (c : ι → E) (x y : ι → L) : ι ⊕ ι → L :=
  Sum.elim (y - U.map (algebraMap E L) *ᵥ x) (x - (algebraMap E L ∘ c))
private def source (c : ι → E) (i : ι) : MvPolynomial (ι ⊕ ι) E := X (.inr i) + C (c i)
def restore (U : Matrix ι ι E) (c : ι → E) : MvPolynomial (ι ⊕ ι) k →ₐ[k] MvPolynomial (ι ⊕ ι) E :=
  aeval (Sum.elim (source c) (fun i => X (.inl i) + ∑ j, C (U i j) * source c j))
variable {L : Type*} [Field L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
theorem eval_restore (U : Matrix ι ι E) (c : ι → E) (x y : ι → L) (f : MvPolynomial (ι ⊕ ι) k) :
    aeval (frame U c x y) (restore U c f) = aeval (Sum.elim x y) f := by
  have eqs (i : ι) : aeval (frame U c x y) (source c i) = x i := by
    simp [source, frame]
  let φ := (aeval (R:=E) (frame U c x y)).restrictScalars k
  have h : φ.comp (restore U c) = aeval (Sum.elim x y) := by
    apply MvPolynomial.algHom_ext
    rintro (i|i) <;> simp only [AlgHom.comp_apply, restore, aeval_X, Sum.elim_inl, Sum.elim_inr]
    · exact eqs i
    · simp only [φ, AlgHom.restrictScalars_apply, map_add, aeval_X, map_sum, map_mul, aeval_C, eqs]
      simp only [frame,
        Sum.elim_inl, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, sub_add_cancel]
  exact congrArg (fun a : MvPolynomial (ι ⊕ ι) k →ₐ[k] L => a f) h
theorem eval_restore_scalar {W : Type*} [Field W] [Algebra k W] [Algebra W L] [IsScalarTower k W L]
    (U : Matrix ι ι E) (c : ι → E) (x y : ι → W) (f : MvPolynomial (ι ⊕ ι) k) :
    aeval (frame U c (algebraMap W L ∘ x) (algebraMap W L ∘ y)) (restore U c f) =
      algebraMap W L (aeval (Sum.elim x y) f) := by
  rw [eval_restore]
  let φ := IsScalarTower.toAlgHom k W L
  change _ = φ (aeval _ f)
  rw [comp_aeval_apply]
  have he : Sum.elim (algebraMap W L ∘ x) (algebraMap W L ∘ y) = (fun i => φ (Sum.elim x y i)) := by
    funext i; cases i <;> rfl
  rw [he]
theorem unframe_ownership {W W' L' : Type*} [Field W] [Field W'] [Field L']
    [Algebra k W] [Algebra k W'] [Algebra W L] [IsScalarTower k W L]
    [Algebra E L'] [Algebra k L'] [IsScalarTower k E L'] [Algebra W' L'] [IsScalarTower k W' L']
    (U : Matrix ι ι E) (c : ι → E) (x y : ι → W) (x' y' : ι → W')
    (h : RingHom.ker (aeval (R:=E) (frame U c (algebraMap W L ∘ x) (algebraMap W L ∘ y))).toRingHom ≤
      RingHom.ker (aeval (R:=E) (frame U c (algebraMap W' L' ∘ x') (algebraMap W' L' ∘ y'))).toRingHom) :
    RingHom.ker (aeval (R:=k) (Sum.elim x y)).toRingHom ≤ RingHom.ker (aeval (R:=k) (Sum.elim x' y')).toRingHom := by
  intro f hf
  change aeval (R:=k) (Sum.elim x y) f = 0 at hf
  change aeval (R:=k) (Sum.elim x' y') f = 0
  have hg : restore U c f ∈ RingHom.ker (aeval (R:=E) (frame U c (algebraMap W L ∘ x) (algebraMap W L ∘ y))).toRingHom := by
    change aeval _ (restore U c f) = 0
    rw [eval_restore_scalar, hf, map_zero]
  have ht := h hg
  change aeval _ (restore U c f) = 0 at ht
  rw [eval_restore_scalar] at ht
  exact (map_eq_zero_iff _ (algebraMap W' L').injective).mp ht
end Erdos1083.ChartOwnership
end
end File_ChartOwnership

section File_ExceptionalEuclidean
/-  # Euclidean physical and angular occupancy of the exceptional component -/
noncomputable section
namespace Erdos1083.ExceptionalEuclidean
open Set MvPolynomial WittPivot WittPivot.Plane ExceptionalCover
variable {k : Type*} [Field k] [CharZero k] [Algebra k ℂ] {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Eu (ι : Type*) := EuclideanSpace ℝ ι
abbrev Motion (ι : Type*) [Fintype ι] := Eu ι ≃ᵃⁱ[ℝ] Eu ι
def act (g : Motion ι) (v : Eu ι) : Eu ι := g v
def diff (p q : Eu ι × Eu ι) : Eu ι × Eu ι := (q.1 - p.1, q.2 - p.2)
def labelIdeal (p : Eu ι × Eu ι) : Ideal (MvPolynomial (ι ⊕ ι) k) :=
  RingHom.ker (aeval (R:=k) (Sum.elim (realTuple p.1) (realTuple p.2))).toRingHom
section Shifted
variable {E W L : Type*} [Field E] [Field W] [Field L] [Algebra k E] [Algebra ℂ E] [IsScalarTower k ℂ E]
  [Algebra E L] [Algebra k W] [Algebra W L] [Algebra k L] [IsScalarTower k W L] [IsScalarTower k E L]
def genericIDE (U : Matrix ι ι E) (c : ι → E) (x y : ι → W) : Ideal (MvPolynomial (ι ⊕ ι) E) :=
  RingHom.ker (aeval (R:=E) (ChartOwnership.frame U c (algebraMap W L ∘ x) (algebraMap W L ∘ y))).toRingHom
def actualIDE (U : Matrix ι ι E) (c : ι → E) (q : Eu ι × Eu ι) : Ideal (MvPolynomial (ι ⊕ ι) E) :=
  RingHom.ker (aeval (R:=E) (ChartOwnership.frame U c (algebraMap ℂ E ∘ realTuple q.1) (algebraMap ℂ E ∘ realTuple q.2))).toRingHom
end Shifted
end Erdos1083.ExceptionalEuclidean
end
end File_ExceptionalEuclidean

section File_HighMotionSupply
/-  # The high-motion input to the three-dimensional wall estimate -/
namespace Erdos1083.HighMotionSupply
open Filter ExceptionalCover
noncomputable section
attribute [local instance low] Classical.propDecidable
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def moment {X Γ : Type*} (act : Γ → X → X) (Q : Finset X) (n : ℕ) (θ : ℝ) : Prop :=
  ∀ G : Finset Γ, (∑ g ∈ G with (n:ℝ)^((2:ℝ)/3+θ) ≤ (mass Q Q (act g):ℝ), (mass Q Q (act g):ℝ)^2) ≤
    (n:ℝ)^((10:ℝ)/3+θ)
def euclidean (θ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ Q : Finset (E 3), Q.card ≤ n → n ≤ 4 * Q.card →
    distinctDistances Q ^ 3 ≤ Q.card ^ 2 →
    (∀ a u : E 3, ‖u‖ = 1 → (Q.filter (fun x => ∃ t : ℝ, x = a + t • u)).card ≤ n.sqrt) →
    moment (fun g : E 3 ≃ᵃⁱ[ℝ] E 3 => g) Q n θ
abbrev site (R : E 4 ≃ₗᵢ[ℝ] E 4) (p : E 4) : Fin 3 → ℝ :=
  ((R p) 0)⁻¹ • fun j => (R p) j.succ
def spherical (θ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (R : E 4 ≃ₗᵢ[ℝ] E 4) (Q : Finset (E 4)),
    (∀ x ∈ Q, ‖x‖ = 1) → (∀ x ∈ Q, -x ∉ Q) → (∀ x ∈ Q, (R x) 0 ≠ 0) →
    Q.card ≤ n → n ≤ 4 * Q.card → distinctDistances Q ^ 3 ≤ Q.card ^ 2 →
    (∀ a b : Fin 3 → ℝ, (Q.filter (fun x => ∃ t : ℝ, site R x = b + t • a)).card ≤ n.sqrt) →
    moment (fun g : E 4 ≃ₗᵢ[ℝ] E 4 => g) Q n θ
end
end Erdos1083.HighMotionSupply
end File_HighMotionSupply

section File_MixedBasis
/-  # Transcendence bases on a scalar extension of a constant component -/
noncomputable section
namespace Erdos1083.MixedFrameField
open Set MvPolynomial Module
variable {k E L ι σ : Type*} [Field k] [Field E] [Field L]
  [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
theorem independent_left_of_disjoint (W : IntermediateField k L) (h : W.LinearDisjoint E)
    (z : ι → W) (hz : AlgebraicIndependent k z) : AlgebraicIndependent E (W.val ∘ z) := by
  have hi := (MvPolynomial.basisMonomials ι k).linearIndependent.map' (aeval z).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hz))
  have hi0 : LinearIndependent k (fun m : ι →₀ ℕ => m.prod fun i n => z i ^ n) := by
    simpa [coe_basisMonomials, Function.comp_def, aeval_monomial] using hi
  have hi' : LinearIndependent E (fun m : ι →₀ ℕ => m.prod fun j n => W.val (z j) ^ n) := by
    convert h.linearIndependent_left hi0 using 1
    ext1 m
    simp only [Function.comp_apply, map_finsuppProd, map_pow]
  apply algebraicIndependent_iff.mpr
  intro p hp
  have hs : ∑ i ∈ p.support, p.coeff i • (i.prod fun j e => W.val (z j) ^ e) = 0 := by
    rw [← p.support_sum_monomial_coeff] at hp
    simpa only [map_sum, aeval_monomial, Algebra.smul_def, Function.comp_apply] using hp
  have hu := linearIndependent_iff'.mp hi' _ _ hs
  exact MvPolynomial.ext_iff.mpr fun m => by
    by_cases hm : m ∈ p.support
    · simpa using hu m hm
    · simpa using MvPolynomial.notMem_support_iff.mp hm
theorem algebraic_over_adjoin_map (W : IntermediateField k L) (z : ι → W) (w : W)
    (hw : IsAlgebraic (IntermediateField.adjoin k (range z)) w) :
    IsAlgebraic (IntermediateField.adjoin E (range (W.val ∘ z))) (W.val w) := by
  let S := IntermediateField.adjoin E (range (W.val ∘ z))
  let D := IntermediateField.adjoin k (range z)
  have hDS : D ≤ (S.restrictScalars k).comap W.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin E _ (Set.mem_range_self i : (W.val ∘ z) i ∈ _)
  let f : D →+* S := (W.val.toRingHom.comp D.val.toRingHom).codRestrict S (fun t => hDS t.property)
  obtain ⟨p,hp,hz⟩ := hw
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  change Polynomial.eval₂ (W.val.toRingHom.comp (algebraMap D W)) (W.val w) p = 0
  exact (Polynomial.hom_eval₂ p (algebraMap D W) W.val.toRingHom w).symm.trans
    ((congrArg W.val hz).trans (map_zero _))
theorem basis_left_of_disjoint (W : IntermediateField k L) (h : W.LinearDisjoint E)
    (x : σ → W) (hx : IntermediateField.adjoin E (range (W.val ∘ x)) = ⊤)
    (z : ι → W) (hz : IsTranscendenceBasis k z) : IsTranscendenceBasis E (W.val ∘ z) := by
  apply (independent_left_of_disjoint W h z hz.1).isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  let S := IntermediateField.adjoin E (range (W.val ∘ z))
  let C := (algebraicClosure S L).restrictScalars E
  have hc : IntermediateField.adjoin E (range (W.val ∘ x)) ≤ C := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_algebraicClosure_iff.mpr (algebraic_over_adjoin_map W z (x i) (hz.isAlgebraic_field.1 _))
  rw [hx] at hc
  exact ⟨fun t => mem_algebraicClosure_iff.mp (hc (IntermediateField.mem_top (x := t)))⟩
section Coordinates
variable (k)
abbrev pointField (x : σ → L) := IntermediateField.adjoin k (range x)
def pointCoord (x : σ → L) (i : σ) : pointField k x :=
  ⟨x i, IntermediateField.subset_adjoin k _ (mem_range_self _)⟩
@[simp] theorem coe_pointCoord (x : σ → L) (i : σ) : (pointCoord k x i : L) = x i := rfl
theorem adjoin_pointCoord (x : σ → L) :
    IntermediateField.adjoin k (range (pointCoord k x)) = ⊤ := by
  apply IntermediateField.lift_injective (pointField k x)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl
theorem algebraic_pointCoord (x : σ → L) :
    Algebra.IsAlgebraic (Algebra.adjoin k (range (pointCoord k x))) (pointField k x) := by
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  exact ⟨fun a => isAlgebraic_algebraMap (A:=pointField k x)
    (⟨a, by rw [adjoin_pointCoord]; trivial⟩ : IntermediateField.adjoin k (range (pointCoord k x)))⟩
end Coordinates
theorem exists_mixed_basis [Finite σ] (x : σ → L) (I : Ideal (MvPolynomial σ k))
    (hI : RingHom.ker (aeval (R:=E) x).toRingHom = I.map (BaseChange.newCoeffs E))
    (hgen : IntermediateField.adjoin E (range x) = ⊤) :
    ∃ (j : ℕ) (z : Fin j → pointField k x),
      IsTranscendenceBasis k z ∧ IsTranscendenceBasis E ((pointField k x).val ∘ z) ∧
      range z ⊆ range (pointCoord k x) := by
  classical
  let := algebraic_pointCoord k x
  obtain ⟨s,hs,hz⟩ := exists_isTranscendenceBasis_subset (R:=k) (range (pointCoord k x))
  let := ((Set.finite_range _).subset hs).fintype
  let e := (Fintype.equivFin s).symm
  let z := Subtype.val ∘ e
  have hz' : IsTranscendenceBasis k z := IsTranscendenceBasis.comp_equiv e hz
  refine ⟨_, z, hz', basis_left_of_disjoint _ (linearlyDisjoint_of_ker_eq_map x I hI)
    (pointCoord k x) hgen z hz', ?_⟩
  rintro _ ⟨i,rfl⟩
  exact hs (e i).property
end Erdos1083.MixedFrameField
end
end File_MixedBasis

section File_TangentJacobian
/-  # Tangent matrices before and after adjoining independent frame parameters -/
noncomputable section
namespace Erdos1083.TangentJacobian
open Module Set Matrix CoordinateDerivations DifferentialRank
open scoped Matrix
section Intrinsic
variable {k W ι : Type*} [Field k] [Field W] [Algebra k W] [CharZero k]
theorem jac_mulVec (D : Derivation k W W) [Fintype ι] {z : ι → W}
    (hz : IsTranscendenceBasis k z) {τ : Type*} (x : τ → W) :
    jac hz x *ᵥ (D ∘ z) = D ∘ x := by
  funext t
  have h := congrArg D.liftKaehlerDifferential ((basis hz).sum_repr (KaehlerDifferential.D k W (x t)))
  change (∑ i, (basis hz).repr (KaehlerDifferential.D k W (x t)) i * D (z i)) = D (x t)
  simpa only [map_sum, map_smul, basis_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using h
theorem eq_zero_of_zero_on_generators (S : Set W) [Algebra.IsAlgebraic (Algebra.adjoin k S) W]
    {V : Type*} [AddCommGroup V] [Module k V] [Module W V] [IsScalarTower k W V]
    (D : Derivation k W V) (hD : ∀ a ∈ S, D a = 0) : D = 0 := by
  obtain ⟨s, hs, h⟩ := exists_isTranscendenceBasis_subset (R := k) S
  exact CoordinateDerivations.ext h D 0 fun i => hD _ (hs i.property)
end Intrinsic
section ScalarMix
variable {k W E L : Type*} [Field k] [Field W] [Field E] [Field L]
  [Algebra k W] [Algebra k E] [Algebra W L] [Algebra E L] [Algebra k L]
  [IsScalarTower k W L] [IsScalarTower k E L] [CharZero k] [CharZero E]
  {ι : Type*} {z : ι → W}
theorem coordDer_mix (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z)) (i : ι) (a : W) :
    coordDer hm i (algebraMap W L a) = algebraMap W L (coordDer hz i a) := by
  classical
  let D₁ := ((coordDer hm i).restrictScalars k).compAlgebraMap W
  let D₂ := (Algebra.linearMap W L).compDer (coordDer hz i)
  have he : D₁ = D₂ := by
    apply CoordinateDerivations.ext hz
    intro j
    change coordDer hm i ((algebraMap W L ∘ z) j) = algebraMap W L (coordDer hz i (z j))
    rw [coordDer_apply_coord hm, coordDer_apply_coord hz]
    split <;> simp
  exact congrArg (fun D : Derivation k W L => D a) he
def visible {ι : Type*} [Fintype ι] (U : Matrix ι ι E) (x y : ι → W) : ι → L :=
  (algebraMap W L ∘ y) - U.map (algebraMap E L) *ᵥ (algebraMap W L ∘ x)
theorem jac_visible {τ : Type*} [Fintype τ] (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z)) (U : Matrix τ τ E) (x y : τ → W) :
    jac hm (visible (L:=L) U x y) = (jac hz y).map (algebraMap W L) -
      U.map (algebraMap E L) * (jac hz x).map (algebraMap W L) := by
  ext j i
  simp [visible, jac, Matrix.mulVec, dotProduct, Matrix.mul_apply, Derivation.leibniz,
    coordDer_mix hz hm]
theorem joint_cols [Fintype ι] {τ : Type*} (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z)) (x y : τ → W)
    [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) W] :
    LinearIndependent L (fromRows ((jac hz x).map (algebraMap W L)) ((jac hz y).map (algebraMap W L))).col := by
  classical
  apply Matrix.mulVec_injective_iff.mp
  let A := fromRows ((jac hz x).map (algebraMap W L)) ((jac hz y).map (algebraMap W L))
  change Function.Injective A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  obtain ⟨D, hD, _⟩ := existsUnique_derivation hm c
  have hDa : D ∘ (algebraMap W L ∘ z) = c := funext hD
  have hj (v : τ → W) : (jac hz v).map (algebraMap W L) *ᵥ c = D ∘ (algebraMap W L ∘ v) := by
    have he : jac hm (algebraMap W L ∘ v) = (jac hz v).map (algebraMap W L) := by
      ext j i; exact coordDer_mix hz hm i (v j)
    rw [← he, ← hDa, jac_mulVec]
  simp only [A, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec, hj] at hc
  let D₀ := (D.restrictScalars k).compAlgebraMap W
  have hz₀ : D₀ = 0 := by
    apply eq_zero_of_zero_on_generators (range x ∪ range y)
    rintro a (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact congrFun hc (.inl j)
    · exact congrFun hc (.inr j)
  funext i
  exact (hD i).symm.trans (congrArg (fun d : Derivation k W L => d (z i)) hz₀)
end ScalarMix
end Erdos1083.TangentJacobian
end
end File_TangentJacobian

section File_TangentSlices
/-  # Square slices of a generic split-orthogonal projection -/
noncomputable section
namespace Erdos1083.TangentSlices
open Module Matrix
open scoped Matrix
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {d j m : ℕ}
def CollisionTest (K : Type*) [Field K] [Algebra K F] (U : Matrix (Fin d) (Fin d) F) : Prop :=
  ∀ m (M N : Matrix (Fin d) (Fin m) K),
    (m < d ∨ m = d ∧ ∃ v, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≠ (N *ᵥ v) ⬝ᵥ (N *ᵥ v)) →
    ∀ c : Fin m → F, U *ᵥ (M.map (algebraMap K F) *ᵥ c) = N.map (algebraMap K F) *ᵥ c →
    M.map (algebraMap K F) *ᵥ c = 0 ∧ N.map (algebraMap K F) *ᵥ c = 0
def projection (U : Matrix (Fin d) (Fin d) F) (M N : Matrix (Fin d) (Fin j) K) :
    Matrix (Fin d) (Fin j) F := N.map (algebraMap K F) - U * M.map (algebraMap K F)
variable {U : Matrix (Fin d) (Fin d) F} {M N : Matrix (Fin d) (Fin j) K}
theorem projection_submatrix (e : Fin m → Fin j) :
    (projection U M N).submatrix id e = projection U (M.submatrix id e) (N.submatrix id e) := by
  ext a b
  simp only [projection, submatrix_apply, Matrix.sub_apply, map_apply, id_eq, mul_apply]
theorem slice_le (hU : CollisionTest K U)
    (hj : LinearIndependent F (fromRows (M.map (algebraMap K F)) (N.map (algebraMap K F))).col)
    (e : Fin m ↪ Fin j)
    (hg : m < d ∨ m = d ∧ ∃ v,
      (M.submatrix id e *ᵥ v) ⬝ᵥ (M.submatrix id e *ᵥ v) ≠
      (N.submatrix id e *ᵥ v) ⬝ᵥ (N.submatrix id e *ᵥ v)) :
    m ≤ (projection U M N).rank := by
  let P := M.submatrix id e
  let Q := N.submatrix id e
  let μ := algebraMap K F
  let S := fromRows (P.map μ) (Q.map μ)
  have hs : LinearIndependent F S.col := by
    convert hj.comp e e.injective using 1
    funext i t
    rcases t with a|a <;> rfl
  have hsi : Function.Injective S.mulVec := Matrix.mulVec_injective_iff.mpr hs
  have hker : (projection U P Q).mulVecLin.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    change (Q.map μ - U * P.map μ) *ᵥ c = 0 at hc
    rw [sub_mulVec, ← mulVec_mulVec, sub_eq_zero] at hc
    obtain ⟨h1,h2⟩ := hU m P Q hg c hc.symm
    apply hsi
    change P.map μ *ᵥ c = 0 at h1
    change Q.map μ *ᵥ c = 0 at h2
    rw [show S *ᵥ c = Sum.elim (P.map μ *ᵥ c) (Q.map μ *ᵥ c) from fromRows_mulVec _ _ _, h1, h2, mulVec_zero]
    funext t; cases t <;> rfl
  calc
    m = (projection U P Q).rank := by
      rw [rank, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)]; simp
    _ = ((projection U M N).submatrix id e).rank := by rw [projection_submatrix]
    _ ≤ _ := Matrix.rank_submatrix_le _ _ _
theorem pred_le (hd : 0 < d) (hjd : d-1 ≤ j) (hU : CollisionTest K U)
    (hj : LinearIndependent F (fromRows (M.map (algebraMap K F)) (N.map (algebraMap K F))).col) :
    d - 1 ≤ (projection U M N).rank :=
  slice_le hU hj (Fin.castLEEmb hjd) (Or.inl (by omega))
theorem col_products [CharZero K] {P Q : Matrix (Fin d) (Fin m) K}
    (h : ∀ v, (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)) (i j : Fin m) :
    P.col i ⬝ᵥ P.col j = Q.col i ⬝ᵥ Q.col j := by
  have h1 := h (Pi.single i 1)
  have h2 := h (Pi.single j 1)
  have h3 := h (Pi.single i 1 + Pi.single j 1)
  simp only [mulVec_add, mulVec_single, MulOpposite.op_one, one_smul,
    dotProduct_add, add_dotProduct] at h1 h2 h3
  rw [dotProduct_comm (P.col j) (P.col i), dotProduct_comm (Q.col j) (Q.col i)] at h3
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (2 : K) * (P.col i ⬝ᵥ P.col j - Q.col i ⬝ᵥ Q.col j) = 0 by
    linear_combination h3 - h1 - h2)).resolve_left (by norm_num)
theorem gram_of_defect [CharZero K] (hd : 2 ≤ d) (hjd : d ≤ j) (hU : CollisionTest K U)
    (hj : LinearIndependent F (fromRows (M.map (algebraMap K F)) (N.map (algebraMap K F))).col)
    (hlt : (projection U M N).rank < d) : Mᵀ * M = Nᵀ * N := by
  classical
  ext a b
  obtain ⟨s, hs, _, hds⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ ({a,b} : Finset (Fin j)))
    ((Finset.card_insert_le _ _).trans (by simpa using hd)) (by simpa using hjd)
  let e := (s.equivFinOfCardEq hds).symm
  let f : Fin d ↪ Fin j := e.toEmbedding.trans (Function.Embedding.subtype _)
  let a' : s := ⟨a, hs (by simp)⟩
  let b' : s := ⟨b, hs (by simp)⟩
  have hsq (v : Fin d → K) : (M.submatrix id f *ᵥ v) ⬝ᵥ (M.submatrix id f *ᵥ v) =
      (N.submatrix id f *ᵥ v) ⬝ᵥ (N.submatrix id f *ᵥ v) := by
    by_contra hn; exact hlt.not_ge (slice_le hU hj f (Or.inr ⟨rfl, v, hn⟩))
  have h := col_products hsq (e.symm a') (e.symm b')
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, dotProduct,
    Matrix.submatrix_apply, id_eq, f, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Function.Embedding.subtype_apply, Equiv.apply_symm_apply, a', b'] using h
theorem le_of_gram (hj : LinearIndependent F (fromRows (M.map (algebraMap K F)) (N.map (algebraMap K F))).col)
    (h : Mᵀ * M = Nᵀ * N) : j ≤ d := by
  let A := M.map (algebraMap K F)
  let B := N.map (algebraMap K F)
  have he : Aᵀ * A = Bᵀ * B := by
    simpa only [Matrix.map_mul, Matrix.transpose_map] using congrArg (fun T => Matrix.map T (algebraMap K F)) h
  have h₁ : Function.Injective (fromRows A B).mulVec := Matrix.mulVec_injective_iff.mpr hj
  have h₂ : Function.Injective (fromRows A (-B)).mulVec := by
    intro u v huv
    rw [fromRows_mulVec, fromRows_mulVec, neg_mulVec, neg_mulVec] at huv
    apply h₁
    rw [fromRows_mulVec, fromRows_mulVec]
    funext t
    rcases t with i|i
    · exact congrFun huv (.inl i)
    · exact neg_injective (congrFun huv (.inr i))
  have hz : (fromRows A (-B))ᵀ * fromRows A B = 0 := by
    rw [transpose_fromRows, fromCols_mul_fromRows, transpose_neg, Matrix.neg_mul, he, add_neg_cancel]
  have hdim := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  have hr (B' : Matrix (Fin d ⊕ Fin d) (Fin j) F) (hb : Function.Injective B'.mulVec) : B'.rank = j := by
    rw [rank, LinearMap.finrank_range_of_inj (f := B'.mulVecLin) hb]; simp
  rw [rank_transpose, hr _ h₂, hr _ h₁, Fintype.card_sum, Fintype.card_fin] at hdim
  omega
end Erdos1083.TangentSlices
end
end File_TangentSlices

section File_MixedWitness
/-  # Actual light and mixed independent coordinates on an exceptional component -/
noncomputable section
namespace Erdos1083.TangentClassification
open Set Submodule Module Matrix DifferentialRank TangentSlices TangentJacobian
open scoped Matrix
section Linear
variable {F : Type*} [Field F] {d j r : ℕ}
private theorem pick_rows (A : Matrix (Fin d) (Fin j) F) (hr : A.rank = r) :
    ∃ f : Fin r ↪ Fin d, LinearIndependent F (A.row ∘ f) ∧ span F (range (A.row ∘ f)) = span F (range A.row) := by
  classical
  obtain ⟨s, _, _, hs, hi⟩ := exists_linearIndepOn_extension (v := A.row)
    (linearIndepOn_empty F _) (empty_subset (univ : Set (Fin d)))
  have hr' : span F (A.row '' s) = span F (range A.row) := by
    rw [image_univ] at hs
    exact le_antisymm (span_mono (image_subset_range _ _)) (span_le.mpr hs)
  have he : Fintype.card s = r := by
    have hh := linearIndependent_iff_card_eq_finrank_span.mp hi
    rwa [← hr, rank_eq_finrank_span_row, ← hr', Set.image_eq_range]
  let e := (Fintype.equivFinOfCardEq he).symm
  let f : Fin r ↪ Fin d := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f,hi.comp e e.injective, ?_⟩
  have hrange : range (A.row ∘ f) = A.row '' s := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨e i,(e i).property,rfl⟩
    · rintro ⟨i, hi, rfl⟩; refine ⟨e.symm ⟨i,hi⟩,congrArg A.row ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
  rwa [hrange]
private theorem joint_visible {A B U : Matrix (Fin d) (Fin d) F}
    (h : LinearIndependent F (fromRows A B).col) :
    LinearIndependent F (fromRows (B - U * A) A).col := by
  apply Matrix.mulVec_injective_iff.mp
  intro v w he
  apply Matrix.mulVec_injective_iff.mpr h
  rw [fromRows_mulVec, fromRows_mulVec, sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at he
  have ha : A *ᵥ v = A *ᵥ w := funext fun i => congrFun he (.inr i)
  have hb : B *ᵥ v - U *ᵥ (A *ᵥ v) = B *ᵥ w - U *ᵥ (A *ᵥ w) := funext fun i => congrFun he (.inl i)
  rw [ha, sub_left_inj] at hb
  rw [fromRows_mulVec, fromRows_mulVec, ha, hb]
private theorem exists_mixed_rows (A B : Matrix (Fin d) (Fin d) F)
    (hj : LinearIndependent F (fromRows A B).col) (hr : A.rank = r) (hd : r < d) :
    ∃ (f : Fin r ↪ Fin d) (i : Fin d),
      LinearIndependent F (Fin.cons (B.row i) (A.row ∘ f) : Fin (r+1) → Fin d → F) := by
  obtain ⟨f, hli, hspan⟩ := pick_rows A hr
  by_cases hg : ∃ i, B.row i ∉ span F (range A.row)
  · obtain ⟨i,hi⟩ := hg
    exact ⟨f,i,hli.finCons (hspan ▸ hi)⟩
  push Not at hg
  have hle : span F (range (fromRows A B).row) ≤ span F (range A.row) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases i with i|i
    · exact subset_span (mem_range_self i)
    · exact hg i
  have hdim := Submodule.finrank_mono hle
  rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, hr] at hdim
  have hr' : (fromRows A B).rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols]; exact (linearIndependent_iff_card_eq_finrank_span.mp hj).symm.trans (Fintype.card_fin d)
  omega
end Linear
variable {k W E L : Type*} [Field k] [Field W] [Field E] [Field L]
  [Algebra k W] [Algebra k E] [Algebra W L] [Algebra E L] [Algebra k L]
  [IsScalarTower k W L] [IsScalarTower k E L] [CharZero k] [CharZero E]
theorem exists_independent_mixed {d : ℕ} (hd : 0 < d)
    {z : Fin d → W} (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z))
    (U : Matrix (Fin d) (Fin d) E) (hU : CollisionTest W (U.map (algebraMap E L)))
    (x y : Fin d → W) [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) W]
    (hl : ¬ AlgebraicIndependent E (visible (L:=L) U x y)) :
    ∃ (e : Fin (d-1) ↪ Fin d) (i : Fin d),
      IsTranscendenceBasis E (Fin.cons (algebraMap W L (x i)) ((visible U x y) ∘ e) : Fin (d-1+1) → L) := by
  let M := jac hz x
  let N := jac hz y
  let μ := algebraMap W L
  let U' := U.map (algebraMap E L)
  let V := visible (L:=L) U x y
  have hJ : LinearIndependent L (fromRows (M.map μ) (N.map μ)).col := joint_cols hz hm x y
  have hV : jac hm V = (N.map μ - U' * M.map μ) := jac_visible hz hm _ _ _
  have hlt : (jac hm V).rank ≠ d := by
    intro h; apply hl; exact (algebraicIndependent_iff_rank hm V).mpr (by simpa using h)
  have hu := (jac hm V).rank_le_height
  have hlo : d-1 ≤ (jac hm V).rank := by rw [hV]; exact pred_le hd (Nat.sub_le d 1) hU hJ
  have hr : (jac hm V).rank = d-1 := by omega
  have hcols : LinearIndependent L (fromRows (jac hm V) (M.map μ)).col := by rw [hV]; exact joint_visible hJ
  obtain ⟨f, i, hli⟩ := exists_mixed_rows (jac hm V) (M.map μ) hcols hr (by omega)
  refine ⟨f,i,?_⟩
  let g := (Fin.cons (μ (x i)) (V ∘ f) : Fin (d-1+1) → L)
  have he : (jac hm g).row = Fin.cons ((M.map μ).row i) ((jac hm V).row ∘ f) := by
    funext s j
    refine Fin.cases ?_ (fun a => ?_) s
    · exact coordDer_mix hz hm j (x i)
    · simp [g,jac,Matrix.row_apply]
  have hA : AlgebraicIndependent E g := (algebraicIndependent_iff_rows hm _).mpr (he ▸ hli)
  apply hA.isTranscendenceBasis_of_lift_trdeg_le_of_finite
  rw [← hm.lift_cardinalMk_eq_trdeg, show d-1+1=d by omega]
theorem exception_of_wall [IsAlgClosed k] {j d : ℕ} (hd : 2 ≤ d) (hjd : d ≤ j)
    {z : Fin j → W} (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z))
    (U : Matrix (Fin d) (Fin d) E) (hU : CollisionTest W (U.map (algebraMap E L)))
    (x y : Fin d → W) [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) W]
    {G : MvPolynomial (Fin d) E} (hG : G ≠ 0) (hw : MvPolynomial.aeval (visible (L:=L) U x y) G = 0) :
    j = d ∧ (∃ P : WittPivot.Plane k (Fin d), P.Rel x y ∧ IsTranscendenceBasis k (P.p x y)) ∧
    ∃ (e : Fin (d-1) ↪ Fin d) (i : Fin d),
      AlgebraicIndependent E ((visible (L:=L) U x y) ∘ e) ∧
      IsTranscendenceBasis E (Fin.cons (algebraMap W L (x i)) ((visible U x y) ∘ e) : Fin (d-1+1) → L) := by
  have hdep : ¬ AlgebraicIndependent E (visible (L:=L) U x y) := fun h => hG (algebraicIndependent_iff.mp h G hw)
  let V := visible (L:=L) U x y
  let M := jac hz x
  let N := jac hz y
  have hJ : LinearIndependent L (fromRows (M.map (algebraMap W L)) (N.map (algebraMap W L))).col := joint_cols hz hm x y
  have he : jac hm V = projection (U.map (algebraMap E L)) M N := jac_visible hz hm _ _ _
  have hne : (jac hm V).rank ≠ d := fun h => hdep ((algebraicIndependent_iff_rank hm _).mpr (by simpa using h))
  have hlt := lt_of_le_of_ne (jac hm V).rank_le_height hne
  rw [he] at hlt
  have : CharZero W := Algebra.charZero_of_charZero k W
  have hgram := gram_of_defect hd hjd hU hJ hlt
  have hEq := (le_of_gram hJ hgram).antisymm hjd
  have hnull (D D' : Derivation k W W) : ∑ i, D (x i) * D' (x i) = ∑ i, D (y i) * D' (y i) := by
    change (D ∘ x) ⬝ᵥ (D' ∘ x) = (D ∘ y) ⬝ᵥ (D' ∘ y)
    rw [← jac_mulVec D hz, ← jac_mulVec D' hz, ← jac_mulVec D hz y, ← jac_mulVec D' hz y]
    change (M *ᵥ _) ⬝ᵥ (M *ᵥ _) = (N *ᵥ _) ⬝ᵥ (N *ᵥ _)
    rw [← dotProduct_transpose_mulVec M, ← dotProduct_transpose_mulVec N, mulVec_mulVec, mulVec_mulVec, hgram]
  subst j
  refine ⟨rfl,WittPivot.exists_plane hz hnull,?_⟩
  obtain ⟨e,i,hB⟩ := exists_independent_mixed (by omega) hz hm U hU x y hdep
  refine ⟨e,i,?_,hB⟩
  simpa only [Fin.cons_comp_succ] using hB.1.comp Fin.succ (Fin.succ_injective _)
end Erdos1083.TangentClassification
end
end File_MixedWitness

section File_MixedClassification
/-  # The exceptional stationary case for an actual generically sheared component -/
noncomputable section
namespace Erdos1083.MixedFrameField
open Set Matrix MvPolynomial Module TangentJacobian
open scoped Matrix
section Dimension
variable {k E L σ : Type} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
theorem trdeg_eq_of_ker_eq_map [Finite σ] (v : σ → L) (I : Ideal (MvPolynomial σ k))
    (hI : RingHom.ker (aeval (R:=E) v).toRingHom = I.map (BaseChange.newCoeffs E))
    (hgen : IntermediateField.adjoin E (range v) = ⊤) :
    Algebra.trdeg k (pointField k v) = Algebra.trdeg E L := by
  obtain ⟨j, z,hz,hm,_⟩ := exists_mixed_basis v I hI hgen
  exact hz.cardinalMk_eq_trdeg.symm.trans hm.cardinalMk_eq_trdeg
end Dimension
variable {k E L : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field E] [Algebra k E] [Field L] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    {d : ℕ}
def light (U : Matrix (Fin d) (Fin d) E) (v : Fin d ⊕ Fin d → L) : Fin d → L :=
  v ∘ Sum.inl - U.map (algebraMap E L) *ᵥ (v ∘ Sum.inr)
theorem exception_of_constant_kernel (hd : 2 ≤ d) (hbig : (d : Cardinal) ≤ Algebra.trdeg E L)
    (v : Fin d ⊕ Fin d → L) (I : Ideal (MvPolynomial (Fin d ⊕ Fin d) k))
    (hI : RingHom.ker (aeval (R:=E) v).toRingHom = I.map (BaseChange.newCoeffs E))
    (hgen : IntermediateField.adjoin E (range v) = ⊤)
    (t : Fin d) (sgn : E) (hs : sgn = 1 ∨ sgn = -1)
    (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u)
    {G : MvPolynomial (Fin d) E} (hG : G ≠ 0)
    (hw : aeval (light (signedCayley t sgn u) v) G = 0) :
    Algebra.trdeg E L = d ∧
    (∃ P : WittPivot.Plane k (Fin d),
      P.Rel (pointCoord k v ∘ Sum.inr) (pointCoord k v ∘ Sum.inl) ∧
        IsTranscendenceBasis k (P.p (pointCoord k v ∘ Sum.inr) (pointCoord k v ∘ Sum.inl))) ∧
    ∃ (e : Fin (d-1) ↪ Fin d) (i : Fin d),
      AlgebraicIndependent E (light (signedCayley t sgn u) v ∘ e) ∧
      IsTranscendenceBasis E (Fin.cons (v (.inr i)) (light (signedCayley t sgn u) v ∘ e) : Fin (d-1+1) → L) := by
  let W := pointField k v
  let x : Fin d → W := pointCoord k v ∘ Sum.inr
  let y : Fin d → W := pointCoord k v ∘ Sum.inl
  let U := signedCayley t sgn u
  have hxy : range x ∪ range y = range (pointCoord k v) := by
    ext a; constructor
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inr i,rfl⟩
      · exact ⟨.inl i,rfl⟩
    · rintro ⟨i,rfl⟩; cases i with
      | inl i => exact Or.inr ⟨i,rfl⟩
      | inr i => exact Or.inl ⟨i,rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) W := hxy ▸ algebraic_pointCoord k v
  have : CharZero E := Algebra.charZero_of_charZero k E
  have : CharZero L := Algebra.charZero_of_charZero k L
  have : CharZero W := Algebra.charZero_of_charZero k W
  obtain ⟨j,z,hz,hm,_⟩ := exists_mixed_basis v I hI hgen
  have hj : Algebra.trdeg E L = (j:Cardinal) := hm.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin _)
  have hjd : d ≤ j := by exact_mod_cast hbig.trans_eq hj
  have htest : TangentSlices.CollisionTest W (U.map (algebraMap E L)) := by
    have hh := signedCayley_spec_of_ker_eq_map v I hI t sgn hs u hu
    exact fun _ => CayleyTangent.NoSmallCenter.eq_zero_of_collision _ hh.1 hh.2.2
  obtain ⟨he,hplane,hbasis⟩ := TangentClassification.exception_of_wall hd hjd hz hm U htest x y hG hw
  exact ⟨hj.trans (congrArg Nat.cast he), hplane,hbasis⟩
end Erdos1083.MixedFrameField
end
end File_MixedClassification

section File_ChartKernel
/-  # Transport of generic-point fields under a change of affine variables -/
noncomputable section
namespace Erdos1083.MixedFrameField
open MvPolynomial Set
variable {E L σ : Type*} [Field E] [Field L] [Algebra E L]
def transported (x : σ → L) (f : MvPolynomial σ E →ₐ[E] MvPolynomial σ E) : σ → L :=
  fun i => aeval x (f (X i))
theorem aeval_transported (x : σ → L) (f : MvPolynomial σ E →ₐ[E] MvPolynomial σ E) :
    aeval (transported x f) = (aeval x).comp f := by
  ext i
  simp [transported]
theorem ker_transported (x : σ → L) (f : MvPolynomial σ E →ₐ[E] MvPolynomial σ E)
    (hf : Function.Bijective f) (I P : Ideal (MvPolynomial σ E))
    (hx : RingHom.ker (aeval (R:=E) x).toRingHom = P) (hP : I.map f.toRingHom = P) :
    RingHom.ker (aeval (R:=E) (transported x f)).toRingHom = I := by
  ext p; rw [RingHom.mem_ker,aeval_transported]
  change aeval (R:=E) x (f p) = 0 ↔ _
  change f p ∈ RingHom.ker (aeval (R:=E) x).toRingHom ↔ _
  rw [hx,←hP,Ideal.mem_map_iff_of_surjective f.toRingHom hf.2]
  exact ⟨fun ⟨q,hq,he⟩ => hf.1 he ▸ hq, fun hp => ⟨p,hp,rfl⟩⟩
theorem adjoin_transported (x : σ → L) (f : MvPolynomial σ E →ₐ[E] MvPolynomial σ E)
    (hf : Function.Surjective f) :
    IntermediateField.adjoin E (range (transported x f)) = IntermediateField.adjoin E (range x) := by
  have hmem (g : σ → L) (p : MvPolynomial σ E) : aeval g p ∈ IntermediateField.adjoin E (range g) := by
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr <;> rintro _ ⟨i,rfl⟩
  · exact hmem x (f (X i))
  · obtain ⟨p,hp⟩ := hf (X i)
    have hh := hmem (transported x f) p
    rw [aeval_transported,AlgHom.comp_apply,hp,aeval_X] at hh
    exact hh
end Erdos1083.MixedFrameField
end
end File_ChartKernel

section File_ShiftedException
/-  # Exceptional stationary loci in the stored shifted `(t,y)` chart -/
noncomputable section
namespace Erdos1083.ShiftedException
open MvPolynomial Matrix Set MixedFrameField NormField
open scoped Matrix
section Coords
variable {E A : Type*} [Field E] [CommRing A] [Algebra E A] {d : ℕ}
def physical (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (p : Fin d ⊕ Fin d → A) : Fin d ⊕ Fin d → A :=
  Sum.elim (fun i => p (.inl i) + ∑ j, algebraMap E A (U i j) * (p (.inr j) + algebraMap E A (c j)))
    (fun j => p (.inr j) + algebraMap E A (c j))
def stored (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (v : Fin d ⊕ Fin d → A) : Fin d ⊕ Fin d → A :=
  Sum.elim (fun i => v (.inl i) - ∑ j, algebraMap E A (U i j) * v (.inr j))
    (fun j => v (.inr j) - algebraMap E A (c j))
@[simp] theorem stored_physical (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (p : Fin d ⊕ Fin d → A) :
    stored U c (physical U c p) = p := by
  funext i; cases i <;> simp [physical,stored]
@[simp] theorem physical_stored (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (v : Fin d ⊕ Fin d → A) :
    physical U c (stored U c v) = v := by
  funext i; cases i <;> simp [physical,stored]
@[simp] theorem eval_physicalPol (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (p : Fin d ⊕ Fin d → A) :
    (aeval p ∘ physical U c (X (R:=E))) = physical U c p := by
  funext i; cases i <;> simp [physical]
@[simp] theorem eval_storedPol (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (v : Fin d ⊕ Fin d → A) :
    (aeval v ∘ stored U c (X (R:=E))) = stored U c v := by
  funext i; cases i <;> simp [stored]
end Coords
section Chart
variable {E : Type} [Field E] {d : ℕ}
abbrev Pol (d : ℕ) (E : Type) [Field E] := MvPolynomial (Fin d ⊕ Fin d) E
structure IsShear (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) (f : Pol d E →ₐ[E] Pol d E) : Prop where
  inl (i : Fin d) : f (X (.inl i)) = X (.inl i) + ∑ j, C (U i j) * (X (.inr j) + C (c j))
  inr (i : Fin d) : f (X (.inr i)) = X (.inr i) + C (c i)
namespace IsShear
variable {U : Matrix (Fin d) (Fin d) E} {c : Fin d → E} {f : MvPolynomial (Fin d ⊕ Fin d) E →ₐ[E] MvPolynomial (Fin d ⊕ Fin d) E}
theorem eq_aeval (h : IsShear U c f) : f = aeval (physical U c X) := by
  apply MvPolynomial.algHom_ext
  intro i; cases i with
  | inl i => simpa [physical] using h.inl i
  | inr i => simpa [physical] using h.inr i
set_option maxHeartbeats 1000000 in
theorem bijective (h : IsShear U c f) : Function.Bijective f := by
  let g : Pol d E →ₐ[E] Pol d E := aeval (stored U c X)
  have hfg : f.comp g = AlgHom.id _ _ := by
    rw [h.eq_aeval]
    apply MvPolynomial.algHom_ext
    intro i
    change aeval (R:=E) (physical U c (X (R:=E))) (g (X i)) = X i
    rw [show g (X i) = stored U c X i from aeval_X _ _]
    exact (congrFun (eval_storedPol U c (physical U c X)) i).trans (congrFun (stored_physical U c X) i)
  have hgf : g.comp f = AlgHom.id _ _ := by
    rw [h.eq_aeval]
    apply MvPolynomial.algHom_ext
    intro i
    change aeval (R:=E) (stored U c (X (R:=E))) (aeval (R:=E) (physical U c (X (R:=E))) (X i)) = X i
    rw [aeval_X]
    exact (congrFun (eval_physicalPol U c (stored U c X)) i).trans (congrFun (physical_stored U c X) i)
  exact ⟨(show Function.LeftInverse g f from fun x => DFunLike.congr_fun hgf x).injective,
    (show Function.RightInverse g f from fun x => DFunLike.congr_fun hfg x).surjective⟩
theorem transported_eq {L : Type*} [Field L] [Algebra E L] (h : IsShear U c f) (p : Fin d ⊕ Fin d → L) :
    transported p f = physical U c p := by
  ext i; rw [transported,h.eq_aeval,aeval_X]
  exact congrFun (eval_physicalPol U c p) i
end IsShear
end Chart
section Generic
variable {k E : Type} [Field k] [Field E] [Algebra k E] {d : ℕ}
@[simp] theorem light_physical {L : Type} [Field L] [Algebra E L] (U : Matrix (Fin d) (Fin d) E)
    (c : Fin d → E) (p : Fin d ⊕ Fin d → L) : light U (physical U c p) = p ∘ Sum.inl := by
  funext i
  simp [light,physical,Matrix.mulVec,dotProduct]
abbrev physGen (P : Ideal (Pol d E)) [P.IsPrime] (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E) :=
  physical U c (fracCoord E P)
theorem ker_frac (P : Ideal (Pol d E)) [P.IsPrime] :
    RingHom.ker (aeval (R:=E) (fracCoord E P)).toRingHom = P := by
  ext q; exact fracCoord_eval_eq_zero E P q
@[simp] theorem stored_physGen (P : Ideal (Pol d E)) [P.IsPrime] (U : Matrix (Fin d) (Fin d) E)
    (c : Fin d → E) : stored U c (physGen P U c) = fracCoord E P := stored_physical ..
theorem trdeg_funcField (P : Ideal (Pol d E)) [P.IsPrime] :
    Algebra.trdeg E (funcField E P) = Algebra.trdeg E (Pol d E ⧸ P) := by
  rw [← trdeg_add_eq E (Pol d E ⧸ P), trdeg_eq_zero_iff.mpr
    (IsLocalization.isAlgebraic (funcField E P) (nonZeroDivisors (Pol d E ⧸ P))), add_zero]
theorem dim_eq (P : Ideal (Pol d E)) [P.IsPrime] :
    (((Algebra.trdeg E (Pol d E ⧸ P)).toNat : ℕ) : Cardinal) = Algebra.trdeg E (funcField E P) := by
  rw [trdeg_funcField]
  obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R:=E) (S:=Pol d E ⧸ P))
  simp [hn]
theorem exception_of_shifted_chart [IsAlgClosed k] [CharZero k]
    (hd : 2 ≤ d) (P : Ideal (Pol d E)) [P.IsPrime]
    (hbig : d ≤ (Algebra.trdeg E (Pol d E ⧸ P)).toNat)
    (J : Ideal (Pol d k)) (t : Fin d) (sgn : E) (hs : sgn = 1 ∨ sgn = -1)
    (u : CayleyCenter.Edge d → E) (hu : AlgebraicIndependent k u) (c : Fin d → E)
    (f : Pol d E →ₐ[E] Pol d E) (hf : IsShear (signedCayley t sgn u) c f)
    (hP : (J.map (BaseChange.newCoeffs E)).map f.toRingHom = P)
    {G : MvPolynomial (Fin d) E} (hG : G ≠ 0) (hW : MvPolynomial.rename Sum.inl G ∈ P) :
    let v := physGen P (signedCayley t sgn u) c
    (Algebra.trdeg E (Pol d E ⧸ P)).toNat = d ∧
    (∃ H : WittPivot.Plane k (Fin d), H.Rel (pointCoord k v ∘ Sum.inr) (pointCoord k v ∘ Sum.inl) ∧
      IsTranscendenceBasis k (H.p (pointCoord k v ∘ Sum.inr) (pointCoord k v ∘ Sum.inl))) ∧
    ∃ (e : Fin (d-1) ↪ Fin d) (i : Fin d),
      AlgebraicIndependent E (fun j => fracCoord E P (.inl (e j))) ∧
      IsTranscendenceBasis E (Fin.cons (fracCoord E P (.inr i) + algebraMap E (funcField E P) (c i))
        (fun j => fracCoord E P (.inl (e j))) : Fin (d-1+1) → funcField E P) := by
  let U := signedCayley t sgn u
  let z := fracCoord E P
  let v := physGen P U c
  have htrans : transported z f = v := hf.transported_eq _
  have hI : RingHom.ker (aeval (R:=E) v).toRingHom = J.map (BaseChange.newCoeffs E) := htrans ▸
    ker_transported z f hf.bijective _ P (ker_frac P) hP
  have hgen : IntermediateField.adjoin E (range v) = ⊤ := htrans ▸
    (adjoin_transported z f hf.bijective.2).trans (fracCoord_gen E P)
  have hhigh : (d:Cardinal) ≤ Algebra.trdeg E (funcField E P) := by rw [←dim_eq]; exact_mod_cast hbig
  have hl : light U v = z ∘ Sum.inl := light_physical ..
  have hw : aeval (light U v) G = 0 := by
    rw [hl, ← MvPolynomial.aeval_rename]; exact (fracCoord_eval_eq_zero ..).mpr hW
  obtain ⟨hD,hplane,e,i,hi,hb⟩ := exception_of_constant_kernel hd hhigh v J hI hgen t sgn hs u hu hG hw
  change AlgebraicIndependent E (light U v ∘ e) at hi
  rw [hl] at hi
  change IsTranscendenceBasis E (Fin.cons (v (.inr i)) (light U v ∘ e) : Fin (d-1+1) → _) at hb
  rw [hl] at hb
  exact ⟨by exact_mod_cast (dim_eq P).trans hD, hplane,e,i,hi,hb⟩
end Generic
end Erdos1083.ShiftedException
end
end File_ShiftedException

section File_ShiftedExceptionOwnership
/-  # Specializing a shifted exceptional chart -/
noncomputable section
namespace Erdos1083.ShiftedExceptionOwnership
open MvPolynomial MixedFrameField ShiftedException NormField ExceptionalEuclidean
variable {k E : Type} [Field k] [Field E] [Algebra k E] {d : ℕ}
variable (k) (P : Ideal (Pol d E)) [P.IsPrime] (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E)
abbrev genSource := pointCoord k (physGen P U c) ∘ Sum.inr
abbrev genTarget := pointCoord k (physGen P U c) ∘ Sum.inl
theorem hP_genericIDE :
    genericIDE (L := funcField E P) U c (genSource k P U c) (genTarget k P U c) = P := by
  change RingHom.ker (aeval (R := E) (stored U c (physGen P U c))).toRingHom = P
  rw [stored_physGen, ker_frac]
section Sample
variable {W L : Type*} [Field W] [Field L] [Algebra k W] [Algebra k L]
  [Algebra E L] [IsScalarTower k E L] [Algebra W L] [IsScalarTower k W L]
theorem pointIdeal_le (x' y' : Fin d → W)
    (hq : P ≤ RingHom.ker (aeval (R := E)
      (ChartOwnership.frame U c (algebraMap W L ∘ x') (algebraMap W L ∘ y'))).toRingHom) :
    RingHom.ker (aeval (R := k) (Sum.elim (genSource k P U c) (genTarget k P U c))).toRingHom ≤
      RingHom.ker (aeval (R := k) (Sum.elim x' y')).toRingHom :=
  ChartOwnership.unframe_ownership (L := funcField E P) (L' := L) U c _ _ x' y'
    ((hP_genericIDE k P U c).le.trans hq)
theorem rel_of_le (H : WittPivot.Plane k (Fin d)) (hH : H.Rel (genSource k P U c) (genTarget k P U c))
    (x' y' : Fin d → W) (hq : P ≤ RingHom.ker (aeval (R := E)
      (ChartOwnership.frame U c (algebraMap W L ∘ x') (algebraMap W L ∘ y'))).toRingHom) :
    H.Rel x' y' :=
  H.specialize hH (pointIdeal_le k P U c x' y' hq)
end Sample
end Erdos1083.ShiftedExceptionOwnership
end
end File_ShiftedExceptionOwnership

section File_ShiftedDimension
/-  # The dimension and primality of the intrinsic ideal do not need to be assumed -/
noncomputable section
namespace Erdos1083.MixedFrameField
open Set MvPolynomial Module
variable {k E L σ : Type} [Field k] [Field E] [Field L]
  [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
theorem newCoeffs_mem_map_iff (J : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    BaseChange.newCoeffs E p ∈ J.map (BaseChange.newCoeffs E) ↔ p ∈ J := by
  refine ⟨?_, Ideal.mem_map_of_mem _⟩
  intro hp
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1:E) ≠ 0)
  have he := BaseChange.part_smul_map l (1:E) p
  simp [hl] at he
  simpa [he] using BaseChange.part_mem_of_mem_map l hp
theorem ker_restrict_eq_of_ker_eq_map (x : σ → L) (J : Ideal (MvPolynomial σ k))
    (hJ : RingHom.ker (aeval (R:=E) x).toRingHom = J.map (BaseChange.newCoeffs E)) :
    RingHom.ker (aeval (R:=k) x).toRingHom = J := by
  ext p
  rw [← newCoeffs_mem_map_iff (E:=E) J p, ← hJ, RingHom.mem_ker, RingHom.mem_ker]
  change aeval (R:=k) x p = 0 ↔ aeval (R:=E) x (BaseChange.newCoeffs E p) = 0
  rw [BaseChange.newCoeffs, MvPolynomial.aeval_map_algebraMap]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_quotient_eq_pointField (x : σ → L) (J : Ideal (MvPolynomial σ k))
    (hJ : RingHom.ker (aeval (R:=k) x).toRingHom = J) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ J) = Algebra.trdeg k (pointField k x) := by
  let ψ := aeval (R:=k) x
  let A := Algebra.adjoin k (range x)
  have hA : A = ψ.range := Algebra.adjoin_range_eq_range_aeval ..
  have hn : Algebra.trdeg A (pointField k x) = 0 := trdeg_eq_zero_iff.mpr inferInstance
  rw [← trdeg_add_eq k A (A:=pointField k x), hn, add_zero,hA,← hJ]
  exact (Ideal.quotientKerEquivRange ψ).trdeg_eq
theorem prime_and_trdeg_of_ker_eq_map [Finite σ] (x : σ → L) (J : Ideal (MvPolynomial σ k))
    (hJ : RingHom.ker (aeval (R:=E) x).toRingHom = J.map (BaseChange.newCoeffs E))
    (hgen : IntermediateField.adjoin E (range x) = ⊤) :
    J.IsPrime ∧ Algebra.trdeg k (MvPolynomial σ k ⧸ J) = Algebra.trdeg E L := by
  have hj := ker_restrict_eq_of_ker_eq_map x J hJ
  exact ⟨hj ▸ RingHom.ker_isPrime (aeval (R:=k) x).toRingHom,
    (trdeg_quotient_eq_pointField x J hj).trans (trdeg_eq_of_ker_eq_map x J hJ hgen)⟩
end Erdos1083.MixedFrameField
namespace Erdos1083.ShiftedException
open Set MvPolynomial Matrix MixedFrameField NormField
variable {k E : Type} [Field k] [Field E] [Algebra k E] {d : ℕ}
theorem prime_and_trdeg_of_chart (P : Ideal (Pol d E)) [P.IsPrime] (J : Ideal (Pol d k))
    (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E)
    (f : Pol d E →ₐ[E] Pol d E) (hf : IsShear U c f)
    (hP : (J.map (BaseChange.newCoeffs E)).map f.toRingHom = P) :
    J.IsPrime ∧ Algebra.trdeg k (Pol d k ⧸ J) = ((Algebra.trdeg E (Pol d E ⧸ P)).toNat : Cardinal) := by
  let z := fracCoord E P
  let v := physGen P U c
  have ht : transported z f = v := hf.transported_eq _
  have hI : RingHom.ker (aeval (R:=E) v).toRingHom = J.map (BaseChange.newCoeffs E) := ht ▸
    ker_transported z f hf.bijective _ P (ker_frac P) hP
  have hg : IntermediateField.adjoin E (range v) = ⊤ := ht ▸
    (adjoin_transported z f hf.bijective.2).trans (fracCoord_gen E P)
  obtain ⟨hp,hd⟩ := prime_and_trdeg_of_ker_eq_map v J hI hg
  exact ⟨hp,hd.trans (dim_eq P).symm⟩
end Erdos1083.ShiftedException
end
end File_ShiftedDimension

