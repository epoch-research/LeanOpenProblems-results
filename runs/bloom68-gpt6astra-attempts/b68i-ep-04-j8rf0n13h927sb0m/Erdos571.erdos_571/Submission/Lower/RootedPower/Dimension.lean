import Submission.Lower.RootedPower.Geometry
import Submission.Lower.RootedPower.ConstructibleCount

/-! The exceptional coefficient locus has codimension at least `a+1`. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Classical SimpleGraph Erdos571LowerAudit MvPolynomial
attribute [local instance 2000] IntermediateField.algebra'

/-- Membership of the images of generators implies membership of the entire generated field. -/
theorem map_generatedField_mem {F K L σ : Type} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] (x : σ → K)
    [Algebra (IntermediateField.adjoin F (Set.range x)) L]
    [IsScalarTower F (IntermediateField.adjoin F (Set.range x)) L]
    (J : IntermediateField F L)
    (hx : ∀ i, algebraMap (IntermediateField.adjoin F (Set.range x)) L
      ⟨x i,IntermediateField.subset_adjoin F _ (Set.mem_range_self i)⟩ ∈ J)
    (e : IntermediateField.adjoin F (Set.range x)) :
    algebraMap (IntermediateField.adjoin F (Set.range x)) L e ∈ J := by
  let E := IntermediateField.adjoin F (Set.range x)
  refine IntermediateField.adjoin_induction F (p := fun v hv => algebraMap E L ⟨v,hv⟩ ∈ J)
    ?_ ?_ ?_ ?_ ?_ e.property
  · rintro v ⟨i,rfl⟩
    exact hx i
  · intro r
    change algebraMap E L (algebraMap F E r) ∈ J
    rw [← IsScalarTower.algebraMap_apply]
    exact J.algebraMap_mem r
  · intro u v hu hv ihu ihv
    change algebraMap E L ((⟨u,hu⟩ : E)+(⟨v,hv⟩ : E)) ∈ J
    simpa only [map_add] using J.add_mem ihu ihv
  · intro u hu ihu
    change algebraMap E L ((⟨u,hu⟩ : E)⁻¹) ∈ J
    simpa only [map_inv₀] using J.inv_mem ihu
  · intro u v hu hv ihu ihv
    change algebraMap E L ((⟨u,hu⟩ : E)*(⟨v,hv⟩ : E)) ∈ J
    simpa only [map_mul] using J.mul_mem ihu ihv

variable {V : Type} [Fintype V] {G : SimpleGraph V} {R : Finset V}
variable {a b d C : ℕ}

/-- For every characteristic-zero geometric coefficient point, badness costs `a+1`
transcendence degrees. The degree is chosen before the UF constant. -/
theorem bad_dimension_le (k : G.Coloring (Fin 2))
    (ha : Fintype.card V-R.card = a) (hb : G.edgeSet.ncard = b)
    (hbal : RootBalanced G R) (hd : (b*R.card+a+1)*b-1 ≤ d)
    (hC : (embeddingFamily k R a b d).finiteFiberBound ≤ C)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (t : CoeffIndex a b d → K)
    (ht : (badCoefficients k R a b d C).Holds (Int.castRingHom K) t) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range t)) ≤
      ((a*Fintype.card (Monomials b d)-a-1 : ℕ) : Cardinal) := by
  obtain ⟨w,z,hz,hinj⟩ := witness_of_badCoefficients k t ht
  have hInf := infinite_embeddingFiber k hC t w z hz hinj
  let s := b*R.card+a+1
  let x : FamilyParam R a b d → K := Sum.elim t w
  let E := IntermediateField.adjoin ℚ (Set.range x)
  let xE : FamilyParam R a b d → E := fun i =>
    ⟨x i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  have hInt : E.subtype.comp (Int.castRingHom E) = Int.castRingHom K := Subsingleton.elim _ _
  have hInfE : ((embeddingFamily k R a b d).fiber
      (E.subtype.comp (Int.castRingHom E)) (E.subtype ∘ xE)).Infinite := by
    rw [hInt]
    exact hInf
  obtain ⟨z',hz',hgeneric⟩ := (embeddingFamily k R a b d).generic_points_in_fiber
    (Int.castRingHom E) xE E.subtype hInfE s
  let L := GenericExtension E s
  letI : Algebra ℚ L := DivisionRing.toRatAlgebra
  let t' : CoeffIndex a b d → L := fun i => algebraMap E L (xE (Sum.inl i))
  let w' : RootCoord R b → L := fun i => algebraMap E L (xE (Sum.inr i))
  have hparam : algebraMap E L ∘ xE = Sum.elim t' w' := by
    funext i
    cases i <;> rfl
  have hIntL : (algebraMap E L).comp (Int.castRingHom E) = Int.castRingHom L :=
    Subsingleton.elim _ _
  have hvalid (i : Fin s) : ValidEmbedding k t' w' (z' i) := by
    apply (holds_embeddingFamily k t' w' (z' i)).mp
    have hh := hz' i
    change (embeddingFamily k R a b d).Holds ((algebraMap E L).comp (Int.castRingHom E))
      (Sum.elim ((algebraMap E L) ∘ xE) (z' i)) at hh
    rw [hIntL,hparam] at hh
    exact hh
  let H := pointCoordinateField E z'
  letI : Algebra E H := H.toSubalgebra.algebra
  letI : Module E H := Algebra.toModule
  letI : FaithfulSMul E H := (faithfulSMul_iff_algebraMap_injective E H).mpr
    (algebraMap E H).injective
  let J := IntermediateField.adjoin ℚ (Set.range (jointValues t' w' z'))
  have hJ : Algebra.trdeg ℚ J ≤ (a*Fintype.card (Monomials b d)+b*R.card : ℕ) :=
    joint_dimension_le k ha hb hbal hd t' w' z' hvalid
  have hbase (e : E) : algebraMap E L e ∈ J := by
    apply map_generatedField_mem x J _ e
    intro i
    rcases i with i | i
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i,rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr (Sum.inl i),rfl⟩
  have hsub : H.restrictScalars ℚ ≤ J := by
    intro v hv
    refine IntermediateField.adjoin_induction E (p := fun v _ => v ∈ J) ?_ hbase
      (fun _ _ _ _ h₁ h₂ => J.add_mem h₁ h₂)
      (fun _ _ h => J.inv_mem h)
      (fun _ _ _ _ h₁ h₂ => J.mul_mem h₁ h₂) hv
    rintro v ⟨⟨i,j⟩,rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr (Sum.inr (i,j)),rfl⟩
  have hH : Algebra.trdeg ℚ H ≤ (a*Fintype.card (Monomials b d)+b*R.card : ℕ) :=
    (trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion hsub).injective).trans hJ
  have hcoef : IntermediateField.adjoin ℚ (Set.range t) ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i,rfl⟩
  have hcoefdim : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range t)) ≤
      Algebra.trdeg ℚ E := trdeg_le_of_injective (IntermediateField.inclusion hcoef)
        (IntermediateField.inclusion hcoef).injective
  have hsum : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range t)) + (s : Cardinal) ≤
      (a*Fintype.card (Monomials b d)+b*R.card : ℕ) := by
    calc
      _ ≤ Algebra.trdeg ℚ E + Algebra.trdeg E H := add_le_add hcoefdim hgeneric
      _ = Algebra.trdeg ℚ H := trdeg_add_eq ℚ E (A := H)
      _ ≤ _ := hH
  have hfin : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range t)) < Cardinal.aleph0 :=
    (le_trans (le_add_of_nonneg_right (show (0 : Cardinal) ≤ s from zero_le)) hsum).trans_lt
      Cardinal.natCast_lt_aleph0
  obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp hfin
  rw [hn] at hsum ⊢
  have hnat : n+s ≤ a*Fintype.card (Monomials b d)+b*R.card := by exact_mod_cast hsum
  have hn' : n ≤ a*Fintype.card (Monomials b d)-a-1 := by dsimp [s] at hnat; omega
  exact_mod_cast hn'

/-- The audited PC bridge applied to the actual bad-coefficient description. -/
theorem bad_coefficient_count (k : G.Coloring (Fin 2))
    (ha : Fintype.card V-R.card = a) (hb : G.edgeSet.ncard = b)
    (hbal : RootBalanced G R) (hd : (b*R.card+a+1)*b-1 ≤ d)
    (hC : (embeddingFamily k R a b d).finiteFiberBound ≤ C) :
    ∃ A P0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], P0 < p →
      (Finset.univ.filter fun t : CoeffIndex a b d → ZMod p =>
        (badCoefficients k R a b d C).Holds (Int.castRingHom (ZMod p)) t).card ≤
        A*p^(a*Fintype.card (Monomials b d)-a-1) := by
  obtain ⟨A,P0,h⟩ := PC_constructible (badCoefficients k R a b d C)
    (bad_dimension_le k ha hb hbal hd hC)
  refine ⟨A,P0,fun p hp hl => ?_⟩
  convert h p hl using 1
  congr 1
  ext t
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

end Erdos571Proof.RootedPowerLower
