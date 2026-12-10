import Submission.Proof.Work.ExchangeRank6

/-! # Transcendence ranks of the two projective fibers of a witness matrix

For a matrix of column rank `a` with coefficients in `K`, each normalized projective
point in its real column space can contribute at most `a-1` transcendence degrees. A
normalized row annihilating it can contribute at most `n-a-1`. Both assertions hold for
any extension field. The proof uses only the **linear span of the coordinates**: over `K`
the coordinates on the blue side lie in the span of the `a` coefficients of a test vector;
on the red side the dot product with the row kills `a` independent columns. The shared
projective normalization removes the scalar `1` before bounding transcendence degrees.
-/
noncomputable section
namespace Erdos1083.WitnessMatrixRank5
open Cardinal Module Submodule IntermediateField Algebra Set

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The point's coordinate field and its transcendence degree. -/
abbrev fieldOf (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] {ι : Type} (p : ι → L) :=
  IntermediateField.adjoin K (Set.range p)

abbrev td (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] {ι : Type} (p : ι → L) :=
  Algebra.trdeg K (fieldOf K p)

theorem td_le_card {ι : Type} [Fintype ι] (p : ι → L) : td K p ≤ (Fintype.card ι : Cardinal) := by
  let s := fieldOf K p
  let x : ι → s := fun i ↦ ⟨p i,IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩
  have hg : IntermediateField.adjoin K (range x) = ⊤ := by
    apply (IntermediateField.lift_injective s)
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,←image_univ,←image_comp,image_univ]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin K (range x)) s := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hg, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (range x)).trans (Cardinal.mk_range_le.trans (Cardinal.mk_fintype _).le)

/-- A coordinate span containing `1` saves one from the transcendence count. -/
theorem td_add_one_le_span {ι : Type} [Fintype ι] (q : ι → L) (hq : (1:L) ∈ span K (range q)) :
    td K q + 1 ≤ (finrank K (span K (range q)) : Cardinal) := by
  let V := span K (range q)
  let : FiniteDimensional K V := FiniteDimensional.span_of_finite K (finite_range q)
  let oneV : V := ⟨1, hq⟩
  obtain ⟨W,hW⟩ := (K ∙ oneV).exists_isCompl
  have fr : Module.Free K W := @Module.Free.of_divisionRing K W _ _ _
  let b := Module.finBasis K W
  let c : Fin (finrank K W) → L := fun i ↦ (b i).val.val
  let F := fieldOf K c
  have hc (w : W) : w.val.val ∈ F := by
    have hh := congrArg (fun v : W ↦ v.val.val) (b.sum_repr w)
    have he : ∑ i, b.repr w i • c i = w.val.val := by
      change ((V.subtype.comp W.subtype) (∑ i, b.repr w i • b i)) = _ at hh
      simpa only [map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply, c] using hh
    rw [← he]
    exact F.toSubalgebra.toSubmodule.sum_mem fun i _ ↦ F.toSubalgebra.toSubmodule.smul_mem _
      (IntermediateField.subset_adjoin K _ (mem_range_self i))
  have hAll (w : V) : w.val ∈ F := by
    have ht : w ∈ K ∙ oneV ⊔ W := hW.sup_eq_top.symm ▸ mem_top
    obtain ⟨z,hz,v,hv,rfl⟩ := mem_sup.mp ht
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
    change t • (1 : L) + v.val ∈ F
    exact F.add_mem (F.toSubalgebra.toSubmodule.smul_mem t F.one_mem) (hc ⟨_,hv⟩)
  have hf : fieldOf K q ≤ F := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i,rfl⟩; exact hAll ⟨_,subset_span (mem_range_self i)⟩)
  have htr : td K q ≤ td K c := trdeg_le_of_injective (IntermediateField.inclusion hf) (IntermediateField.inclusion hf).injective
  have hrank := finrank_add_eq_of_isCompl hW
  have ho : oneV ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
  rw [finrank_span_singleton ho] at hrank
  have h1 : td K c ≤ (finrank K W : Cardinal) := by simpa using td_le_card (K := K) c
  calc
    td K q + 1 ≤ (finrank K W : Cardinal) + 1 := add_le_add_left (htr.trans h1) _
    _ = (finrank K V : Cardinal) := by exact_mod_cast (by omega : finrank K W + 1 = finrank K V)

/-- Column independence over `K` suffices for the red estimate. The row itself has entries
in the larger field. -/
theorem red_fiber_rank {ι α : Type} [Fintype ι] [Fintype α] (M : α → ι → K)
    (hind : LinearIndependent K M) (q : ι → L) (hproj : 1 ∈ range q)
    (hann : ∀ j, ∑ i, M j i • q i = 0) :
    td K q + 1 + (Fintype.card α : Cardinal) ≤ (Fintype.card ι : Cardinal) := by
  let f := Fintype.linearCombination K q
  have hm j : M j ∈ LinearMap.ker f := LinearMap.mem_ker.mpr (hann j)
  let v (j : α) : f.ker := ⟨M j,hm j⟩
  have hi : LinearIndependent K v := LinearIndependent.of_comp f.ker.subtype hind
  have hk := hi.fintype_card_le_finrank
  have he := f.finrank_range_add_finrank_ker
  have hfr : f.range = span K (range q) := Fintype.range_linearCombination K q
  rw [hfr, Module.finrank_pi] at he
  have h := td_add_one_le_span q (subset_span hproj : (1 : L) ∈ span K (range q))
  calc
    _ ≤ (finrank K (span K (range q)) : Cardinal) + Fintype.card α := add_le_add_left h _
    _ ≤ _ := by exact_mod_cast (by omega : finrank K (span K (range q)) + Fintype.card α ≤ Fintype.card ι)

/-- A normalized column-space point contributes at most `a-1`, also for a noninjective
generator parametrization. -/
theorem blue_fiber_rank {ι α : Type} [Fintype ι] [Fintype α] (M : α → ι → K)
    (c : α → L) (b : ι → L) (hproj : 1 ∈ range b)
    (hcol : ∀ i, b i = ∑ j, M j i • c j) : td K b + 1 ≤ (Fintype.card α : Cardinal) := by
  have hsp : span K (range b) ≤ span K (range c) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩; rw [hcol]
    exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span (mem_range_self j))
  let : FiniteDimensional K (span K (range c)) := FiniteDimensional.span_of_finite K (finite_range c)
  have h₁ := finrank_mono hsp
  have h₂ := (Fintype.linearCombination K c).finrank_range_le
  rw [Fintype.range_linearCombination, Module.finrank_pi] at h₂
  refine (td_add_one_le_span b (subset_span hproj : (1:L) ∈ span K (range b))).trans ?_
  exact_mod_cast h₁.trans h₂

/-- Transpose the two coordinates of a finite incidence, retaining the TOTAL number of
independent parameters. No disjointness or independence of the two tuples is needed. -/
theorem td_swap {ι α : Type} (q : ι → L) (w : α → L) :
    td K q + td (fieldOf K q) w = td K w + td (fieldOf K w) q := by
  exact RealRank.exchange_trdeg (K := K) q w

abbrev rk (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] {ι : Type} (p : ι → L) := (td K p).toNat

theorem td_finite {ι : Type} [Finite ι] (p : ι → L) : td K p < ℵ₀ := by
  classical let := Fintype.ofFinite ι
  exact (td_le_card (K := K) p).trans_lt Cardinal.natCast_lt_aleph0

theorem natCast_rk {ι : Type} [Finite ι] (p : ι → L) : (rk K p : Cardinal) = td K p :=
  Cardinal.cast_toNat_of_lt_aleph0 (td_finite p)

theorem rk_swap {ι α : Type} [Finite ι] [Finite α] (q : ι → L) (w : α → L) :
    rk K q + rk (fieldOf K q) w = rk K w + rk (fieldOf K w) q := by
  have h := td_swap (K := K) q w
  simp only [← natCast_rk,← Nat.cast_add] at h
  exact_mod_cast h

/-- Red form of the witness-wall dimension inequality, with no natural subtraction. -/
theorem red_wall {ι α ω : Type} [Fintype ι] [Fintype α] [Finite ω] (w : ω → L)
    (M : α → ι → fieldOf K w) (hind : LinearIndependent (fieldOf K w) M) (q : ι → L)
    (hproj : 1 ∈ range q) (hann : ∀ j, ∑ i, (M j i) • q i = 0) :
    rk K q + rk (fieldOf K q) w + 1 + Fintype.card α ≤ rk K w + Fintype.card ι := by
  have h := red_fiber_rank M hind q hproj hann
  rw [← natCast_rk, ← Nat.cast_one (R := Cardinal), ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le] at h
  rw [rk_swap]
  omega

/-- Blue form of the witness-wall dimension inequality. -/
theorem blue_wall {ι α ω : Type} [Fintype ι] [Fintype α] [Finite ω] (w : ω → L)
    (M : α → ι → fieldOf K w) (c : α → L) (b : ι → L) (hproj : 1 ∈ range b)
    (hcol : ∀ i, b i = ∑ j, M j i • c j) :
    rk K b + rk (fieldOf K b) w + 1 ≤ rk K w + Fintype.card α := by
  have h := blue_fiber_rank M c b hproj hcol
  rw [← natCast_rk, ← Nat.cast_one (R := Cardinal), ← Nat.cast_add, Nat.cast_le] at h
  rw [rk_swap]
  omega

end Erdos1083.WitnessMatrixRank5
