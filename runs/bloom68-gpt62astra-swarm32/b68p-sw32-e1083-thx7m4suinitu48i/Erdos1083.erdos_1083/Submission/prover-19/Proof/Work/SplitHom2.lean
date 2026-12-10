import Submission.Proof.Work.HomChart2
import Submission.Proof.Work.SplitShore32

/-! # Homogeneous tests on a normalized split shore

The points, forms, and cut polars here all use the *same* chart and original subspaces.
In particular the polar of a sum is tested even on the diagonal. The conclusions of
`regularPair` and `pairRank` are the defining expressions of `QuadCorePackages21`'s
predicates, without a dependency on its jet/packaging theorems.
-/

noncomputable section
namespace Erdos1083.SplitHom2

open Module (finrank finrank_fin_fun)
open PolarClaims5 (Space Perp)
open SplitShore32 (Shore)
open PolarSection (RegularFor formRank)
open PolarRanks28 (reducedPolar)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {X Y : Finset (Space V)} {r n : ℕ}

section Chart
variable (s : Shore B X Y r) (c : RootSlice.Chart s.ell s.g.ker n)

/-- With `SplitEndpoint32.chart` this is definitionally `SplitEndpoint32.coord`. -/
def coord (i : X) : Fin n → ℝ := c.equiv.symm ⟨s.x i, (s.x_mem i).2, s.x_grade i⟩

/-- The actual grade-one marker, in the coordinate slots used for homogeneous tests. -/
abbrev marker (i : X) : Option (Fin n) → ℝ := RootSlice.gradeOne (coord s c i)

/-- The full linear support of a tester, in the homogeneous domain of this chart. -/
abbrev cut (U : Space V) := (B.orthogonal U).comap c.homLift

/-- The form in the very same homogeneous slots, with both arguments pulled back. -/
abbrev sectionForm := B.compl₁₂ c.homLift c.homLift

theorem sectionForm_symm (h : B.IsSymm) : (sectionForm s c).IsSymm :=
  ⟨fun x y ↦ h.eq (c.homLift x) (c.homLift y)⟩

@[simp] theorem homLift_marker (i : X) : c.homLift (marker s c i) = s.x i :=
  (c.homLift_gradeOne _).trans (c.F_equiv_symm _)

theorem homLift_marker_mem (i : X) : c.homLift (marker s c i) ∈ i.val := by
  rw [homLift_marker]
  exact (s.x_mem i).1

theorem marker_injective : Function.Injective (marker s c) := fun i j h ↦
  s.x_injective (by simpa only [homLift_marker] using congrArg c.homLift h)

/-- All affine sites are tested against the original polar, not just the finite marks. -/
theorem gradeOne_mem_cut_iff (z : Fin n → ℝ) (U : Space V) :
    RootSlice.gradeOne z ∈ cut s c U ↔ c.F z ∈ B.orthogonal U := by
  change c.homLift (RootSlice.gradeOne z) ∈ B.orthogonal U ↔ _
  rw [c.homLift_gradeOne]

theorem sectionForm_gradeOne (z : Fin n → ℝ) :
    sectionForm s c (RootSlice.gradeOne z) (RootSlice.gradeOne z) = B (c.F z) (c.F z) := by
  change B (c.homLift (RootSlice.gradeOne z)) _ = _
  rw [c.homLift_gradeOne]

/-- A true whole-carrier incidence, in the orientation of `PolarClaims5.Perp`. -/
theorem marker_mem_cut_iff (i : X) (j : Y) : marker s c i ∈ cut s c j.val ↔ Perp B i.val j.val := by
  change c.homLift (marker s c i) ∈ B.orthogonal j.val ↔ _
  rw [homLift_marker, s.mem_polar_iff]

/-- Nullity of an original totally null source passes to the marked row. There is
no such assertion about the marks of nonnull sources. -/
theorem marker_null (i : X) (hi : Perp B i.val i.val) :
    sectionForm s c (marker s c i) (marker s c i) = 0 := by
  have hm := homLift_marker_mem s c i
  exact hi hm _ hm

/-- The corresponding flat-trace identity on an arbitrary (possibly empty) patch. -/
theorem flatTrace_eq (S : Set (Fin n → ℝ)) (U : Space V) :
    {z ∈ S | RootSlice.gradeOne z ∈ cut s c U} = {z ∈ S | c.F z ∈ B.orthogonal U} := by
  ext z
  simp only [Set.mem_ofPred_eq, gradeOne_mem_cut_iff]

/-- On any chosen null patch, the chart's ordinary polar trace and the homogeneous
null trace have precisely the same sites. No assertion of fullness on the polar. -/
theorem nullTrace_eq (S : Set (Fin n → ℝ)) (U : Space V) (hS : ∀ z ∈ S, B (c.F z) (c.F z) = 0) :
    {z ∈ S | RootSlice.gradeOne z ∈ cut s c U ∧
      sectionForm s c (RootSlice.gradeOne z) (RootSlice.gradeOne z) = 0} =
      {z ∈ S | c.F z ∈ B.orthogonal U} := by
  ext z
  simp only [Set.mem_ofPred_eq, gradeOne_mem_cut_iff, sectionForm_gradeOne]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hS z h.1⟩⟩

/-- Image in the old ambient space is exactly its reduced polar. -/
theorem map_cut (U : Space V) : (cut s c U).map c.homLift = reducedPolar B U s.g := by
  rw [cut, Submodule.map_comap_eq, c.range_homLift, inf_comm]

/-- The same linear support as the annihilator of the projected original covectors. -/
theorem cut_eq_dualCoannihilator (U : Space V) :
    cut s c U = (U.map (c.homLift.dualMap.comp B)).dualCoannihilator := by
  ext z
  rw [Submodule.mem_dualCoannihilator]
  exact ⟨fun hz _ ⟨x, hx, he⟩ ↦ he ▸ hz x hx, fun hz x hx ↦ hz _ ⟨x, hx, rfl⟩⟩

theorem cut_sup (U W : Space V) : cut s c (U ⊔ W) = cut s c U ⊓ cut s c W := by
  simp only [cut_eq_dualCoannihilator, Submodule.map_sup, Submodule.dualCoannihilator_sup_eq]

theorem marker_mem_cut_sup_iff (i : X) (j k : Y) :
    marker s c i ∈ cut s c (j.val ⊔ k.val) ↔ Perp B i.val j.val ∧ Perp B i.val k.val := by
  rw [cut_sup, Submodule.mem_inf, marker_mem_cut_iff, marker_mem_cut_iff]

/-- Regularity on the ambient pair polar, in exactly the range-first/intersection and
rank-first/minimum order of `QuadCorePackages21.RegularPair B c.homLift r U W`. -/
theorem regularPair : ∀ U ∈ Y, ∀ W ∈ Y, let J := B.orthogonal (U ⊔ W)
    finrank ℝ (c.homLift.range ⊓ J : Space V) = finrank ℝ J - r ∧
    formRank B (c.homLift.range ⊓ J) = min (formRank B J) (finrank ℝ (c.homLift.range ⊓ J : Space V)) := by
  intro U hU W hW
  dsimp only
  rw [c.range_homLift, inf_comm s.g.ker]
  have h := s.reg_polar_sup ⟨U, hU⟩ ⟨W, hW⟩
  exact ⟨h.1, h.2.trans (by rw [h.1, min_comm])⟩

/-- Dimensions and *two-sided* restricted-form ranks transport on any regular test. -/
theorem regular_homCut (J : Space V) (h : RegularFor B J s.g) :
    finrank ℝ (J.comap c.homLift) = finrank ℝ J - r ∧
    formRank (sectionForm s c) (J.comap c.homLift) = min (finrank ℝ (J.comap c.homLift)) (formRank B J) := by
  rw [c.finrank_homCut, sectionForm, c.formRank_homCut, h.1]
  exact ⟨rfl, h.2⟩

/-- Clipped ranks on the polar of *every* pair (equal pairs included), in chart coordinates. -/
theorem pair_cut_ranks (j k : Y) : let U := j.val ⊔ k.val
    finrank ℝ (cut s c U) = finrank ℝ (B.orthogonal U) - r ∧
    formRank (sectionForm s c) (cut s c U) = min (finrank ℝ (cut s c U)) (formRank B (B.orthogonal U)) :=
  regular_homCut s c _ (s.reg_polar_sup j k)

end Chart

section Ranks
variable [FiniteDimensional ℝ V] (s : Shore B X Y r) (c : RootSlice.Chart s.ell s.g.ker n)

include s c in
/-- Rank-nullity for the actual surjective shore cut, in homogeneous chart slots. -/
theorem codim : finrank ℝ (Option (Fin n) → ℝ) + r = finrank ℝ V := by
  have h := s.g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr s.surj, finrank_top, finrank_fin_fun,
    ← c.range_homLift, LinearMap.finrank_range_of_inj c.homLift_injective] at h
  omega

/-- The complete covector min-rank rule of `QuadCorePackages21.PairRank`. The dimension
clause of pair regularity (on this very cut) suffices, with no separate genericity premise. -/
theorem pairRank (hn : B.Nondegenerate) : ∀ U ∈ Y, ∀ W ∈ Y,
    finrank ℝ ((U ⊔ W).map (c.homLift.dualMap.comp B)) =
      min (finrank ℝ ↥(U ⊔ W)) (finrank ℝ (Option (Fin n) → ℝ)) := by
  intro U hU W hW
  have hd : finrank ℝ (cut s c (U ⊔ W)) = finrank ℝ (B.orthogonal (U ⊔ W)) - r :=
    (pair_cut_ranks s c ⟨U, hU⟩ ⟨W, hW⟩).1
  rw [cut_eq_dualCoannihilator] at hd
  have hcov := Subspace.finrank_add_finrank_dualCoannihilator_eq ((U ⊔ W).map (c.homLift.dualMap.comp B))
  have hpol := PolarRanks28.finrank_orthogonal_add hn (U ⊔ W)
  have hcod := codim s c
  omega

/-- A nonzero homogeneous cut detects reverse inclusion of the original testers. -/
theorem cut_le_cut_iff (hn : B.Nondegenerate) (j k : Y) (hp : 0 < finrank ℝ (cut s c j.val)) :
    cut s c j.val ≤ cut s c k.val ↔ k.val ≤ j.val := by
  rw [cut, c.finrank_homCut] at hp
  exact ⟨fun h ↦ (PolarRanks28.reducedPolar_le_iff hn hp (s.reg_polar_sup j k).1).mp
    (by simpa only [map_cut] using Submodule.map_mono (f := c.homLift) h),
    fun h ↦ Submodule.comap_mono (LinearMap.BilinForm.orthogonal_le h)⟩

/-- Coincidence of homogeneous cuts is coincidence of labels, provided the common cut
is nonzero. Without this proviso several saturated polars can indeed give the zero cut. -/
theorem cut_eq_iff (hn : B.Nondegenerate) (j k : Y) (hp : 0 < finrank ℝ (cut s c j.val)) :
    cut s c j.val = cut s c k.val ↔ j = k := by
  refine ⟨fun h ↦ Subtype.ext (le_antisymm ?_ ?_), fun h ↦ congrArg (fun i : Y ↦ cut s c i.val) h⟩
  · exact (cut_le_cut_iff s c hn k j (h ▸ hp)).mp h.ge
  · exact (cut_le_cut_iff s c hn j k hp).mp h.le

/-- Under the usual room inequality no two distinct original testers have coincident
homogeneous supports (whether or not their affine parts in a given patch are empty). -/
theorem cut_injOn (hn : B.Nondegenerate) (room : ∀ U ∈ Y, finrank ℝ U + r < finrank ℝ V) :
    Set.InjOn (cut s c) (Y : Set (Space V)) := by
  intro U hU W hW h
  have hd := (regular_homCut s c _ (s.reg_polar ⟨U, hU⟩)).1
  have hpol := PolarRanks28.finrank_orthogonal_add hn U
  have hroom := room U hU
  have hp : 0 < finrank ℝ (cut s c U) := by
    change finrank ℝ (cut s c U) = finrank ℝ (B.orthogonal U) - r at hd
    omega
  exact congrArg Subtype.val ((cut_eq_iff s c hn ⟨U, hU⟩ ⟨W, hW⟩ hp).mp h)

end Ranks

section Bins
variable [FiniteDimensional ℝ V] {e f d δ θ : ℕ}
    (s : Shore B X Y (e + δ)) (c : RootSlice.Chart s.ell s.g.ker n)

/-- The exact f713 homogeneous dimension and clipped form rank on a single original tester. -/
theorem cut_ranks (hs : B.IsSymm) (hn : B.Nondegenerate) (hd : finrank ℝ V = 2*d+2)
    (j : Y) (hj : finrank ℝ j.val = f+1+θ) (he : e ≤ d) (hf : f+θ ≤ d) :
    finrank ℝ (cut s c j.val) = (d-e)+(d-f)+1-θ-δ ∧
    formRank (sectionForm s c) (cut s c j.val) =
      min (finrank ℝ (cut s c j.val)) (2*(d-f-θ) + formRank B j.val) := by
  simpa only [cut, sectionForm, c.finrank_homCut, c.formRank_homCut] using
    PolarRanks28.homogeneous_test_ranks hs hn hd hj he hf (s.reg_polar j)

/-- On a null-source shore, all admissible opponent types give rank at least four. -/
theorem null_source_rank {e : ℕ} (t : Shore B X Y e) (C : RootSlice.Chart t.ell t.g.ker n)
    (hs : B.IsSymm) (hn : B.Nondegenerate) (hd : finrank ℝ V = 2*d+2)
    (j : Y) (hj : finrank ℝ j.val = f+1+θ) (he : 2 ≤ d-e) (hf : 2 ≤ d-f)
    (hθ : θ ≤ 1) (hnn : θ = 1 → 3 ≤ formRank B j.val) :
    4 ≤ formRank (sectionForm t C) (cut t C j.val) := by
  have h := PolarRanks28.null_test_rank_lower hs hn hd hj he hf hθ hnn (t.reg_polar j)
  simpa only [sectionForm, cut, C.formRank_homCut] using h.1.trans h.2

/-- Null/null primary arm: dimension `s+1` and exact clipped rank in the same slots. -/
theorem null_null_ranks {e : ℕ} (t : Shore B X Y e) (C : RootSlice.Chart t.ell t.g.ker n)
    (hs : B.IsSymm) (hn : B.Nondegenerate) (hd : finrank ℝ V = 2*d+2)
    (j : Y) (hj : finrank ℝ j.val = f+1) (hnull : Perp B j.val j.val) (he : e ≤ d) (hf : f ≤ d) :
    finrank ℝ (cut t C j.val) = (d-e)+(d-f)+1 ∧
    formRank (sectionForm t C) (cut t C j.val) = min (finrank ℝ (cut t C j.val)) (2*(d-f)) := by
  simpa only [cut, sectionForm, C.finrank_homCut, C.formRank_homCut, Nat.sub_zero] using
    PolarRanks28.null_opponent_test_ranks (δr := 0) hs hn hd hj
      (PolarRanks28.formRank_eq_zero_iff.mpr hnull) he hf (t.reg_polar j)

end Bins

section Zero
variable (s : Shore B X Y 0) (c : RootSlice.Chart s.ell s.g.ker n)

theorem zero_ker : s.g.ker = ⊤ := LinearMap.ker_eq_top.mpr (Subsingleton.elim ..)

/-- On the unsectioned shore the same homogeneous map is a coordinate equivalence
onto the *original* ambient space, as required by the one-sided rank-five caller. -/
def zeroEquiv : (Option (Fin n) → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofBijective c.homLift
  ⟨c.homLift_injective, LinearMap.range_eq_top.mp (c.range_homLift.trans (zero_ker s))⟩

@[simp] theorem zeroEquiv_toLinearMap : (zeroEquiv s c).toLinearMap = c.homLift := rfl

/-- Zero section rows means the full polar, with its exact restricted rank. -/
theorem zero_cut_ranks (U : Space V) :
    finrank ℝ (cut s c U) = finrank ℝ (B.orthogonal U) ∧
    formRank (sectionForm s c) (cut s c U) = formRank B (B.orthogonal U) := by
  have h : B.orthogonal U ⊓ s.g.ker = B.orthogonal U := by rw [zero_ker s, inf_top_eq]
  exact ⟨(c.finrank_homCut _).trans (congrArg (fun J : Space V ↦ finrank ℝ J) h),
    (c.formRank_homCut B _).trans (congrArg (formRank B) h)⟩

variable [FiniteDimensional ℝ V] {e d : ℕ}

/-- One-sided null test, including the untruncated actual form rank at the endpoint. -/
theorem oneSided_null_ranks (hs : B.IsSymm) (hn : B.Nondegenerate) (hd : finrank ℝ V = 2*d+2)
    (j : Y) (hj : finrank ℝ j.val = e+1) (hnull : Perp B j.val j.val) (he : 2 ≤ d-e) :
    finrank ℝ (cut s c j.val) = d+(d-e)+1 ∧
    formRank (sectionForm s c) (cut s c j.val) = 2*(d-e) ∧ 4 ≤ 2*(d-e) := by
  rw [(zero_cut_ranks s c j.val).1, (zero_cut_ranks s c j.val).2]
  exact PolarRanks28.oneSided_null_ranks hs hn hd hj (PolarRanks28.formRank_eq_zero_iff.mpr hnull) he

/-- One-sided nonflat test, including the rank-five bound even when `d-e=2`. -/
theorem oneSided_nonnull_ranks (hs : B.IsSymm) (hn : B.Nondegenerate) (hd : finrank ℝ V = 2*d+2)
    (j : Y) (hj : finrank ℝ j.val = e+2) (hnn : 3 ≤ formRank B j.val) (he : 2 ≤ d-e) :
    finrank ℝ (cut s c j.val) = d+(d-e) ∧
    2*(d-e)+1 ≤ formRank (sectionForm s c) (cut s c j.val) ∧ 5 ≤ 2*(d-e)+1 := by
  rw [(zero_cut_ranks s c j.val).1, (zero_cut_ranks s c j.val).2]
  exact PolarRanks28.oneSided_nonnull_ranks hs hn hd hj hnn he

end Zero
end Erdos1083.SplitHom2
