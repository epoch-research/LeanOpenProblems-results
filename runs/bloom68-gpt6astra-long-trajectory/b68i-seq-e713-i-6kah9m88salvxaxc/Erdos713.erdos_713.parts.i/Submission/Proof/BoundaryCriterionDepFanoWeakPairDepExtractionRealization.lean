import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionFrames
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionHoles

/-!
# The direct graph realization of a bad rectangle

All fifteen vertices and twenty-two incidences are exhibited. The two shores
are proved injective separately, and all 34 regular pairs are checked from the
actual frame/cell filters. No ordinary injectivity is asserted here.
-/
noncomputable section
namespace FanoExtraction
open BinaryPolarity LatinRepair
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {V : Type*} {G : SimpleGraph V} (F : Frame G)

/-- H2's labels are a,b,c,d,e,f,g,abd,ace,bcf,afg,beg,cdg,de,df. -/
def rectangleProjection (r r' c c' s t u A B C Z : V) : Fin 15 → V :=
  ![F.u,F.v,A,F.w,B,C,Z,F.ell,r,c,r',c',s,t,u]

variable {F} {r r' c c' s t u A B C Z : V}

lemma rectangle_map_adj
    (hA : F.Cell r c s A) (hB : F.Cell r c' t B)
    (hC : F.Cell r' c u C) (hZ : F.Cell r' c' s Z) :
    ∀ i j, H2.Adj i j → G.Adj (rectangleProjection F r r' c c' s t u A B C Z i)
      (rectangleProjection F r r' c c' s t u A B C Z j) := by
  let f := rectangleProjection F r r' c c' s t u A B C Z
  have hinc : ∀ i j, H2Inc i j → G.Adj (f i) (f j) := by
    intro i j h
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ |
      ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · rcases h with rfl | rfl | rfl
      · simpa [f,rectangleProjection] using F.property.u_inc.symm
      · simpa [f,rectangleProjection] using F.property.v_inc.symm
      · simpa [f,rectangleProjection] using F.property.w_inc.symm
    · rcases h with rfl | rfl | rfl
      · simpa [f,rectangleProjection] using hA.row.inc.symm
      · simpa [f,rectangleProjection] using hA.pr.symm
      · simpa [f,rectangleProjection] using hB.pr.symm
    · rcases h with rfl | rfl | rfl
      · simpa [f,rectangleProjection] using hA.col.inc.symm
      · simpa [f,rectangleProjection] using hA.pc.symm
      · simpa [f,rectangleProjection] using hC.pc.symm
    · rcases h with rfl | rfl | rfl
      · simpa [f,rectangleProjection] using hC.row.inc.symm
      · simpa [f,rectangleProjection] using hC.pr.symm
      · simpa [f,rectangleProjection] using hZ.pr.symm
    · rcases h with rfl | rfl | rfl
      · simpa [f,rectangleProjection] using hB.col.inc.symm
      · simpa [f,rectangleProjection] using hB.pc.symm
      · simpa [f,rectangleProjection] using hZ.pc.symm
    · rcases h with rfl | rfl | rfl
      · simpa [f,rectangleProjection] using hA.ps.symm
      · simpa [f,rectangleProjection] using hA.sym.inc.symm
      · simpa [f,rectangleProjection] using hZ.ps.symm
    · rcases h with rfl | rfl
      · simpa [f,rectangleProjection] using hB.sym.inc.symm
      · simpa [f,rectangleProjection] using hB.ps.symm
    · rcases h with rfl | rfl
      · simpa [f,rectangleProjection] using hC.sym.inc.symm
      · simpa [f,rectangleProjection] using hC.ps.symm
  intro i j h
  rcases h with h | h
  · exact hinc i j h
  · exact (hinc j i h).symm

lemma rectangle_point_inj
    (hA : F.Cell r c s A) (hB : F.Cell r c' t B)
    (hC : F.Cell r' c u C) (hZ : F.Cell r' c' s Z)
    (hr : r ≠ r') (hc : c ≠ c') :
    ∀ i j : Fin 15, i.val < 7 → j.val < 7 →
      rectangleProjection F r r' c c' s t u A B C Z i =
      rectangleProjection F r r' c c' s t u A B C Z j → i = j := by
  have huv := F.property.uv
  have huw := F.property.uw
  have hvw := F.property.vw
  have hAu := hA.ne_u
  have hAv := hA.ne_v
  have hAw := hA.ne_w
  have hBu := hB.ne_u
  have hBv := hB.ne_v
  have hBw := hB.ne_w
  have hCu := hC.ne_u
  have hCv := hC.ne_v
  have hCw := hC.ne_w
  have hZu := hZ.ne_u
  have hZv := hZ.ne_v
  have hZw := hZ.ne_w
  have hAB : A ≠ B := fun he => hc (hA.col_of_point_eq hB he)
  have hAC : A ≠ C := fun he => hr (hA.row_of_point_eq hC he)
  have hAZ : A ≠ Z := fun he => hr (hA.row_of_point_eq hZ he)
  have hBC : B ≠ C := fun he => hr (hB.row_of_point_eq hC he)
  have hBZ : B ≠ Z := fun he => hr (hB.row_of_point_eq hZ he)
  have hCZ : C ≠ Z := fun he => hc (hC.col_of_point_eq hZ he)
  intro i j hi hj he
  fin_cases i <;> fin_cases j <;>
    simp_all [rectangleProjection]

lemma rectangle_line_inj
    (hA : F.Cell r c s A) (hB : F.Cell r c' t B)
    (hC : F.Cell r' c u C) (_hZ : F.Cell r' c' s Z)
    (hr : r ≠ r') (hc : c ≠ c') (htu : t ≠ u) :
    ∀ i j : Fin 15, 7 ≤ i.val → 7 ≤ j.val →
      rectangleProjection F r r' c c' s t u A B C Z i =
      rectangleProjection F r r' c c' s t u A B C Z j → i = j := by
  have hst : s ≠ t := by
    intro he; subst t
    exact hc (hA.row_injective hB)
  have hsu : s ≠ u := by
    intro he; subst u
    exact hr (hA.col_injective hC)
  have hn_7_8 : F.ell ≠ r := hA.row.ne_ell.symm
  have hn_7_9 : F.ell ≠ c := hA.col.ne_ell.symm
  have hn_7_10 : F.ell ≠ r' := hC.row.ne_ell.symm
  have hn_7_11 : F.ell ≠ c' := hB.col.ne_ell.symm
  have hn_7_12 : F.ell ≠ s := hA.sym.ne_ell.symm
  have hn_7_13 : F.ell ≠ t := hB.sym.ne_ell.symm
  have hn_7_14 : F.ell ≠ u := hC.sym.ne_ell.symm
  have hn_8_9 : r ≠ c := F.pencil_ne F.property.u_inc F.property.v_inc F.property.uv hA.row hA.col
  have hn_8_11 : r ≠ c' := F.pencil_ne F.property.u_inc F.property.v_inc F.property.uv hA.row hB.col
  have hn_8_12 : r ≠ s := F.pencil_ne F.property.u_inc F.property.w_inc F.property.uw hA.row hA.sym
  have hn_8_13 : r ≠ t := F.pencil_ne F.property.u_inc F.property.w_inc F.property.uw hA.row hB.sym
  have hn_8_14 : r ≠ u := F.pencil_ne F.property.u_inc F.property.w_inc F.property.uw hA.row hC.sym
  have hn_9_10 : c ≠ r' := (F.pencil_ne F.property.u_inc F.property.v_inc F.property.uv hC.row hA.col).symm
  have hn_9_12 : c ≠ s := F.pencil_ne F.property.v_inc F.property.w_inc F.property.vw hA.col hA.sym
  have hn_9_13 : c ≠ t := F.pencil_ne F.property.v_inc F.property.w_inc F.property.vw hA.col hB.sym
  have hn_9_14 : c ≠ u := F.pencil_ne F.property.v_inc F.property.w_inc F.property.vw hA.col hC.sym
  have hn_10_11 : r' ≠ c' := F.pencil_ne F.property.u_inc F.property.v_inc F.property.uv hC.row hB.col
  have hn_10_12 : r' ≠ s := F.pencil_ne F.property.u_inc F.property.w_inc F.property.uw hC.row hA.sym
  have hn_10_13 : r' ≠ t := F.pencil_ne F.property.u_inc F.property.w_inc F.property.uw hC.row hB.sym
  have hn_10_14 : r' ≠ u := F.pencil_ne F.property.u_inc F.property.w_inc F.property.uw hC.row hC.sym
  have hn_11_12 : c' ≠ s := F.pencil_ne F.property.v_inc F.property.w_inc F.property.vw hB.col hA.sym
  have hn_11_13 : c' ≠ t := F.pencil_ne F.property.v_inc F.property.w_inc F.property.vw hB.col hB.sym
  have hn_11_14 : c' ≠ u := F.pencil_ne F.property.v_inc F.property.w_inc F.property.vw hB.col hC.sym
  intro i j hi hj he
  fin_cases i <;> fin_cases j <;>
    simp_all [rectangleProjection]

lemma rectangle_unique
    (hA : F.Cell r c s A) (hB : F.Cell r c' t B)
    (hC : F.Cell r' c u C) (hZ : F.Cell r' c' s Z) :
    ∀ i j, RegularPair i j →
      UniqueCommon G (rectangleProjection F r r' c c' s t u A B C Z i)
        (rectangleProjection F r r' c c' s t u A B C Z j) := by
  have hf : ∀ i j, (i,j) ∈ regularPairs →
      UniqueCommon G (rectangleProjection F r r' c c' s t u A B C Z i)
        (rectangleProjection F r r' c c' s t u A B C Z j) := by
    intro i j h
    simp only [regularPairs,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [rectangleProjection] using F.property.uv_one
    · simpa [rectangleProjection] using F.property.uw_one
    · simpa [rectangleProjection] using F.property.vw_one
    · simpa [rectangleProjection] using UniqueCommon.symm G hA.row.unique
    · simpa [rectangleProjection] using UniqueCommon.symm G hA.col.unique
    · simpa [rectangleProjection] using UniqueCommon.symm G hC.row.unique
    · simpa [rectangleProjection] using UniqueCommon.symm G hB.col.unique
    · simpa [rectangleProjection] using UniqueCommon.symm G hA.sym.unique
    · simpa [rectangleProjection] using UniqueCommon.symm G hB.sym.unique
    · simpa [rectangleProjection] using UniqueCommon.symm G hC.sym.unique
    · simpa [rectangleProjection] using UniqueCommon.symm G hA.pu
    · simpa [rectangleProjection] using UniqueCommon.symm G hB.pu
    · simpa [rectangleProjection] using UniqueCommon.symm G hC.pu
    · simpa [rectangleProjection] using UniqueCommon.symm G hZ.pu
    · simpa [rectangleProjection] using UniqueCommon.symm G hA.pv
    · simpa [rectangleProjection] using UniqueCommon.symm G hB.pv
    · simpa [rectangleProjection] using UniqueCommon.symm G hC.pv
    · simpa [rectangleProjection] using UniqueCommon.symm G hZ.pv
    · simpa [rectangleProjection] using hA.pw
    · simpa [rectangleProjection] using UniqueCommon.symm G hB.pw
    · simpa [rectangleProjection] using UniqueCommon.symm G hC.pw
    · simpa [rectangleProjection] using UniqueCommon.symm G hZ.pw
    · simpa [rectangleProjection] using hA.rc
    · simpa [rectangleProjection] using hA.rs
    · simpa [rectangleProjection] using hA.cs
    · simpa [rectangleProjection] using hB.rc
    · simpa [rectangleProjection] using hB.rs
    · simpa [rectangleProjection] using hB.cs
    · simpa [rectangleProjection] using UniqueCommon.symm G hC.rc
    · simpa [rectangleProjection] using hC.rs
    · simpa [rectangleProjection] using hC.cs
    · simpa [rectangleProjection] using hZ.rc
    · simpa [rectangleProjection] using hZ.rs
    · simpa [rectangleProjection] using hZ.cs
  intro i j h
  rcases h with h | h
  · exact hf i j h
  · exact UniqueCommon.symm G (hf j i h)

/-- Fully proved regularity of the direct H2 projection from four bad cells. -/
theorem rectangle_isRegular
    (hA : F.Cell r c s A) (hB : F.Cell r c' t B)
    (hC : F.Cell r' c u C) (hZ : F.Cell r' c' s Z)
    (hr : r ≠ r') (hc : c ≠ c') (htu : t ≠ u) :
    IsRegular G (rectangleProjection F r r' c c' s t u A B C Z) where
  map_adj := rectangle_map_adj hA hB hC hZ
  point_inj := rectangle_point_inj hA hB hC hZ hr hc
  line_inj := rectangle_line_inj hA hB hC hZ hr hc htu
  unique := rectangle_unique hA hB hC hZ

/-- The output lift recovers the frame and all four row/column objects. -/
theorem exists_regular_from_bad (h : F.table.Bad r r' c c') :
    ∃ f : RegularLift G, f.val 0 = F.u ∧ f.val 1 = F.v ∧ f.val 3 = F.w ∧
      f.val 7 = F.ell ∧ f.val 8 = r ∧ f.val 10 = r' ∧ f.val 9 = c ∧ f.val 11 = c' := by
  have hd := Optional.bad_distinct F.table h
  obtain ⟨s,t,u,ha,hz,hb,hc,htu⟩ := h
  obtain ⟨A,hA⟩ := (F.table_some _ _ _).mp ha
  obtain ⟨Z,hZ⟩ := (F.table_some _ _ _).mp hz
  obtain ⟨B,hB⟩ := (F.table_some _ _ _).mp hb
  obtain ⟨C,hC⟩ := (F.table_some _ _ _).mp hc
  refine ⟨⟨rectangleProjection F r r' c c' s t u A B C Z,
    rectangle_isRegular hA hB hC hZ hd.1 hd.2 htu⟩, ?_⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end FanoExtraction
