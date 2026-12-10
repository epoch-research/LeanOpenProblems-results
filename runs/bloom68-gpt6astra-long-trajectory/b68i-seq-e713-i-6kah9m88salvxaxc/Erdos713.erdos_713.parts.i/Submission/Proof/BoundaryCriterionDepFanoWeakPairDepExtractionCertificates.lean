import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionBasic

/-!
# All 34 ordinary projection-collision recovery certificates

Generated from the fresh (not the old) independent R14 exposure chains.
All finite facts are reduced with `decide`; all U-steps invoke `recover`, which
uses the host graph's actual local common-neighbor uniqueness. Free labels
are genuine coordinates. The two neighbor cases are kept distinct.
-/
noncomputable section
namespace FanoExtraction
open BinaryPolarity
variable {V : Type*} (G : SimpleGraph V)
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-- Collision a = bcf; 3 free coordinates. -/
lemma recovery_00 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 0 = f 9) (hgc : g 0 = g 9)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_13 : f 13 = g 13)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_0
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_0
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 13) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨13, 3, by decide, by decide, by decide⟩) h_7 h_13
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 13) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨13, 4, by decide, by decide, by decide⟩) h_8 h_13
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 4) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_0
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact hfc.symm.trans (h_0.trans hgc)
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision a = beg; 3 free coordinates. -/
lemma recovery_01 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 0 = f 11) (hgc : g 0 = g 11)
    (h_1 : f 1 = g 1)
    (h_12 : f 12 = g 12)
    (h_4 : f 4 = g 4)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 1) (y := 4) (z := 0)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_7 : f 7 = g 7 := recover G hf hg (x := 0) (y := 1) (z := 7)
    hfc hgc (by decide) (by exact ⟨0, 7, by decide, by decide, by decide⟩)
    (by exact ⟨1, 7, by decide, by decide, by decide⟩) h_0 h_1
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 4) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨4, 8, by decide, by decide, by decide⟩) h_0 h_4
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_8 h_12
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_12
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_0 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact hfc.symm.trans (h_0.trans hgc)
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision a = cdg; 3 free coordinates. -/
lemma recovery_02 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 0 = f 12) (hgc : g 0 = g 12)
    (h_7 : f 7 = g 7)
    (h_9 : f 9 = g 9)
    (h_10 : f 10 = g 10)
    : f = g := by
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 10) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨10, 0, by decide, by decide, by decide⟩) h_7 h_10
  have h_2 : f 2 = g 2 := recover G hf hg (x := 9) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨9, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_9 h_0
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_0
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_10 h_0
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 2) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨2, 8, by decide, by decide, by decide⟩) h_0 h_2
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact hfc.symm.trans (h_0.trans hgc)
  · exact h_13
  · exact h_14

/-- Collision a = de; 3 free coordinates. -/
lemma recovery_03 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 0 = f 13) (hgc : g 0 = g 13)
    (h_7 : f 7 = g 7)
    (h_9 : f 9 = g 9)
    (h_8 : f 8 = g 8)
    : f = g := by
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_9
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 13) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨13, 3, by decide, by decide, by decide⟩) h_7 h_0
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 13) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨13, 4, by decide, by decide, by decide⟩) h_8 h_0
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 4) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact hfc.symm.trans (h_0.trans hgc)
  · exact h_14

/-- Collision a = df; 3 free coordinates. -/
lemma recovery_04 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 0 = f 14) (hgc : g 0 = g 14)
    (h_7 : f 7 = g 7)
    (h_9 : f 9 = g 9)
    (h_8 : f 8 = g 8)
    : f = g := by
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_9
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 14) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨14, 3, by decide, by decide, by decide⟩) h_7 h_0
  have h_5 : f 5 = g 5 := recover G hf hg (x := 9) (y := 14) (z := 5)
    hfc hgc (by decide) (by exact ⟨9, 5, by decide, by decide, by decide⟩)
    (by exact ⟨14, 5, by decide, by decide, by decide⟩) h_9 h_0
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 5) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨5, 10, by decide, by decide, by decide⟩) h_0 h_5
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_10 h_12
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact hfc.symm.trans (h_0.trans hgc)

/-- Collision b = ace; 3 free coordinates. -/
lemma recovery_05 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 1 = f 8) (hgc : g 1 = g 8)
    (h_0 : f 0 = g 0)
    (h_2 : f 2 = g 2)
    (h_13 : f 13 = g 13)
    : f = g := by
  have h_1 : f 1 = g 1 := recover G hf hg (x := 0) (y := 2) (z := 1)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨2, 8, by decide, by decide, by decide⟩) h_0 h_2
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_7 : f 7 = g 7 := recover G hf hg (x := 0) (y := 1) (z := 7)
    hfc hgc (by decide) (by exact ⟨0, 7, by decide, by decide, by decide⟩)
    (by exact ⟨1, 7, by decide, by decide, by decide⟩) h_0 h_1
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 13) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨13, 3, by decide, by decide, by decide⟩) h_7 h_13
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 13) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨13, 4, by decide, by decide, by decide⟩) h_1 h_13
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 4) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact hfc.symm.trans (h_1.trans hgc)
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision b = afg; 3 free coordinates. -/
lemma recovery_06 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 1 = f 10) (hgc : g 1 = g 10)
    (h_0 : f 0 = g 0)
    (h_12 : f 12 = g 12)
    (h_5 : f 5 = g 5)
    : f = g := by
  have h_1 : f 1 = g 1 := recover G hf hg (x := 0) (y := 5) (z := 1)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨5, 10, by decide, by decide, by decide⟩) h_0 h_5
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 5) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨5, 9, by decide, by decide, by decide⟩) h_1 h_5
  have h_2 : f 2 = g 2 := recover G hf hg (x := 9) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨9, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_9 h_12
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_1 h_12
  have h_7 : f 7 = g 7 := recover G hf hg (x := 0) (y := 1) (z := 7)
    hfc hgc (by decide) (by exact ⟨0, 7, by decide, by decide, by decide⟩)
    (by exact ⟨1, 7, by decide, by decide, by decide⟩) h_0 h_1
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 2) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨2, 8, by decide, by decide, by decide⟩) h_0 h_2
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_12
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact hfc.symm.trans (h_1.trans hgc)
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision b = cdg; 3 free coordinates. -/
lemma recovery_07 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 1 = f 12) (hgc : g 1 = g 12)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_11 : f 11 = g 11)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 11) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨11, 1, by decide, by decide, by decide⟩) h_7 h_11
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_8 h_1
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_1
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_1
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact hfc.symm.trans (h_1.trans hgc)
  · exact h_13
  · exact h_14

/-- Collision b = de; 3 free coordinates. -/
lemma recovery_08 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 1 = f 13) (hgc : g 1 = g 13)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_9 : f 9 = g 9)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_9
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 13) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨13, 3, by decide, by decide, by decide⟩) h_7 h_1
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 13) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨13, 4, by decide, by decide, by decide⟩) h_8 h_1
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 4) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact hfc.symm.trans (h_1.trans hgc)
  · exact h_14

/-- Collision b = df; 3 free coordinates. -/
lemma recovery_09 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 1 = f 14) (hgc : g 1 = g 14)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_9 : f 9 = g 9)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_9
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 14) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨14, 3, by decide, by decide, by decide⟩) h_7 h_1
  have h_5 : f 5 = g 5 := recover G hf hg (x := 9) (y := 14) (z := 5)
    hfc hgc (by decide) (by exact ⟨9, 5, by decide, by decide, by decide⟩)
    (by exact ⟨14, 5, by decide, by decide, by decide⟩) h_9 h_1
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 5) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨5, 10, by decide, by decide, by decide⟩) h_0 h_5
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_10 h_12
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact hfc.symm.trans (h_1.trans hgc)

/-- Collision c = abd; 3 free coordinates. -/
lemma recovery_10 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 2 = f 7) (hgc : g 2 = g 7)
    (h_10 : f 10 = g 10)
    (h_1 : f 1 = g 1)
    (h_3 : f 3 = g 3)
    : f = g := by
  have h_2 : f 2 = g 2 := recover G hf hg (x := 1) (y := 3) (z := 2)
    hfc hgc (by decide) (by exact ⟨1, 7, by decide, by decide, by decide⟩)
    (by exact ⟨3, 7, by decide, by decide, by decide⟩) h_1 h_3
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_10 h_12
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 10) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨10, 0, by decide, by decide, by decide⟩) h_2 h_10
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 2) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨2, 8, by decide, by decide, by decide⟩) h_0 h_2
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact hfc.symm.trans (h_2.trans hgc)
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision c = afg; 3 free coordinates. -/
lemma recovery_11 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 2 = f 10) (hgc : g 2 = g 10)
    (h_7 : f 7 = g 7)
    (h_9 : f 9 = g 9)
    (h_12 : f 12 = g 12)
    : f = g := by
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_2 : f 2 = g 2 := recover G hf hg (x := 9) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨9, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_9 h_12
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_12
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_2 h_9
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_2 h_12
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 10) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨10, 0, by decide, by decide, by decide⟩) h_7 h_2
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 2) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨2, 8, by decide, by decide, by decide⟩) h_0 h_2
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact hfc.symm.trans (h_2.trans hgc)
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision c = beg; 3 free coordinates. -/
lemma recovery_12 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 2 = f 11) (hgc : g 2 = g 11)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_12 : f 12 = g 12)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_8 h_12
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_12
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_2
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_2 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 11) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨11, 1, by decide, by decide, by decide⟩) h_7 h_2
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact hfc.symm.trans (h_2.trans hgc)
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision c = de; 3 free coordinates. -/
lemma recovery_13 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 2 = f 13) (hgc : g 2 = g 13)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_9 : f 9 = g 9)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_9
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 13) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨13, 3, by decide, by decide, by decide⟩) h_7 h_2
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 13) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨13, 4, by decide, by decide, by decide⟩) h_8 h_2
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 4) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact hfc.symm.trans (h_2.trans hgc)
  · exact h_14

/-- Collision c = df; 3 free coordinates. -/
lemma recovery_14 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 2 = f 14) (hgc : g 2 = g 14)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_9 : f 9 = g 9)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_9
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 14) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨14, 3, by decide, by decide, by decide⟩) h_7 h_2
  have h_5 : f 5 = g 5 := recover G hf hg (x := 9) (y := 14) (z := 5)
    hfc hgc (by decide) (by exact ⟨9, 5, by decide, by decide, by decide⟩)
    (by exact ⟨14, 5, by decide, by decide, by decide⟩) h_9 h_2
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 5) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨5, 10, by decide, by decide, by decide⟩) h_0 h_5
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_10 h_12
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact hfc.symm.trans (h_2.trans hgc)

/-- Collision d = ace; 3 free coordinates. -/
lemma recovery_15 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 3 = f 8) (hgc : g 3 = g 8)
    (h_0 : f 0 = g 0)
    (h_9 : f 9 = g 9)
    (h_4 : f 4 = g 4)
    : f = g := by
  have h_3 : f 3 = g 3 := recover G hf hg (x := 0) (y := 4) (z := 3)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨4, 8, by decide, by decide, by decide⟩) h_0 h_4
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_7 : f 7 = g 7 := recover G hf hg (x := 0) (y := 3) (z := 7)
    hfc hgc (by decide) (by exact ⟨0, 7, by decide, by decide, by decide⟩)
    (by exact ⟨3, 7, by decide, by decide, by decide⟩) h_0 h_3
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 4) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_3 h_9
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact hfc.symm.trans (h_3.trans hgc)
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision d = bcf; 3 free coordinates. -/
lemma recovery_16 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 3 = f 9) (hgc : g 3 = g 9)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_13 : f 13 = g 13)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 13) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨13, 3, by decide, by decide, by decide⟩) h_7 h_13
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 13) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨13, 4, by decide, by decide, by decide⟩) h_8 h_13
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_3
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 4) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_3
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_3
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact hfc.symm.trans (h_3.trans hgc)
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision d = afg; 3 free coordinates. -/
lemma recovery_17 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 3 = f 10) (hgc : g 3 = g 10)
    (h_0 : f 0 = g 0)
    (h_9 : f 9 = g 9)
    (h_6 : f 6 = g 6)
    : f = g := by
  have h_3 : f 3 = g 3 := recover G hf hg (x := 0) (y := 6) (z := 3)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_3 h_9
  have h_7 : f 7 = g 7 := recover G hf hg (x := 0) (y := 3) (z := 7)
    hfc hgc (by decide) (by exact ⟨0, 7, by decide, by decide, by decide⟩)
    (by exact ⟨3, 7, by decide, by decide, by decide⟩) h_0 h_3
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_12 : f 12 = g 12 := recover G hf hg (x := 3) (y := 6) (z := 12)
    hfc hgc (by decide) (by exact ⟨3, 12, by decide, by decide, by decide⟩)
    (by exact ⟨6, 12, by decide, by decide, by decide⟩) h_3 h_6
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  have h_2 : f 2 = g 2 := recover G hf hg (x := 9) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨9, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_9 h_12
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 2) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨2, 8, by decide, by decide, by decide⟩) h_0 h_2
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact hfc.symm.trans (h_3.trans hgc)
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision d = beg; 3 free coordinates. -/
lemma recovery_18 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 3 = f 11) (hgc : g 3 = g 11)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_12 : f 12 = g 12)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_8 h_12
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_12
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_3 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 11) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨11, 1, by decide, by decide, by decide⟩) h_7 h_3
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact hfc.symm.trans (h_3.trans hgc)
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision e = abd; 3 free coordinates. -/
lemma recovery_19 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 4 = f 7) (hgc : g 4 = g 7)
    (h_10 : f 10 = g 10)
    (h_1 : f 1 = g 1)
    (h_3 : f 3 = g 3)
    : f = g := by
  have h_4 : f 4 = g 4 := recover G hf hg (x := 1) (y := 3) (z := 4)
    hfc hgc (by decide) (by exact ⟨1, 7, by decide, by decide, by decide⟩)
    (by exact ⟨3, 7, by decide, by decide, by decide⟩) h_1 h_3
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 10) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨10, 0, by decide, by decide, by decide⟩) h_4 h_10
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 4) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨4, 8, by decide, by decide, by decide⟩) h_0 h_4
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 4) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 11) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨11, 6, by decide, by decide, by decide⟩) h_10 h_11
  have h_12 : f 12 = g 12 := recover G hf hg (x := 3) (y := 6) (z := 12)
    hfc hgc (by decide) (by exact ⟨3, 12, by decide, by decide, by decide⟩)
    (by exact ⟨6, 12, by decide, by decide, by decide⟩) h_3 h_6
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_8 h_12
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact hfc.symm.trans (h_4.trans hgc)
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision e = bcf; 3 free coordinates. -/
lemma recovery_20 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 4 = f 9) (hgc : g 4 = g 9)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_13 : f 13 = g 13)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 13) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨13, 3, by decide, by decide, by decide⟩) h_7 h_13
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 13) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨13, 4, by decide, by decide, by decide⟩) h_8 h_13
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_4
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 4) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_4
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_12
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_4
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact hfc.symm.trans (h_4.trans hgc)
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision e = afg; 3 free coordinates. -/
lemma recovery_21 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 4 = f 10) (hgc : g 4 = g 10)
    (h_7 : f 7 = g 7)
    (h_11 : f 11 = g 11)
    (h_13 : f 13 = g 13)
    : f = g := by
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 11) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨11, 1, by decide, by decide, by decide⟩) h_7 h_11
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 13) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨13, 3, by decide, by decide, by decide⟩) h_7 h_13
  have h_4 : f 4 = g 4 := recover G hf hg (x := 11) (y := 13) (z := 4)
    hfc hgc (by decide) (by exact ⟨11, 4, by decide, by decide, by decide⟩)
    (by exact ⟨13, 4, by decide, by decide, by decide⟩) h_11 h_13
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 11) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨11, 6, by decide, by decide, by decide⟩) h_4 h_11
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 10) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨10, 0, by decide, by decide, by decide⟩) h_7 h_4
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 4) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨4, 8, by decide, by decide, by decide⟩) h_0 h_4
  have h_12 : f 12 = g 12 := recover G hf hg (x := 3) (y := 6) (z := 12)
    hfc hgc (by decide) (by exact ⟨3, 12, by decide, by decide, by decide⟩)
    (by exact ⟨6, 12, by decide, by decide, by decide⟩) h_3 h_6
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_8 h_12
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_4 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact hfc.symm.trans (h_4.trans hgc)
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision e = cdg; 3 free coordinates. -/
lemma recovery_22 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 4 = f 12) (hgc : g 4 = g 12)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_11 : f 11 = g 11)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 11) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨11, 1, by decide, by decide, by decide⟩) h_7 h_11
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_4
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_8 h_4
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_4
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact hfc.symm.trans (h_4.trans hgc)
  · exact h_13
  · exact h_14

/-- Collision e = df; 3 free coordinates, one neighbor coordinate. -/
lemma recovery_23 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 4 = f 14) (hgc : g 4 = g 14)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_11 : f 11 = g 11)
    (h_10 : f 10 = g 10)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 11) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨11, 1, by decide, by decide, by decide⟩) h_7 h_11
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 14) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨14, 5, by decide, by decide, by decide⟩) h_10 h_4
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 11) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨11, 6, by decide, by decide, by decide⟩) h_10 h_11
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 5) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨5, 9, by decide, by decide, by decide⟩) h_1 h_5
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_9
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 14) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨14, 3, by decide, by decide, by decide⟩) h_7 h_4
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact hfc.symm.trans (h_4.trans hgc)

/-- Collision f = abd; 3 free coordinates. -/
lemma recovery_24 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 5 = f 7) (hgc : g 5 = g 7)
    (h_8 : f 8 = g 8)
    (h_1 : f 1 = g 1)
    (h_3 : f 3 = g 3)
    : f = g := by
  have h_5 : f 5 = g 5 := recover G hf hg (x := 1) (y := 3) (z := 5)
    hfc hgc (by decide) (by exact ⟨1, 7, by decide, by decide, by decide⟩)
    (by exact ⟨3, 7, by decide, by decide, by decide⟩) h_1 h_3
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_5 h_8
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 5) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨5, 10, by decide, by decide, by decide⟩) h_0 h_5
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 5) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨5, 9, by decide, by decide, by decide⟩) h_1 h_5
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_9
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_10 h_12
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact hfc.symm.trans (h_5.trans hgc)
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision f = ace; 3 free coordinates. -/
lemma recovery_25 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 5 = f 8) (hgc : g 5 = g 8)
    (h_7 : f 7 = g 7)
    (h_9 : f 9 = g 9)
    (h_14 : f 14 = g 14)
    : f = g := by
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 14) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨14, 3, by decide, by decide, by decide⟩) h_7 h_14
  have h_5 : f 5 = g 5 := recover G hf hg (x := 9) (y := 14) (z := 5)
    hfc hgc (by decide) (by exact ⟨9, 5, by decide, by decide, by decide⟩)
    (by exact ⟨14, 5, by decide, by decide, by decide⟩) h_9 h_14
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_5
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 5) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨5, 10, by decide, by decide, by decide⟩) h_0 h_5
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_5 h_9
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_10 h_12
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_5 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact hfc.symm.trans (h_5.trans hgc)
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision f = beg; 3 free coordinates. -/
lemma recovery_26 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 5 = f 11) (hgc : g 5 = g 11)
    (h_7 : f 7 = g 7)
    (h_10 : f 10 = g 10)
    (h_14 : f 14 = g 14)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 10) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨10, 0, by decide, by decide, by decide⟩) h_7 h_10
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 14) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨14, 3, by decide, by decide, by decide⟩) h_7 h_14
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 14) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨14, 5, by decide, by decide, by decide⟩) h_10 h_14
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 11) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨11, 6, by decide, by decide, by decide⟩) h_10 h_5
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 11) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨11, 1, by decide, by decide, by decide⟩) h_7 h_5
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 5) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨5, 9, by decide, by decide, by decide⟩) h_1 h_5
  have h_12 : f 12 = g 12 := recover G hf hg (x := 3) (y := 6) (z := 12)
    hfc hgc (by decide) (by exact ⟨3, 12, by decide, by decide, by decide⟩)
    (by exact ⟨6, 12, by decide, by decide, by decide⟩) h_3 h_6
  have h_2 : f 2 = g 2 := recover G hf hg (x := 9) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨9, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_9 h_12
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 2) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨2, 8, by decide, by decide, by decide⟩) h_0 h_2
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_5
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact hfc.symm.trans (h_5.trans hgc)
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision f = cdg; 3 free coordinates. -/
lemma recovery_27 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 5 = f 12) (hgc : g 5 = g 12)
    (h_7 : f 7 = g 7)
    (h_10 : f 10 = g 10)
    (h_9 : f 9 = g 9)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 10) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨10, 0, by decide, by decide, by decide⟩) h_7 h_10
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_10 h_5
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_2 : f 2 = g 2 := recover G hf hg (x := 9) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨9, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_9 h_5
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_5
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 2) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨2, 8, by decide, by decide, by decide⟩) h_0 h_2
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact hfc.symm.trans (h_5.trans hgc)
  · exact h_13
  · exact h_14

/-- Collision f = de; 3 free coordinates, one neighbor coordinate. -/
lemma recovery_28 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 5 = f 13) (hgc : g 5 = g 13)
    (h_7 : f 7 = g 7)
    (h_8 : f 8 = g 8)
    (h_9 : f 9 = g 9)
    (h_10 : f 10 = g 10)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_8
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_9
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 9) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨9, 2, by decide, by decide, by decide⟩) h_8 h_9
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 13) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨13, 3, by decide, by decide, by decide⟩) h_7 h_5
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 13) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨13, 4, by decide, by decide, by decide⟩) h_8 h_5
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 4) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨4, 11, by decide, by decide, by decide⟩) h_1 h_4
  have h_12 : f 12 = g 12 := recover G hf hg (x := 2) (y := 3) (z := 12)
    hfc hgc (by decide) (by exact ⟨2, 12, by decide, by decide, by decide⟩)
    (by exact ⟨3, 12, by decide, by decide, by decide⟩) h_2 h_3
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 11) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨11, 6, by decide, by decide, by decide⟩) h_10 h_11
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact hfc.symm.trans (h_5.trans hgc)
  · exact h_14

/-- Collision g = abd; 3 free coordinates. -/
lemma recovery_29 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 6 = f 7) (hgc : g 6 = g 7)
    (h_8 : f 8 = g 8)
    (h_1 : f 1 = g 1)
    (h_3 : f 3 = g 3)
    : f = g := by
  have h_6 : f 6 = g 6 := recover G hf hg (x := 1) (y := 3) (z := 6)
    hfc hgc (by decide) (by exact ⟨1, 7, by decide, by decide, by decide⟩)
    (by exact ⟨3, 7, by decide, by decide, by decide⟩) h_1 h_3
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_6 h_8
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_12 : f 12 = g 12 := recover G hf hg (x := 3) (y := 6) (z := 12)
    hfc hgc (by decide) (by exact ⟨3, 12, by decide, by decide, by decide⟩)
    (by exact ⟨6, 12, by decide, by decide, by decide⟩) h_3 h_6
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_8 h_12
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact hfc.symm.trans (h_6.trans hgc)
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision g = ace; 3 free coordinates. -/
lemma recovery_30 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 6 = f 8) (hgc : g 6 = g 8)
    (h_7 : f 7 = g 7)
    (h_11 : f 11 = g 11)
    (h_12 : f 12 = g 12)
    : f = g := by
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 11) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨11, 1, by decide, by decide, by decide⟩) h_7 h_11
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_12
  have h_6 : f 6 = g 6 := recover G hf hg (x := 11) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨11, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_11 h_12
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 8) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨8, 0, by decide, by decide, by decide⟩) h_7 h_6
  have h_10 : f 10 = g 10 := recover G hf hg (x := 0) (y := 6) (z := 10)
    hfc hgc (by decide) (by exact ⟨0, 10, by decide, by decide, by decide⟩)
    (by exact ⟨6, 10, by decide, by decide, by decide⟩) h_0 h_6
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_6 h_12
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_6 h_11
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact hfc.symm.trans (h_6.trans hgc)
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision g = bcf; 3 free coordinates. -/
lemma recovery_31 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 6 = f 9) (hgc : g 6 = g 9)
    (h_7 : f 7 = g 7)
    (h_10 : f 10 = g 10)
    (h_12 : f 12 = g 12)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 10) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨10, 0, by decide, by decide, by decide⟩) h_7 h_10
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 12) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨12, 3, by decide, by decide, by decide⟩) h_7 h_12
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 12) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨12, 6, by decide, by decide, by decide⟩) h_10 h_12
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 9) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨9, 1, by decide, by decide, by decide⟩) h_7 h_6
  have h_11 : f 11 = g 11 := recover G hf hg (x := 1) (y := 6) (z := 11)
    hfc hgc (by decide) (by exact ⟨1, 11, by decide, by decide, by decide⟩)
    (by exact ⟨6, 11, by decide, by decide, by decide⟩) h_1 h_6
  have h_2 : f 2 = g 2 := recover G hf hg (x := 9) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨9, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_6 h_12
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_6
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 2) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨2, 8, by decide, by decide, by decide⟩) h_0 h_2
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact hfc.symm.trans (h_6.trans hgc)
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14

/-- Collision g = de; 3 free coordinates. -/
lemma recovery_32 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 6 = f 13) (hgc : g 6 = g 13)
    (h_7 : f 7 = g 7)
    (h_10 : f 10 = g 10)
    (h_11 : f 11 = g 11)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 10) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨10, 0, by decide, by decide, by decide⟩) h_7 h_10
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 11) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨11, 1, by decide, by decide, by decide⟩) h_7 h_11
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 11) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨11, 6, by decide, by decide, by decide⟩) h_10 h_11
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 13) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨13, 3, by decide, by decide, by decide⟩) h_7 h_6
  have h_4 : f 4 = g 4 := recover G hf hg (x := 11) (y := 13) (z := 4)
    hfc hgc (by decide) (by exact ⟨11, 4, by decide, by decide, by decide⟩)
    (by exact ⟨13, 4, by decide, by decide, by decide⟩) h_11 h_6
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 4) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨4, 8, by decide, by decide, by decide⟩) h_0 h_4
  have h_12 : f 12 = g 12 := recover G hf hg (x := 3) (y := 6) (z := 12)
    hfc hgc (by decide) (by exact ⟨3, 12, by decide, by decide, by decide⟩)
    (by exact ⟨6, 12, by decide, by decide, by decide⟩) h_3 h_6
  have h_2 : f 2 = g 2 := recover G hf hg (x := 8) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨8, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_8 h_12
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 2) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨2, 9, by decide, by decide, by decide⟩) h_1 h_2
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 9) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨9, 5, by decide, by decide, by decide⟩) h_10 h_9
  have h_14 : f 14 = g 14 := recover G hf hg (x := 3) (y := 5) (z := 14)
    hfc hgc (by decide) (by exact ⟨3, 14, by decide, by decide, by decide⟩)
    (by exact ⟨5, 14, by decide, by decide, by decide⟩) h_3 h_5
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact hfc.symm.trans (h_6.trans hgc)
  · exact h_14

/-- Collision g = df; 3 free coordinates. -/
lemma recovery_33 {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (hfc : f 6 = f 14) (hgc : g 6 = g 14)
    (h_7 : f 7 = g 7)
    (h_10 : f 10 = g 10)
    (h_11 : f 11 = g 11)
    : f = g := by
  have h_0 : f 0 = g 0 := recover G hf hg (x := 7) (y := 10) (z := 0)
    hfc hgc (by decide) (by exact ⟨7, 0, by decide, by decide, by decide⟩)
    (by exact ⟨10, 0, by decide, by decide, by decide⟩) h_7 h_10
  have h_1 : f 1 = g 1 := recover G hf hg (x := 7) (y := 11) (z := 1)
    hfc hgc (by decide) (by exact ⟨7, 1, by decide, by decide, by decide⟩)
    (by exact ⟨11, 1, by decide, by decide, by decide⟩) h_7 h_11
  have h_6 : f 6 = g 6 := recover G hf hg (x := 10) (y := 11) (z := 6)
    hfc hgc (by decide) (by exact ⟨10, 6, by decide, by decide, by decide⟩)
    (by exact ⟨11, 6, by decide, by decide, by decide⟩) h_10 h_11
  have h_3 : f 3 = g 3 := recover G hf hg (x := 7) (y := 14) (z := 3)
    hfc hgc (by decide) (by exact ⟨7, 3, by decide, by decide, by decide⟩)
    (by exact ⟨14, 3, by decide, by decide, by decide⟩) h_7 h_6
  have h_5 : f 5 = g 5 := recover G hf hg (x := 10) (y := 14) (z := 5)
    hfc hgc (by decide) (by exact ⟨10, 5, by decide, by decide, by decide⟩)
    (by exact ⟨14, 5, by decide, by decide, by decide⟩) h_10 h_6
  have h_9 : f 9 = g 9 := recover G hf hg (x := 1) (y := 5) (z := 9)
    hfc hgc (by decide) (by exact ⟨1, 9, by decide, by decide, by decide⟩)
    (by exact ⟨5, 9, by decide, by decide, by decide⟩) h_1 h_5
  have h_12 : f 12 = g 12 := recover G hf hg (x := 3) (y := 6) (z := 12)
    hfc hgc (by decide) (by exact ⟨3, 12, by decide, by decide, by decide⟩)
    (by exact ⟨6, 12, by decide, by decide, by decide⟩) h_3 h_6
  have h_2 : f 2 = g 2 := recover G hf hg (x := 9) (y := 12) (z := 2)
    hfc hgc (by decide) (by exact ⟨9, 2, by decide, by decide, by decide⟩)
    (by exact ⟨12, 2, by decide, by decide, by decide⟩) h_9 h_12
  have h_8 : f 8 = g 8 := recover G hf hg (x := 0) (y := 2) (z := 8)
    hfc hgc (by decide) (by exact ⟨0, 8, by decide, by decide, by decide⟩)
    (by exact ⟨2, 8, by decide, by decide, by decide⟩) h_0 h_2
  have h_4 : f 4 = g 4 := recover G hf hg (x := 8) (y := 11) (z := 4)
    hfc hgc (by decide) (by exact ⟨8, 4, by decide, by decide, by decide⟩)
    (by exact ⟨11, 4, by decide, by decide, by decide⟩) h_8 h_11
  have h_13 : f 13 = g 13 := recover G hf hg (x := 3) (y := 4) (z := 13)
    hfc hgc (by decide) (by exact ⟨3, 13, by decide, by decide, by decide⟩)
    (by exact ⟨4, 13, by decide, by decide, by decide⟩) h_3 h_4
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact hfc.symm.trans (h_6.trans hgc)

/-- Every nonincident point-line equality, in the certificate order. -/
def collisionPair : Fin 34 → Fin 15 × Fin 15 :=
  ![(0,9), (0,11), (0,12), (0,13), (0,14), (1,8), (1,10), (1,12), (1,13), (1,14), (2,7), (2,10), (2,11), (2,13), (2,14), (3,8), (3,9), (3,10), (3,11), (4,7), (4,9), (4,10), (4,12), (4,14), (5,7), (5,8), (5,11), (5,12), (5,13), (6,7), (6,8), (6,9), (6,13), (6,14)]

lemma collisionPair_spec :
    ∀ k, (collisionPair k).1.val < 7 ∧ 7 ≤ (collisionPair k).2.val ∧
      ¬ H2.Adj (collisionPair k).1 (collisionPair k).2 := by decide

lemma collisionPair_injective : Function.Injective collisionPair := by decide

/-- This computation verifies completeness, not merely validity of listed rows. -/
lemma collisionPair_complete :
    ∀ p l : Fin 15, p.val < 7 → 7 ≤ l.val → ¬ H2.Adj p l →
      ∃ k, collisionPair k = (p,l) := by decide

end FanoExtraction
