import Submission.CertDataExtra
import Submission.ApproxRoot

/-! Integer dyadic centers and a dyadic inverse matrix certify all hypotheses of `square_root`. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace E97Num
open E97Cert ApproxRoot Matrix
abbrev I := Fin 56
def qa : Matrix I I ℚ := fun i j ↦ (H i j : ℚ)
def qb : Matrix I I ℚ := fun i j ↦ (L i j : ℚ)
def qK : Matrix I I ℚ := fun i j ↦ (U i j : ℚ) / 2 ^ 120
def qJ : Matrix I I ℚ := fun i j ↦ (IJ i j : ℚ) / 2 ^ 96
def qc : I → ℚ := fun i ↦ (C i : ℚ) / 2 ^ 96
def qF : I → ℚ := fun i ↦ (IF i : ℚ) / 2 ^ 192

def good (i : I) : Prop := (∑ j, |qa i j|) ≤ 6 ∧ (∑ j, |qb i j|) ≤ 6 ∧
   (∑ j, |qK i j|) ≤ (2:ℚ)^37 ∧ (∑ j, |(1 - qK * qJ) i j|) ≤ (1:ℚ)/4 ∧
   |(qK *ᵥ qF) i| ≤ (1:ℚ)/2^48/2 ∧ qF i = residual qa qb qc i ∧
   ∀ j, qJ i j = jac qa qb qc i j
instance (i : I) : Decidable (good i) := by unfold good; infer_instance
private theorem good0 : good 0 := by decide +kernel
private theorem good1 : good 1 := by decide +kernel
private theorem good2 : good 2 := by decide +kernel
private theorem good3 : good 3 := by decide +kernel
private theorem good4 : good 4 := by decide +kernel
private theorem good5 : good 5 := by decide +kernel
private theorem good6 : good 6 := by decide +kernel
private theorem good7 : good 7 := by decide +kernel
private theorem good8 : good 8 := by decide +kernel
private theorem good9 : good 9 := by decide +kernel
private theorem good10 : good 10 := by decide +kernel
private theorem good11 : good 11 := by decide +kernel
private theorem good12 : good 12 := by decide +kernel
private theorem good13 : good 13 := by decide +kernel
private theorem good14 : good 14 := by decide +kernel
private theorem good15 : good 15 := by decide +kernel
private theorem good16 : good 16 := by decide +kernel
private theorem good17 : good 17 := by decide +kernel
private theorem good18 : good 18 := by decide +kernel
private theorem good19 : good 19 := by decide +kernel
private theorem good20 : good 20 := by decide +kernel
private theorem good21 : good 21 := by decide +kernel
private theorem good22 : good 22 := by decide +kernel
private theorem good23 : good 23 := by decide +kernel
private theorem good24 : good 24 := by decide +kernel
private theorem good25 : good 25 := by decide +kernel
private theorem good26 : good 26 := by decide +kernel
private theorem good27 : good 27 := by decide +kernel
private theorem good28 : good 28 := by decide +kernel
private theorem good29 : good 29 := by decide +kernel
private theorem good30 : good 30 := by decide +kernel
private theorem good31 : good 31 := by decide +kernel
private theorem good32 : good 32 := by decide +kernel
private theorem good33 : good 33 := by decide +kernel
private theorem good34 : good 34 := by decide +kernel
private theorem good35 : good 35 := by decide +kernel
private theorem good36 : good 36 := by decide +kernel
private theorem good37 : good 37 := by decide +kernel
private theorem good38 : good 38 := by decide +kernel
private theorem good39 : good 39 := by decide +kernel
private theorem good40 : good 40 := by decide +kernel
private theorem good41 : good 41 := by decide +kernel
private theorem good42 : good 42 := by decide +kernel
private theorem good43 : good 43 := by decide +kernel
private theorem good44 : good 44 := by decide +kernel
private theorem good45 : good 45 := by decide +kernel
private theorem good46 : good 46 := by decide +kernel
private theorem good47 : good 47 := by decide +kernel
private theorem good48 : good 48 := by decide +kernel
private theorem good49 : good 49 := by decide +kernel
private theorem good50 : good 50 := by decide +kernel
private theorem good51 : good 51 := by decide +kernel
private theorem good52 : good 52 := by decide +kernel
private theorem good53 : good 53 := by decide +kernel
private theorem good54 : good 54 := by decide +kernel
private theorem good55 : good 55 := by decide +kernel

theorem checked (i : I) : good i := by
  fin_cases i
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55

end E97Num
