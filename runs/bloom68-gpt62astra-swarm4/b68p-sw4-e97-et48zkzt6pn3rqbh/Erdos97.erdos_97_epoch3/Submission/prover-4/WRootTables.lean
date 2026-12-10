import Submission.WRootData

/-! # Kernel checks for the sparse 56-variable root certificate

For each row the kernel checks the rational value and Jacobian identities and
quadratic mass, then the denominator-cleared preconditioner bounds. Keeping
rows as separate declarations bounds the working set of kernel reduction. -/

namespace E97Cert.RootCert

open QuadCert

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def JacMatch (i j : Fin 56) : Prop :=
  qsys.jac center i j = (entry (jacCols j) i : ℚ) / 100000000000000

instance (i j : Fin 56) : Decidable (JacMatch i j) := by unfold JacMatch; infer_instance

def Checked (i : Fin 56) : Prop :=
  (∀ j, JacMatch i j) ∧
  (-4 : ℚ) + (qrows i).bi center center =
    (entry residual i : ℚ) / 10000000000000000000000000000 ∧
  (qrows i).mass = (entry masses i : ℚ) ∧
  IntOK (invRow i) i

instance (i : Fin 56) : Decidable (Checked i) := by unfold Checked; infer_instance

private theorem check0 : Checked 0 := by decide +kernel
private theorem check1 : Checked 1 := by decide +kernel
private theorem check2 : Checked 2 := by decide +kernel
private theorem check3 : Checked 3 := by decide +kernel
private theorem check4 : Checked 4 := by decide +kernel
private theorem check5 : Checked 5 := by decide +kernel
private theorem check6 : Checked 6 := by decide +kernel
private theorem check7 : Checked 7 := by decide +kernel
private theorem check8 : Checked 8 := by decide +kernel
private theorem check9 : Checked 9 := by decide +kernel
private theorem check10 : Checked 10 := by decide +kernel
private theorem check11 : Checked 11 := by decide +kernel
private theorem check12 : Checked 12 := by decide +kernel
private theorem check13 : Checked 13 := by decide +kernel
private theorem check14 : Checked 14 := by decide +kernel
private theorem check15 : Checked 15 := by decide +kernel
private theorem check16 : Checked 16 := by decide +kernel
private theorem check17 : Checked 17 := by decide +kernel
private theorem check18 : Checked 18 := by decide +kernel
private theorem check19 : Checked 19 := by decide +kernel
private theorem check20 : Checked 20 := by decide +kernel
private theorem check21 : Checked 21 := by decide +kernel
private theorem check22 : Checked 22 := by decide +kernel
private theorem check23 : Checked 23 := by decide +kernel
private theorem check24 : Checked 24 := by decide +kernel
private theorem check25 : Checked 25 := by decide +kernel
private theorem check26 : Checked 26 := by decide +kernel
private theorem check27 : Checked 27 := by decide +kernel
private theorem check28 : Checked 28 := by decide +kernel
private theorem check29 : Checked 29 := by decide +kernel
private theorem check30 : Checked 30 := by decide +kernel
private theorem check31 : Checked 31 := by decide +kernel
private theorem check32 : Checked 32 := by decide +kernel
private theorem check33 : Checked 33 := by decide +kernel
private theorem check34 : Checked 34 := by decide +kernel
private theorem check35 : Checked 35 := by decide +kernel
private theorem check36 : Checked 36 := by decide +kernel
private theorem check37 : Checked 37 := by decide +kernel
private theorem check38 : Checked 38 := by decide +kernel
private theorem check39 : Checked 39 := by decide +kernel
private theorem check40 : Checked 40 := by decide +kernel
private theorem check41 : Checked 41 := by decide +kernel
private theorem check42 : Checked 42 := by decide +kernel
private theorem check43 : Checked 43 := by decide +kernel
private theorem check44 : Checked 44 := by decide +kernel
private theorem check45 : Checked 45 := by decide +kernel
private theorem check46 : Checked 46 := by decide +kernel
private theorem check47 : Checked 47 := by decide +kernel
private theorem check48 : Checked 48 := by decide +kernel
private theorem check49 : Checked 49 := by decide +kernel
private theorem check50 : Checked 50 := by decide +kernel
private theorem check51 : Checked 51 := by decide +kernel
private theorem check52 : Checked 52 := by decide +kernel
private theorem check53 : Checked 53 := by decide +kernel
private theorem check54 : Checked 54 := by decide +kernel
private theorem check55 : Checked 55 := by decide +kernel

theorem checked (i : Fin 56) : Checked i := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55

end E97Cert.RootCert
