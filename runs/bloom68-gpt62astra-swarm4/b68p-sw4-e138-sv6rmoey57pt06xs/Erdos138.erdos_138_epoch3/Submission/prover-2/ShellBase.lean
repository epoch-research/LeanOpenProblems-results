import Submission.ShellCatalog
import Submission.ShellMiddle
import Submission.ShellFine

namespace SC138
noncomputable section
open Finset
/-- Public parameters of the two-table construction. -/
abbrev Key (m : ℕ) := (Fin m → ℤ) × (Fin m → ℕ)
abbrev FKey (m : ℕ) := (Fin m → ℤ) × ℤ
def phases (R : ℕ) {m : ℕ} (n : ℕ) (i : Fin m) : ℝ := (n:ℝ)/(R:ℝ)^(i.val+1)
def rawKey {m : ℕ} (q R n : ℕ) : Fin m → ℤ := fun i => ⌊(q:ℝ)*Int.fract (phases R n i)⌋
def shellKey {m : ℕ} (S : Finset ℝ) (L R n : ℕ) : Fin m → ℕ := fun i => cutTag S (Int.fract ((L:ℝ)*phases R n i))
def middleKey {m : ℕ} (S : Finset ℝ) (q L R n : ℕ) : Key m := (rawKey q R n, shellKey S L R n)
def digi {m : ℕ} (L R n : ℕ) (i : Fin m) : ℤ := (((L*n)/(R^i.val))%R : ℕ)
def normKey (m L R n : ℕ) : ℤ := ∑ i : Fin m, digi L R n i ^ 2
def fineKey {m : ℕ} (q L R n : ℕ) : FKey m := (rawKey q R n, normKey m L R n)
abbrev point {k : ℕ} (a d : ℕ) (t : Fin k) := a + t.val*d
/-- A physical window in the closed interval [0,N]. -/
def Window (k N a d : ℕ) : Prop := 0<d ∧ ∀ t : Fin k, point a d t ≤ N
def ShortReturn {m k : ℕ} (q R a d U : ℕ) : Prop := ∃ s t : Fin k, s<t ∧ t.val-s.val ≤ U ∧ @rawKey m q R (point a d s) = rawKey q R (point a d t)
abbrev glob (m k q C : ℕ) := ((k*(2*(q*(k+1))+1)+1)^3)^m * ((k*(k+1)*(C+1)+1)^3)^m
abbrev loc (m k C : ℕ) := repeatBound k ^ m * ((k*(k+1)*(C+1)+1)^3)^m
abbrev quadBound (m R : ℕ) := (8 * (m+1) * (R+1)^2+1)^3
end
end SC138
