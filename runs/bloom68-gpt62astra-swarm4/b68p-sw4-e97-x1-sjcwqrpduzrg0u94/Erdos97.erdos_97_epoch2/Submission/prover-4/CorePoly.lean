import Submission.CoreData

namespace E97Core

def cI (e : Row) : ℤ := if ek e = 0 then D else C
def sI (e : Row) : ℤ := -ek e * S
def huI (e : Row) : ℤ := cI e * X (ej e) - sI e * (es e * Y (ej e))
def hvI (e : Row) : ℤ := sI e * X (ej e) + cI e * (es e * Y (ej e))

def fI (e : Row) : ℤ := (X (ei e)^2 + Y (ei e)^2 + X (ej e)^2 + Y (ej e)^2 - K^2)*D +
  2 * (X (ei e) * huI e + Y (ei e) * hvI e)

def jI (e a : Row) : ℤ :=
    (if a = ix (ei e) then 2 * (D * X (ei e) + huI e) else 0) +
    (if ei e ≠ 0 ∧ a = iy (ei e) then 2 * (D * Y (ei e) + hvI e) else 0) +
    (if a = ix (ej e) then 2 * (D * X (ej e) + cI e * X (ei e) + sI e * Y (ei e)) else 0) +
    (if ej e ≠ 0 ∧ a = iy (ej e) then
        2 * es e * (D * (es e * Y (ej e)) + cI e * Y (ei e) - sI e * X (ei e)) else 0)

noncomputable def jmid (e a : Row) : ℝ := (jI e a : ℝ) / ((D:ℝ)*(K:ℝ))
noncomputable def fmid (e : Row) : ℝ := (fI e : ℝ) / ((D:ℝ)*(K:ℝ)^2)

theorem es_cases : ∀ e, es e = -1 ∨ es e = 1 := by decide +kernel
theorem ek_cases : ∀ e, ek e = -1 ∨ ek e = 0 ∨ ek e = 1 := by decide +kernel
theorem sector_cases : ∀ v, sector v = 0 ∨ sector v = 1 := by decide +kernel

end E97Core
