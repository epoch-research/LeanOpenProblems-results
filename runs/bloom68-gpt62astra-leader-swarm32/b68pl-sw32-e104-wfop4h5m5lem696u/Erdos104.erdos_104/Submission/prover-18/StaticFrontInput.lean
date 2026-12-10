import Submission.SplitTileRecords

/-!
# Finite dense rows for the literal-static-role obstruction

The interface for subsequent sampling only imports the split-germ record
library. Finite role-label and center types are subtypes of authentic planar
rosters. Role `2` is static; roles `0` and `1` are individually moving. The
original proper real marks and the split-coordinate marks use precisely the
same flag, so all pair caps apply to both.
-/

noncomputable section
open Finset Filter
namespace Erdos104.StaticFront
open SplitGerms

scoped instance complexAlgebra : Algebra kC LC := (diag H).toAlgebra

open Classical in
structure Row where
  width : ℕ
  roster : Fin 3 → Finset (ℝ×ℝ)
  centers : Finset (ℝ×ℝ)
  flag : (e:↥centers) → (r:Fin 3) → ↥(roster r)
  size : ∀ r, (roster r).card ≤ width
  separate : ∀ r s j, j∈roster r → j∈roster s → r=s
  proper : ∀ e : ↥centers, ∀ r, (e.val.1-(flag e r).val.1)^2+(e.val.2-(flag e r).val.2)^2=1
  cap : ∀ r s : Fin 3, r≠s → ∀ i j,
    ((univ:Finset ↥centers).filter (fun e ↦ flag e r=i ∧ flag e s=j)).card ≤ 2
  split : Records (u:=H) kPlane (fun r ↦ ↥(roster r)) ↥centers flag 2

namespace Row
variable (R : Row)
abbrev E := ↥R.centers
abbrev Sites (r : Fin 3) := ↥(R.roster r)
abbrev a (e : R.E) := R.flag e 2
abbrev b (e : R.E) := R.flag e 0
abbrev c (e : R.E) := R.flag e 1

lemma sites_le (r:Fin 3) : Fintype.card (R.Sites r) ≤ R.width := by simpa using R.size r
end Row

/-- `D` is fixed before any choices of row, sites, or test marks. The
widths leave room for the seven original opposite-site witnesses. -/
structure Sequence where
  D : ℕ
  pos : 0 < D
  row : ℕ → Row
  large : ∀ n, n+128*D ≤ (row n).width
  dense : ∀ n, (row n).width^2 ≤ D*Fintype.card ((row n).E)

namespace Sequence
variable (P : Sequence)

lemma atTop_width : Tendsto (fun n ↦ (P.row n).width) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro n; exact ⟨n,fun j hj ↦ (hj.trans (Nat.le_add_right ..)).trans (P.large j)⟩

lemma room (n : ℕ) : 8*2*P.D*(7+1) ≤ (P.row n).width := by have h := P.large n; omega

lemma positive (n : ℕ) : 0 < Fintype.card ((P.row n).E) := by
  have h := P.room n; have d := P.dense n; have hD := P.pos
  by_contra! hz; rw [Nat.le_zero.mp hz,mul_zero] at d; nlinarith

end Sequence
end Erdos104.StaticFront
end
