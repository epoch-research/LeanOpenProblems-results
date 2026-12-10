import Submission.CorePoly

namespace E97Core

/-- One site for each positive sign, then the 168 distinct negative-sign sites. -/
def baseVert (b : Row) : Vertex :=
  if h : b.val < 169 then ⟨b.val,h⟩ else ⟨b.val-168, by have := b.isLt; omega⟩
def signI (b : Row) : ℤ := if b.val < 169 then 1 else -1
noncomputable def atom (z : Row → ℝ) (b : Row) : ℂ :=
  rot (sector (baseVert b)) * symm (signI b) (site z (baseVert b))
abbrev Idx := Row × ZMod N
noncomputable def point (z : Row → ℝ) (p : Idx) : ℂ :=
  rot (2*(p.2.val:ℤ)) * atom z p.1
end E97Core
