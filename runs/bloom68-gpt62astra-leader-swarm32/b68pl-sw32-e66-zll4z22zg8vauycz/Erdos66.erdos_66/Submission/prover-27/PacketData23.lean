import Submission.RollCell23

/-! # Local common-window profile transfer surface (shared by the field and frame proofs) -/
namespace Erdos66.Roll
open Finset
variable (M : Model)

/-- Lowest residue and upper quotient outside the common wall determine the complete
outer-frame state. -/
def Model.shared23 (t s : ℕ) := Ico (M.left s) t

/-- Equality of the local information extracted from the signatures, on *reachable*
label pairs only. Both orientations of the first-hue collision flag are included. -/
def Model.packetEq23 (n n' t s q : ℕ) : Prop := ∀ (r : Fin q) (c : ℕ), c ∈ M.shared23 t s →
  let i := r.val % M.k t
  let j := complement q (n%q) r.val % M.k s
  (∀ u v d, d<2 → ∀ e, e<2 → M.kern23 c n i j u v d e = M.kern23 c n' i j u v d e) ∧
  ∀ d e : Fin 2,
   (M.collision c i j (complement (M.p c) (M.x c n) d) (complement (M.p c) (M.y c n) e) ↔
    M.collision c i j (complement (M.p c) (M.x c n') d) (complement (M.p c) (M.y c n') e)) ∧
   (M.collision c j i (complement (M.p c) (M.x c n) d) (complement (M.p c) (M.y c n) e) ↔
    M.collision c j i (complement (M.p c) (M.x c n') d) (complement (M.p c) (M.y c n') e))

end Erdos66.Roll
