import Submission.Basic

/-! Cyclic words and their stride-two descents. -/
namespace EG

def closeW (w : List ℕ) : List ℕ := w ++ w.take 1
def we (w : List ℕ) : ES := pe (closeW w)
/-- Descents in the comparison between a vertex and the vertex two turns later. -/
def drops (w : List ℕ) : ℕ :=
  ((List.zip w (w.rotate 2)).filter (fun ab => decide (ab.2 < ab.1))).length

def TrailW (w : List ℕ) : Prop := 3 ≤ w.length ∧ (pel (closeW w)).Nodup

end EG
