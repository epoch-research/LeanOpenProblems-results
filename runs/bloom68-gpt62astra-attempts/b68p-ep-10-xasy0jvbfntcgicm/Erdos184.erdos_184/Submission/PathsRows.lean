import Submission.PathsOrientation

/-! # The two neighbor rows at each pivot

The common vertex rank defines two rows per vertex. Their order is by increasing
rank distance, i.e. from nearest to farthest on the given side of the pivot.
-/
namespace EGSolve.PathConstruction
open SimpleGraph Finset Function Equiv EG184Winding
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

def row (r : V → ℕ) (d : G.Dart) : V × Bool := (d.fst, decide (r d.fst < r d.snd))

def width (r : V → ℕ) (d : G.Dart) := Nat.dist (r d.fst) (r d.snd)

/-- The port enumeration, with an orientation respecting its consecutive pairs. -/
structure Rows (G : SimpleGraph V) (r : V → ℕ) where
  size : V × Bool → ℕ
  port : (Σ k, Fin (size k)) ≃ G.Dart
  row_port : ∀ k i, row r (port ⟨k,i⟩) = k
  increasing : ∀ k, StrictMono (fun i : Fin (size k) => width r (port ⟨k,i⟩))
  O : Orientation G
  opposite : ∀ k (i j : Fin (size k)), i.val/2 = j.val/2 → i ≠ j →
    (Out O (port ⟨k,i⟩) ↔ ¬ Out O (port ⟨k,j⟩))

lemma exists_rows [Fintype V] (G : SimpleGraph V) (r : V → ℕ) (hr : Injective r) :
    Nonempty (Rows G r) := by
  classical
  let A (k : V × Bool) := {d : G.Dart // row r d = k}
  have inj (k : V × Bool) : Injective (fun d : A k => width r d.val) := by
    intro x y h
    have he := x.prop.trans y.prop.symm
    have hf : x.val.fst = y.val.fst := congrArg (fun z : V × Bool => z.1) he
    have hs := congrArg Prod.snd he
    simp only [row, hf, decide_eq_decide] at hs
    simp only [width, Nat.dist, hf] at h
    apply Subtype.ext (Dart.ext _ _ (Prod.ext hf (hr ?_)))
    omega
  let (k : V × Bool) : LinearOrder (A k) := LinearOrder.lift' _ (inj k)
  let n (k : V × Bool) := Fintype.card (A k)
  let e (k : V × Bool) := Fintype.orderIsoFinOfCardEq (A k) (k := n k) rfl
  let port := (sigmaCongrRight fun k => (e k).toEquiv).trans (sigmaFiberEquiv (row r))
  obtain ⟨O,hO⟩ := row_orientation n port
  exact ⟨⟨n,port, (fun k i => (e k i).property), (fun k => (e k).strictMono), O,hO⟩⟩

end
end EGSolve.PathConstruction
