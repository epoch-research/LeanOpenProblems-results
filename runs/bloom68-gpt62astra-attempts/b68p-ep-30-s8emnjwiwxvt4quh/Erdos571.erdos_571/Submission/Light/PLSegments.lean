import Submission.Light.PLTail

/-! # Reversing and extending avoiding segments -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {V X : Type} {G : SimpleGraph V} {x y z : V} {F : Finset V} {l J : ℕ}

def Segment.rev (s : Segment G l x y F) : Segment G l y x F where
  p i := s.p (l-i)
  start := by simpa using s.stop
  stop := by simpa using s.start
  edge i hi := by simpa only [show l-(i+1)+1=l-i by omega] using (s.edge (l-(i+1)) (by omega)).symm
  inj i hi j hj e := by have := s.inj _ (Nat.sub_le ..) _ (Nat.sub_le ..) e; omega
  fresh i hi hj := s.fresh (l-i) (by omega) (by omega)

/-- Attach a fresh first edge. A realization avoids x internally but its
prescribed endpoints are not forbidden by that request; the endpoint checks
are therefore explicit. -/
def Segment.prepend (s : Segment G l y z (insert x F)) (edge : G.Adj x y) (hz : x≠z) (clear : y∉F) : Segment G (l+1) x z F := by
  have avoid i (hi : i≤l) : x≠s.p i := by
    by_cases h : i=0
    · rw [h,s.start]; exact edge.ne
    by_cases e : i=l
    · rwa [e,s.stop]
    intro eq; exact s.fresh i (by omega) (by omega) (mem_insert.mpr (Or.inl eq.symm))
  refine { p := fun i => Nat.casesOn i x s.p, start := rfl, stop := s.stop, edge := ?_, inj := ?_, fresh := ?_ }
  · intro i hi; cases i with
    | zero => simpa [s.start] using edge
    | succ i => exact s.edge i (by omega)
  · intro i hi j hj eq; cases i <;> cases j
    · rfl
    · exact (avoid _ (by omega) eq).elim
    · exact (avoid _ (by omega) eq.symm).elim
    · exact congrArg Nat.succ (s.inj _ (by omega) _ (by omega) eq)
  · intro i hi hj; cases i with
    | zero => omega
    | succ i =>
      change s.p i∉F; rcases Nat.eq_zero_or_pos i with h|h
      · rwa [h,s.start]
      · exact fun hF => s.fresh i h (by omega) (mem_insert_of_mem hF)

/-- The slack accounts for reserving all previously drawn ends and midpoints;
adding one edge increases the guard by one. -/
def Reach (C : Finset X) (G : SimpleGraph V) (a b : X→V) (J l : ℕ) := ∀ p∈C, ∀ F : Finset V,
  F.card+l+4≤J → Nonempty (Segment G l (a p) (b p) F)

lemma Reach.rev {C : Finset X} {a b : X→V} (r : Reach C G a b J l) : Reach C G b a J l := by
  intro p hp F hF; exact (r p hp F hF).map Segment.rev

end
end PP.PL
