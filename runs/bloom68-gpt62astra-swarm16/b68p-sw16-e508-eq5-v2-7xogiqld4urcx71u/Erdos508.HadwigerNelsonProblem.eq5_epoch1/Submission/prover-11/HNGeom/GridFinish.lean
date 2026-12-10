import Submission.HNGeom.MeshVotes
import Submission.HNGeom.GridParity

/-! # Grid obstruction for the tagged open-plane argument
This terminal combinatorial lemma takes a square grid whose edges have been
replaced by paths. A separate chart may be used for each square, and a boundary
hypothesis only mentions tags on the four perimeter sides.
-/
namespace GridFinish
open GridParity GridFill

variable {A : Type*} [Fintype A] [DecidableEq A]
omit [Fintype A] in
private theorem cost_path (D : MeshVotes.Data A) (a : A) (l : List A) (b : A) :
    pathCost D.vote a l b = D.path a l b := by
  induction l generalizing a with
  | nil => rfl
  | cons z zs ih => simp only [pathCost, MeshVotes.Data.path, ih]

/-- Boundary conditions for a path include its two endpoints. -/
structure Along (p : A → Prop) (a : A) (m : List A) (b : A) : Prop where
  left : p a
  middle : ∀ t ∈ m, p t
  right : p b

/-- A face can use any chart on at most four tags compatible with its four walks.
`tri` puts its allowed triangles into the global family indexed by their roots. -/
structure Face (D : MeshVotes.Data A) (a b c d : A) (h r t l : List A) where
  root : ℂ
  G : SimpleGraph A
  T : Finset A
  card : T.card ≤ 4
  chord : NoChordlessFour G T
  tri : ∀ {a b c : A}, a∈T → b∈T → c∈T → G.Adj a b → G.Adj b c → G.Adj c a → D.Tri root {a,b,c}
  bottom : Carried G T a h b
  right : Carried G T b r c
  top : Carried G T d t c
  left : Carried G T a l d

/-- No assignment of tags, carriers and boundary representatives can satisfy
the indicated square chart conditions. Indices run from 0 to N inclusive;
paths at indices outside the used range are ignored. -/
theorem no_grid (D : MeshVotes.Data A) (N : ℕ) (hN : 0 < N)
    (v : ℕ → ℕ → A) (h l : ℕ → ℕ → List A)
    (cells : ∀ i<N, ∀ j<N, Nonempty (Face D (v i j) (v (i+1) j) (v (i+1) (j+1)) (v i (j+1))
        (h i j) (l (i+1) j) (h i (j+1)) (l i j)))
    (left : ∀j<N, Along (fun t => (D.pos t).re < 0) (v 0 j) (l 0 j) (v 0 (j+1)))
    (right : ∀j<N, Along (fun t => 0 ≤ (D.pos t).re) (v N j) (l N j) (v N (j+1)))
    (top : ∀i<N, Along (fun t => 0 < (D.pos t).im) (v i N) (h i N) (v (i+1) N))
    (bottom : ∀i<N, Along (fun t => (D.pos t).im ≤ -8) (v i 0) (h i 0) (v (i+1) 0)) : False := by
  let H i j := D.path (v i j) (h i j) (v (i+1) j)
  let V i j := D.path (v i j) (l i j) (v i (j+1))
  have hface : ∀ i<N, ∀ j<N, H i j + V (i+1) j + H i (j+1) + V i j = 0 := by
    intro i hi j hj
    obtain ⟨f⟩ := cells i hi j hj
    have hz := cellZero D.vote D.vote_comm D.vote_self f.card f.chord
      (fun ha hb hc hab hbc hca => D.vote_triangle (f.tri ha hb hc hab hbc hca) (by simp) (by simp) (by simp))
      f.bottom f.right f.top f.left
    simpa only [cost_path, H, V] using hz
  have con := MeshVotes.rectangle N H V (fun i => D.sign (v i 0)) hface
    (fun i hi => D.path_zero (S:= {t | (D.pos t).re < 0}) (fun _ ha _ hb => D.vote_left ha hb) _
      (left i hi).left (left i hi).middle (left i hi).right)
    (fun i hi => D.path_zero (S:= {t | 0 ≤ (D.pos t).re}) (fun _ ha _ hb => D.vote_right ha hb) _
      (right i hi).left (right i hi).middle (right i hi).right)
    (fun i hi => D.path_zero (S:= {t | 0 < (D.pos t).im}) (fun _ ha _ _ => D.vote_top ha) _
      (top i hi).left (top i hi).middle (top i hi).right)
    (fun i hi => D.path_bottom _ (bottom i hi).left (bottom i hi).middle (bottom i hi).right)
  simp only [MeshVotes.Data.sign,(left 0 hN).left.not_ge,(right 0 hN).left, if_true, if_false] at con
  exact one_ne_zero con

end GridFinish
#print axioms GridFinish.no_grid
