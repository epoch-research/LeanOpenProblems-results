import Submission.E713.WordPath
import Submission.E713.WordProb

/-! # Injecting defined medial errors into nonreturning words -/
namespace E713.Word
open Round Round.Steiner
noncomputable section
variable {V : Type*} (D : Steiner V)

def testCode (t : Quad V) : Sample V :=
  (![D.row t.2.1 t.2.2, t.1.2, D.row t.1.1 t.2.1], D.evalSide t)

def decodeTest (p : Sample V) : Quad V :=
  let x := D.row (p.1 1) (D.row (p.1 0) p.2)
  let z := D.row (p.1 2) x
  ((x,p.1 1),(z,D.row (p.1 0) z))

/-- Read the six gates along `i -q→ p -y→ x -r→ z -q→ w -y→ s -r→ j`.
This also recovers the input without assuming any identities at holes. -/
lemma test_read {t : Quad V} (hl : D.SideDefined t) (hc : D.SideDefined (cross V t)) :
    decodeTest D (testCode D t) = t ∧
    word D (testCode D t).1 (word D (testCode D t).1 (testCode D t).2) = D.evalSide (cross V t) := by
  rcases t with ⟨⟨x,y⟩,⟨z,w⟩⟩
  obtain ⟨p,q,hp,hq,hi⟩ := D.eval_defined hl
  obtain ⟨r,s,hr,hs,hj⟩ := D.eval_defined hc
  change D.op x y = some p at hp
  change D.op z w = some q at hq
  change D.op x z = some r at hr
  change D.op y w = some s at hs
  have h1 := D.row_of_eq (D.rev ((D.symm _ _).trans hi))
  have h2 := D.row_of_eq (D.rev ((D.symm _ _).trans hp))
  have h3 := D.row_swap_of_eq (D.rev hr)
  have h4 := D.row_swap_of_eq (D.rev hq)
  have h5 := D.row_of_eq hs
  have h6 := D.row_of_eq hj
  have code : testCode D ((x,y),(z,w)) = (![q,y,r], D.evalSide ((x,y),(z,w))) := by
    simp [testCode,D.row_of_eq hq,D.row_of_eq hr]
  rw [code]; constructor
  · change ((D.row y (D.row q _),y),(D.row r (D.row y (D.row q _)),D.row q (D.row r (D.row y (D.row q _))))) = _
    rw [h1,h2,h3,h4]
  · change D.row r (D.row y (D.row q (D.row r (D.row y (D.row q _))))) = _
    rw [h1,h2,h3,h4,h5,h6]

lemma defined_le_nonreturn [Fintype V] : D.definedErrors ≤
    Round.hits (fun p : Sample V ↦ word D p.1 (word D p.1 p.2) ≠ p.2) := by
  apply hits_injOn (testCode D)
  · intro t ⟨hl,hc,ne⟩
    rw [(test_read D hl hc).2]; exact ne.symm
  · intro t u ht hu he
    obtain ⟨hl,hc,_⟩ := ht; obtain ⟨hl',hc',_⟩ := hu
    exact (test_read D hl hc).1.symm.trans ((congrArg (decodeTest D) he).trans (test_read D hl' hc').1)

end
end E713.Word
