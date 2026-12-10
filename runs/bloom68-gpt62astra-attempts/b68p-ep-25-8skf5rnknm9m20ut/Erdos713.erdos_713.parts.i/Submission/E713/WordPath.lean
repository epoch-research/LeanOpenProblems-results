import Submission.E713.Interface

/-! # Two coordinate systems for a three-color word

With the colors fixed, each state is a permutation of the start. In the
opposite direction, encode an arbitrary four-state tuple using the *state*
rows. This encoding is bijective even at holes. Its inverse agrees with the
fixed-color walk on valid cycles; no column injectivity at holes is needed.
-/
namespace E713.Word
open Round
noncomputable section
variable {V : Type*} (D : Steiner V)

abbrev Roots (V : Type*) := Fin 3 → V
abbrev States (V : Type*) := Fin 4 → V
abbrev Sample (V : Type*) := Roots V × V

def permAt (h : Roots V) : Fin 4 → Equiv.Perm V :=
  ![1, D.row (h 0), D.row (h 1) * D.row (h 0), D.row (h 2) * (D.row (h 1) * D.row (h 0))]

def walk (h : Roots V) (a : V) : States V := fun i ↦ permAt D h i a

def word (h : Roots V) := permAt D h 3

def roots (x : States V) (i : Fin 3) := D.row (x i.castSucc) (x i.succ)

def terminal (x : States V) := D.row (x 3) (x 0)

def Valid (x : States V) := ∀ i, D.Defined (x i, x (i+1))

/-- Total state-to-sample encoding: read each color from its source row. -/
def encode : States V ≃ Sample V where
  toFun x := (roots D x, x 0)
  invFun p :=
    let b := D.row p.2 (p.1 0)
    let c := D.row b (p.1 1)
    ![p.2,b,c,D.row c (p.1 2)]
  left_inv x := by
    funext i; fin_cases i <;> simp [roots]
  right_inv p := by
    refine Prod.ext ?_ rfl; funext i; fin_cases i <;> simp [roots]

/-- If an edge is present then reading its color as a row sends the source
back to the destination. -/
lemma color_step {a b : V} (h : D.Defined (a,b)) : D.row (D.row a b) a = b := by
  obtain ⟨z,hz⟩ := h
  rw [D.row_of_eq hz]; exact D.row_swap_of_eq (D.rev hz)

lemma walk_encode {x : States V} (h : Valid D x) : walk D (roots D x) (x 0) = x := by
  have h0 := color_step D (h 0); have h1 := color_step D (h 1); have h2 := color_step D (h 2)
  change D.row (D.row (x 0) (x 1)) (x 0) = x 1 at h0
  change D.row (D.row (x 1) (x 2)) (x 1) = x 2 at h1
  change D.row (D.row (x 2) (x 3)) (x 2) = x 3 at h2
  funext i; fin_cases i
  · rfl
  · exact h0
  · exact (congrArg (D.row (D.row (x 1) (x 2))) h0).trans h1
  · change D.row (D.row (x 2) (x 3)) (D.row (D.row (x 1) (x 2)) (D.row (D.row (x 0) (x 1)) (x 0))) = _
    rw [h0,h1,h2]; rfl

lemma terminal_step {h : Roots V} {a : V} (hv : Valid D (walk D h a)) :
    D.row (terminal D (walk D h a)) a = word D h a := by
  obtain ⟨z,hz⟩ := hv 3
  change D.op (word D h a) a = some z at hz
  change D.row (D.row (word D h a) a) a = _
  rw [D.row_of_eq hz]; exact D.row_swap_of_eq (D.rev ((D.symm _ _).trans hz))

end
end E713.Word
