import Submission.Light.PLSegments

/-! # Realizing the parity-prescribed lengthened ends of a path in one reservoir -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {V X : Type} {G : SimpleGraph V} {C : Finset X} {J l : ℕ}

structure Pool (C : Finset X) (G : SimpleGraph V) (J : ℕ) where
  a : X→V
  b : X→V
  u : X→V
  v : X→V
  edgeA : ∀ r∈C, G.Adj (a r) (u r)
  edgeB : ∀ r∈C, G.Adj (b r) (v r)
  ab : ∀ r∈C, a r≠b r
  ub : ∀ r∈C, u r≠b r
  va : ∀ r∈C, v r≠a r
  uv : ∀ r∈C, u r≠v r
  plant : ∀ r∈C, ∀ F : Finset V, F.card≤J → ∃ s∈C, a s=a r ∧ b s=b r ∧ u s∉F ∧ v s∉F
  moveA : ∀ r∈C, ∀ F : Finset V, F.card≤J → ∃ s∈C, a s∉F ∧ b s=b r ∧ u s=u r ∧ v s=v r
  moveB : ∀ r∈C, ∀ F : Finset V, F.card≤J → ∃ s∈C, b s∉F ∧ a s=a r ∧ v s=v r ∧ u s=u r

variable (W : Pool C G J)
def Pool.flip : Pool C G J where
  a := W.b
  b := W.a
  u := W.v
  v := W.u
  edgeA := W.edgeB
  edgeB := W.edgeA
  ab r h := (W.ab r h).symm
  ub := W.va
  va := W.ub
  uv r h := (W.uv r h).symm
  plant r h F hf := by obtain ⟨s,hs,ha,hb,hu,hv⟩ := W.plant r h F hf; exact ⟨s,hs,hb,ha,hv,hu⟩
  moveA := W.moveB
  moveB := W.moveA

/-- Two-step move on an even deficit. Replanting preserves the *current*
boundary roots but need not preserve an interior. All odd moves must already
have been made at the time this operation is executed. -/
lemma Pool.two (reach : Reach C G W.a W.b J l) : Reach C G W.a W.b J (l+2) := by
  intro p hp F hF
  let f₁ := insert (W.a p) F
  have sz₁ : f₁.card≤F.card+1 := card_insert_le ..
  obtain ⟨s,hs,as',bs',us,_⟩ := W.plant p hp f₁ (by omega)
  have usF : W.u s∉F := fun h => us (mem_insert_of_mem h)
  let f₂ := insert (W.u s) f₁
  have sz₂ : f₂.card≤f₁.card+1 := card_insert_le ..
  obtain ⟨s',hs',fresh,bs,us',_⟩ := W.moveA s hs f₂ (by omega)
  obtain ⟨g⟩ := reach s' hs' f₂ (by omega)
  have he : G.Adj (W.u s) (W.a s') := us' ▸ (W.edgeA s' hs').symm
  have he₂ : G.Adj (W.a p) (W.u s) := as' ▸ W.edgeA s hs
  have eb := bs.trans bs'
  have h := g.prepend he (bs ▸ W.ub s hs) (fun h => fresh (mem_insert_of_mem h))
  have h' := h.prepend he₂ (eb ▸ W.ab p hp) usF
  exact ⟨eb ▸ h'⟩

lemma Pool.pairs (reach : Reach C G W.a W.b J l) (n : ℕ) : Reach C G W.a W.b J (l+2*n) := by
  induction n with
  | zero => simpa using reach
  | succ n ih => simpa [Nat.mul_succ,Nat.add_assoc] using W.two ih

def Pool.far (shift : Bool) := if shift then W.v else W.b

/-- A single initial move leaves the *rest of the old row* unchanged, so an
already prescribed far end may be the other inward neighbour. -/
lemma Pool.one (shift : Bool) (reach : Reach C G W.a (W.far shift) J l) : Reach C G W.u (W.far shift) J (l+1) := by
  intro p hp F hF
  let f := insert (W.u p) F
  have sz : f.card≤F.card+1 := card_insert_le ..
  obtain ⟨s,hs,fresh,bs,us,vs⟩ := W.moveA p hp f (by omega)
  obtain ⟨g⟩ := reach s hs f (by omega)
  have he : G.Adj (W.u p) (W.a s) := us ▸ (W.edgeA s hs).symm
  have same : W.far shift s=W.far shift p := by cases shift <;> first | exact bs | exact vs
  have other : W.u p≠W.far shift p := by cases shift <;> first | exact W.ub p hp | exact W.uv p hp
  exact ⟨same ▸ g.prepend he (same ▸ other) (fun h => fresh (mem_insert_of_mem h))⟩

/-- Add any two deficits, specifying the original endpoint at even deficits
and the original inward neighbour at odd deficits. -/
lemma Pool.realize (reach : Reach C G W.a W.b J l) (a b : ℕ) :
    Reach C G (if a%2=0 then W.a else W.u) (if b%2=0 then W.b else W.v) J (l+a+b) := by
  have left := W.pairs reach (a/2)
  have even := (W.flip.pairs left.rev (b/2)).rev
  let m := l+2*(a/2)+2*(b/2)
  change Reach C G W.a W.b J m at even
  by_cases hb : b%2=0
  · rw [if_pos hb]; by_cases ha : a%2=0
    · rw [if_pos ha,show l+a+b=m by dsimp [m]; omega]; exact even
    · rw [if_neg ha,show l+a+b=m+1 by dsimp [m]; omega]; exact W.one false even
  · rw [if_neg hb]; have hfar : Reach C G W.a W.v J (m+1) := (W.flip.one false even.rev).rev
    by_cases ha : a%2=0
    · rw [if_pos ha,show l+a+b=m+1 by dsimp [m]; omega]; exact hfar
    · rw [if_neg ha,show l+a+b=(m+1)+1 by dsimp [m]; omega]; exact W.one true hfar

end
end PP.PL
