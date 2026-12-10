import Submission.Stage

/-!
# Diagonalizing the layer cuts

Recursively choose layers along the well-order. Encoding all their cuts at
once lets block avoidance choose a history that cannot suffer a loss at any
level, even at the last level of a monochromatic triangle.
-/

namespace Erdos595.Construction

universe u

variable {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {B : Base I} {U : Arena B} [Nonempty U.V] {c : U.V → U.V → ℕ}

/-- The default layer makes the recursion total; induction shows that only
layers chosen from sound pasts occur in the resulting family. -/
private theorem valid_layers
    (step : ∀ (j : I) (F : Past U j), Sound c F → ∃ L : Layer B U j, Valid c j F L) :
    ∃ L : (j : I) → Layer B U j, ∀ j, Valid c j (fun i _ => L i) (L j) := by
  classical
  let fallback (j : I) : Layer B U j :=
    { u := fun _ => Classical.arbitrary U.V
      h := fun _ _ => 0
      key := fun _ => Sum.inl ∅
      cut := fun _ _ _ => ∅ }
  let advance (j : I) (F : Past U j) : Layer B U j :=
    if s : Sound c F then (step j F s).choose else fallback j
  let L := WellFoundedLT.fix (motive := fun j : I => Layer B U j) advance
  refine ⟨L, ?_⟩
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    let F : Past U j := fun i _ => L i
    have s : Sound c F := fun i hi => ih i hi
    have eqn : L j = (step j F s).choose := calc
      L j = advance j F := WellFoundedLT.fix_eq advance j
      _ = _ := dif_pos s
    rw [eqn]
    exact (step j F s).choose_spec

/-- A monochromatic triple on an everywhere live history would force a cut
separating two blocks whose cut codes are equal. -/
theorem diagonal_false
    (mono : ∀ d : Matrix I, ∃ i j k, i < j ∧ j < k ∧ d i j = d i k ∧ d i j = d j k)
    (step : ∀ (j : I) (F : Past U j), Sound c F → ∃ L : Layer B U j, Valid c j F L) : False := by
  obtain ⟨L, hL⟩ := valid_layers step
  let b (k : I) (t : B.P k) : Code I := {s | t ∈ (L s.1).cut k s.2.1 s.2.2}
  obtain ⟨x, hx⟩ := B.avoid b
  let w : Hist B := ⟨x, fun j => (L j).key (B.p j x)⟩
  have hw (j : I) : live (j := j) (fun i _ => L i) w := fun _ _ => rfl
  let d : Matrix I := fun i j => (L j).h w i
  obtain ⟨i, j, k, hij, hjk, hi, hj⟩ := mono d
  obtain ⟨n, e, a, hp, hq⟩ := (hL k).loss w (hw k) rfl i j hij hjk hi hj
  change (k, e, a) ∈ b n (B.p n x) at hp
  rw [hx n] at hp
  exact hq hp

end Erdos595.Construction
