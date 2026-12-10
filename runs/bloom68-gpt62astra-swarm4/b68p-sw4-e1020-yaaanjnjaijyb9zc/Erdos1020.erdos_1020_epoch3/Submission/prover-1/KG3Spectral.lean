import Submission.KG3SpectralFrame

/-! # The two Kneser spectral inequalities for the three-matching certificate

The constant, centered point-incidence, and higher-degree components are
orthogonal for both quadratic forms. Their eigenvalues are respectively
`1`, `-p r`, and (on each higher layer) between `-b r` and `l r`.
-/
namespace K3Flags
open Johnson
noncomputable section
variable {r : ℕ}

private theorem spectral_pair (hr : 2 ≤ r) (f : Slice (3*r+1) r → ℝ) :
    -(p r-b r)*levelSq f ≤ dot f (K f) - (mean f)^2 + b r*(dot f f-(mean f)^2) ∧
    (p r+l r)*levelSq f ≤ l r*(dot f f-(mean f)^2) - dot f (K f) + (mean f)^2 := by
  let n := 3*r+1
  have hn : r < n := by dsimp [n]; omega
  let x : E n r := WithLp.toLp 2 f
  let c := constPart f
  let u := firstPart f
  let v := tailPart f
  have dec : x = (c+u)+v := decompose f
  have hc : c ∈ space n r 0 := constPart_mem f
  have hu : u ∈ space n r 1 := firstPart_mem f
  have hu' : u ∈ (space n r 0)ᗮ := firstPart_orthogonal (by omega) hn.le f
  have hv : v ∈ (space n r 1)ᗮ := tailPart_orthogonal hr hn f
  have h₀ := split_forms (Nat.zero_le r) hc hu'
  have h₁ := split_forms (by omega : 1 ≤ r) ((space n r 1).add_mem (space_mono (Nat.zero_le 1) hc) hu) hv
  have kc : op n r c = c := by
    change op n r (mean f • oneVec n r) = mean f • oneVec n r
    rw [map_smul, op_oneVec (by dsimp [n]; omega)]
  have ku : op n r u = (-p r) • u := by
    rw [op_on_layer (j := 0) (by omega) hu hu', show eigen n r (0+1) = -p r from eigen_one (by omega)]
  have sc : form c c = (mean f)^2 := by
    change form (mean f • oneVec n r) (mean f • oneVec n r) = _
    rw [form_smul_left, form_smul_right, form_one_one hn.le]
    ring
  have su : form u u = levelSq f := firstPart_norm hr hn.le f
  have normEq : dot f f = (mean f)^2 + levelSq f + form v v := calc
    _ = form x x := (form_dot x x).symm
    _ = _ := by rw [dec, h₁.1, h₀.1, sc, su]
  have energyEq : dot f (K f) = (mean f)^2 - p r*levelSq f + form v (op n r v) := calc
    _ = form x (op n r x) := (form_dot x (op n r x)).symm
    _ = _ := by rw [dec, h₁.2, h₀.2, kc, ku, form_smul_right, sc, su]; ring
  obtain ⟨hL,hU⟩ := rayleigh_tail (by omega : 1 ≤ r) (lo := -b r) (hi := l r)
    (fun _ hj hjr ↦ eigen_bounds hr hj hjr) v hv
  rw [normEq, energyEq]
  exact ⟨by linarith only [hL], by linarith only [hU]⟩

/-- Lower bound on the centered Kneser energy, with the exact degree-one term. -/
theorem spectral_lower (hr : 2 ≤ r) (f : Slice (3*r+1) r → ℝ) :
    -(p r-b r)*levelSq f ≤ dot f (K f)-(mean f)^2 + b r*(dot f f-(mean f)^2) :=
  (spectral_pair hr f).1

/-- Upper bound on the centered Kneser energy, with the exact degree-one term. -/
theorem spectral_upper (hr : 2 ≤ r) (f : Slice (3*r+1) r → ℝ) :
    (p r+l r)*levelSq f ≤ l r*(dot f f-(mean f)^2)-dot f (K f)+(mean f)^2 :=
  (spectral_pair hr f).2

end
end K3Flags
