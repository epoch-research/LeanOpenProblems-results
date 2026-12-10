import Submission.RichModel

/-! Concentration case of the two-hub transfer. The reservoir size and the template
are fixed before `Q` is known; the multiplicity is chosen afterwards to make the
anchor viable. No lower bound on the minimum degree of the host is used. -/

namespace E571

set_option linter.unusedVariables false in
theorem rich_forces (F : Pattern) {k K j : ℕ} (hK : 0 < K) (hj : 2 ≤ j) (hjk : j ≤ k) :
    RichForces F k K j := by
  classical
  let n := k / j
  let i := k % j
  have hn : 0 < n := Nat.div_pos hjk (by omega)
  have hi : i < j := Nat.mod_lt _ (by omega)
  have hk : i + n*j = k := by simpa [i,n,Nat.mul_comm] using Nat.mod_add_div k j
  let B := RichFrame.branching F j i
  let C := RichModel.capacity F i n j
  let A := j * B * K^(j-1)
  refine ⟨Fintype.card (Unit ⊕ F.V) + C + 1, fun Q ↦ ?_⟩
  let M := A*Q + C + 1
  refine ⟨M, Q*C+1, ?_⟩
  intro V _ G _ d hd hdeg hres
  obtain ⟨v,R,Y,hR,hpow,-,hsp,hr⟩ := hres
  have hY : C < Y.card := by
    by_contra! h
    have h₁ : d ≤ d^(j-1) := Nat.le_pow (by omega)
    have h₂ := Nat.mul_le_mul_left Q h
    omega
  have hcount : j*B*(K*d)^(j-1) < Y.card*M := calc
    _ = A*d^(j-1) := by simp [A,mul_pow,Nat.mul_assoc]
    _ ≤ A*(Q*Y.card) := Nat.mul_le_mul_left _ hpow
    _ = Y.card*(A*Q) := by ring
    _ < Y.card*M := Nat.mul_lt_mul_of_pos_left (by dsimp [M]; omega) (by omega)
  have hv (x) (hx : x ∈ R) := RichTree.root_viable G Y B hdeg (hr x hx) hcount
  obtain ⟨fr⟩ := RichFrame.build (F := F) v (by omega) hsp hv hj hi (le_refl B) n
  exact RichModel.complete fr (by omega) hn hk (le_refl C) (by dsimp [M]; omega) (by omega) hY hr

end E571
