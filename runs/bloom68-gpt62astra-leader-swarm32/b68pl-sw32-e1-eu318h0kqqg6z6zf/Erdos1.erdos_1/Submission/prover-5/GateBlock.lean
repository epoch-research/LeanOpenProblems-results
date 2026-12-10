import Submission.GateCycle

/-!
# Single-gateway block assembly

Each cyclic component receives its successor's sum at its one gateway coordinate.
The scalar cycle inequality controls all block outputs. At external input zero,
every block output vanishes, and therefore every component vector vanishes.
-/

namespace Erdos1Construction

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem gateway_mulVec {p : ℕ} (B : Matrix ι ι ℚ) (h : ι)
    (z : Cycle p × ι → ℤ) (j : Cycle p) (i : ι) :
    (block p B h).mulVec (fun a => (z a : ℚ)) (j,i) =
    B.mulVec (fun b => (z (j,b) : ℚ)) i +
      (if i = h then (1/2 : ℚ) * ((∑ b, z (nxt j,b) : ℤ) : ℚ) else 0) := by
  classical
  change (∑ a, (block p B h (j,i) a) * (z a : ℚ)) = _
  rw [Fintype.sum_prod_type]
  simp only [block, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_irrel]
  by_cases hi : i = h
  · simp [hi, Finset.mul_sum]
    rfl
  · simp [hi]
    rfl

private theorem block_response {p : ℕ} (hp : 0 < p) {B : Matrix ι ι ℚ} {h : ι}
    (hg : Gate B h) (z : Cycle p × ι → ℤ) (c : ℚ)
    (hz : ∀ i, |(block p B h).mulVec (fun a => (z a : ℚ)) i +
                 (if i = (Fin.last (2*p), h) then c else 0)| < 1) :
    (c = 0 → z = 0) ∧
    (0 < ∑ a, z a → c < 1 - ((∑ a, z a : ℤ) : ℚ)) ∧
    ((∑ a, z a) < 0 → -1 - ((∑ a, z a : ℤ) : ℚ) < c) := by
  let w (j : Cycle p) : ℤ := ∑ i, z (j, i)
  let input (j : Cycle p) : ℚ := (1/2 : ℚ) * w (nxt j) +
    (if j = Fin.last (2*p) then c else 0)
  have hsmall (j : Cycle p) (i : ι) :
      |B.mulVec (fun b => (z (j,b) : ℚ)) i + (if i = h then input j else 0)| < 1 := by
    have hz' := hz (j,i)
    rw [gateway_mulVec] at hz'
    by_cases hi : i = h <;> by_cases hj : j = Fin.last (2*p) <;>
      simpa [input, w, Prod.mk.injEq, hi, hj, add_assoc] using hz'
  have hc := gate_cycle hp w c (fun j => hg.2 (fun i => z (j, i)) (input j) (hsmall j))
  have hsum : (∑ a, z a) = ∑ j, w j := Fintype.sum_prod_type z
  refine ⟨?_, hsum.symm ▸ hc.2⟩
  intro h0
  have hw : w = 0 := hc.1 h0
  funext a
  rcases a with ⟨j,i⟩
  have hzj : (fun b => z (j,b)) = 0 := hg.1 _ (fun b => by
    simpa [input, hw, h0] using hsmall j b)
  exact congrFun hzj i

theorem gate_block {p : ℕ} (hp : 0 < p) {B : Matrix ι ι ℚ} {h : ι}
    (hg : Gate B h) : Gate (block p B h) (Fin.last (2*p), h) := by
  constructor
  · intro z hz
    exact (block_response hp hg z 0 (fun i => by simpa using hz i)).1 rfl
  · intro z c hz
    exact (block_response hp hg z c hz).2

end Erdos1Construction
