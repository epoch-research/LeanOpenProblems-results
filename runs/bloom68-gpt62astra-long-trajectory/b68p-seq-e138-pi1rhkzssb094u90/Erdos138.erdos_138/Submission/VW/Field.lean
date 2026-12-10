import Submission.VW.Interface
import Submission.VW.FieldNorm
import Submission.VW.FieldTag

/-!
# Finite-field readouts and tags

Import this file for both constructions. `readout p m` has domain of dimension
`m^2`; use `exists_readout_polynomial` on a line, or `linePoly_natDegree_of_last`
for its exact degree. `tag p R γ` is a linear functional; use `tag_affine` to
rewrite on a line and `card_bad_tags` to bound the bad labels on a used finset.
-/

namespace VW.Field

open Polynomial

/-- Interface with a separately named dimension: the readout is chosen *before*
the origin and direction of the line. -/
theorem exists_readout_of_square {p h m : ℕ} [Fact p.Prime] (hh : h = m ^ 2) :
    ∃ E : (Fin h → ZMod p) → ZMod p, ∀ c v : Fin h → ZMod p, v ≠ 0 →
      ∃ P : (ZMod p)[X], 0 < P.natDegree ∧ P.natDegree ≤ 2 * m ∧
        ∀ t : ZMod p, E (fun i ↦ c i + t * v i) = P.eval t := by
  subst h
  exact ⟨readout p m, exists_readout_polynomial p⟩

/-- Even using the looser degree bound `2*m`, the dimension-to-degree ratio
(in natural-number division) grows linearly in `m`. -/
theorem dim_div_degree_bound (m : ℕ) (hm : 0 < m) : m ^ 2 / (2 * m) = m / 2 := by
  rw [pow_two, Nat.mul_comm 2 m, Nat.mul_div_mul_left _ _ hm]

/-- Read the digit vector of an `AffineOn` packet by one nonconstant polynomial
on every packet index in `S`. -/
theorem exists_polynomial_of_affineOn {p m k : ℕ} [Fact p.Prime]
    {x : Fin k → Fin (m ^ 2) → ZMod p} {S : Set (Fin k)} {v : Fin (m ^ 2) → ZMod p}
    (hx : AffineOn x S v) (hv : v ≠ 0) :
    ∃ P : (ZMod p)[X], 0 < P.natDegree ∧ P.natDegree ≤ 2 * m ∧
      ∀ t ∈ S, readout p m (x t) = P.eval (t.val : ZMod p) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨P, hpos, hdeg, heval⟩ := exists_readout_polynomial p c v hv
  refine ⟨P, hpos, hdeg, fun t ht ↦ ?_⟩
  rw [funext (hc t ht)]
  exact heval _

/-- The same intercept vector works for *all* labels on an `AffineOn` packet.
In particular the formula still applies if the label is chosen at index `t`. -/
theorem tags_of_affineOn {p h k : ℕ} (R : ℕ) {x : Fin k → Fin h → ZMod p}
    {S : Set (Fin k)} {v : Fin h → ZMod p} (hx : AffineOn x S v) :
    ∃ c : Fin h → ZMod p, ∀ t ∈ S, ∀ γ : Vec h,
      tag p R γ (x t) = tag p R γ c + (t.val : ZMod p) * tag p R γ v := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, fun t ht γ ↦ ?_⟩
  rw [funext (hc t ht)]
  exact tag_affine p R γ c v _

end VW.Field
