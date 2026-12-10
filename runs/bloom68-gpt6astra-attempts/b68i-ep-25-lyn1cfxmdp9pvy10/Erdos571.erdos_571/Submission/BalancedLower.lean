import Submission.GenericRootedFibers
import Submission.FiniteAlgebraicGraphs
import Submission.ExtremalTransport
import Submission.ExtremalBounds

/-!
# Extremal lower bounds for powers of balanced rooted graphs

For a finite, connected, balanced rooted graph with a chosen bipartition, a
nonempty root set and a nonempty nonroot set, write `a` for the number of nonroots
and `b` for the number of edges. If `a ≤ b`, every sufficiently large rooted power
has extremal lower bound of exponent `2 - a / b`.

The uniform two-orientation fiber bound over `GenericFieldTwo` excludes a fixed
power from suitable finite algebraic graphs. Sampling over binary Galois fields
provides dense hosts of order `2 * (2 ^ m) ^ b`. Padding and geometric
interpolation give the lower bound at every sufficiently large order. No
extremal upper bound is assumed.

The final API is `RootedGraph.exists_power_hasExtremalLower`.
-/

namespace Erdos571Proof

/-- Convert the algebraic edge-count scale into the vertex-count scale. -/
private theorem balancedLower_power_identity {a b : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (q : ℝ) (hq : 0 ≤ q) :
    (1 / (2 * (2 : ℝ) ^ (2 - (a : ℝ) / b))) *
        (2 * q ^ b) ^ (2 - (a : ℝ) / b) = q ^ (2 * b - a) / 2 := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hab2 : a ≤ 2 * b := by omega
  have hexp : ((2 * b - a : ℕ) : ℝ) = (b : ℝ) * (2 - (a : ℝ) / b) := by
    rw [Nat.cast_sub hab2, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hrpow : (q ^ b : ℝ) ^ (2 - (a : ℝ) / b) = q ^ (2 * b - a) := by
    rw [← Real.rpow_natCast_mul hq, ← hexp, Real.rpow_natCast]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hq b), hrpow]
  have htwo : (2 : ℝ) ^ (2 - (a : ℝ) / b) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp

namespace RootedGraph

section FiberBound

variable {R U K : Type*} [Nonempty R] [Nonempty U] [CommSemiring K]
    (F : RootedGraph R U)

/-- A uniform finite bound on the fibers in both orientations excludes every
power larger than that bound, for ordinary (not necessarily induced) copies. -/
theorem power_free_algebraicGraph_of_rootFiber_bound
    (fc : F.Bicoloring) (hconn : F.graph.Connected) {a b d C t : ℕ}
    (c : PolynomialCoeffIndex a (2 * b) d → K)
    (hbound : ∀ (s : Bool) (w : R → Fin b → K),
      (F.rootFiber (F.orientBicoloring fc s) a b d c w).Finite ∧
      (F.rootFiber (F.orientBicoloring fc s) a b d c w).ncard ≤ C)
    (ht : C < t) : (F.power t).graph.Free (algebraicGraph a b d c) := by
  rintro ⟨f⟩
  obtain ⟨s, hs⟩ := F.exists_le_rootFiber_ncard_of_powerCopy fc hconn f
    (fun s => (hbound s (F.powerCopyRootCoordinates f)).1)
  exact (not_le_of_gt ht) (hs.trans (hbound s (F.powerCopyRootCoordinates f)).2)

end FiberBound

variable {R U : Type*} [Fintype R] [Fintype U] [Nonempty R] [Nonempty U]
    (F : RootedGraph R U)

/-- **Balanced rooted-graph lower bound.** For all sufficiently large powers of
a finite connected balanced bipartite rooted graph of density at least one,
`ex(n, F.power t)` is eventually bounded below by a positive constant times
`n ^ (2 - card U / F.edgeCount)`. No upper-bound hypothesis is needed. -/
theorem exists_power_hasExtremalLower
    (hconn : F.graph.Connected) (hbal : F.Balanced) (fc : F.Bicoloring)
    (hab : Fintype.card U ≤ F.edgeCount) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      HasExtremalLower (F.power t).graph
        (2 - (Fintype.card U : ℝ) / (F.edgeCount : ℝ)) := by
  classical
  have ha : 0 < Fintype.card U := Fintype.card_pos
  have hb : 0 < F.edgeCount := ha.trans_le hab
  have hd : 1 ≤ F.genericRootedDegree := by
    change 1 ≤ (F.edgeCount * Fintype.card R + 1) * F.edgeCount
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) hb)
  obtain ⟨C, P, hC, hP, hbound⟩ :=
    F.exists_rootFiber_bound_polynomial_both_orientations
      (k := ZMod 2) (K := GenericFieldTwo) fc hbal
      (aleph0_le_trdeg_genericField (ZMod 2))
  obtain ⟨m₀, hsample⟩ :=
    eventually_exists_galoisField_algebraicGraph ha hab hd P hP
  have hno : NoIsolates (F.power (C + 1)).graph :=
    F.power_noIsolates (Nat.succ_pos C) hconn
  have hβ : 0 ≤ 2 - (Fintype.card U : ℝ) / (F.edgeCount : ℝ) := by
    have hb' : (0 : ℝ) < F.edgeCount := by exact_mod_cast hb
    have hab' : (Fintype.card U : ℝ) ≤ F.edgeCount := by exact_mod_cast hab
    have hratio := (div_le_one hb').mpr hab'
    linarith
  have hlower : HasExtremalLower (F.power (C + 1)).graph
      (2 - (Fintype.card U : ℝ) / (F.edgeCount : ℝ)) := by
    apply HasExtremalLower.of_binary_subsequence hno hb hβ
      (c := 1 / (2 * (2 : ℝ) ^ (2 - (Fintype.card U : ℝ) / F.edgeCount)))
      (by positivity) (max m₀ 1)
    intro m hm
    have hm0 : m ≠ 0 := by omega
    obtain ⟨φ, c, hc, he⟩ := hsample m ((le_max_left m₀ 1).trans hm)
    have hfreeK : (F.power (C + 1)).graph.Free
        (algebraicGraph (Fintype.card U) F.edgeCount F.genericRootedDegree (φ ∘ c)) :=
      F.power_free_algebraicGraph_of_rootFiber_bound fc hconn (φ ∘ c)
        (hbound (φ ∘ c) hc) (Nat.lt_succ_self C)
    have hfree : (F.power (C + 1)).graph.Free
        (algebraicGraph (Fintype.card U) F.edgeCount F.genericRootedDegree c) := by
      rintro ⟨f⟩
      exact hfreeK ⟨(algebraicGraphMapEmbedding φ φ.injective c).toCopy.comp f⟩
    let : Fintype (GaloisField 2 m) := Fintype.ofFinite _
    have hq : Fintype.card (GaloisField 2 m) = 2 ^ m := by
      simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 m hm0
    have hvertices : Nat.card (Bool × (Fin F.edgeCount → GaloisField 2 m)) =
        2 * (2 ^ m) ^ F.edgeCount := by
      rw [Nat.card_eq_fintype_card, card_algebraicGraph_vertices, hq]
    have hex := natCard_edges_le_extremalNumber_of_natCard_le hno _ hfree hvertices.le
    have he' : ((2 ^ m : ℕ) : ℝ) ^ (2 * F.edgeCount - Fintype.card U) ≤
        2 * (SimpleGraph.extremalNumber (2 * (2 ^ m) ^ F.edgeCount)
          (F.power (C + 1)).graph : ℝ) := by
      exact_mod_cast he.trans (Nat.mul_le_mul_left 2 hex)
    calc
      _ = ((2 ^ m : ℕ) : ℝ) ^ (2 * F.edgeCount - Fintype.card U) / 2 := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
          balancedLower_power_identity hab hb ((2 ^ m : ℕ) : ℝ) (Nat.cast_nonneg _)
      _ ≤ _ := by linarith
  refine ⟨C + 1, by omega, fun t ht => ?_⟩
  exact HasExtremalLower.of_isContained (F.power_isContained ht) hlower

end RootedGraph
end Erdos571Proof
