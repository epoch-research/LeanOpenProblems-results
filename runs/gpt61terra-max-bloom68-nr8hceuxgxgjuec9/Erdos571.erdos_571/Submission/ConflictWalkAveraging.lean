import Submission.ConflictFiberCounts
import Submission.ConflictJointPathSelection

/-!
# From a global bad closed-walk count to a jointly clean theta

An ordered pair of `k`-walks with the same endpoints is a homomorphic
closed `2k`-walk: traverse the first walk forward and the second backward.
The total count and the bad count below are grouped by their endpoints.
A small global bad fraction selects one fiber and then `p` pairwise good
walks, which are glued into a jointly clean theta.  This is a purely finite
criterion; it does not assert the hard density-dependent bad-walk estimate.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictWalkAverage

open E571EdgeConflict E571VertexEdgeConflict E571ThetaFamily
open E571ConflictFiberAverage E571ConflictJointPaths

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A length-`k` graph homomorphism of the path, not assumed injective. -/
abbrev KWalk (k : ℕ) :=
  {f : Fin (k+1) → V // ∀ u v, (pathGraph (k+1)).Adj u v → G.Adj (f u) (f v)}

/-- Ordered start and finish of a walk. -/
def endpoints (k : ℕ) (w : KWalk G k) : V × V :=
  (w.val ⟨0, by omega⟩, w.val ⟨k, by omega⟩)

/-- Number of ordered pairs of `k`-walks with equal ordered endpoints.
Equivalently, this counts homomorphic closed walks of length `2k` with a
marked starting point and direction. -/
noncomputable def totalPairedWalks (k : ℕ) : ℕ := totalPairs (endpoints G k)

/-- Number of those pairs where one walk is not individually simple and
clean, or their union has a collision or a vertex/edge conflict.  Identical
walks are also counted bad. -/
noncomputable def badPairedWalks (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) : ℕ :=
  badFiberPairs (endpoints G k) (JointBad RV RE k (fun w : KWalk G k => w.val))

/-- The total is the cardinality of the actual set of equal-endpoint
ordered walk pairs, not a maximum or an auxiliary upper bound. -/
theorem totalPairedWalks_eq_card (k : ℕ) :
    totalPairedWalks G k = Fintype.card (EqualEndpointPair (endpoints G k)) := by
  classical
  convert! totalPairs_eq_card (endpoints G k)

/-- The bad count is likewise the cardinality of the actual set of bad
ordered walk pairs with equal endpoints. -/
theorem badPairedWalks_eq_card (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) : badPairedWalks G RV RE k =
      Fintype.card (BadEqualEndpointPair (endpoints G k)
        (JointBad RV RE k (fun w : KWalk G k => w.val))) := by
  classical
  convert! badFiberPairs_eq_card (endpoints G k) (JointBad RV RE k (fun w : KWalk G k => w.val))

/-- A global few-bad-pairs estimate for all homomorphic `2k`-walks implies
a genuine jointly conflict-free copy of `theta_{k,p}`.  It allows repeated
vertices in the counted walks and needs no local- or global-degree
hypothesis: all the remaining extremal work is in proving the displayed
numerical inequality from density and local conflict bounds. -/
theorem joint_theta_of_few_bad_paired_walks
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (hfew : (p-1) * badPairedWalks G RV RE k < totalPairedWalks G k) :
    JointCleanCopy G RV RE (theta k hk p) := by
  classical
  let P : KWalk G k → Fin (k+1) → V := fun w => w.val
  let Bad : KWalk G k → KWalk G k → Prop := JointBad RV RE k P
  have hBadSym : Std.Symm Bad := jointBad_symm RV RE hsymV hsymE k P
  have hdiag : ∀ w, Bad w w := fun w => Or.inl rfl
  have hglobal : (p-1) * badFiberPairs (endpoints G k) Bad < totalPairs (endpoints G k) := by
    exact hfew
  obtain ⟨ends, f, _, hends, hgood⟩ :=
    exists_good_fiber_of_few_bad (endpoints G k) Bad hBadSym hdiag p hp hglobal
  have hpair (i j : Fin p) (hij : i ≠ j) :
      JointSimple RV RE k (P (f i)) ∧ JointSimple RV RE k (P (f j)) ∧
        JointCompatible RV RE k (P (f i)) (P (f j)) := by
    by_contra h
    exact hgood i j hij (Or.inr h)
  have hother (i : Fin p) : ∃ j : Fin p, i ≠ j := by
    by_cases hi : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_mk] at hv
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_mk] at hv
      exact hi hv
  have hsimple (i : Fin p) : JointSimple RV RE k (P (f i)) := by
    obtain ⟨j, hij⟩ := hother i
    exact (hpair i j hij).1
  apply joint_theta_of_compatible_paths G RV RE k hk p (by omega) (fun i => P (f i))
  · intro i u v huv
    exact (f i).property u v huv
  · intro i j u hu
    have heq : endpoints G k (f i) = endpoints G k (f j) :=
      (hends i).trans (hends j).symm
    rcases hu with hu | hu
    · have hidx : u = (⟨0, by omega⟩ : Fin (k+1)) := Fin.ext hu
      rw [hidx]
      exact congrArg Prod.fst heq
    · have hidx : u = (⟨k, by omega⟩ : Fin (k+1)) := Fin.ext hu
      rw [hidx]
      exact congrArg Prod.snd heq
  · exact hsimple
  · intro i j hij
    exact (hpair i j hij).2.2

/-- Contrapositive form: a joint-clean-theta-free host must have at least a
`1/(p-1)` fraction of bad paired walks, counted with multiplicity. -/
theorem many_bad_paired_walks_of_joint_theta_free
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    totalPairedWalks G k ≤ (p-1) * badPairedWalks G RV RE k := by
  by_contra h
  have hfew : (p-1) * badPairedWalks G RV RE k < totalPairedWalks G k := by omega
  exact hfree (joint_theta_of_few_bad_paired_walks G RV RE hsymV hsymE k hk p hp hfew)

end E571ConflictWalkAverage
