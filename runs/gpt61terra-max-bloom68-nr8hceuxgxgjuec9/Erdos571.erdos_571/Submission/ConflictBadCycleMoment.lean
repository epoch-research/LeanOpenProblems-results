import Submission.ConflictCycleVertexCount
import Submission.ConflictBadCycleHom

/-!
# A complete local bad-cycle moment bound and theta criterion

Every non-good homomorphism from an even cycle either identifies/conflicts
at two distinct cycle vertices or uses two distinct conflicting physical
edges.  The two local marked-event estimates therefore control *all* bad
cycle homomorphisms, including non-injective ones.  Combining this with
finite bad-pair selection yields a concrete, all-length growth criterion
for a jointly clean theta.  Only local conflict bounds are used.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictWalkAverage

open E571EdgeConflict E571VertexEdgeConflict E571ThetaFamily

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A non-good cycle homomorphism has a vertex defect or a physical-edge
conflict. -/
theorem badCycle_vertex_or_edge (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (h : BadCycleHom G RV RE k) :
    (∃ i j, i ≠ j ∧ (h.val i = h.val j ∨ RV (h.val i) (h.val j))) ∨
      (∃ a b c d, (cycleGraph (2*k)).Adj a b ∧ (cycleGraph (2*k)).Adj c d ∧
        s(h.val a,h.val b) ≠ s(h.val c,h.val d) ∧ RE s(h.val a,h.val b) s(h.val c,h.val d)) := by
  classical
  by_contra hneither
  have hvertex : ¬ ∃ i j, i ≠ j ∧ (h.val i = h.val j ∨ RV (h.val i) (h.val j)) :=
    fun hv => hneither (Or.inl hv)
  have hedge : ¬ ∃ a b c d, (cycleGraph (2*k)).Adj a b ∧ (cycleGraph (2*k)).Adj c d ∧
      s(h.val a,h.val b) ≠ s(h.val c,h.val d) ∧ RE s(h.val a,h.val b) s(h.val c,h.val d) :=
    fun he => hneither (Or.inr he)
  apply h.property
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    by_contra hdiff
    exact hvertex ⟨i,j,hdiff,Or.inl hij⟩
  · intro i j hdiff hrel
    exact hvertex ⟨i,j,hdiff,Or.inr hrel⟩
  · intro a b c d hab hcd hdiff hrel
    exact hedge ⟨a,b,c,d,hab,hcd,hdiff,hrel⟩

/-- Encode a bad cycle as a vertex-defective or edge-conflicting cycle. -/
noncomputable def badCycleToDefectSum (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (h : BadCycleHom G RV RE k) :
    VertexDefectiveCycleHom G RV k ⊕ EdgeConflictCycleHom G RE k := by
  classical
  by_cases hv : ∃ i j, i ≠ j ∧ (h.val i = h.val j ∨ RV (h.val i) (h.val j))
  · exact Sum.inl ⟨h.val,hv⟩
  · exact Sum.inr ⟨h.val,(badCycle_vertex_or_edge G RV RE k h).resolve_left hv⟩

/-- Forgetting the chosen kind of defect recovers the original cycle. -/
theorem badCycleToDefectSum_val (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (h : BadCycleHom G RV RE k) :
    Sum.elim (fun a : VertexDefectiveCycleHom G RV k => a.val)
      (fun b : EdgeConflictCycleHom G RE k => b.val) (badCycleToDefectSum G RV RE k h) = h.val := by
  classical
  unfold badCycleToDefectSum
  split <;> rfl

/-- The defect encoding cannot identify distinct cycle homomorphisms. -/
theorem badCycleToDefectSum_injective (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) : Function.Injective (badCycleToDefectSum G RV RE k) := by
  intro a b hab
  apply Subtype.ext
  have h := congrArg (Sum.elim (fun x : VertexDefectiveCycleHom G RV k => x.val)
    (fun y : EdgeConflictCycleHom G RE k => y.val)) hab
  simpa only [badCycleToDefectSum_val] using h

/-- All bad-cycle homomorphisms are covered by the sum of the vertex and
edge defect counts. -/
theorem badCycleHomCount_le_defects (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) : badCycleHomCount G RV RE k ≤
      Fintype.card (VertexDefectiveCycleHom G RV k) + Fintype.card (EdgeConflictCycleHom G RE k) := by
  classical
  have hc := Fintype.card_le_of_injective (badCycleToDefectSum G RV RE k)
    (badCycleToDefectSum_injective G RV RE k)
  simpa only [badCycleHomCount, Fintype.card_sum] using hc

/-- A fixed local-conflict budget for all edge and vertex defects of a
`2k`-cycle.  The `+1` accounts for vertex collisions. -/
def badCycleBudget (k qV qE : ℕ) : ℕ :=
  2*(2*k)^2 * ((k+1)*(qV+1) + k*qE)

/-- The actual number of bad `C_{2k}` homomorphisms has this local
second-moment bound.  `D` is a maximum vertex-degree bound; no bound on
the global number of edge or vertex conflicts is assumed. -/
theorem badCycleHomCount_sq_le (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (qV qE D k : ℕ) (hk : 2 ≤ k)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hmax : ∀ v, G.degree v ≤ D) :
    (badCycleHomCount G RV RE k)^2 ≤
      badCycleBudget k qV qE * D * totalPairedWalks G (k-1) * totalPairedWalks G k := by
  let A := Fintype.card (VertexDefectiveCycleHom G RV k)
  let B := Fintype.card (EdgeConflictCycleHom G RE k)
  have hcount : badCycleHomCount G RV RE k ≤ A+B := badCycleHomCount_le_defects G RV RE k
  have hv : A^2 ≤ (2*k)^2 * D*((k+1)*(qV+1)) *
      totalPairedWalks G (k-1) * totalPairedWalks G k :=
    card_vertexDefectiveCycleHom_sq_le G RV hsymV qV D k hk hV hmax
  have he : B^2 ≤ (2*k)^2 * D*(k*qE) *
      totalPairedWalks G (k-1) * totalPairedWalks G k :=
    card_edgeConflictCycleHom_sq_le G RE hsymE qE D k hk hE hmax
  have hadd : (A+B)^2 ≤ 2*(A^2+B^2) := by
    have ht := two_mul_le_add_sq A B
    nlinarith
  calc
    (badCycleHomCount G RV RE k)^2 ≤ (A+B)^2 := Nat.pow_le_pow_left hcount 2
    _ ≤ 2*(A^2+B^2) := hadd
    _ ≤ 2*((2*k)^2 * D*((k+1)*(qV+1)) * totalPairedWalks G (k-1) * totalPairedWalks G k +
        (2*k)^2 * D*(k*qE) * totalPairedWalks G (k-1) * totalPairedWalks G k) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add hv he)
    _ = badCycleBudget k qV qE * D * totalPairedWalks G (k-1) * totalPairedWalks G k := by
      unfold badCycleBudget
      ring

/-- In a host with no jointly clean theta, the ratio of the two adjacent
paired-walk moments is bounded by an explicit multiple of the maximum
host degree.  This is an unconditional consequence of the displayed
local conflict bounds, not an additional bad-cycle assumption. -/
theorem pairedWalks_le_of_joint_theta_free
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (qV qE D k : ℕ) (hk : 2 ≤ k)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hmax : ∀ v, G.degree v ≤ D) (p : ℕ) (hp : 2 ≤ p)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    totalPairedWalks G k ≤
      (p-1)^2 * badCycleBudget k qV qE * D * totalPairedWalks G (k-1) := by
  let H := totalPairedWalks G k
  let C := (p-1)^2 * badCycleBudget k qV qE * D * totalPairedWalks G (k-1)
  have hs : H ≤ (p-1) * badCycleHomCount G RV RE k := by
    dsimp only [H]
    rw [totalPairedWalks_eq_cycleHom_card G k hk]
    exact many_bad_cycle_homs_of_joint_theta_free G RV RE hsymV hsymE k hk p hp hfree
  have hb := badCycleHomCount_sq_le G RV RE hsymV hsymE qV qE D k hk hV hE hmax
  have hsq : H*H ≤ C*H := by
    calc
      H*H = H^2 := (pow_two H).symm
      _ ≤ ((p-1)*badCycleHomCount G RV RE k)^2 := Nat.pow_le_pow_left hs 2
      _ = (p-1)^2 * (badCycleHomCount G RV RE k)^2 := by rw [mul_pow]
      _ ≤ (p-1)^2 * (badCycleBudget k qV qE * D * totalPairedWalks G (k-1) * H) :=
        Nat.mul_le_mul_left _ hb
      _ = C*H := by dsimp [C]; ring
  by_cases hz : H = 0
  · simp [H, hz]
  · have hpos : 0 < H := Nat.pos_of_ne_zero hz
    exact Nat.le_of_mul_le_mul_right hsq hpos

/-- If the actual paired-walk moment grows faster than the explicit local
budget times the maximum degree, the host contains a genuinely
vertex- and edge-conflict-free `theta_{k,p}`. -/
theorem joint_theta_of_pairedWalks_growth
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (qV qE D k : ℕ) (hk : 2 ≤ k)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hmax : ∀ v, G.degree v ≤ D) (p : ℕ) (hp : 2 ≤ p)
    (hgrowth : (p-1)^2 * badCycleBudget k qV qE * D * totalPairedWalks G (k-1) <
      totalPairedWalks G k) :
    JointCleanCopy G RV RE (theta k hk p) := by
  by_contra hfree
  exact (not_lt_of_ge (pairedWalks_le_of_joint_theta_free G RV RE hsymV hsymE qV qE D k hk
    hV hE hmax p hp hfree)) hgrowth

end E571ConflictWalkAverage
