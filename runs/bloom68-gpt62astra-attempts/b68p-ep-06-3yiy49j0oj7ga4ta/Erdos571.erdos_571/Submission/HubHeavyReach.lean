import Submission.HubReservoir

/-! Exact-length reachability, without a minimum degree requirement. -/
namespace Hub.Heavy
open Finset SimpleGraph
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Classical in
noncomputable def reach : ℕ → V → Finset V
  | 0, x => {x}
  | n+1, x => (G.neighborFinset x).biUnion (reach n)

theorem card_reach {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) (n : ℕ) (x : V) :
    (reach G n x).card ≤ Δ^n := by
  classical
  induction n generalizing x with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach, pow_succ']
    refine (card_biUnion_le_card_mul _ _ _ (fun y _ => ih y)).trans ?_
    rw [G.card_neighborFinset_eq_degree]
    exact Nat.mul_le_mul_right _ (hdeg x)

theorem walk_mem_reach {n : ℕ} (p : Seq V n) (hw : IsWalk G p) :
    p (Fin.last n) ∈ reach G n (p 0) := by
  classical
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    let q : Seq V n := fun i => p i.succ
    have hq : IsWalk G q := fun i => hw i.succ
    exact mem_biUnion.mpr ⟨q 0, (G.mem_neighborFinset _ _).mpr (hw 0), ih q hq⟩

/-- Equal-length walks from opposite initial colors terminate at opposite
colors. Thus the two layers of the last-edge graph are disjoint in the host. -/
theorem disjoint_reach (c : G.Coloring (Fin 2)) (n : ℕ) {x w : V} (hc : c x ≠ c w) :
    Disjoint (reach G n x) (reach G n w) := by
  classical
  induction n generalizing x w with
  | zero => simpa [reach] using (fun (he : x = w) => hc (congrArg _ he))
  | succ n ih =>
    apply Finset.disjoint_left.mpr
    intro z hzx hzw
    obtain ⟨u,hu,hzu⟩ := mem_biUnion.mp hzx
    obtain ⟨v,hv,hzv⟩ := mem_biUnion.mp hzw
    have hu' := c.valid ((G.mem_neighborFinset _ _).mp hu)
    have hv' := c.valid ((G.mem_neighborFinset _ _).mp hv)
    have huv : c u ≠ c v := by
      revert hc hu' hv'
      generalize c x = a, c w = b, c u = d, c v = e
      fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> decide
    exact Finset.disjoint_left.mp (ih huv) hzu hzv

end Hub.Heavy
