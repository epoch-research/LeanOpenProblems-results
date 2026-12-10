import Submission.DenseAccounting
import Submission.OuterBuild
import Submission.QuotientFrames
import Submission.TripleFrames
import Submission.ThinFrames
import Submission.Backbone
import Submission.SelectLinks
import Submission.FramedRouting
import Submission.Telescope
import Submission.CostBridge

/-!
# The linear bound

In a dense region we keep one proxy per routing class. An exterior edge is
accounted for in a lifted child piece, a pair at an exterior center, or the
bipartite cut to the shell. We combine those frames with the internal ones
*before* routing them. Thus the child price is charged only once, and all new
costs are proportional to the size of the eliminated region, even if the
exterior is very large. The sparse separator and the bounded induction weight
in `Telescope` then give the uniform bound.
-/

namespace EG184

private abbrev shellFactor : ℕ := 2 * (1 + 64^4)
private abbrev extFactor : ℕ := 20 + shellFactor

private theorem exterior_frames (g : Region) (O : OuterData g) {k : ℕ} (hk : Cost O.Q.E.val k) :
    ∃ P : Framing g.outer.val, P.price ≤ k + extFactor*g.s ∧ P.OK g (2*g.D) := by
  classical
  obtain ⟨Q, hQ, okQ⟩ := quotient_frames g O.Q hk
  obtain ⟨B, hB, okB⟩ := triple_frames g O.P
  have hd : Disjoint g.W g.Z := Finset.disjoint_left.mpr
    (fun _ hw hz => (Finset.mem_sdiff.mp (g.core.Z_sub hz)).2 hw)
  have shell := cost_between_parts g.F hd
  have cap : 2 * (g.W ∪ g.Z).card ≤ shellFactor * g.s := by
    have h := Finset.card_union_le g.W g.Z
    have := g.core.Z_card
    change 2*(g.W ∪ g.Z).card ≤ (2 * (1 + 64^4)) * g.W.card
    omega
  have pay := shell.mono cap
  rw [← O.account]
  refine ⟨(Q.add B).add (Framing.ofCost pay), ?_, ?_⟩
  · simp only [Framing.price_add, Framing.price_ofCost]
    change _ ≤ k + (20+shellFactor)*g.s
    rw [Nat.add_mul]; omega
  · simpa only [Nat.add_zero, two_mul] using (okQ.add okB).add (Framing.ok_ofCost pay g)

private abbrev eliminationFactor : ℕ := extFactor + 5 + 2 + 4

private theorem eliminate_region (g : Region) :
    ∃ (V : Finset ℕ) (J : Finset Edge), Valid V J ∧ V.card < g.m ∧
      ∀ k, Cost J.val k → Cost g.F.val (k + (eliminationFactor*2)*(g.m-V.card)) := by
  classical
  obtain ⟨O⟩ := outerData_exists g
  obtain ⟨thin, tp, to₁⟩ := thin_frames g
  obtain ⟨links, back, sub, degree, bp, bo⟩ := backbone_framing g (hasLinks g)
  refine ⟨O.Q.V, O.Q.E, O.Q.valid, O.smaller, ?_⟩
  intro k hk
  obtain ⟨ext, xp, xo⟩ := exterior_frames g O hk
  have covered := dense_account g ext thin back xp xo tp to₁ bp bo sub degree
    (fun P hok => framed_routing g P hok links degree)
  apply covered.mono
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left eliminationFactor O.loss).trans_eq
    (Nat.mul_assoc ..).symm) k

/-- A graph above the sparse threshold reduces to one smaller graph. The cost
of lifting its partition is paid by the drop in vertex count. -/
theorem dense_reduction : ∃ M C : ℕ, ∀ {S : Finset ℕ} {F : Finset Edge},
    M ≤ S.card → Valid S F → S.card^2 / (S.card.log2+1)^4 < F.card →
    ∃ (V : Finset ℕ) (J : Finset Edge), Valid V J ∧ V.card < S.card ∧
      ∀ k, Cost J.val k → Cost F.val (k+C*(S.card-V.card)) := by
  obtain ⟨M, h⟩ := dense_core_gap 100000
  refine ⟨M, eliminationFactor*2, ?_⟩
  intro S F hm hv he
  obtain ⟨p,W,Z,hp,hcore⟩ := h hm hv he
  obtain ⟨T,us,hcls⟩ := dense_classes hp hcore.p_upper hcore.W_sub Finset.sdiff_subset
    hcore.degree hcore.outside
  obtain ⟨R,hres⟩ := hcls.reserve (by omega) hcore.p_upper hcore.W_sub hcore.W_card
  exact eliminate_region ⟨S,F,W,Z,T,R,us,p,hp,hv,hcore,hcls,hres⟩

/-- Uniform linear size for finite simple edge lists. -/
theorem linear_bound : ∃ C : ℕ, ∀ (S : Finset ℕ) (F : Finset Edge),
    Valid S F → Cost F.val (C*S.card) := uniform_of_dense_reduction dense_reduction

end EG184
