import Submission.NearGeomBase
import Submission.DesignNearMean

/-! # Actual irregular edges are covered by one-endpoint row failures

The graph is the ordered antidiagonal graph, not its simple graph of keys.
The finite cover even includes irregular loops: any subpool, in particular the
nonloop pool used for rare events, can be charged without a diagonal correction.
-/
noncomputable section
namespace Erdos66.Assembly.Design
open Finset Filter Topology NearMean Schedule
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

/-- Sum of endpoint *products*, keeping every ordered natural edge name. -/
def edgeWeight (z : ℕ × ℕ) : ℝ :=
  (W.S.keyProb 32 W.lay (W.lay.key z.1):ℝ)*W.S.keyProb 32 W.lay (W.lay.key z.2)

lemma edgeWeight_nonneg (z : ℕ × ℕ) : 0 ≤ W.edgeWeight z :=
  mul_nonneg (W.S.keyProb 32 W.lay (W.lay.key z.1)).property.1
    (W.S.keyProb 32 W.lay (W.lay.key z.2)).property.1

def commonFactors (s t : ℕ) := Ico (max (W.lay.lo s) (W.lay.lo t)) (min (W.lay.hi s) (W.lay.hi t))

@[simp] lemma mem_commonFactors {s t f : ℕ} : f ∈ W.commonFactors s t ↔ W.lay.Common s t f := by
  simp only [commonFactors,mem_Ico,Geom.Layout.Common,Geom.Layout.Active]; omega

lemma card_commonFactors_le (s t : ℕ) : (W.commonFactors s t).card ≤ W.S.W.m (max s t) := by
  rw [commonFactors,Nat.card_Ico]; change min (s+1) (t+1) - max (W.S.W.b s+1) (W.S.W.b t+1) ≤ _
  have := W.S.W.cut s; have := W.S.W.length_mono (le_max_left s t); omega

/-- Convert a failed *actual* regularity flag, with its actual tag and physical
incoming carries, to the target-specific one-endpoint predicate of the DP. -/
theorem badAt_of_not_regularAt {s t n f : ℕ} {z : ℕ × ℕ} (hz : z ∈ W.lay.edges s t n)
    (hf : W.lay.Common s t f) (h : ¬ W.lay.regularAt f n z) : W.badAt n f z.1 :=
  GuardedCell.badFirst_of_not_reg W.fam W.S.start Ladder.topEnd (W.S.occ 32) f _ _ _ _ _ _ _
    (Geom.carry_le_one W.lay.hM f z) (Geom.Layout.near_compatible (W.lay.mem_edges.mp hz).1)
    (Geom.Layout.digs_mem_fiber hz hf) h

/-- The alternative for the second endpoint uses the *reversed actual fiber*.
No symmetry of the first-code classes is assumed. -/
theorem exists_badAt_of_not_good {s t n : ℕ} {z : ℕ × ℕ} (hz : z ∈ W.lay.edges s t n)
    (hb : ¬ W.lay.Good s t n z) : ∃ f ∈ W.commonFactors s t, W.badAt n f z.1 ∨ W.badAt n f z.2 := by
  classical
  by_contra! h
  apply hb; intro f hf
  have no := h f ((W.mem_commonFactors).2 hf)
  exact ⟨not_not.mp (fun hn ↦ no.1 (W.badAt_of_not_regularAt hz hf hn)),
    not_not.mp (fun hn ↦ no.2 (W.badAt_of_not_regularAt (Geom.Layout.swap_edges.mpr hz) hf.symm hn))⟩

/-- Single-endpoint charge, with both original mask gates retained. -/
def hitMass (s t n f : ℕ) := weighted W.S 32 W.lay s t n (fun x ↦ gates W.lay s t n x ∧ W.badAt n f x)

/-- The graph/slice identity also holds for arbitrary subpools of the actual
edge pool. In particular the product is not changed on parallel edges. -/
theorem sum_subpool_eq_weighted {s t n : ℕ} {X : Finset (ℕ × ℕ)} (hX : X ⊆ W.lay.edges s t n) :
    ∑ z ∈ X, W.edgeWeight z = weighted W.S 32 W.lay s t n (fun x ↦ (x,n-x) ∈ X) := by
  calc
    _ = ∑ z ∈ X, (W.S.keyProb 32 W.lay (W.lay.keyAt s z.1) : ℝ) * W.S.keyProb 32 W.lay (W.lay.keyAt t z.2) := by
      apply sum_congr rfl; intro z hz; obtain ⟨_,hs,ht,_,_⟩ := W.lay.mem_edges.mp (hX hz)
      simp only [edgeWeight,Geom.Layout.key,hs,ht]
    _ = _ := sum_edges_eq_weighted X (· ∈ X) (fun z ↦ ⟨fun hz ↦ by
      obtain ⟨hn,hs,ht,_,_⟩ := W.lay.mem_edges.mp (hX hz); exact ⟨hn,hs,ht,hz⟩, fun h ↦ h.2.2.2⟩)

open Classical in
private theorem sum_cover {α ι : Type*} (S : Finset α) (C : Finset ι) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (Q : α → Prop) (L R : ι → α → Prop) (hc : ∀ x ∈ S, Q x → ∃ f ∈ C, L f x ∨ R f x) :
    ∑ x ∈ S.filter Q, w x ≤ ∑ f ∈ C, ((∑ x ∈ S.filter (L f), w x) + ∑ x ∈ S.filter (R f), w x) := by
  simp only [sum_filter,←sum_add_distrib]; rw [sum_comm (s := C)]
  apply sum_le_sum; intro x hx
  let v f := (if L f x then w x else 0) + (if R f x then w x else 0)
  have hv f : 0 ≤ v f := add_nonneg (by split_ifs <;> simp [hw]) (by split_ifs <;> simp [hw])
  change (if Q x then w x else 0) ≤ ∑ f ∈ C, v f
  split_ifs with hq
  · obtain ⟨f,hf,h⟩ := hc x hx hq; apply le_trans _ (single_le_sum (fun i _ ↦ hv i) hf)
    rcases h with h|h <;> simp [v,h] <;> split_ifs <;> simp [hw]
  · exact sum_nonneg fun i _ ↦ hv i

/-- The unconditional finite union bound, before any flatness/limit estimates.
`X` may also exclude all equal-key edges. -/
theorem sum_bad_le_hits {s t n : ℕ} {X : Finset (ℕ × ℕ)}
    (hX : X ⊆ W.lay.edges s t n \ W.lay.goodEdges s t n) :
    ∑ z ∈ X, W.edgeWeight z ≤ ∑ f ∈ W.commonFactors s t, (W.hitMass s t n f + W.hitMass t s n f) := by
  classical
  let G := gates W.lay s t n
  let L f x := G x ∧ W.badAt n f x
  let R f x := G x ∧ W.badAt n f (n-x)
  have hc (x) (_ : x ∈ slice W.lay s t n) (hx : (x,n-x) ∈ X) :
      ∃ f ∈ W.commonFactors s t, L f x ∨ R f x := by
    obtain ⟨he,hb⟩ := mem_sdiff.mp (hX hx); obtain ⟨_,_,_,hl,hr⟩ := W.lay.mem_edges.mp he
    obtain ⟨f,hf,h⟩ := W.exists_badAt_of_not_good he (fun hg ↦ hb (W.lay.mem_goodEdges.mpr ⟨he,hg⟩))
    exact ⟨f,hf,h.imp (fun h ↦ ⟨⟨hl,hr⟩,h⟩) (fun h ↦ ⟨⟨hl,hr⟩,h⟩)⟩
  rw [W.sum_subpool_eq_weighted (hX.trans sdiff_subset)]
  apply (sum_cover (slice W.lay s t n) (W.commonFactors s t) (keyWeight W.S 32 W.lay n)
    (keyWeight_nonneg n) _ L R hc).trans
  apply sum_le_sum; intro f _
  apply add_le_add (le_refl (W.hitMass s t n f))
  change weighted W.S 32 W.lay s t n (R f) ≤ _
  rw [W.weighted_swap]; apply weighted_mono; intro y hy h
  obtain ⟨⟨h₁,h₂⟩,hb⟩ := h
  have e := Nat.sub_sub_self (mem_slice.mp hy).1
  exact ⟨⟨by simpa only [e] using h₂,h₁⟩,by simpa only [e] using hb⟩

/-- Transfer one normalized bad-row count to an endpoint-product charge. The
geometric maturity cutoff does not depend on `ε` (even if `ε=0`). -/
theorem hitMass_le_of_cyclic : ∀ᶠ j in atTop, ∀ s t n f : ℕ, max s t=j → Adj s t → W.lay.Common s t f →
    ∀ ε : ℝ, 0 ≤ ε → densityInv W.S s t * W.cyclicBadFirst s t n f / W.S.B j ≤ ε →
    W.hitMass s t n f ≤ 8*ε*Real.log n := by
  filter_upwards [exceptional_cyclic_le W.aligned (by decide)] with j h s t n f e hst hf ε hε hcy
  subst j; apply h s t n rfl hst (W.tag_period _) _ (W.badRow s n f) (gateRow W.lay t) ε hε
  · intro x _ hx; exact (W.rows_bad_iff (hf.1.2.trans_le (Nat.succ_le_succ (le_max_left ..)))).2 hx
  · exact (div_le_iff₀ (Nat.cast_pos.mpr (W.S.B_pos _))).1 hcy

/-- Per ordered stage pair: `16 * #common * ε * log n`. The normalized
hypothesis is only on the concrete first-endpoint count (in each order); it
does not assume any weighted estimate or a bound on an abstract bad subgraph. -/
theorem sum_bad_le_of_cyclic : ∀ᶠ j in atTop, ∀ s t n : ℕ, max s t=j → Adj s t →
    ∀ ε : ℝ, 0 ≤ ε → (∀ f ∈ W.commonFactors s t,
      densityInv W.S s t * W.cyclicBadFirst s t n f / W.S.B j ≤ ε ∧
      densityInv W.S t s * W.cyclicBadFirst t s n f / W.S.B j ≤ ε) →
    ∀ X ⊆ W.lay.edges s t n \ W.lay.goodEdges s t n,
      ∑ z ∈ X, W.edgeWeight z ≤ 16*((W.commonFactors s t).card:ℝ)*ε*Real.log n := by
  filter_upwards [W.hitMass_le_of_cyclic] with j h s t n e hst ε hε hc X hX
  apply (W.sum_bad_le_hits hX).trans
  calc _ ≤ ∑ _ ∈ W.commonFactors s t, (8*ε*Real.log n + 8*ε*Real.log n) := by
         apply sum_le_sum; intro f hf; have hh := (W.mem_commonFactors).1 hf
         exact add_le_add (h s t n f e hst hh ε hε (hc f hf).1)
           (h t s n f ((max_comm ..).trans e) ⟨hst.2,hst.1⟩ hh.symm ε hε (hc f hf).2)
       _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end Erdos66.Assembly.Design
