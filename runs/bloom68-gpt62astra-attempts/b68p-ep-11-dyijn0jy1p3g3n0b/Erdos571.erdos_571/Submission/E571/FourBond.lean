import Submission.E571.FourBondForest
import Submission.E571.ShortHandoff

/-!
# The sparse four-bond branch (`j = 3`, `k = 4`)

`ShortPrep.sparse_four_of_not_thin` already implements the positive mass
reduction and eliminates the rich-tag alternative by the common-tag forest.
Here the bounded-degree alternative also produces an **actual** `FullAmple`
tuple, for an arbitrary finite kernel. No long-socket or port assumption.

`FourBond.sparse_suffices` is finite and uses the same host and passing
threshold as the handoff. Its constants are fixed before choosing either.
`HostSeq.thin_three_of_four_bonds` is the resulting path-induction input.
-/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical BigOperators
namespace Erdos571.Upper
namespace FourBond
open ShortPrep ShortRouting

/-- The local sufficiency half of the handoff. Request `#K.A` reserved tags
(one available for every terminal). The actual-degree parameter of `prep.J`
is irrelevant *after* the rich/sparse fork: we build new actual first-edge
cores from the surviving row packings, not from that original `J`. -/
theorem sparse_suffices {β : ℝ} (H : HostSeq β) (K : Kernel) (N C F : ℕ) :
    ∃ A₁ D₀ : ℕ, ∀ {i L A : ℕ} {w : H.V i}
      (prep : Prepared H i 2 (Fintype.card K.A) C L A w), SparseFour prep K N F →
      A₁ ≤ A → D₀ ≤ H.K*H.d i → ∃ v, K.FullAmple 4 (H.G i) N v := by
  classical
  let m := Fintype.card K.A
  let P := forestBudget K N
  let L₂ := (N+1)*(P+1) + 2*(P+3) + 1
  let factor := F*(2*(4*C))^m
  let Q := L₂*m*factor + 1
  let B := Q+L₂+(P+1)
  let cost := starBudget K (N+1)+m
  refine ⟨cost+2*(2*(2*C)*B+B)+(P+1), (2*(4*C))*m+1, ?_⟩
  intro i L A w prep s hA hD
  let D := H.K*H.d i
  let G := H.G i
  let U := prep.pool \ s.excluded
  have hd : 0 < D := by change _ ≤ D at hD; omega
  have dd : D ≤ D^2 := by nlinarith only [Nat.mul_le_mul_left D hd]
  have der (x) : (G.neighborFinset x).card ≤ D := (G.card_neighborFinset_eq_degree x).le.trans (H.degHi i x)
  have hU : U.card ≤ D^2 := (card_le_card (sdiff_subset.trans prep.pool_sub)).trans (card_points H i 2 w)
  have row (b) (hb : b ∈ s.tags) : D^2 ≤ 4*C * (U.filter (fun u => Bright G s.excluded U B u b)).card := by
    rw [show 4*C = 2*(2*C) by omega]
    apply bright_row s.excluded U b (A := A) (by dsimp [B]; omega) (s.row b hb)
    · exact (card_biUnion_le_card_mul (G.neighborFinset b) _ D (fun z _ => der z)).trans
        ((Nat.mul_le_mul_right _ (der b)).trans_eq (pow_two D).symm)
    · have := s.bound; change s.excluded.card ≤ cost at this; omega
  -- Reverse the point/tag roles in the finite common-list selection. Every
  -- remaining *tag* has a fixed bright fraction of the original point scale.
  obtain ⟨S,hSU,hSc,W,hW,hWc,cross⟩ := reserve (fun b u => Bright G s.excluded U B u b) m
    (pow_pos hd 2) hd (by change _ ≤ D at hD; omega)
    hU s.many row
  change D ≤ factor*W.card at hWc
  obtain ⟨a,ha⟩ := Embedding.exists_of_card_le_finset (α := K.A) hSc.ge
  obtain ⟨r,hr⟩ := Embedding.exists_of_card_le_finset (α := K.A) prep.card_reserved.ge
  have asub (x) : a x ∈ U := hSU (ha (Set.mem_range_self x))
  have rsub (x) : r x ∈ prep.reserved := hr (Set.mem_range_self x)
  have sep (x y) : a x ≠ r y := fun eq => (mem_sdiff.mp (asub x)).2 (eq ▸ s.reserve_sub (rsub y))
  have families (x : K.A) (b : H.V i) : ∃ f : Fan G s.excluded (a x) b, b ∈ W →
      B ≤ f.states.card ∧ ∀ y ∈ f.states, B ≤ (U.filter (G.Adj y)).card := by
    by_cases hb : b ∈ W
    · obtain ⟨f,hf⟩ := cross b hb (a x) (ha (Set.mem_range_self x)); exact ⟨f,fun _ => hf⟩
    · exact ⟨emptyFan ..,fun h => (hb h).elim⟩
  choose f hf using families
  have sumDeg : (∑ x, (G.neighborFinset (a x)).card) ≤ m*D := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,m] using sum_le_sum (s := univ) (fun x _ => der (a x))
  have pos : 0 < W.card := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hWc; omega
  have mass : L₂*(∑ x, (G.neighborFinset (a x)).card) < Q*W.card := calc
    _ ≤ L₂*(m*D) := Nat.mul_le_mul_left _ sumDeg
    _ ≤ L₂*(m*(factor*W.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hWc)
    _ = (L₂*m*factor)*W.card := by ring
    _ < Q*W.card := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos
  obtain ⟨moves⟩ := moves_of_fans a r sep f hW (fun z hz => Nat.le_of_lt_succ (s.cap z hz))
    (fun x b hb => (show Q+L₂ ≤ B by dsimp [B]; omega).trans (hf x b hb).1)
    (fun x b hb => (hf x b hb).2) (fun u hu x => prep.pass_reserved u (mem_sdiff.mp hu).1 _ (rsub x))
    mass (by dsimp only [L₂]; omega) (by dsimp only [L₂]; omega) (by dsimp only [B]; omega) (by omega : P+1 ≤ A)
  exact fullAmple_of_moves K moves (le_refl P)

end FourBond

namespace HostSeq
variable {β : ℝ} (H : HostSeq β) (K : Kernel)

/-- Exceptional `(j,k)=(3,4)` input to increasing-length path induction.
Only the two-link light test and exclusion of one fixed full threshold are
assumed. The conclusion is on ordinary three-walks, not the pivot law. -/
theorem thin_three_of_four_bonds {A₀ : ℕ} (arm : H.Light 2)
    (avoid : ∀ i (v : K.A → H.V i), ¬ K.FullAmple 4 (H.G i) A₀ v) : H.Thin 3 3 := by
  by_contra bad
  obtain ⟨C,F,_,_,prepare⟩ := ShortPrep.sparse_four_of_not_thin H K arm bad avoid (Fintype.card K.A)
  obtain ⟨A₁,D₀,force⟩ := FourBond.sparse_suffices H K A₀ C F
  obtain ⟨i,_,_,_,prep,_,hA,hD,⟨s⟩⟩ := prepare 0 A₁ D₀
  obtain ⟨v,hv⟩ := force prep s hA hD
  exact avoid i v hv

/-- Positive ordinary mass at every three-link threshold forces an actual
full tuple at *any* requested output threshold (on some sequence member). -/
theorem exists_fullAmple_four_of_not_thin (arm : H.Light 2) (bad : ¬H.Thin 3 3) (A₀ : ℕ) :
    ∃ (i : ℕ) (v : K.A → H.V i), K.FullAmple 4 (H.G i) A₀ v := by
  by_contra! avoid
  exact bad (H.thin_three_of_four_bonds K arm avoid)

end HostSeq
end Erdos571.Upper
