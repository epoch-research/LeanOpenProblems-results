import Submission.Erdos571.DualCensusJoin
import Submission.Erdos571.DualCensusSlots

/-! The incompatible-pair estimate. Charge every defective stitched walk to
an unordered pair of cyclic slots and a witness (vertex or edge mark). The
cardinalities on the right are *unrestricted* closed-walk counts, so they
can be evaluated by the two-slot trace estimates. -/
namespace E571Work.Dual
open Finset
noncomputable section
open scoped Classical
namespace Census
variable {V M : Type} [Fintype V] [Fintype M] (H : Host V M)

def slotPairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun t ↦ t.1 < t.2)

lemma card_slotPairs (n : ℕ) : (slotPairs n).card = n.choose 2 := by
  simp only [slotPairs, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Union bound over increasing slot pairs and individual witnesses. -/
lemma card_defective_le (n : ℕ) (x : V) : (defective H n x).card ≤
    ∑ t ∈ slotPairs n, ((∑ z : V, (fixed H t.1 t.2 (fun u _ ↦ u = z) x).card) +
      ∑ c : M, (fixed H t.1 t.2 (fun u v ↦ c ∈ H.marks u v) x).card) := by
  let A (t : Fin n × Fin n) (z : V) := fixed H t.1 t.2 (fun u _ ↦ u = z) x
  let B (t : Fin n × Fin n) (c : M) := fixed H t.1 t.2 (fun u v ↦ c ∈ H.marks u v) x
  let U (t : Fin n × Fin n) := (univ.biUnion (A t)) ∪ (univ.biUnion (B t))
  have sub : defective H n x ⊆ (slotPairs n).biUnion U := by
    intro r hr; rcases mem_filter.mp hr with ⟨hroute,i,j,hij,hcl⟩
    refine mem_biUnion.mpr ⟨(i,j), mem_filter.mpr ⟨mem_univ _,hij⟩, ?_⟩
    rcases hcl with h|⟨c,hi,hj⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨r i.castSucc,mem_univ _,(mem_fixed_iff H i j _ x r).mpr ⟨hroute,rfl,h.symm⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_univ _,(mem_fixed_iff H i j _ x r).mpr ⟨hroute,hi,hj⟩⟩)
  apply (card_le_card sub).trans card_biUnion_le |>.trans
  apply sum_le_sum; intro t _
  exact (card_union_le _ _).trans (add_le_add card_biUnion_le card_biUnion_le)
end Census

variable {V M : Type} [Fintype V] [Fintype M] (H : Host V M)

/-- Indexed bad pairs of positive length. There is no minimum-degree
hypothesis, and `MarkMoment` is the only numerical mark hypothesis. -/
theorem totalBad_le_of_pos {k b B : ℕ} {D : ℝ} (hk : 0 < k) (hm : MarkMoment H D b B)
    (hD : ∀ v, (H.G.degree v : ℝ) ≤ D) :
    TotalBad H k ≤ ((2*k).choose 2 : ℝ) * (1+(b:ℝ)*B) * D * W H (k-1) := by
  let n := k+k
  let vcost (t : Fin n × Fin n) (x : V) :=
    ∑ z : V, ((Census.fixed H t.1 t.2 (fun u _ ↦ u = z) x).card : ℝ)
  let mcost (t : Fin n × Fin n) (x : V) :=
    ∑ c : M, ((Census.fixed H t.1 t.2 (fun u v ↦ c ∈ H.marks u v) x).card : ℝ)
  have hcard (x : V) : ((Census.defective H n x).card : ℝ) ≤
      ∑ t ∈ Census.slotPairs n, (vcost t x + mcost t x) := by
    dsimp only [vcost, mcost]; exact_mod_cast Census.card_defective_le H n x
  have cost (t : Fin n × Fin n) (ht : t ∈ Census.slotPairs n) :
      (∑ x, (vcost t x + mcost t x)) ≤ D * W H (k-1) + (b:ℝ)*B*D*W H (k-1) := by
    have hij : t.1 < t.2 := (mem_filter.mp ht).2
    rw [sum_add_distrib]; apply add_le_add
    · dsimp only [vcost]; rw [sum_comm]; exact Census.fixed_vertex_le H hij hD
    · dsimp only [mcost]; rw [sum_comm]; exact Census.fixed_mark_le H hij hm
  calc
    _ ≤ ∑ x, ((Census.defective H n x).card : ℝ) := Census.totalBad_le_defective H hk
    _ ≤ ∑ x, ∑ t ∈ Census.slotPairs n, (vcost t x + mcost t x) := sum_le_sum fun x _ ↦ hcard x
    _ = ∑ t ∈ Census.slotPairs n, ∑ x, (vcost t x + mcost t x) := sum_comm
    _ ≤ ∑ _t ∈ Census.slotPairs n, (D * W H (k-1) + (b:ℝ)*B*D*W H (k-1)) := sum_le_sum cost
    _ = _ := by rw [sum_const, nsmul_eq_mul, Census.card_slotPairs, show n = 2*k by dsimp [n]; omega]; ring

/-- The bad-cycle estimate at the lengths used by the transfer. -/
theorem totalBad_le {k b B : ℕ} {D : ℝ} (hk : 1 < k) (hm : MarkMoment H D b B)
    (hD : ∀ v, (H.G.degree v : ℝ) ≤ D) :
    TotalBad H k ≤ ((2*k).choose 2 : ℝ) * (1+(b:ℝ)*B) * D * W H (k-1) :=
  totalBad_le_of_pos H (by omega) hm hD

/-- The version with only the original edge-list and degree assumptions. -/
theorem totalBad_le_of_bounded {k b B : ℕ} {D : ℝ} (hk : 0 < k) (hb : Bounded H b B)
    (hD : ∀ v, (H.G.degree v : ℝ) ≤ D) :
    TotalBad H k ≤ ((2*k).choose 2 : ℝ) * (1+(b:ℝ)*B) * D * W H (k-1) :=
  totalBad_le_of_pos H hk (markMoment_of_markFormula H hb hD (markFormula H)) hD

end
end E571Work.Dual
