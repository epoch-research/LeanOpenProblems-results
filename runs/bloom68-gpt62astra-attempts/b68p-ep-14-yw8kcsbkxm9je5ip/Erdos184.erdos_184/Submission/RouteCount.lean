import Submission.LocalDefs

/-! # Choosing clean routing resources

The used edge set is fixed during one request. We exclude its high-degree
vertices and the externally forbidden vertices. A bridge can then be lost
to a vertex (bounded bank load) or to an edge (pairwise disjoint stocks
within the bank). A common neighbor can be lost to either end's used degree.
-/

namespace EG184.Local.RouteConstruction
set_option exponentiation.threshold 1100

variable {t : ℕ} {A S : Finset ℕ} {E : Edges} {C : Classes t A S E}
  {D : Stocks t A S E C} {col : ℕ → Hue}

private lemma scale_lt {c i j : ℕ} (hc : c < t) (hij : i < j) : c*t^i < t^j := by
  have ht : 0 < t := by omega
  calc
    _ < t*t^i := Nat.mul_lt_mul_of_pos_right hc (pow_pos ht _)
    _ = t^(i+1) := (pow_succ' t i).symm
    _ ≤ t^j := Nat.pow_le_pow_right ht hij

/-- Saturation is only tested on the ambient vertex set: every vertex we
use, including every codegree witness, will belong to it. -/
def heavy (t : ℕ) (A : Finset ℕ) (used : Edges) :=
  A.filter fun z => t^960 ≤ degree used z

def forbidden (t : ℕ) (A : Finset ℕ) (used : Edges) (bad : Finset ℕ) :=
  bad ∪ heavy t A used

private lemma heavy_card (ht : 0 < t) (used : Edges) (hu : used.card ≤ t^1006) :
    (heavy t A used).card ≤ 2*t^46 := by
  have hc : (heavy t A used).card * t^960 ≤ used.card * 2 := by
    apply Finset.card_mul_le_card_mul (fun (z : ℕ) (e : Edge) => z ∈ e)
    · intro z hz; exact (Finset.mem_filter.mp hz).2
    · intro e _
      have hs : Finset.bipartiteBelow (fun (z : ℕ) (e : Edge) => z ∈ e) (heavy t A used) e ⊆ e.toFinset :=
        fun z hz => Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
      exact (Finset.card_le_card hs).trans (by rw [Sym2.card_toFinset]; split <;> decide)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 960)
  calc
    _ ≤ used.card * 2 := hc
    _ ≤ t^1006 * 2 := Nat.mul_le_mul_right _ hu
    _ = (2*t^46)*t^960 := by rw [Nat.mul_assoc, ← pow_add, Nat.mul_comm]

lemma forbidden_card (ht : 4 ≤ t) {used : Edges} (hu : used.card ≤ t^1006)
    {bad : Finset ℕ} (hb : bad.card ≤ t^5) : (forbidden t A used bad).card ≤ t^48 := by
  have h₁ := heavy_card (A := A) (by omega : 0 < t) used hu
  have h₂ := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 5 ≤ 46)
  have h₃ := scale_lt (by omega : 3 < t) (by decide : 46 < 48)
  have h₄ := Finset.card_union_le bad (heavy t A used)
  unfold forbidden
  omega

lemma end_clean (ht : 4 ≤ t) {used : Edges} {bad : Finset ℕ} {x : ℕ}
    (hx : x ∉ bad) (hdeg : degree used x ≤ 2*t^950) : x ∉ forbidden t A used bad := by
  have hlt := scale_lt (by omega : 2 < t) (by decide : 950 < 960)
  intro h
  rcases Finset.mem_union.mp h with hb | hh
  · exact hx hb
  · exact hlt.not_ge ((Finset.mem_filter.mp hh).2.trans hdeg)

lemma deg_of_clean {used : Edges} {bad : Finset ℕ} {z : ℕ} (hz : z ∈ A)
    (hf : z ∉ forbidden t A used bad) : degree used z < t^960 := by
  exact lt_of_not_ge fun h => hf (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h⟩))

/-- At a given vertex different neighbors give different unordered edges. -/
private lemma neighbors_le_degree (used : Edges) (x : ℕ) :
    (Rotation.neighbors A used x).card ≤ degree used x := by
  change _ ≤ (used.filter (x ∈ ·)).card
  apply Finset.card_le_card_of_injOn (fun z => s(x,z))
  · exact fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, Sym2.mem_mk_left ..⟩
  · exact fun _ _ _ _ h => Sym2.congr_right.mp h

/-- A two-edge lift, respecting both the vertex channel and edge freshness. -/
lemma common_step (ht : 4 ≤ t) (R : Reservoir C D col) (l : Hue) (used : Edges)
    {F : Finset ℕ} (hF : F.card ≤ t^48) {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A)
    (huv : AdjC t A E u v) (hdu : degree used u < t^960) (hdv : degree used v < t^960) :
    ∃ z ∈ A, z ∉ F ∧ col z = l ∧ s(u,z) ∈ R.R l \ used ∧ s(z,v) ∈ R.R l \ used := by
  let N := Rotation.neighbors A used
  let B := F ∪ (N u ∪ N v)
  have hc : B.card < t^989 := by
    have hu' : (N u).card ≤ degree used u := neighbors_le_degree ..
    have hv' : (N v).card ≤ degree used v := neighbors_le_degree ..
    have h₁ := Finset.card_union_le (N u) (N v)
    have h₂ := Finset.card_union_le F (N u ∪ N v)
    have h₃ := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 48 ≤ 960)
    have h₄ := scale_lt (by omega : 3 < t) (by decide : 960 < 989)
    dsimp only [B]; omega
  obtain ⟨z, hz, hzB⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_le (R.common u hu v hv huv l))
  obtain ⟨hcom,hzl⟩ := Finset.mem_filter.mp hz
  obtain ⟨hzA,huz,hvz⟩ := Finset.mem_filter.mp hcom
  have hf : z ∉ F := fun h => hzB (Finset.mem_union_left _ h)
  have fresh : z ∉ N u ∪ N v := fun h => hzB (Finset.mem_union_right _ h)
  have xu : s(u,z) ∉ used := fun h => fresh (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzA,h⟩))
  have xv : s(v,z) ∉ used := fun h => fresh (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzA,h⟩))
  exact ⟨z,hzA,hf,hzl,Finset.mem_sdiff.mpr ⟨huz,xu⟩, Sym2.eq_swap ▸ Finset.mem_sdiff.mpr ⟨hvz,xv⟩⟩

/-- In the same stock at most one word is lost per used edge. -/
private lemma edge_load {B : Finset Word} (hd : (B : Set Word).PairwiseDisjoint edgeSet) (e : Edge) :
    (B.filter fun w => e ∈ edgeSet w).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro w hw v hv
  obtain ⟨hwB,hew⟩ := Finset.mem_filter.mp hw
  obtain ⟨hvB,hev⟩ := Finset.mem_filter.mp hv
  exact Classical.byContradiction fun hne => Finset.disjoint_left.mp (hd hwB hvB hne) hew hev

/-- Choose an oriented, entirely clean sampled bridge for one class hop. -/
lemma clean_bridge (ht : 4 ≤ t) (R : Reservoir C D col) (l : Hue)
    {used : Edges} (hu : used.card ≤ t^1006) {F : Finset ℕ} (hF : F.card ≤ t^48)
    {i j : ℕ} (hij : D.link i j) : ∃ w ∈ D.bank i j,
      (∀ z ∈ w, col z = l ∧ z ∉ F) ∧ edgeSet w ⊆ R.R l \ used := by
  classical
  let B := D.bank i j
  have ok := D.ok hij
  let V := F.biUnion fun z => B.filter fun w => z ∈ w
  let U := used.biUnion fun e => B.filter fun w => e ∈ edgeSet w
  have hV : V.card ≤ t^978 := calc
    V.card ≤ F.card*t^930 := Finset.card_biUnion_le_card_mul _ _ _ fun z _ => ok.load z
    _ ≤ t^48*t^930 := Nat.mul_le_mul_right _ hF
    _ = t^978 := (pow_add t 48 930).symm
  have hU : U.card ≤ used.card := calc
    U.card ≤ used.card*1 := Finset.card_biUnion_le_card_mul _ _ _ fun e _ => edge_load ok.disj e
    _ = _ := Nat.mul_one _
  have hlose : (V ∪ U).card < t^1021 := by
    have h₁ := Finset.card_union_le V U
    have h₂ := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 978 ≤ 1006)
    have h₃ := scale_lt (by omega : 2 < t) (by decide : 1006 < 1021)
    omega
  obtain ⟨w,hw,hclean⟩ := Finset.exists_mem_notMem_of_card_lt_card (hlose.trans_le (R.stock hij l))
  obtain ⟨hwB,hcol,hR⟩ := Finset.mem_filter.mp hw
  refine ⟨w,hwB, fun z hz => ⟨hcol z hz, fun hf => ?_⟩, fun e he => Finset.mem_sdiff.mpr ⟨hR he, fun hu => ?_⟩⟩
  · apply hclean <| Finset.mem_union_left U ?_
    exact Finset.mem_biUnion.mpr ⟨z,hf,Finset.mem_filter.mpr ⟨hwB,hz⟩⟩
  · apply hclean <| Finset.mem_union_right V ?_
    exact Finset.mem_biUnion.mpr ⟨e,hu,Finset.mem_filter.mpr ⟨hwB,he⟩⟩

end EG184.Local.RouteConstruction
