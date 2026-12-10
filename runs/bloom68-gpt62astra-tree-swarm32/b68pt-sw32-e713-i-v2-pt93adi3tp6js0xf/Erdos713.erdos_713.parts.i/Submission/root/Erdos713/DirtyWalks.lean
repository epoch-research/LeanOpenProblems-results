import FormalConjecturesUtil

/-!
# Dirty two-walk bounds

An edge `x y` has a small link cover if every length-three simple return
path from `x` to `y` meets that cover in one of its two internal vertices.
The cover bounds the number of heavy diagonals incident to that edge, and
the number of light-diagonal squares that it witnesses.
-/

namespace Lac713

open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

/-- Center vertices of the two-walks with endpoints `x,z`. -/
def walkCommon (H : SimpleGraph V) (x z : V) : Finset V :=
  (H.neighborFinset x).filter (H.Adj z)

@[simp] theorem mem_walkCommon {H : SimpleGraph V} {x y z : V} :
    y ∈ walkCommon H x z ↔ H.Adj x y ∧ H.Adj z y := by simp [walkCommon]

/-- Codegree inside the current graph, including diagonal pairs. -/
def walkCodeg (H : SimpleGraph V) (x z : V) : ℕ := (walkCommon H x z).card

@[simp] theorem walkCodeg_self (H : SimpleGraph V) (x : V) : walkCodeg H x x = H.degree x := by
  unfold walkCodeg
  have h : walkCommon H x x = H.neighborFinset x := by ext; simp
  rw [h, H.card_neighborFinset_eq_degree]

/-- Link covers hit all three-edge paths opposite a closing edge. -/
def DirtyLinkCover (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ x y, H.Adj x y → ∃ Z : Finset V, Z.card ≤ k ∧
    ∀ w z, H.Adj x w → H.Adj w z → H.Adj z y → w ≠ y → z ≠ x → w ∈ Z ∨ z ∈ Z

/-- Repeated endpoint, heavy diagonal, or diagonal with two distinct centers
that form a light pair on the opposite diagonal. -/
def DirtyPair (H : SimpleGraph V) (L : ℕ) (x z : V) : Prop :=
  x = z ∨ L ≤ walkCodeg H x z ∨
    ∃ y ∈ walkCommon H x z, ∃ w ∈ walkCommon H x z, w ≠ y ∧ walkCodeg H y w < L

private theorem swap_walks (H : SimpleGraph V) (x : V) (P : V → Prop) [DecidablePred P] :
    (∑ z, if P z then walkCodeg H x z else 0) =
      ∑ y ∈ H.neighborFinset x, ((H.neighborFinset y).filter P).card := by
  classical
  calc
    _ = ∑ z, ∑ y ∈ H.neighborFinset x, if P z ∧ H.Adj z y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : P z
      · simp only [hz, if_true, true_and, walkCodeg, walkCommon, Finset.card_filter]
      · simp [hz]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.card_filter]
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]; rw [H.adj_comm (u := z) (v := y), and_comm]

private theorem heavy_edge (H : SimpleGraph V) {k L : ℕ} (hk : k+1 < L)
    (hcov : DirtyLinkCover H k) {x y : V} (hxy : H.Adj x y) :
    ((H.neighborFinset y).filter (fun z => z ≠ x ∧ L ≤ walkCodeg H x z)).card ≤ k := by
  classical
  obtain ⟨Z, hZ, hhit⟩ := hcov x y hxy
  refine (Finset.card_le_card ?_).trans hZ
  intro z hz
  obtain ⟨hzN, hzx, hbig⟩ := Finset.mem_filter.mp hz
  by_contra hzon
  have hc : walkCommon H x z ⊆ insert y Z := by
    intro w hw
    obtain ⟨hxw, hzw⟩ := mem_walkCommon.mp hw
    by_cases he : w = y
    · simp [he]
    · exact Finset.mem_insert.mpr (.inr ((hhit w z hxw hzw.symm
        ((H.mem_neighborFinset y z).mp hzN).symm he hzx).resolve_right hzon))
  have hle := (Finset.card_le_card hc).trans (Finset.card_insert_le y Z)
  change L ≤ (walkCommon H x z).card at hbig
  omega

/-- Distinct light endpoints of a square whose other diagonal is also light. -/
private def sqPair (H : SimpleGraph V) (L : ℕ) (x z : V) : Prop :=
  z ≠ x ∧ walkCodeg H x z < L ∧
    ∃ y ∈ walkCommon H x z, ∃ w ∈ walkCommon H x z, w ≠ y ∧ walkCodeg H y w < L

/-- Possible third vertices for a square with first edge `x y`. -/
private def sqEnds (H : SimpleGraph V) (L : ℕ) (x y : V) :=
  (H.neighborFinset y).filter fun z => z ≠ x ∧
    ∃ w ∈ walkCommon H x z, w ≠ y ∧ walkCodeg H y w < L

private theorem sqEnds_le (H : SimpleGraph V) {k L : ℕ} (hcov : DirtyLinkCover H k)
    {x y : V} (hxy : H.Adj x y) : (sqEnds H L x y).card ≤ k+k*L := by
  classical
  obtain ⟨Z, hZ, hhit⟩ := hcov x y hxy
  let Z' := Z.filter fun w => walkCodeg H y w < L
  have hZZ : Z'.card ≤ k := (Finset.card_le_card (Finset.filter_subset _ _)).trans hZ
  have hsub : sqEnds H L x y ⊆ Z ∪ Z'.biUnion (walkCommon H y) := by
    intro z hz
    obtain ⟨hzN, hzx, w, hw, hwy, hl⟩ := Finset.mem_filter.mp hz
    obtain ⟨hxw, hzw⟩ := mem_walkCommon.mp hw
    have hyz := (H.mem_neighborFinset y z).mp hzN
    rcases hhit w z hxw hzw.symm hyz.symm hwy hzx with hwZ | hzZ
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨w, Finset.mem_filter.mpr ⟨hwZ, hl⟩, mem_walkCommon.mpr ⟨hyz, hzw.symm⟩⟩)
    · exact Finset.mem_union_left _ hzZ
  have hu : (Z'.biUnion (walkCommon H y)).card ≤ k*L := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _w ∈ Z', L := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2.le
      _ = Z'.card * L := by simp
      _ ≤ k * L := Nat.mul_le_mul_right _ hZZ
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hZ hu))

private theorem sq_row (H : SimpleGraph V) {k L : ℕ} (hcov : DirtyLinkCover H k)
    (x : V) : (∑ z, if sqPair H L x z then walkCodeg H x z else 0) ≤
      H.degree x * ((k+k*L)*L) := by
  classical
  let S := Finset.univ.filter (sqPair H L x)
  have hS : S ⊆ (H.neighborFinset x).biUnion (sqEnds H L x) := by
    intro z hz
    obtain ⟨hzx, _, y, hy, w, hw, hwy, hl⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨hxy, hzy⟩ := mem_walkCommon.mp hy
    exact Finset.mem_biUnion.mpr ⟨y, (H.mem_neighborFinset x y).mpr hxy,
      Finset.mem_filter.mpr ⟨(H.mem_neighborFinset y z).mpr hzy.symm, hzx, w, hw, hwy, hl⟩⟩
  have hle : S.card ≤ H.degree x * (k+k*L) := by
    refine (Finset.card_le_card hS).trans (Finset.card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _y ∈ H.neighborFinset x, (k+k*L) := Finset.sum_le_sum fun y hy =>
        sqEnds_le H hcov ((H.mem_neighborFinset x y).mp hy)
      _ = _ := by simp
  calc
    _ = ∑ z ∈ S, walkCodeg H x z := by simp [S, Finset.sum_filter]
    _ ≤ ∑ _z ∈ S, L := Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2.2.1.le
    _ = S.card * L := by simp
    _ ≤ (H.degree x * (k+k*L)) * L := Nat.mul_le_mul_right _ hle
    _ = _ := Nat.mul_assoc _ _ _

/-- A bounded link cover makes all dirty two-walks contribute only a constant
(depending on the link-cover size and the light threshold) times the edge mass. -/
theorem dirtyWalks_le (H : SimpleGraph V) {k L : ℕ} (hk : k+1 < L)
    (hcov : DirtyLinkCover H k) :
    (∑ x, ∑ z, if DirtyPair H L x z then walkCodeg H x z else 0) ≤
      (∑ x, H.degree x) * (1+k+(k+k*L)*L) := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hHeavy : (∑ z, if z ≠ x ∧ L ≤ walkCodeg H x z then walkCodeg H x z else 0) ≤
      H.degree x * k := by
    refine le_trans (le_of_eq (swap_walks H x (fun z => z ≠ x ∧ L ≤ walkCodeg H x z))) ?_
    refine (Finset.sum_le_sum fun y hy => heavy_edge H hk hcov
      ((H.mem_neighborFinset x y).mp hy)).trans_eq ?_
    simp
  calc
    _ ≤ ∑ z, ((if z=x then H.degree x else 0) +
          (if z ≠ x ∧ L ≤ walkCodeg H x z then walkCodeg H x z else 0) +
          (if sqPair H L x z then walkCodeg H x z else 0)) := by
      apply Finset.sum_le_sum
      intro z _
      split_ifs with hdirty <;> try omega
      all_goals first
        | subst z; simp_all [DirtyPair, sqPair]
        | unfold DirtyPair at hdirty
          unfold sqPair at *
          grind [walkCodeg_self]
    _ = H.degree x + (∑ z, if z ≠ x ∧ L ≤ walkCodeg H x z then walkCodeg H x z else 0) +
          (∑ z, if sqPair H L x z then walkCodeg H x z else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    _ ≤ H.degree x + H.degree x * k + H.degree x * ((k+k*L)*L) :=
      Nat.add_le_add (Nat.add_le_add_left hHeavy _) (sq_row H hcov x)
    _ = H.degree x * (1+k+(k+k*L)*L) := by ring

/-- Relate the filtered common-neighbor finset used here to the intersection of neighborhoods. -/
theorem walkCommon_eq_inter (H : SimpleGraph V) (x z : V) :
    walkCommon H x z = H.neighborFinset x ∩ H.neighborFinset z := by ext; simp

end
end Lac713
