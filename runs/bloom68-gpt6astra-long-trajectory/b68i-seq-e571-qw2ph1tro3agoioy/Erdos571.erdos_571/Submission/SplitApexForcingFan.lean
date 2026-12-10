import Submission.SplitApexForcingRich

/-! # A fixed literal common stem and a fixed physical child reservoir -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Forcing
open Finset SimpleGraph OrientedTheta Rich
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {F : ℕ → ℕ} {a Δ R S A d : ℕ}

structure Fan (H : RichFamily G F a Δ R S A d) (M r : ℕ) where
  depth_pos : 1 ≤ r
  depth_le : r ≤ a+1
  original : Path G (a+1)
  original_mem : original ∈ H.paths
  children : Finset V
  card_children : children.card = M
  child : ∀ x ∈ children, ∃ p ∈ H.paths,
    p.subpath (r-1) 0 (by omega) = original.subpath (r-1) 0 (by omega) ∧
      p ⟨r,by omega⟩ = x

namespace Fan
variable {H : RichFamily G F a Δ R S A d} {M r : ℕ} (Z : Fan H M r)

def stem : Path G (r-1) := Z.original.subpath (r-1) 0 (by have := Z.depth_le; omega)
def apex : V := Z.stem.last
def initial : V := Z.original.first
def right : Finset V := H.X.erase Z.initial
def ledger : Finset V := (Z.stem.support ∪ {H.reference}) ∪ Z.children

theorem prefix_first : Z.stem.first = Z.initial := by simp [stem,initial,Path.subpath_first]
theorem apex_coordinate : Z.apex = Z.original ⟨r-1,by have := Z.depth_le; omega⟩ := by
  simp [apex,stem,Path.subpath_last]

theorem apex_mem_ledger : Z.apex ∈ Z.ledger :=
  mem_union_left _ (mem_union_left _ (Z.stem.apply_mem_support _))
theorem reference_mem_ledger : H.reference ∈ Z.ledger := by simp [ledger]
theorem children_subset_ledger : Z.children ⊆ Z.ledger := subset_union_right

theorem ledger_card : Z.ledger.card ≤ r+1+M := by
  have h1 := card_union_le (Z.stem.support ∪ {H.reference}) Z.children
  have h2 := card_union_le Z.stem.support {H.reference}
  rw [Path.card_support,card_singleton] at h2
  rw [Z.card_children] at h1
  have hr := Z.depth_pos
  dsimp only [ledger]
  omega

theorem apex_ne_reference : Z.apex ≠ H.reference := by
  intro he
  exact H.avoids Z.original Z.original_mem
    (he ▸ subpath_support_subset Z.original (r-1) 0 (by have := Z.depth_le; omega)
      (Z.stem.apply_mem_support _))

theorem child_colour (x : V) (hx : x ∈ Z.children) :
    H.colour x = ⟨r,by have := Z.depth_le; omega⟩ := by
  obtain ⟨p,hp,_,hpx⟩ := Z.child x hx
  rw [←hpx]
  exact H.roles p hp _

theorem child_nonzero (x : V) (hx : x ∈ Z.children) : H.colour x ≠ 0 := by
  rw [Z.child_colour x hx]
  intro he
  have hh := congrArg Fin.val he
  have hr := Z.depth_pos
  change r = 0 at hh
  omega

theorem child_not_X (x : V) (hx : x ∈ Z.children) : x ∉ H.X :=
  H.nonzero_not_X (Z.child_nonzero x hx)

theorem child_ne_reference (x : V) (hx : x ∈ Z.children) : x ≠ H.reference := by
  obtain ⟨p,hp,_,hpx⟩ := Z.child x hx
  intro he
  exact H.avoids p hp ((hpx.trans he) ▸ p.apply_mem_support _)

theorem child_adj (x : V) (hx : x ∈ Z.children) : G.Adj Z.apex x := by
  obtain ⟨p,hp,he,hpx⟩ := Z.child x hx
  have hz : p ⟨r-1,by have := Z.depth_le; omega⟩ = Z.apex := by
    have hh := congrArg Path.last he
    simpa only [Path.subpath_last,Nat.zero_add,stem,apex] using hh
  rw [←hz,←hpx]
  apply p.toHom.map_rel
  rw [pathGraph_adj]
  exact Or.inl (by change r-1+1 = r; have := Z.depth_pos; omega)

theorem initial_mem_X : Z.initial ∈ H.X := mem_image.mpr ⟨Z.original,Z.original_mem,rfl⟩

theorem right_subset_X : Z.right ⊆ H.X := erase_subset _ _
theorem right_not_initial : Z.initial ∉ Z.right := by simp [right]
theorem right_not_reference : H.reference ∉ Z.right := fun h => H.reference_not_X (Z.right_subset_X h)

theorem apex_not_right : Z.apex ∉ Z.right := by
  by_cases hr : r = 1
  · have he : Z.apex = Z.initial := by rw [apex_coordinate]; simp [hr,initial]
    rw [he]; exact Z.right_not_initial
  · have hc : H.colour Z.apex ≠ 0 := by
      rw [Z.apex_coordinate,H.roles Z.original Z.original_mem]
      intro he
      have hh := congrArg Fin.val he
      change r-1 = 0 at hh
      have := Z.depth_pos
      omega
    exact fun h => hc (H.X_colour _ (Z.right_subset_X h))

theorem children_disjoint_right : Disjoint Z.children Z.right := by
  apply Finset.disjoint_left.mpr
  intro x hx hright
  exact Z.child_not_X x hx (Z.right_subset_X hright)

/-- The right reservoir is large because one supported right endpoint is rich,
not because an unrelated degree reservoir was assumed. -/
theorem right_size : d ≤ A*(Z.right.card+1) := by
  obtain ⟨p,hp⟩ := H.nonempty
  have hN := H.right_large p hp
  have hNX := card_le_card (H.rightNeighbors_subset p.last)
  have hcard : H.X.card = Z.right.card+1 := by
    simpa only [right] using (card_erase_add_one (Z.initial_mem_X)).symm
  rw [hcard] at hNX
  exact hN.trans (Nat.mul_le_mul_left _ hNX)

/-- Deleting only the common-stem start costs at most one endpoint neighbour. -/
theorem right_degree (y : V) (hy : y ∈ H.Y) :
    d ≤ A*((rightNeighbors G H.paths y ∩ Z.right).card+1) := by
  have hn := H.right_degree y hy
  have hs : rightNeighbors G H.paths y ∩ Z.right = (rightNeighbors G H.paths y).erase Z.initial := by
    ext x
    simp only [mem_inter,mem_erase,right]
    have hsub := H.rightNeighbors_subset y
    tauto
  rw [hs]
  apply hn.trans (Nat.mul_le_mul_left _ ?_)
  by_cases hx : Z.initial ∈ rightNeighbors G H.paths y
  · exact (card_erase_add_one hx).symm.le
  · rw [erase_eq_of_notMem hx]
    omega

end Fan

/-- Reserve any prescribed fixed number of physical children of ONE literal
stem. The constant `M` is fixed before the host degree is quantified. -/
theorem exists_fan (H : RichFamily G F a Δ R S A d) (hΔ : 0 < Δ)
    (hmax : ∀ v, G.degree v ≤ Δ) (M r : ℕ) (hM : M ≤ R)
    (hr : 1 ≤ r) (hrj : r ≤ a+1) : Nonempty (Fan H M r) := by
  obtain ⟨p,hp⟩ := H.nonempty
  let C := prefixFibre G H.paths (r-1) (by omega) (p.subpath (r-1) 0 (by omega))
  let P := C.image (fun q => q ⟨r,by omega⟩)
  have hc : M ≤ P.card := hM.trans (H.children_large hΔ hmax r hr hrj p hp)
  obtain ⟨U,hUP,hU⟩ := exists_subset_card_eq hc
  refine ⟨⟨hr,hrj,p,hp,U,hU,?_⟩⟩
  intro x hx
  obtain ⟨q,hq,hqx⟩ := mem_image.mp (hUP hx)
  exact ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2,hqx⟩

end Erdos571.SplitApex.Forcing
