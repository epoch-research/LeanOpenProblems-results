import Submission.E571.Roles

/-! # Geometry of the physical kernel

Edges are either short spokes, or edges of the indicated oriented copy of a
path. Connectivity and a surjection onto the unordered edges certify treeness;
there is no assumption that image subgraphs on different bonds are disjoint.
-/

noncomputable section
open SimpleGraph Function
open scoped Classical
namespace Erdos571.Upper.PathTools

/-- Reversing the coordinates of a path preserves its unit steps. -/
@[simp] theorem path_adj_rev_iff {k : ℕ} (i j : Fin (k+1)) :
    (Path k).Adj i.rev j.rev ↔ (Path k).Adj i j := by
  simp only [pathGraph_adj, Fin.val_rev]; have := i.isLt; have := j.isLt; omega

def revIso (k : ℕ) : Path k ≃g Path k where
  toEquiv := Fin.revPerm
  map_rel_iff' := path_adj_rev_iff ..

@[simp] theorem revIso_apply (k : ℕ) (i : Fin (k+1)) : revIso k i = i.rev := rfl

end Erdos571.Upper.PathTools
namespace Erdos571.Upper.Kernel

variable (K : Kernel) {k : ℕ}

@[simp] theorem anchor_cell (k : ℕ) (c : {x // K.IsCell x}) :
    K.anchor k c.val = K.short k c := dif_pos c.prop

@[simp] theorem anchor_of_cell (k : ℕ) {x : K.A} (hx : K.IsCell x) :
    K.anchor k x = K.short k ⟨x,hx⟩ := dif_pos hx

@[simp] theorem anchor_of_not_cell (k : ℕ) {x : K.A} (hx : ¬K.IsCell x) :
    K.anchor k x = K.center k x := dif_neg hx

@[simp] theorem anchor_eq_center_iff (k : ℕ) (x y : K.A) :
    K.anchor k x = K.center k y ↔ x = y ∧ ¬K.IsCell x := by
  by_cases hx : K.IsCell x <;> simp [anchor, hx]

@[simp] theorem anchor_eq_short_iff (k : ℕ) (x : K.A) (c : {x // K.IsCell x}) :
    K.anchor k x = K.short k c ↔ x = c.val := by
  by_cases hx : K.IsCell x
  · simp [anchor, hx, Subtype.ext_iff]
  · have hn : x ≠ c.val := fun e => hx (e ▸ c.prop)
    simp [anchor, hx, hn]

@[simp] theorem anchor_ne_middle (k : ℕ) (x : K.A) (e : K.D.edgeSet) (j : PathTools.Cut k) :
    K.anchor k x ≠ K.middle k e j := by by_cases hx : K.IsCell x <;> simp [anchor, hx]

theorem anchor_injective (k : ℕ) : Injective (K.anchor k) := by
  intro x y h
  by_cases hy : K.IsCell y
  · exact (K.anchor_eq_short_iff k x ⟨y,hy⟩).mp (h.trans (dif_pos hy))
  · exact ((K.anchor_eq_center_iff k x y).mp (h.trans (dif_neg hy))).1

/-- The ordered representative really is an edge, in either orientation. -/
theorem bond_out_adj (e : K.D.edgeSet) : K.D.Adj e.val.out.1 e.val.out.2 :=
  show s(e.val.out.1, e.val.out.2) ∈ K.D.edgeSet by rw [Sym2.mk, Quot.out_eq]; exact e.prop

theorem adj_out_cases {x y : K.A} (h : K.D.Adj x y) : ∃ e : K.D.edgeSet,
    (x = e.val.out.1 ∧ y = e.val.out.2) ∨ (x = e.val.out.2 ∧ y = e.val.out.1) :=
  ⟨⟨s(x,y),h⟩, Sym2.eq_iff.mp (Quot.out_eq (s(x,y))).symm⟩

@[simp] theorem atBond_zero (k : ℕ) (e : K.D.edgeSet) :
    K.atBond k e 0 = K.center k e.val.out.1 := dif_pos rfl

@[simp] theorem atBond_last (hk : 0 < k) (e : K.D.edgeSet) :
    K.atBond k e (Fin.last k) = K.center k e.val.out.2 := by
  have hn : Fin.last k ≠ 0 := fun h => hk.ne' (congrArg Fin.val h)
  simp [atBond, hn]

@[simp] theorem atBond_cut (k : ℕ) (e : K.D.edgeSet) (j : PathTools.Cut k) :
    K.atBond k e j.val = K.middle k e j := by simp [atBond, j.prop.1, j.prop.2]

@[simp] theorem atBond_eq_center_iff (hk : 0 < k) (e : K.D.edgeSet) (i : Fin (k+1)) (x : K.A) :
    K.atBond k e i = K.center k x ↔ (i = 0 ∧ e.val.out.1 = x) ∨ (i = Fin.last k ∧ e.val.out.2 = x) := by
  have hn : Fin.last k ≠ 0 := fun h => hk.ne' (congrArg Fin.val h)
  by_cases h₀ : i = 0
  · subst i; simp [hn.symm]
  by_cases h₁ : i = Fin.last k
  · subst i; simp [hk, hn]
  · simp [atBond, h₀, h₁]

@[simp] theorem atBond_ne_short (k : ℕ) (e : K.D.edgeSet) (i : Fin (k+1)) (c : {x // K.IsCell x}) :
    K.atBond k e i ≠ K.short k c := by unfold atBond; split <;> first | exact Sum.inl_ne_inr | split <;> simp

@[simp] theorem atBond_eq_middle_iff (k : ℕ) (e e' : K.D.edgeSet) (i : Fin (k+1)) (j : PathTools.Cut k) :
    K.atBond k e i = K.middle k e' j ↔ e = e' ∧ i = j.val := by
  by_cases h₀ : i = 0
  · subst i; simp [Ne.symm j.prop.1]
  by_cases h₁ : i = Fin.last k
  · rw [atBond, dif_neg h₀, dif_pos h₁]; simp [h₁, Ne.symm j.prop.2]
  · simp [atBond, h₀, h₁, Subtype.ext_iff]

theorem atBond_injective (k : ℕ) (e : K.D.edgeSet) : Injective (K.atBond k e) := by
  let index : K.Role k → Fin (k+1)
    | .inl x => if x = e.val.out.1 then 0 else Fin.last k
    | .inr (.inl _) => 0
    | .inr (.inr (_,j)) => j.val
  apply LeftInverse.injective (g := index)
  intro i
  by_cases h₀ : i = 0
  · subst i; simp [index]
  by_cases h₁ : i = Fin.last k
  · rw [atBond, dif_neg h₀, dif_pos h₁]; simpa only [index, if_neg (K.bond_out_adj e).ne.symm] using h₁.symm
  · simp [atBond, h₀, h₁, index]

@[simp] theorem fromEnd_out (k : ℕ) (e : K.D.edgeSet) (i : Fin (k+1)) :
    K.fromEnd k e.val.out.1 e.val.out.2 i = K.atBond k e i := by
  have he : (⟨s(e.val.out.1, e.val.out.2), K.bond_out_adj e⟩ : K.D.edgeSet) = e :=
    Subtype.ext (Quot.out_eq e.val)
  simp only [fromEnd, dif_pos (K.bond_out_adj e)]
  change K.atBond k _ (if (⟨_, K.bond_out_adj e⟩ : K.D.edgeSet).val.out.1 = _ then _ else _) = _
  rw [he, if_pos rfl]

@[simp] theorem fromEnd_out_swap (k : ℕ) (e : K.D.edgeSet) (i : Fin (k+1)) :
    K.fromEnd k e.val.out.2 e.val.out.1 i = K.atBond k e i.rev := by
  have he : (⟨s(e.val.out.2, e.val.out.1), (K.bond_out_adj e).symm⟩ : K.D.edgeSet) = e :=
    Subtype.ext (Sym2.eq_swap.trans (Quot.out_eq e.val))
  simp only [fromEnd, dif_pos (K.bond_out_adj e).symm]
  change K.atBond k _ (if (⟨_, (K.bond_out_adj e).symm⟩ : K.D.edgeSet).val.out.1 = _ then _ else _) = _
  rw [he, if_neg (K.bond_out_adj e).ne]

@[simp] theorem fromEnd_of_not_adj (k : ℕ) {x y : K.A} (h : ¬ K.D.Adj x y) (i : Fin (k+1)) :
    K.fromEnd k x y i = K.center k x := dif_neg h

@[simp] theorem fromEnd_zero (hk : 0 < k) {x y : K.A} (h : K.D.Adj x y) :
    K.fromEnd k x y 0 = K.center k x := by
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := K.adj_out_cases h <;> simp [hk]

@[simp] theorem fromEnd_last (hk : 0 < k) {x y : K.A} (h : K.D.Adj x y) :
    K.fromEnd k x y (Fin.last k) = K.center k y := by
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := K.adj_out_cases h <;> simp [hk]

@[simp] theorem fromEnd_rev (k : ℕ) {x y : K.A} (h : K.D.Adj x y) (i : Fin (k+1)) :
    K.fromEnd k x y i.rev = K.fromEnd k y x i := by
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := K.adj_out_cases h <;> simp

theorem fromEnd_injective (k : ℕ) {x y : K.A} (h : K.D.Adj x y) : Injective (K.fromEnd k x y) := by
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := K.adj_out_cases h
  · simpa only [Injective, fromEnd_out] using K.atBond_injective k e
  · simpa only [Injective, fromEnd_out_swap, comp_apply] using (K.atBond_injective k e).comp Fin.rev_injective

/-- A short spoke or two consecutive positions of one bond, in either order. -/
theorem phys_adj_iff (k : ℕ) (u v : K.Role k) : (K.phys k).Adj u v ↔
    (∃ c : {x // K.IsCell x}, (u = K.center k c ∧ v = K.short k c) ∨
      (u = K.short k c ∧ v = K.center k c)) ∨
    ∃ (e : K.D.edgeSet) (i j : Fin (k+1)), (Path k).Adj i j ∧ K.atBond k e i = u ∧ K.atBond k e j = v := by
  simp only [phys, sup_adj, iSup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, map_adj']
  apply or_congr <;> apply exists_congr <;> intro a
  · refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨i,j,hij,rfl,rfl⟩ := h
    exact (K.atBond_injective k a).ne hij.ne

@[simp] theorem adj_short (k : ℕ) (c : {x // K.IsCell x}) :
    (K.phys k).Adj (K.center k c) (K.short k c) :=
  (K.phys_adj_iff k _ _).mpr (.inl ⟨c,.inl ⟨rfl,rfl⟩⟩)

theorem adj_atBond (e : K.D.edgeSet) {i j : Fin (k+1)} (h : (Path k).Adj i j) :
    (K.phys k).Adj (K.atBond k e i) (K.atBond k e j) :=
  (K.phys_adj_iff k _ _).mpr (.inr ⟨e,i,j,h,rfl,rfl⟩)

/-- Canonical ordered path of a bond, with no quotient by reversal on its positions. -/
def atBondCopy (k : ℕ) (e : K.D.edgeSet) : (Path k).Copy (K.phys k) where
  toHom := ⟨K.atBond k e, K.adj_atBond e⟩
  injective' := K.atBond_injective k e

@[simp] theorem atBondCopy_apply (k : ℕ) (e : K.D.edgeSet) (i : Fin (k+1)) :
    K.atBondCopy k e i = K.atBond k e i := rfl

/-- The actual path copy oriented from the specified kernel endpoint. -/
def fromEndCopy (k : ℕ) {x y : K.A} (h : K.D.Adj x y) : (Path k).Copy (K.phys k) where
  toHom := { toFun := K.fromEnd k x y
             map_rel' := by
               intro i j hij
               obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := K.adj_out_cases h
               · simpa only [fromEnd_out] using K.adj_atBond e hij
               · simp only [fromEnd_out_swap]
                 apply K.adj_atBond
                 exact (PathTools.path_adj_rev_iff i j).mpr hij }
  injective' := K.fromEnd_injective k h

@[simp] theorem fromEndCopy_apply (k : ℕ) {x y : K.A} (h : K.D.Adj x y) (i : Fin (k+1)) :
    K.fromEndCopy k h i = K.fromEnd k x y i := rfl

/-- Unit-step form with no `Sym2.out` orientations in the conclusion: orient
from the other end when traversing a stored bond backwards. -/
theorem phys_adj_iff_spoke_or_step (k : ℕ) (u v : K.Role k) : (K.phys k).Adj u v ↔
    (∃ c : {x // K.IsCell x}, (u = K.center k c ∧ v = K.short k c) ∨
      (u = K.short k c ∧ v = K.center k c)) ∨
    ∃ (x y : K.A) (i : Fin k), K.D.Adj x y ∧
      u = K.fromEnd k x y i.castSucc ∧ v = K.fromEnd k x y i.succ := by
  rw [K.phys_adj_iff]; apply or_congr_right
  constructor
  · rintro ⟨e,i,j,h,rfl,rfl⟩
    have step (i j : Fin (k+1)) (h : i.val + 1 = j.val) : ∃ l : Fin k, l.castSucc = i ∧ l.succ = j :=
      ⟨⟨i.val, by have := j.isLt; omega⟩, Fin.ext rfl, Fin.ext h⟩
    rcases pathGraph_adj.mp h with hf | hb
    · obtain ⟨l,hl,hl'⟩ := step i j hf
      exact ⟨_,_,l,K.bond_out_adj e,by simp [hl],by simp [hl']⟩
    · obtain ⟨l,hl,hl'⟩ := step i.rev j.rev (by simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega)
      exact ⟨_,_,l,(K.bond_out_adj e).symm,by simp [hl],by simp [hl']⟩
  · rintro ⟨x,y,l,h,rfl,rfl⟩
    obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := K.adj_out_cases h
    · exact ⟨e,l.castSucc,l.succ,pathGraph_adj.mpr (Or.inl rfl), by simp, by simp⟩
    · exact ⟨e,_,_,(PathTools.path_adj_rev_iff l.castSucc l.succ).mpr (pathGraph_adj.mpr (.inl rfl)), by simp, by simp⟩

/-- Every kernel edge lifts to physical reachability between its two centers. -/
theorem center_reachable_center (hk : 0 < k) (x y : K.A) :
    (K.phys k).Reachable (K.center k x) (K.center k y) := by
  obtain ⟨w⟩ := K.tree.connected x y
  induction w with
  | nil => rfl
  | cons h w ih =>
    have hpath := ((pathGraph_connected k) 0 (Fin.last k)).map (K.fromEndCopy k h).toHom
    exact (show (K.phys k).Reachable _ _ from by simpa [hk, h] using hpath).trans ih

theorem phys_connected (hk : 0 < k) : (K.phys k).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨K.center k K.tip0, ?_⟩
  rintro (x | c | ⟨e,j⟩)
  · exact K.center_reachable_center hk _ x
  · exact (K.center_reachable_center hk _ c.val).trans (K.adj_short k c).reachable
  · have h := ((pathGraph_connected k) 0 j.val).map (K.atBondCopy k e).toHom
    exact (K.center_reachable_center hk _ e.val.out.1).trans (by simpa using h)

/-- There are `k-1` strictly interior positions on a `k`-path. -/
theorem card_cut (k : ℕ) : Nat.card (PathTools.Cut k) = k-1 := by
  let f : PathTools.Cut k ≃ Fin (k-1) := {
    toFun := fun j => ⟨j.left - 1, by have := j.left_lt; have := j.left_pos; omega⟩
    invFun := fun i => ⟨⟨i.val+1, by have := i.isLt; omega⟩,
      fun e => by have : i.val+1 = 0 := congrArg Fin.val e; omega,
      fun e => by have : i.val+1 = k := congrArg Fin.val e; have := i.isLt; omega⟩
    left_inv := fun j => Subtype.ext (Fin.ext (by change j.left-1+1 = j.left; have := j.left_pos; omega))
    right_inv := fun i => Fin.ext (Nat.add_sub_cancel ..) }
  rw [Nat.card_congr f, Nat.card_fin]

theorem card_role (hk : 0 < k) : Nat.card (K.Role k) = K.physicalEdges k + 1 := by
  have h : k = (k-1)+1 := by omega
  rw [Role, Nat.card_sum, Nat.card_sum, Nat.card_prod, card_cut,
    Nat.card_eq_fintype_card (α := K.A), card_nodes, Nat.card_eq_fintype_card (α := {x // K.IsCell x}),
    ← cellCount_eq_card, ← bonds, physicalEdges, h, Nat.add_one_sub_one]; ring

/-- The labels `cell` and `(bond, path edge)` cover all unordered physical edges. -/
private theorem phys_edge_bound (k : ℕ) : Nat.card (K.phys k).edgeSet ≤ K.physicalEdges k := by
  let spoke (c : {x // K.IsCell x}) : (K.phys k).edgeSet := ⟨s(K.center k c, K.short k c),K.adj_short k c⟩
  let step (p : K.D.edgeSet × (Path k).edgeSet) : (K.phys k).edgeSet := (K.atBondCopy k p.1).mapEdgeSet p.2
  have hs : Surjective (Sum.elim spoke step) := by
    rintro ⟨s, hs⟩
    induction s using Sym2.inductionOn with
    | _ u v =>
      rcases (K.phys_adj_iff k u v).mp hs with ⟨c,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨e,i,j,h,rfl,rfl⟩
      · exact ⟨.inl c,rfl⟩
      · exact ⟨.inl c,Subtype.ext Sym2.eq_swap⟩
      · exact ⟨.inr (e,⟨s(i,j),h⟩),rfl⟩
  have hp := (isTree_iff_connected_and_card.mp (PathTools.isTree k)).2
  rw [Nat.card_fin] at hp
  have h := Nat.card_le_card_of_surjective _ hs
  rw [Nat.card_sum, Nat.card_prod, Nat.add_right_cancel hp, ← bonds,
    Nat.card_eq_fintype_card (α := {x // K.IsCell x}), ← cellCount_eq_card] at h
  simpa only [physicalEdges, Nat.mul_comm k, Nat.add_comm _ K.cellCount] using h

theorem phys_isTree (hk : 0 < k) : (K.phys k).IsTree := by
  have hc := K.phys_connected hk
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [K.card_role hk]; exact Nat.add_le_add_right (K.phys_edge_bound k) 1

@[simp] theorem phys_card_edges (hk : 0 < k) : Nat.card (K.phys k).edgeSet = K.physicalEdges k := by
  have h := (isTree_iff_connected_and_card.mp (K.phys_isTree hk)).2
  exact Nat.add_right_cancel (h.trans (K.card_role hk))

/-- An anchor on a long bond can occur only at an endpoint. -/
theorem endpoint_of_atBond_eq_anchor (e : K.D.edgeSet) (i : Fin (k+1)) {x : K.A}
    (h : K.atBond k e i = K.anchor k x) : i = 0 ∨ i = Fin.last k := by
  by_contra! hn
  exact K.anchor_ne_middle k x e ⟨i,hn⟩ (h.symm.trans (K.atBond_cut k e ⟨i,hn⟩))

theorem anchor_independent (hk : 2 ≤ k) (x y : K.A) : ¬(K.phys k).Adj (K.anchor k x) (K.anchor k y) := by
  intro h
  have hc (z : K.A) (c : {x // K.IsCell x}) : K.anchor k z ≠ K.center k c := by
    intro he; obtain ⟨rfl,hn⟩ := (K.anchor_eq_center_iff ..).mp he; exact hn c.prop
  rcases (K.phys_adj_iff k _ _).mp h with ⟨c,⟨hx,_⟩ | ⟨_,hy⟩⟩ | ⟨e,i,j,h,hi,hj⟩
  · exact hc x c hx
  · exact hc y c hy
  · rcases K.endpoint_of_atBond_eq_anchor e i hi with rfl | rfl <;>
      rcases K.endpoint_of_atBond_eq_anchor e j hj with rfl | rfl <;>
      simp only [pathGraph_adj, Fin.val_zero, Fin.val_last] at h <;> omega

end Erdos571.Upper.Kernel
