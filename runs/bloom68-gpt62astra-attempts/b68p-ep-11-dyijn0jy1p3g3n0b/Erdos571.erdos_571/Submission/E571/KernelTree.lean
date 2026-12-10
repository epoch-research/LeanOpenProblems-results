import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-! # Finite kernels with two active terminals

`copyV i` glues the **same** terminal `tip0` in every copy. The origin map
forgets the copy index; it is a left inverse on every copy, not an injection
on the join. No vertices for subdivision or for short leaves occur here.
-/

noncomputable section
open SimpleGraph Function
open scoped Classical
namespace Erdos571.Upper

/-- An actual finite kernel tree. The active tips need not be its only leaves. -/
structure Kernel where
  A : Type
  [fintype : Fintype A]
  D : SimpleGraph A
  tree : D.IsTree
  tip0 : A
  tip1 : A
  tips_ne : tip0 ≠ tip1
  degree_tip0 : D.degree tip0 = 1
  degree_tip1 : D.degree tip1 = 1

attribute [instance] Kernel.fintype
attribute [simp] Kernel.degree_tip0 Kernel.degree_tip1

namespace Kernel
variable (K : Kernel)

/-- Bonds are the actual (unordered) edges of the kernel. -/
def bonds : ℕ := Nat.card K.D.edgeSet

@[simp] theorem card_nodes : Fintype.card K.A = K.bonds + 1 := by
  simpa only [bonds, Nat.card_eq_fintype_card (α := K.A)] using
    (isTree_iff_connected_and_card.mp K.tree).2.symm

def IsCell (x : K.A) : Prop := K.D.degree x ≠ 1
def IsTerminal (x : K.A) : Prop := K.D.degree x = 1

@[simp] theorem not_cell_tip0 : ¬ K.IsCell K.tip0 := by simp [IsCell]
@[simp] theorem not_cell_tip1 : ¬ K.IsCell K.tip1 := by simp [IsCell]

def cellsIn (S : Finset K.A) : ℕ := (S.filter K.IsCell).card
def cellCount : ℕ := K.cellsIn Finset.univ

theorem cellCount_eq_card : K.cellCount = Fintype.card {x // K.IsCell x} := by
  simp [cellCount, cellsIn, Fintype.card_subtype]

theorem cellsIn_add_compl [DecidableEq K.A] (S : Finset K.A) : K.cellsIn S + K.cellsIn Sᶜ = K.cellCount := by
  have h (T : Finset K.A) : T.filter K.IsCell = (Finset.univ.filter K.IsCell).filter (· ∈ T) := by
    ext; simp [and_comm]
  rw [cellsIn, cellsIn, h S, h Sᶜ]
  simpa [cellCount, cellsIn] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ.filter K.IsCell) (· ∈ S))

/-- Counts for replacing each bond by a `k`-path and attaching one short leaf per cell. -/
def physicalEdges (k : ℕ) : ℕ := k * K.bonds + K.cellCount
/-- All nodes on the side have a root role. The inward bond is not included. -/
def sideEdges (k : ℕ) (S : Finset K.A) : ℕ := k * (S.card - 1) + K.cellsIn S

/-- The single-bond kernel, with its ends in the specified order. -/
def base : Kernel where
  A := Fin 2
  D := ⊤
  tree := ⟨connected_top, IsAcyclic.of_card_le_two (by simp)⟩
  tip0 := 0
  tip1 := 1
  tips_ne := by decide
  degree_tip0 := by refine (@degree_eq_one_iff_existsUnique_adj _ _ _ ?_).2 ?_; exact ⟨1, by decide, by decide⟩
  degree_tip1 := by refine (@degree_eq_one_iff_existsUnique_adj _ _ _ ?_).2 ?_; exact ⟨0, by decide, by decide⟩

@[simp] theorem bonds_base : base.bonds = 1 := by
  have := base.card_nodes
  change Fintype.card (Fin 2) = _ at this
  simp only [Fintype.card_fin] at this
  omega

@[simp] theorem not_cell_base (v : base.A) : ¬ base.IsCell v := by
  change Fin 2 at v
  fin_cases v
  · exact base.not_cell_tip0
  · exact base.not_cell_tip1

@[simp] theorem cellsIn_base (S : Finset base.A) : base.cellsIn S = 0 := by simp [cellsIn]
@[simp] theorem cellCount_base : base.cellCount = 0 := cellsIn_base _

/-- The actual vertex type of the wedge. -/
abbrev JoinVertex (s : ℕ) := Unit ⊕ (Fin s × {x : K.A // x ≠ K.tip0})
abbrev hub (s : ℕ) : K.JoinVertex s := .inl ()

def origin {s : ℕ} : K.JoinVertex s → K.A
  | .inl _ => K.tip0
  | .inr (_, x) => x.val

def copyV {s : ℕ} (i : Fin s) (x : K.A) : K.JoinVertex s :=
  if h : x = K.tip0 then K.hub s else .inr (i, ⟨x, h⟩)

@[simp] theorem copyV_tip0 {s} (i : Fin s) : K.copyV i K.tip0 = K.hub s := by simp [copyV]
@[simp] theorem copyV_other {s} (i : Fin s) (x : {x // x ≠ K.tip0}) :
    K.copyV i x.val = .inr (i, x) := by simp [copyV, x.prop]
@[simp] theorem origin_copyV {s} (i : Fin s) (x : K.A) : K.origin (K.copyV i x) = x := by
  by_cases h : x = K.tip0 <;> simp [copyV, h, origin]

theorem copyV_injective {s} (i : Fin s) : Injective (K.copyV i) :=
  LeftInverse.injective (K.origin_copyV i)

@[simp] theorem copyV_eq_hub_iff {s} (i : Fin s) (x : K.A) :
    K.copyV i x = K.hub s ↔ x = K.tip0 := by rw [← K.copyV_tip0 i, (K.copyV_injective i).eq_iff]

/-- Distinct copies meet only at the consumed terminal. -/
theorem copyV_eq_copyV_iff {s} {i j : Fin s} {x y : K.A} :
    K.copyV i x = K.copyV j y ↔ x = y ∧ (i = j ∨ x = K.tip0) := by
  constructor
  · intro h
    have he : x = y := by simpa only [origin_copyV] using congrArg K.origin h
    subst y
    refine ⟨rfl, ?_⟩
    by_cases hx : x = K.tip0
    · exact Or.inr hx
    · simpa [copyV, hx] using h
  · rintro ⟨rfl, rfl | rfl⟩ <;> simp

private def Compatible {s : ℕ} : K.JoinVertex s → K.JoinVertex s → Prop
  | .inr (i, _), .inr (j, _) => i = j
  | _, _ => True

def joinGraph (s : ℕ) : SimpleGraph (K.JoinVertex s) where
  Adj x y := K.D.Adj (K.origin x) (K.origin y) ∧ K.Compatible x y
  symm := ⟨fun {x y} h => ⟨h.1.symm, by
    rcases x with _ | ⟨i,x⟩ <;> rcases y with _ | ⟨j,y⟩ <;> first | trivial | exact h.2.symm⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

@[simp] theorem joinGraph_adj_copyV {s} (i : Fin s) (x y : K.A) :
    (K.joinGraph s).Adj (K.copyV i x) (K.copyV i y) ↔ K.D.Adj x y := by
  change (_ ∧ _) ↔ _
  simp only [origin_copyV]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  by_cases hx : x = K.tip0 <;> by_cases hy : y = K.tip0 <;> simp [copyV, hx, hy, Compatible]

/-- Each component copy is an induced embedding (not just an injective homomorphism). -/
def copyEmb {s} (i : Fin s) : K.D ↪g K.joinGraph s where
  toFun := K.copyV i
  inj' := K.copyV_injective i
  map_rel_iff' := K.joinGraph_adj_copyV i _ _

@[simp] theorem copyEmb_apply {s} (i : Fin s) (x : K.A) : K.copyEmb i x = K.copyV i x := rfl

/-- An oriented edge has two preimages joined by an old edge in a single copy. -/
theorem joinGraph_adj_iff {s} (u v : K.JoinVertex s) :
    (K.joinGraph s).Adj u v ↔ ∃ (i : Fin s) (x y : K.A),
      K.D.Adj x y ∧ K.copyV i x = u ∧ K.copyV i y = v := by
  refine ⟨?_, ?_⟩
  · intro h
    rcases u with ⟨⟩ | ⟨i,x⟩ <;> rcases v with ⟨⟩ | ⟨j,y⟩
    · exact (h.ne rfl).elim
    · exact ⟨j, _, _, h.1, K.copyV_tip0 j, K.copyV_other j y⟩
    · exact ⟨i, _, _, h.1, K.copyV_other i x, K.copyV_tip0 i⟩
    · have hij : i = j := h.2
      subst j
      exact ⟨i, _, _, h.1, K.copyV_other i x, K.copyV_other i y⟩
  · rintro ⟨i, x, y, h, rfl, rfl⟩
    exact (K.joinGraph_adj_copyV i x y).2 h

/-- The ordered lift of an edge is unique, even if one endpoint is the hub. -/
theorem copyV_edge_injective {s} {i j : Fin s} {x y x' y' : K.A} (h : K.D.Adj x y)
    (hx : K.copyV i x = K.copyV j x') (hy : K.copyV i y = K.copyV j y') :
    i = j ∧ x = x' ∧ y = y' := by
  obtain ⟨ex, hs⟩ := K.copyV_eq_copyV_iff.mp hx
  obtain ⟨ey, ht⟩ := K.copyV_eq_copyV_iff.mp hy
  refine ⟨?_, ex, ey⟩
  by_contra hn
  exact h.ne ((hs.resolve_left hn).trans (ht.resolve_left hn).symm)

theorem joinGraph_connected (s : ℕ) : (K.joinGraph s).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨K.hub s, ?_⟩
  rintro (⟨⟩ | ⟨i,x⟩)
  · rfl
  · simpa only [RelEmbedding.coe_toRelHom, copyEmb_apply, copyV_tip0, copyV_other] using
      (K.tree.connected K.tip0 x.val).map (K.copyEmb i).toHom

theorem card_joinVertex (s : ℕ) : Fintype.card (K.JoinVertex s) = s * K.bonds + 1 := by
  have h := Fintype.card_subtype_compl (fun x : K.A => x = K.tip0)
  simp only [Fintype.card_subtype_eq, card_nodes, Nat.add_sub_cancel] at h
  simp [JoinVertex, h, Nat.add_comm]

/-- Enumeration of the bonds of the join by copies of old bonds. -/
def copyBond {s} (p : Fin s × K.D.edgeSet) : (K.joinGraph s).edgeSet :=
  (K.copyEmb p.1).mapEdgeSet p.2

theorem copyBond_surjective (s : ℕ) : Surjective (K.copyBond (s := s)) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨i, x, y, h, rfl, rfl⟩ := (K.joinGraph_adj_iff a b).mp he
    exact ⟨⟨i, ⟨s(x,y), h⟩⟩, rfl⟩

theorem joinGraph_isTree (s : ℕ) : (K.joinGraph s).IsTree := by
  have hc := K.joinGraph_connected s
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have h := Nat.card_le_card_of_surjective _ (K.copyBond_surjective s)
  rw [Nat.card_prod, Nat.card_fin] at h
  rw [Nat.card_eq_fintype_card (α := K.JoinVertex s), K.card_joinVertex]
  exact Nat.add_le_add_right h 1

/-- The entire star of any unconsumed vertex is inherited from its copy. -/
theorem adj_copyV_other_iff {s} (i : Fin s) (x : K.A) (hx : x ≠ K.tip0) (v : K.JoinVertex s) :
    (K.joinGraph s).Adj (K.copyV i x) v ↔ ∃ y, K.D.Adj x y ∧ K.copyV i y = v := by
  constructor
  · intro h
    obtain ⟨j, a, b, hab, ha, rfl⟩ := (K.joinGraph_adj_iff _ _).mp h
    obtain ⟨rfl, ht⟩ := K.copyV_eq_copyV_iff.mp ha.symm
    obtain rfl := ht.resolve_right hx
    exact ⟨b, hab, rfl⟩
  · rintro ⟨y, h, rfl⟩
    exact (K.joinGraph_adj_copyV i x y).2 h

theorem degree_copyV_other {s} (i : Fin s) (x : K.A) (hx : x ≠ K.tip0) :
    (K.joinGraph s).degree (K.copyV i x) = K.D.degree x := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let f := (K.copyEmb i).mapNeighborSet x
  refine (Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, ?_⟩)).symm
  rintro ⟨v,hv⟩
  obtain ⟨y, hy, he⟩ := (K.adj_copyV_other_iff i x hx v).1 hv
  exact ⟨⟨y, hy⟩, Subtype.ext he⟩

/-- One neighbor for each copy, including in the degree-two case. -/
theorem degree_hub (s : ℕ) : (K.joinGraph s).degree (K.hub s) = s := by
  obtain ⟨w, hw, hw'⟩ := degree_eq_one_iff_existsUnique_adj.mp K.degree_tip0
  let f (i : Fin s) : (K.joinGraph s).neighborSet (K.hub s) :=
    ⟨K.copyV i w, by change (K.joinGraph s).Adj _ _; simpa only [copyV_tip0] using (K.joinGraph_adj_copyV i _ _).2 hw⟩
  rw [← card_neighborSet_eq_degree]
  refine (Fintype.card_congr (Equiv.ofBijective f ?_).symm).trans (Fintype.card_fin s)
  constructor
  · intro i j h
    exact (K.copyV_eq_copyV_iff.mp (congrArg Subtype.val h)).2.resolve_right hw.ne'
  · rintro ⟨v,hv⟩
    obtain ⟨i,x,y,h,he,rfl⟩ := (K.joinGraph_adj_iff _ _).mp hv
    obtain rfl := (K.copyV_eq_hub_iff _ _).mp he
    obtain rfl := hw' y h
    exact ⟨i, rfl⟩

/-- Glue `s` copies at their `tip0`; copies zero and one donate their `tip1`. -/
def join (s : ℕ) (hs : 2 ≤ s) : Kernel where
  A := K.JoinVertex s
  D := K.joinGraph s
  tree := K.joinGraph_isTree s
  tip0 := K.copyV ⟨0, by omega⟩ K.tip1
  tip1 := K.copyV ⟨1, by omega⟩ K.tip1
  tips_ne := by
    intro h
    obtain hi := (K.copyV_eq_copyV_iff.mp h).2.resolve_right K.tips_ne.symm
    exact Nat.zero_ne_one (congrArg Fin.val hi)
  degree_tip0 := (K.degree_copyV_other _ _ K.tips_ne.symm).trans K.degree_tip1
  degree_tip1 := (K.degree_copyV_other _ _ K.tips_ne.symm).trans K.degree_tip1

@[simp] theorem bonds_join (s hs) : (K.join s hs).bonds = s * K.bonds := by
  have h := (K.join s hs).card_nodes
  change Fintype.card (K.JoinVertex s) = _ at h
  have hc := K.card_joinVertex s
  omega

@[simp] theorem isCell_hub (s hs) : (K.join s hs).IsCell (K.hub s) := by
  change (K.joinGraph s).degree (K.hub s) ≠ 1
  rw [degree_hub]; omega

@[simp] theorem isCell_inr (s hs) (i : Fin s) (x : {x // x ≠ K.tip0}) :
    (K.join s hs).IsCell (.inr (i, x)) ↔ K.IsCell x.val := by
  change (K.joinGraph s).degree _ ≠ 1 ↔ _
  rw [← K.copyV_other i x, K.degree_copyV_other i _ x.prop]; rfl

theorem isCell_copyV_iff {s} (hs : 2 ≤ s) (i : Fin s) (x : K.A) :
    (K.join s hs).IsCell (K.copyV i x) ↔ x = K.tip0 ∨ K.IsCell x := by
  by_cases hx : x = K.tip0
  · simp [hx]
  · simp [copyV, hx]

theorem isTerminal_copyV_iff {s} (hs : 2 ≤ s) (i : Fin s) (x : K.A) :
    (K.join s hs).IsTerminal (K.copyV i x) ↔ x ≠ K.tip0 ∧ K.IsTerminal x := by
  simpa [IsCell, IsTerminal] using not_congr (K.isCell_copyV_iff hs i x)

/-- A join adds the hub cell and keeps every old cell in every copy. -/
def cellEquiv (s hs) : Unit ⊕ (Fin s × {x // K.IsCell x}) ≃ {v // (K.join s hs).IsCell v} where
  toFun
    | .inl _ => ⟨K.hub s, K.isCell_hub s hs⟩
    | .inr (i,x) => ⟨K.copyV i x, (K.isCell_copyV_iff hs i _).2 (.inr x.prop)⟩
  invFun
    | ⟨.inl _, _⟩ => .inl ()
    | ⟨.inr (i,x), h⟩ => .inr (i, ⟨x.val, (K.isCell_inr s hs i x).1 h⟩)
  left_inv := by
    rintro (⟨⟩ | ⟨i,⟨x,hx⟩⟩)
    · rfl
    · have hn : x ≠ K.tip0 := fun e => K.not_cell_tip0 (e ▸ hx)
      simp [copyV, hn]
  right_inv := by
    rintro ⟨(⟨⟩ | ⟨i,x⟩), _⟩
    · rfl
    · apply Subtype.ext; exact K.copyV_other i x

@[simp] theorem cellCount_join (s hs) : (K.join s hs).cellCount = s * K.cellCount + 1 := by
  rw [cellCount_eq_card, ← Fintype.card_congr (K.cellEquiv s hs), K.cellCount_eq_card]
  simp [Nat.add_comm]

@[simp] theorem physicalEdges_base (k : ℕ) : base.physicalEdges k = k := by simp [physicalEdges]
@[simp] theorem physicalEdges_join (k s hs) : (K.join s hs).physicalEdges k = s * K.physicalEdges k + 1 := by
  simp [physicalEdges, Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc]

@[simp] theorem join_tip0 (s hs) : (K.join s hs).tip0 = K.copyV ⟨0, by omega⟩ K.tip1 := rfl
@[simp] theorem join_tip1 (s hs) : (K.join s hs).tip1 = K.copyV ⟨1, by omega⟩ K.tip1 := rfl

/-- For indexing subdivision coordinates by (copy, old bond). -/
def bondEquiv (s hs) : Fin s × K.D.edgeSet ≃ (K.join s hs).D.edgeSet :=
  Equiv.ofBijective (K.copyBond (s := s)) <| (Fintype.bijective_iff_surjective_and_card _).2
    ⟨K.copyBond_surjective s, by
      have h := K.bonds_join s hs
      simpa only [Fintype.card_prod, Fintype.card_fin, bonds, Nat.card_eq_fintype_card] using h.symm⟩

theorem terminal_iff_exists_copy {s} (hs : 2 ≤ s) (v : K.JoinVertex s) :
    (K.join s hs).IsTerminal v ↔ ∃ (i : Fin s) (x : K.A),
      x ≠ K.tip0 ∧ K.IsTerminal x ∧ K.copyV i x = v := by
  constructor
  · intro h
    rcases v with ⟨⟩ | ⟨i,x⟩
    · exact (K.isCell_hub s hs h).elim
    · refine ⟨i, x.val, x.prop, ?_, K.copyV_other i x⟩
      rw [← K.copyV_other i x] at h
      exact ((K.isTerminal_copyV_iff hs i _).1 h).2
  · rintro ⟨i,x,hn,ht,rfl⟩
    exact (K.isTerminal_copyV_iff hs i x).2 ⟨hn,ht⟩

/-- All unconsumed terminals survive, not only the two chosen as active. -/
def terminalCount : ℕ := Fintype.card {x // K.IsTerminal x}

theorem terminalCount_add_cellCount : K.terminalCount + K.cellCount = Fintype.card K.A := by
  rw [terminalCount, K.cellCount_eq_card, ← Fintype.card_sum]
  exact Fintype.card_congr (show {x // K.IsTerminal x} ⊕ {x // K.IsCell x} ≃ K.A from Equiv.sumCompl _)

theorem terminalCount_join (s hs) : (K.join s hs).terminalCount = s * (K.terminalCount - 1) := by
  have h := (K.join s hs).terminalCount_add_cellCount
  rw [cellCount_join, card_nodes, bonds_join] at h
  have hc := K.terminalCount_add_cellCount
  rw [card_nodes] at hc
  have hp : 0 < K.terminalCount := by
    let _ : Nonempty {x // K.IsTerminal x} := ⟨⟨K.tip0, K.degree_tip0⟩⟩
    exact Fintype.card_pos
  have e : K.terminalCount - 1 + K.cellCount = K.bonds := by omega
  rw [← e, Nat.mul_add] at h
  omega

end Kernel
end Erdos571.Upper
