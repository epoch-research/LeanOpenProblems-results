import Submission.E571.KernelTree

/-! # Oriented kernel boundaries

A side is specified by its vertex finset. `Boundary G S a b` orients the unique
crossing edge *from* the first node `a` of the side. At a join the side in the
crossing copy determines the entire side: keep just its image if it omits the
consumed tip, and attach all the other copies if it contains that tip.
-/

noncomputable section
open SimpleGraph Function
open scoped Classical
namespace Erdos571.Upper.Kernel

/-- Exactly one crossing edge, with the endpoint in `S` listed first. -/
structure Boundary {V : Type*} (G : SimpleGraph V) (S : Finset V) (first outside : V) : Prop where
  inside : first ∈ S
  outer : outside ∉ S
  adj : G.Adj first outside
  only_edge : ∀ ⦃u v⦄, u ∈ S → v ∉ S → G.Adj u v → u = first ∧ v = outside

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {a b : V}

theorem Boundary.compl [Fintype V] (h : Boundary G S a b) : Boundary G Sᶜ b a where
  inside := Finset.mem_compl.mpr h.outer
  outer := by simpa using h.inside
  adj := h.adj.symm
  only_edge := by
    intro u v hu hv huv
    exact (h.only_edge (by simpa using hv) (Finset.mem_compl.mp hu) huv.symm).symm

private theorem propagate {x y : V} {p : V → Prop} (r : G.Reachable x y)
    (step : ∀ ⦃u v⦄, G.Adj u v → p u → p v) : p x → p y := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => exact id
  | cons h _ ih => exact ih ∘ step h

/-- Traversing any bond except the specified boundary bond preserves membership. -/
theorem Boundary.mem_iff_of_ne {u v : V} (h : Boundary G S a b) (hadj : G.Adj u v)
    (hne : s(u,v) ≠ s(a,b)) : u ∈ S ↔ v ∈ S := by
  constructor
  · intro hu; by_contra hv
    obtain ⟨rfl,rfl⟩ := h.only_edge hu hv hadj
    exact hne rfl
  · intro hv; by_contra hu
    obtain ⟨rfl,rfl⟩ := h.only_edge hv hu hadj.symm
    exact hne Sym2.eq_swap

theorem Boundary.unique_side {T : Finset V} (h : Boundary G S a b) (h' : Boundary G T a b)
    (hc : G.Connected) : S = T := by
  have step {u v : V} (hadj : G.Adj u v) (hu : u ∈ S ↔ u ∈ T) : v ∈ S ↔ v ∈ T := by
    by_cases he : s(u,v) = s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [h.outer,h'.outer]
      · simp [h.inside,h'.inside]
    · exact (h.mem_iff_of_ne hadj he).symm.trans (hu.trans (h'.mem_iff_of_ne hadj he))
  ext x
  exact propagate (p := fun u => u ∈ S ↔ u ∈ T) (hc a x) @step (iff_of_true h.inside h'.inside)

/-- In a connected graph the unique crossing edge leaves an internally connected side. -/
theorem Boundary.connected_induce (h : Boundary G S a b) (hc : G.Connected) :
    (G.induce (S : Set V)).Connected := by
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨⟨a, h.inside⟩, ?_⟩
  rintro ⟨x,hx⟩
  let P (v : V) := ∀ hv : v ∈ S, (G.induce (S : Set V)).Reachable ⟨a,h.inside⟩ ⟨v,hv⟩
  have step {u v : V} (huv : G.Adj u v) (pu : P u) : P v := by
    intro hv
    by_cases hu : u ∈ S
    · exact (pu hu).trans (show (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable
    · obtain rfl := (h.only_edge hv hu huv.symm).1
      rfl
  exact propagate (p := P) (hc a x) @step (fun _ => .rfl) hx

variable (K : Kernel)

theorem Boundary.induce_isTree {T : Finset K.A} {a b} (h : Boundary K.D T a b) :
    (K.D.induce (T : Set K.A)).IsTree :=
  ⟨h.connected_induce K.tree.connected, K.tree.isAcyclic.induce _⟩

theorem Boundary.internal_bonds {T : Finset K.A} {a b} (h : Boundary K.D T a b) :
    Nat.card (K.D.induce (T : Set K.A)).edgeSet = T.card - 1 := by
  have hc := (isTree_iff_connected_and_card.mp (h.induce_isTree K)).2
  change Nat.card _ + 1 = Nat.card ↥T at hc
  rw [Nat.card_eq_fintype_card (α := ↥T), Fintype.card_coe] at hc
  omega

/-- The component of `a` after removing the unordered bond `{a,b}`. -/
def cutSide (a b : K.A) : Finset K.A :=
  Finset.univ.filter (fun x => (K.D.deleteEdges {s(a,b)}).Reachable a x)

@[simp] theorem mem_cutSide (a b x : K.A) : x ∈ K.cutSide a b ↔
    (K.D.deleteEdges {s(a,b)}).Reachable a x := by simp [cutSide]

theorem cutSide_boundary {a b : K.A} (hab : K.D.Adj a b) : Boundary K.D (K.cutSide a b) a b := by
  have hsep := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp K.tree.isAcyclic hab)
  refine ⟨(K.mem_cutSide ..).2 .rfl, fun hb => hsep ((K.mem_cutSide ..).1 hb), hab, ?_⟩
  intro u v hu hv huv
  have he : s(u,v) = s(a,b) := by
    by_contra hn
    have hadj : (K.D.deleteEdges {s(a,b)}).Adj u v := deleteEdges_adj.mpr ⟨huv, hn⟩
    exact hv ((K.mem_cutSide ..).2 (((K.mem_cutSide ..).1 hu).trans hadj.reachable))
  rcases Sym2.eq_iff.mp he with h | ⟨rfl,rfl⟩
  · exact h
  · exact (hv ((K.mem_cutSide ..).2 .rfl)).elim

theorem Boundary.eq_cutSide {S : Finset K.A} {a b} (h : Boundary K.D S a b) : S = K.cutSide a b :=
  h.unique_side (K.cutSide_boundary h.adj) K.tree.connected

theorem cutSide_compl {a b : K.A} (h : K.D.Adj a b) : (K.cutSide a b)ᶜ = K.cutSide b a :=
  (K.cutSide_boundary h).compl.eq_cutSide K

/-- The part of `S` seen in copy `i` before identification. -/
def pull {s} (i : Fin s) (S : Finset (K.JoinVertex s)) : Finset K.A :=
  Finset.univ.filter (fun x => K.copyV i x ∈ S)

@[simp] theorem mem_pull {s} (i : Fin s) (S : Finset (K.JoinVertex s)) (x : K.A) :
    x ∈ K.pull i S ↔ K.copyV i x ∈ S := by simp [pull]

/-- Image of an old finset, including the hub iff the consumed tip was present. -/
def copySet {s} (i : Fin s) (T : Finset K.A) : Finset (K.JoinVertex s) := T.map (K.copyEmb i).toEmbedding

theorem mem_copySet {s} (i : Fin s) (T : Finset K.A) (v : K.JoinVertex s) :
    v ∈ K.copySet i T ↔ ∃ x ∈ T, K.copyV i x = v := Finset.mem_map

@[simp] theorem copyV_mem_copySet {s} (i : Fin s) (x : K.A) (T : Finset K.A) :
    K.copyV i x ∈ K.copySet i T ↔ x ∈ T := by
  simp only [mem_copySet, (K.copyV_injective i).eq_iff, exists_eq_right]

theorem copyV_mem_copySet_other {s} {i j : Fin s} (hj : i ≠ j) (x : K.A) (T : Finset K.A) :
    K.copyV j x ∈ K.copySet i T ↔ x ∈ T ∧ x = K.tip0 := by
  simp only [mem_copySet, copyV_eq_copyV_iff, hj, false_or]
  grind

/-- Boundary *nodes* for flags with arbitrarily many outgoing bonds. -/
def OuterNeighbor {V : Type*} (G : SimpleGraph V) (T : Finset V) (v : V) : Prop :=
  v ∉ T ∧ ∃ u ∈ T, G.Adj u v

/-- For a flag away from the hub, even its outer neighbors are in the same
copy, with the hub corresponding to the child's old terminal when present. -/
theorem outerNeighbor_copySet_iff {s} (i : Fin s) (T : Finset K.A) (ht : K.tip0 ∉ T)
    (v : K.JoinVertex s) : OuterNeighbor (K.joinGraph s) (K.copySet i T) v ↔
      ∃ y, OuterNeighbor K.D T y ∧ K.copyV i y = v := by
  constructor
  · rintro ⟨hv, u, hu, hadj⟩
    obtain ⟨x, hx, rfl⟩ := (K.mem_copySet i T u).1 hu
    obtain ⟨y,hy,rfl⟩ := (K.adj_copyV_other_iff i x (fun he => ht (he ▸ hx)) v).1 hadj
    exact ⟨y, ⟨fun hy' => hv ((K.copyV_mem_copySet i _ T).2 hy'), x, hx, hy⟩, rfl⟩
  · rintro ⟨y, ⟨hy, x, hx, hxy⟩, rfl⟩
    exact ⟨fun hv => hy ((K.copyV_mem_copySet i _ T).1 hv), K.copyV i x,
      (K.copyV_mem_copySet i x T).2 hx, (K.joinGraph_adj_copyV i x y).2 hxy⟩

/-- Induced graphs on old sets are not changed by the copy embedding. -/
def copySetIso {s} (i : Fin s) (T : Finset K.A) :
    K.D.induce (T : Set K.A) ≃g (K.joinGraph s).induce (K.copySet i T : Set (K.JoinVertex s)) where
  toFun x := ⟨K.copyV i x.val, (K.copyV_mem_copySet i _ T).2 x.prop⟩
  invFun v := ⟨K.origin v.val, by
    obtain ⟨x,hx,he⟩ := (K.mem_copySet i T v.val).1 v.prop
    change K.origin v.val ∈ T
    rwa [← he, origin_copyV]⟩
  left_inv x := Subtype.ext (K.origin_copyV i x.val)
  right_inv v := by
    apply Subtype.ext
    obtain ⟨x,hx,he⟩ := (K.mem_copySet i T v.val).1 v.prop
    change K.copyV i (K.origin v.val) = v.val
    rw [← he, origin_copyV]
  map_rel_iff' := K.joinGraph_adj_copyV i _ _

/-- Extend an old side to a side with the same inward edge in copy `i`. -/
def liftSide {s} (i : Fin s) (T : Finset K.A) : Finset (K.JoinVertex s) :=
  if K.tip0 ∈ T then (K.copySet i Tᶜ)ᶜ else K.copySet i T

@[simp] theorem copyV_mem_liftSide {s} (i : Fin s) (x : K.A) (T : Finset K.A) :
    K.copyV i x ∈ K.liftSide i T ↔ x ∈ T := by by_cases ht : K.tip0 ∈ T <;> simp [liftSide, ht]

theorem copyV_mem_liftSide_other {s} {i j : Fin s} (hne : i ≠ j) (x : K.A) (T : Finset K.A) :
    K.copyV j x ∈ K.liftSide i T ↔ K.tip0 ∈ T := by
  by_cases ht : K.tip0 ∈ T <;> simp [liftSide, ht, K.copyV_mem_copySet_other hne] <;> grind

@[simp] theorem hub_mem_liftSide {s} (i : Fin s) (T : Finset K.A) :
    K.hub s ∈ K.liftSide i T ↔ K.tip0 ∈ T := by rw [← K.copyV_tip0 i, copyV_mem_liftSide]

@[simp] theorem pull_liftSide {s} (i : Fin s) (T : Finset K.A) : K.pull i (K.liftSide i T) = T := by
  ext; simp

/-- The old oriented boundary lifts with both endpoints in the selected copy. -/
theorem Boundary.liftSide {s} (i : Fin s) {T : Finset K.A} {a b} (h : Boundary K.D T a b) :
    Boundary (K.joinGraph s) (K.liftSide i T) (K.copyV i a) (K.copyV i b) where
  inside := (K.copyV_mem_liftSide i _ _).2 h.inside
  outer := fun he => h.outer ((K.copyV_mem_liftSide i _ _).1 he)
  adj := (K.joinGraph_adj_copyV i a b).2 h.adj
  only_edge := by
    intro u v hu hv huv
    obtain ⟨j,x,y,hadj,rfl,rfl⟩ := (K.joinGraph_adj_iff _ _).1 huv
    by_cases hj : i = j
    · subst j
      obtain ⟨rfl,rfl⟩ := h.only_edge ((K.copyV_mem_liftSide i _ _).1 hu)
        (fun hy => hv ((K.copyV_mem_liftSide i _ _).2 hy)) hadj
      exact ⟨rfl,rfl⟩
    · exact (hv ((K.copyV_mem_liftSide_other hj y T).2 ((K.copyV_mem_liftSide_other hj x T).1 hu))).elim

/-- Deleting an actual copied bond gives precisely the extended child component. -/
theorem cutSide_join {s} (hs : 2 ≤ s) (i : Fin s) {a b : K.A} (h : K.D.Adj a b) :
    (K.join s hs).cutSide (K.copyV i a) (K.copyV i b) = K.liftSide i (K.cutSide a b) :=
  (((K.cutSide_boundary h).liftSide K i).eq_cutSide (K.join s hs)).symm

/-- A boundary edge in copy `i` restricts to the same oriented boundary there. -/
theorem Boundary.pull {s} {i : Fin s} {S : Finset (K.JoinVertex s)} {a b}
    (h : Boundary (K.joinGraph s) S (K.copyV i a) (K.copyV i b)) : Boundary K.D (K.pull i S) a b where
  inside := (K.mem_pull i _ _).2 h.inside
  outer := fun ha => h.outer ((K.mem_pull i _ _).1 ha)
  adj := (K.joinGraph_adj_copyV i _ _).1 h.adj
  only_edge := by
    intro x y hx hy hxy
    have he := h.only_edge ((K.mem_pull i _ _).1 hx) (fun hv => hy ((K.mem_pull i _ _).2 hv))
      ((K.joinGraph_adj_copyV i _ _).2 hxy)
    exact ⟨K.copyV_injective i he.1, K.copyV_injective i he.2⟩

/-- On every *other* copy membership of all nodes agrees with membership of the hub. -/
theorem Boundary.otherCopy {s} {i j : Fin s} {S : Finset (K.JoinVertex s)} {a b}
    (h : Boundary (K.joinGraph s) S (K.copyV i a) (K.copyV i b)) (hne : j ≠ i) (x : K.A) :
    K.copyV j x ∈ S ↔ K.hub s ∈ S := by
  have step {u v : K.A} (huv : K.D.Adj u v) (hu : K.copyV j u ∈ S) : K.copyV j v ∈ S := by
    by_contra hv
    have e := h.only_edge hu hv ((K.joinGraph_adj_copyV j _ _).2 huv)
    exact hne (K.copyV_edge_injective huv e.1 e.2).1
  rw [← K.copyV_tip0 j]
  exact ⟨propagate (p := fun w => K.copyV j w ∈ S) (K.tree.connected x K.tip0) @step,
    propagate (p := fun w => K.copyV j w ∈ S) (K.tree.connected K.tip0 x) @step⟩

/-- Explicit reconstruction (contains the hub: complement of a copy image;
 misses the hub: just a copy image). -/
theorem Boundary.eq_liftSide {s} {i : Fin s} {S : Finset (K.JoinVertex s)} {a b}
    (h : Boundary (K.joinGraph s) S (K.copyV i a) (K.copyV i b)) : S = K.liftSide i (K.pull i S) := by
  ext v
  rcases v with ⟨⟩ | ⟨j,x⟩
  · change K.hub s ∈ _ ↔ K.hub s ∈ _
    simp
  · rw [← K.copyV_other j x]
    by_cases hj : j = i
    · subst j; rw [copyV_mem_liftSide, mem_pull]
    · rw [K.copyV_mem_liftSide_other (Ne.symm hj), mem_pull, copyV_tip0]
      exact h.otherCopy K hj _

/-- Structural elimination for an arbitrary one-bond cut of the join. -/
theorem Boundary.descend {s} {S : Finset (K.JoinVertex s)} {u v}
    (h : Boundary (K.joinGraph s) S u v) :
    ∃ (i : Fin s) (a b : K.A), K.copyV i a = u ∧ K.copyV i b = v ∧
      Boundary K.D (K.pull i S) a b ∧ S = K.liftSide i (K.pull i S) := by
  obtain ⟨i,a,b,_,rfl,rfl⟩ := (K.joinGraph_adj_iff _ _).1 h.adj
  exact ⟨i,a,b,rfl,rfl,h.pull K,h.eq_liftSide K⟩

/-- This does *not* require a one-bond boundary: every connected induced
 finset missing the hub is contained in one copy. -/
theorem connected_away_in_copy {s} (S : Finset (K.JoinVertex s)) (hh : K.hub s ∉ S)
    (hc : ((K.joinGraph s).induce (S : Set (K.JoinVertex s))).Connected) :
    ∃ i : Fin s, (S : Set (K.JoinVertex s)) ⊆ Set.range (K.copyV i) := by
  obtain ⟨⟨z,hz⟩⟩ := hc.nonempty
  rcases z with ⟨⟩ | ⟨i,x⟩
  · exact (hh hz).elim
  refine ⟨i, ?_⟩
  intro v hv
  let P (y : (S : Set (K.JoinVertex s))) := y.val ∈ Set.range (K.copyV i)
  have step {u v : (S : Set (K.JoinVertex s))}
      (h : ((K.joinGraph s).induce (S : Set (K.JoinVertex s))).Adj u v) (hu : P u) : P v := by
    obtain ⟨a, ha⟩ := hu
    have hn : a ≠ K.tip0 := by rintro rfl; exact hh (by rw [← K.copyV_tip0 i, ha]; exact u.prop)
    have h' : (K.joinGraph s).Adj (K.copyV i a) v.val := ha ▸ h
    obtain ⟨b, _, hb⟩ := (K.adj_copyV_other_iff i a hn _).1 h'
    exact ⟨b, hb⟩
  exact propagate (p := P) (hc ⟨.inr (i,x), hz⟩ ⟨v,hv⟩) @step ⟨x.val, K.copyV_other i x⟩

/-- Descent for a general connected flag: its vertex set is exactly the
image of a connected child set not containing the consumed child tip. -/
theorem connected_away_descend {s} (S : Finset (K.JoinVertex s)) (hh : K.hub s ∉ S)
    (hc : ((K.joinGraph s).induce (S : Set (K.JoinVertex s))).Connected) :
    ∃ (i : Fin s) (T : Finset K.A), K.tip0 ∉ T ∧ (K.D.induce (T : Set K.A)).Connected ∧ S = K.copySet i T := by
  obtain ⟨i,hi⟩ := K.connected_away_in_copy S hh hc
  have he : S = K.copySet i (K.pull i S) := by
    ext v
    rw [mem_copySet]
    constructor
    · intro hv
      obtain ⟨x,hx⟩ := hi hv
      exact ⟨x,(K.mem_pull i _ _).2 (hx ▸ hv),hx⟩
    · rintro ⟨x,hx,rfl⟩; exact (K.mem_pull i _ _).1 hx
  refine ⟨i, K.pull i S, by simpa using hh, (K.copySetIso i _).connected_iff.mpr ?_, he⟩
  exact he ▸ hc

@[simp] theorem card_copySet {s} (i : Fin s) (T : Finset K.A) : (K.copySet i T).card = T.card := by
  simp [copySet]

theorem cellsIn_copySet_of_notMem {s} (hs : 2 ≤ s) (i : Fin s) (T : Finset K.A) (ht : K.tip0 ∉ T) :
    (K.join s hs).cellsIn (K.copySet i T) = K.cellsIn T := by
  change ((T.map (K.copyEmb i).toEmbedding).filter (fun v : K.JoinVertex s => (K.join s hs).IsCell v)).card = (T.filter K.IsCell).card
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x hx
  change (K.join s hs).IsCell (K.copyV i x) ↔ _
  rw [K.isCell_copyV_iff]
  exact or_iff_right (fun he => ht (he ▸ hx))

theorem liftSide_away_counts {s} (hs : 2 ≤ s) (i : Fin s) (T : Finset K.A) (ht : K.tip0 ∉ T) :
    (K.liftSide i T).card = T.card ∧ (K.join s hs).cellsIn (K.liftSide i T) = K.cellsIn T := by
  simp [liftSide, ht, K.cellsIn_copySet_of_notMem hs i T ht]

private theorem mul_pred_add {s : ℕ} (hs : 2 ≤ s) (n : ℕ) : s * n = (s - 1) * n + n := by
  nth_rw 1 [show s = s - 1 + 1 by omega]
  simp [Nat.add_mul]

theorem liftSide_hub_counts {s} (hs : 2 ≤ s) (i : Fin s) (T : Finset K.A) (ht : K.tip0 ∈ T) :
    (K.liftSide i T).card = T.card + (s - 1) * K.bonds ∧
    (K.join s hs).cellsIn (K.liftSide i T) = K.cellsIn T + (s - 1) * K.cellCount + 1 := by
  rw [liftSide, if_pos ht]
  constructor
  · have h := (K.copySet i Tᶜ).card_add_card_compl
    rw [card_copySet, card_joinVertex, mul_pred_add hs] at h
    have hc := T.card_add_card_compl
    rw [K.card_nodes] at hc
    omega
  · have h := @cellsIn_add_compl (K.join s hs) (inferInstanceAs (DecidableEq (K.JoinVertex s))) (K.copySet i Tᶜ)
    rw [K.cellsIn_copySet_of_notMem hs _ _ (by simpa using ht), cellCount_join, mul_pred_add hs] at h
    let C : Finset (K.JoinVertex s) := (K.copySet i Tᶜ)ᶜ
    change K.cellsIn Tᶜ + (K.join s hs).cellsIn C = _ at h
    change (K.join s hs).cellsIn C = _
    have hc := K.cellsIn_add_compl T
    omega

end Erdos571.Upper.Kernel
