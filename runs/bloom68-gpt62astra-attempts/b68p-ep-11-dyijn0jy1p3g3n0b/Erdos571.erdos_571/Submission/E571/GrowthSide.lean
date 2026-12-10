import Submission.E571.FlagGeometryCore

/-! # The ordinary physical side of an oriented cut

The cut removes the whole inward bond. All remaining bonds have their full
path of `k` edges, and the spokes are indexed by the *original* cells in the
side (in particular, the first cell keeps its spoke).
-/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel
variable (K : Kernel) {k : ℕ} {I S : Finset K.A} {v u : K.A}

@[simp] theorem center_mem_side (k : ℕ) (S : Finset K.A) (x : K.A) :
    K.center k x ∈ K.side k S ↔ x ∈ S := Iff.rfl
@[simp] theorem short_mem_side (k : ℕ) (S : Finset K.A) (c : K.Cell) :
    K.short k c ∈ K.side k S ↔ c.val ∈ S := Iff.rfl
@[simp] theorem middle_mem_side (k : ℕ) (S : Finset K.A) (e : K.D.edgeSet) (j : PathTools.Cut k) :
    K.middle k e j ∈ K.side k S ↔ ∀ x ∈ e.val, x ∈ S := Iff.rfl
@[simp] theorem anchor_mem_side (k : ℕ) (S : Finset K.A) (x : K.A) :
    K.anchor k x ∈ K.side k S ↔ x ∈ S := by unfold anchor; split <;> rfl

/-- Ordinary true root as an actual vertex of the side. -/
def sideRoot (k : ℕ) (S : Finset K.A) (x : ↥S) : ↥(K.side k S) :=
  ⟨K.anchor k x, (K.anchor_mem_side ..).mpr x.prop⟩

@[simp] theorem sideRoot_val (k : ℕ) (S : Finset K.A) (x : ↥S) :
    (K.sideRoot k S x).val = K.anchor k x := rfl

theorem sideRoot_injective (k : ℕ) (S : Finset K.A) : Injective (K.sideRoot k S) :=
  fun _ _ e => Subtype.ext (K.anchor_injective k (congrArg Subtype.val e))

theorem fromEnd_cut_mem_side_iff {x y : K.A} (h : K.D.Adj x y) (j : PathTools.Cut k) :
    K.fromEnd k x y j.val ∈ K.side k S ↔ x ∈ S ∧ y ∈ S := by
  obtain ⟨t,he⟩ := K.fromEnd_cut_middle h j
  rw [he, middle_mem_side]
  exact ⟨fun hs => ⟨hs x (Sym2.mem_mk_left ..), hs y (Sym2.mem_mk_right ..)⟩,
    fun ⟨hx,hy⟩ _ hm => (Sym2.mem_iff.mp hm).elim (· ▸ hx) (· ▸ hy)⟩

theorem fromEnd_mem_side (hk : 0 < k) {x y : K.A} (h : K.D.Adj x y)
    (hx : x ∈ S) (hy : y ∈ S) (i : Fin (k+1)) : K.fromEnd k x y i ∈ K.side k S := by
  by_cases h₀ : i = 0
  · simpa only [h₀, K.fromEnd_zero hk h, center_mem_side] using hx
  by_cases h₁ : i = Fin.last k
  · simpa only [h₁, K.fromEnd_last hk h, center_mem_side] using hy
  exact (K.fromEnd_cut_mem_side_iff h ⟨i,h₀,h₁⟩).mpr ⟨hx,hy⟩

/-- A full, oriented bond in the ordinary side. -/
def sideBondCopy (hk : 0 < k) {x y : K.A} (h : K.D.Adj x y) (hx : x ∈ S) (hy : y ∈ S) :
    (Path k).Copy (K.GraphOn k (K.side k S)) where
  toHom := ⟨fun i => ⟨_,K.fromEnd_mem_side hk h hx hy i⟩, fun hij => (K.fromEndCopy k h).toHom.map_adj hij⟩
  injective' := fun _ _ he => K.fromEnd_injective k h (congrArg Subtype.val he)

@[simp] theorem sideBondCopy_val (hk : 0 < k) {x y : K.A} (h : K.D.Adj x y)
    (hx : x ∈ S) (hy : y ∈ S) (i : Fin (k+1)) :
    (K.sideBondCopy hk h hx hy i).val = K.fromEnd k x y i := rfl

theorem side_isTree (hk : 0 < k) (b : Boundary K.D S v u) : (K.GraphOn k (K.side k S)).IsTree := by
  let F := K.GraphOn k (K.side k S)
  let c (x : ↥S) : ↥(K.side k S) := ⟨K.center k x,x.prop⟩
  have cc (x y : ↥S) : F.Reachable (c x) (c y) := by
    obtain ⟨w⟩ := (b.connected_induce K.tree.connected) x y
    induction w with
    | nil => rfl
    | @cons x z y h _ ih =>
      let p := K.sideBondCopy hk h x.prop z.prop
      have hp := ((pathGraph_connected k) 0 (Fin.last k)).map p.toHom
      rw [show p.toHom 0 = c x from Subtype.ext (K.fromEnd_zero hk h),
        show p.toHom (Fin.last k) = c z from Subtype.ext (K.fromEnd_last hk h)] at hp
      exact hp.trans ih
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨c ⟨v,b.inside⟩,?_⟩,
    (K.phys_isTree hk).isAcyclic.induce _⟩
  rintro ⟨x | d | ⟨e,j⟩,hx⟩
  · exact cc _ ⟨x,hx⟩
  · exact (cc _ ⟨d.val,hx⟩).trans (show F.Adj (c ⟨d.val,hx⟩) ⟨_,hx⟩ from K.adj_short k d).reachable
  · have hf := hx e.val.out.1 (Sym2.out_fst_mem _)
    have hs := hx e.val.out.2 (Sym2.out_snd_mem _)
    let p := K.sideBondCopy hk (K.bond_out_adj e) hf hs
    have hp := ((pathGraph_connected k) 0 j.val).map p.toHom
    rw [show p.toHom 0 = c ⟨_,hf⟩ from Subtype.ext (K.fromEnd_zero hk (K.bond_out_adj e)),
      show p.toHom j.val = ⟨_,hx⟩ from Subtype.ext (by change K.fromEnd _ _ _ _ = _; simp)] at hp
    exact (cc _ _).trans hp

private abbrev InternalBond (S : Finset K.A) := {e : K.D.edgeSet // ∀ x ∈ e.val, x ∈ S}

private def internalBondEquiv (S : Finset K.A) : (K.D.induce (S : Set K.A)).edgeSet ≃ K.InternalBond S := by
  let f := (Copy.induce K.D (S : Set K.A)).mapEdgeSet
  let g (e : (K.D.induce (S : Set K.A)).edgeSet) : K.InternalBond S := ⟨f e,by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro x hx; change x ∈ s(a.val,b.val) at hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact a.prop
      · exact b.prop⟩
  apply Equiv.ofBijective g
  refine ⟨fun _ _ h => f.injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨⟨e,he⟩,hs⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    let x : ↥S := ⟨a, hs a (Sym2.mem_mk_left ..)⟩
    let y : ↥S := ⟨b, hs b (Sym2.mem_mk_right ..)⟩
    exact ⟨⟨s(x,y),he⟩,rfl⟩

private def sideLabels (k : ℕ) (S : Finset K.A) : ↥(K.side k S) ≃
    ↥S ⊕ (↥(S.filter K.IsCell) ⊕ (K.InternalBond S × PathTools.Cut k)) where
  toFun
    | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
    | ⟨.inr (.inl c),h⟩ => .inr (.inl ⟨c.val,mem_filter.mpr ⟨h,c.prop⟩⟩)
    | ⟨.inr (.inr (e,j)),h⟩ => .inr (.inr (⟨e,h⟩,j))
  invFun
    | .inl x => ⟨K.center k x,x.prop⟩
    | .inr (.inl c) => ⟨K.short k ⟨c.val,(mem_filter.mp c.prop).2⟩,(mem_filter.mp c.prop).1⟩
    | .inr (.inr (e,j)) => ⟨K.middle k e.val j,e.prop⟩
  left_inv := by rintro ⟨(x | c | ⟨e,j⟩),h⟩ <;> rfl
  right_inv := by rintro (x | c | ⟨e,j⟩) <;> rfl

theorem card_side (hk : 0 < k) (b : Boundary K.D S v u) : Nat.card ↥(K.side k S) = K.sideEdges k S + 1 := by
  rw [Nat.card_congr (K.sideLabels k S), Nat.card_sum, Nat.card_sum, Nat.card_prod,
    ← Nat.card_congr (K.internalBondEquiv S), b.internal_bonds K, card_cut]
  simp only [Nat.card_eq_fintype_card (α := ↥S), Nat.card_eq_fintype_card (α := ↥(S.filter K.IsCell)), Fintype.card_coe]
  have hs := card_pos.mpr (show S.Nonempty from ⟨v,b.inside⟩)
  unfold sideEdges cellsIn
  rw [show k = (k-1)+1 by omega, Nat.add_one_sub_one, Nat.add_one_mul, mul_comm (k-1)]
  omega

theorem card_side_edgeSet (hk : 0 < k) (b : Boundary K.D S v u) :
    Nat.card (K.GraphOn k (K.side k S)).edgeSet = K.sideEdges k S :=
  Nat.add_right_cancel ((isTree_iff_connected_and_card.mp (K.side_isTree hk b)).2.trans (K.card_side hk b))

/-- At a short leaf the spoke is the only incident physical edge. -/
theorem phys_short_adj_iff (k : ℕ) (c : K.Cell) (a : K.Role k) :
    (K.phys k).Adj (K.short k c) a ↔ a = K.center k c := by
  refine ⟨fun ha => ?_, fun he => he ▸ (K.adj_short k c).symm⟩
  rcases (K.phys_adj_iff k _ _).mp ha with ⟨d,⟨he,_⟩ | ⟨he,rfl⟩⟩ | ⟨e,i,j,_,he,_⟩
  · contradiction
  · obtain rfl : c = d := Sum.inl.inj (Sum.inr.inj he); rfl
  · exact (K.atBond_ne_short k e i c he).elim

theorem adj_flagStep (hk : 0 < k) {x y : K.A} (h : K.D.Adj x y) :
    (K.phys k).Adj (K.center k x) (K.fromEnd k x y (flagStep k)) := by
  have hj : (Path k).Adj 0 (flagStep k) := pathGraph_adj.mpr (.inl (by change 0+1 = min 1 k; omega))
  simpa only [Copy.toHom_apply, fromEndCopy_apply, K.fromEnd_zero hk h] using (K.fromEndCopy k h).toHom.map_adj hj

/-- At a center every non-spoke neighbor is step one on an incident bond.
This oriented description applies also to subdivisions of length two. -/
theorem phys_center_adj_iff (hk : 0 < k) (x : K.A) (a : K.Role k) : (K.phys k).Adj (K.center k x) a ↔
    (∃ hx : K.IsCell x, a = K.short k ⟨x,hx⟩) ∨ ∃ y, K.D.Adj x y ∧ a = K.fromEnd k x y (flagStep k) := by
  constructor
  · intro ha
    rcases (K.phys_adj_iff_spoke_or_step k _ _).mp ha with ⟨c,⟨he,rfl⟩ | ⟨he,_⟩⟩ | ⟨w,y,j,h,he,rfl⟩
    · obtain rfl := Sum.inl.inj he; exact .inl ⟨c.prop,rfl⟩
    · contradiction
    · have h₀ : j.castSucc = 0 := by
        by_contra hn
        obtain ⟨t,ht⟩ := K.fromEnd_cut_middle h ⟨j.castSucc,hn,j.castSucc_ne_last⟩
        rw [ht] at he; contradiction
      rw [h₀,K.fromEnd_zero hk h] at he; obtain rfl := Sum.inl.inj he
      have hj : j.succ = flagStep k := Fin.ext (by have : j.val = 0 := congrArg Fin.val h₀; dsimp; omega)
      exact .inr ⟨_,h,congrArg _ hj⟩
  · rintro (⟨hx,rfl⟩ | ⟨y,h,rfl⟩)
    · exact K.adj_short k ⟨x,hx⟩
    · exact K.adj_flagStep hk h

/-- There is a bond on the side at each center, even at the first center:
the first vertex was a cell in the uncut kernel, not a degree-one vertex. -/
theorem Growth.exists_side_adj (g : K.Growth I S v u) {x : K.A} (hx : x ∈ S) :
    ∃ y ∈ S, K.D.Adj x y := by
  by_cases hv : x = v
  · subst x; by_contra! hn
    apply g.first
    exact degree_eq_one_iff_existsUnique_adj.mpr ⟨u,g.boundary.adj,fun y hy =>
      (g.boundary.only_edge hx (fun h => hn y h hy) hy).2⟩
  · let : Nontrivial K.A := ⟨K.tip0,K.tip1,K.tips_ne⟩
    obtain ⟨y,hy⟩ := K.tree.connected.preconnected.exists_adj_of_nontrivial x
    exact ⟨y,by_contra (fun hn => hv (g.boundary.only_edge hx hn hy).1),hy⟩

/-- The leaves of the ordinary side are exactly its `S.card` distinct ordinary
anchors. No extra leaf appears at the cut cell or at a bond interior. -/
theorem side_degree_one_iff (hk : 2 ≤ k) (g : K.Growth I S v u) (a : ↥(K.side k S)) :
    (K.GraphOn k (K.side k S)).degree a = 1 ↔ ∃ x : ↥S, a.val = K.anchor k x := by
  have hp : 0 < k := by omega
  rw [degree_eq_one_iff_existsUnique_adj]
  constructor
  · rintro ⟨q,_,hu⟩; rcases a with ⟨x | c | ⟨e,j⟩,ha⟩
    · by_cases hc : K.IsCell x
      · obtain ⟨y,hy,h⟩ := g.exists_side_adj K ha
        let d : K.Cell := ⟨x,hc⟩
        have h₁ := hu ⟨K.short k d,ha⟩ (K.adj_short k d)
        have h₂ := hu ⟨_,K.fromEnd_mem_side hp h ha hy (flagStep k)⟩ (K.adj_flagStep hp h)
        have bad : K.fromEnd k x y (flagStep k) = K.short k d := congrArg Subtype.val (h₂.trans h₁.symm)
        obtain ⟨t,he⟩ := K.fromEnd_cut_middle h (flagStepCut hk)
        change K.fromEnd k x y (flagStep k) = _ at he
        rw [he] at bad; exact (Sum.inr_ne_inl (Sum.inr.inj bad)).elim
      · exact ⟨⟨x,ha⟩,(K.anchor_of_not_cell k hc).symm⟩
    · exact ⟨⟨c.val,ha⟩,(K.anchor_cell k c).symm⟩
    · let p := K.sideBondCopy hp (K.bond_out_adj e) (ha _ (Sym2.out_fst_mem _)) (ha _ (Sym2.out_snd_mem _))
      have eq : p j.val = ⟨_,ha⟩ := Subtype.ext (by simp [p])
      have lt := j.left_lt; have pos := j.left_pos
      let l : Fin (k+1) := ⟨j.left-1,by omega⟩
      let r : Fin (k+1) := ⟨j.left+1,by omega⟩
      have hl : (Path k).Adj j.val l := pathGraph_adj.mpr (.inr (by change j.left-1+1 = j.left; omega))
      have hr : (Path k).Adj j.val r := pathGraph_adj.mpr (.inl rfl)
      have he := p.injective ((hu (p l) (eq ▸ p.toHom.map_adj hl)).trans (hu (p r) (eq ▸ p.toHom.map_adj hr)).symm)
      have : j.left - 1 = j.left + 1 := congrArg Fin.val he; omega
  · rintro ⟨x,he⟩
    by_cases hc : K.IsCell x.val
    · rw [K.anchor_of_cell k hc] at he
      refine ⟨⟨K.center k x,x.prop⟩,?_,fun b hb => Subtype.ext ?_⟩
      · change (K.phys k).Adj a.val _; rw [he]; exact (K.adj_short k ⟨_,hc⟩).symm
      · exact (K.phys_short_adj_iff ..).mp (he ▸ (show (K.phys k).Adj a.val b.val from hb))
    · rw [K.anchor_of_not_cell k hc] at he
      obtain ⟨y,hy,h⟩ := g.exists_side_adj K x.prop
      let p := K.sideBondCopy hp h x.prop hy (flagStep k)
      refine ⟨p,?_,fun b hb => Subtype.ext ?_⟩
      · change (K.phys k).Adj a.val _; rw [he]; exact K.adj_flagStep hp h
      · obtain ⟨hh,_⟩ | ⟨z,hz,eq⟩ := (K.phys_center_adj_iff hp _ _).mp (he ▸ (show (K.phys k).Adj a.val b.val from hb))
        · exact (hc hh).elim
        · obtain ⟨_,_,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (not_not.mp hc : K.D.degree x.val = 1)
          obtain rfl : z = y := (uniq z hz).trans (uniq y h).symm
          exact eq

theorem Growth.sideEdges_pos (g : K.Growth I S v u) (k : ℕ) : 0 < K.sideEdges k S := by
  have h : 0 < K.cellsIn S := card_pos.mpr ⟨v,mem_filter.mpr ⟨g.boundary.inside,g.first⟩⟩
  unfold sideEdges; omega

end Erdos571.Upper.Kernel
