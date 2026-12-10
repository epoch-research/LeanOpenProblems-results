import Submission.E571.SocketPhysical

/-! Splice old actual copies at one fresh column. This lemma applies to each
avoidance ban separately. Thus only one column needs to be filled, as long
as the rectangle has more distinct columns than the successor ban size. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel
variable (K : Kernel) {k s : ℕ} (hs : 2 ≤ s) {V : Type*} {G : SimpleGraph V}

/-- The tuple in an old row: replace just its consumed terminal by the column. -/
def childVals (a : K.JoinVertex s → V) (z : V) (i : Fin s) (x : K.A) :=
  if x = K.tip0 then z else a (K.copyV i x)

/-- Budget for an individual old copy. Reserve the ban, the new private hub,
all new roots, and private vertices used by the other rows. -/
def restartBudget (k s B : ℕ) := B + 1 + Nat.card (K.JoinVertex s) + (s-1)*Nat.card (K.Private k)

theorem restartBudget_eq (hk : 0 < k) (s B : ℕ) : K.restartBudget k s B =
    B + 1 + (s*K.bonds + 1) + (s-1)*(K.physicalEdges k - K.bonds) := by
  rw [restartBudget,Nat.card_eq_fintype_card (α := K.JoinVertex s), K.card_joinVertex,K.card_private hk]

/-- Purely geometric gluing at one column `z`. The root at the new hub is its
**short neighbor**, `a (K.hub s)`; `z` is private and must avoid the ban. -/
theorem splice_column (hk : 0 < k) (a : K.JoinVertex s ↪ V) (z : V) (ban : Finset V) {B : ℕ}
    (hb : ban.card ≤ B) (hz : z ∉ ban) (hz' : z ∉ Set.range a) (edge : G.Adj z (a (K.hub s)))
    (ample : ∀ i : Fin s, K.FullAmple k G (K.restartBudget k s B) (K.childVals a z i)) :
    ∃ f : ((K.join s hs).phys k).Copy G, (∀ x, f ((K.join s hs).anchor k x) = a x) ∧
      ∀ x, x ∉ Set.range ((K.join s hs).anchor k) → f x ∉ ban := by
  classical
  let reserved := ban ∪ insert z (univ.image a)
  let foot (f : (K.phys k).Copy G) := univ.image (fun t : K.Private k => f (K.privatePos k t))
  have mem (f : (K.phys k).Copy G) (t : K.Private k) : f (K.privatePos k t) ∈ foot f := mem_image_of_mem _ (mem_univ t)
  have br : reserved.card ≤ B + 1 + Nat.card (K.JoinVertex s) := calc
    _ ≤ ban.card + (insert z (univ.image a)).card := card_union_le ..
    _ ≤ ban.card + ((univ.image a).card + 1) := Nat.add_le_add_left (card_insert_le ..) _
    _ ≤ ban.card + (Nat.card (K.JoinVertex s) + 1) := by
      gcongr; exact card_image_le.trans_eq (by rw [card_univ,Nat.card_eq_fintype_card])
    _ ≤ _ := by omega
  obtain ⟨f,hf,dis⟩ := PhysicalPacking.select_fresh
    (fun (i : Fin s) (f : (K.phys k).Copy G) => ∀ x, f (K.anchor k x) = K.childVals a z i x) foot reserved
    (L := Nat.card (K.Private k)) (A := K.restartBudget k s B)
    (fun _ => card_image_le.trans_eq (by rw [card_univ,Nat.card_eq_fintype_card]))
    (by simp only [Fintype.card_fin,restartBudget]; omega) (by
      intro i D hD
      obtain ⟨g,hg,avoid⟩ := ample i D hD
      refine ⟨g,hg,disjoint_left.mpr ?_⟩
      intro v hv; obtain ⟨t,_,rfl⟩ := mem_image.mp hv
      exact avoid _ (K.privatePos_notMem_range_anchor k t))
  let g (t : Fin s × K.Private k) := f t.1 (K.privatePos k t.2)
  have inj : Injective g := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    obtain rfl : i = j := by
      by_contra hn
      exact disjoint_iff_ne.mp (dis hn) _ (mem _ u) _ (mem _ v) h
    exact Prod.ext rfl ((K.privatePos_injective k) ((f i).injective h))
  have away (t : Fin s × K.Private k) : g t ∉ reserved := disjoint_left.mp (hf t.1).2 (mem _ t.2)
  let val : K.JoinCoord s k → V := Sum.elim a (Sum.elim (fun _ => z) g)
  have val_inj : Injective val := by
    apply Sum.elim_injective.mpr
    refine ⟨a.injective,Sum.elim_injective.mpr ⟨fun _ _ _ => Subsingleton.elim ..,inj,?_⟩,?_⟩
    · intro _ t h; exact away t (h ▸ mem_union_right _ (mem_insert_self ..))
    · rintro x (_ | t) h
      · exact hz' ⟨x,h⟩
      · change a x = g t at h
        exact away t (h ▸ mem_union_right _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ x))))
  let J := K.join s hs
  let F : J.Role k → V := val ∘ (K.coordEquiv hs hk).symm
  have atCoord (t : K.JoinCoord s k) : F (K.coordRole hs k t) = val t :=
    congrArg val ((K.coordEquiv hs hk).symm_apply_apply t)
  have atRoot (x : J.A) : F (J.anchor k x) = a x := atCoord (.inl x)
  have atHub : F (J.center k (K.hub s)) = z := atCoord (.inr (.inl ()))
  have old (i : Fin s) (x : K.Role k) : F (K.liftRole hs k i x) = f i x := by
    rw [← K.coordRole_oldCoord hs,atCoord]
    obtain ⟨a' | t,rfl⟩ := (K.roleEquiv k).surjective x
    · simp only [roleEquiv_inl,oldCoord_anchor,(hf i).1,rootCoord,childVals]
      split <;> rfl
    · simp only [roleEquiv_inr,oldCoord_private]; rfl
  have spokes (c : {x // J.IsCell x}) : G.Adj (F (J.center k c.val)) (F (J.short k c)) := by
    obtain ⟨⟨⟩ | ⟨i,d⟩,rfl⟩ := (K.cellEquiv s hs).surjective c
    · have har := atRoot (K.hub s)
      rw [J.anchor_of_cell k (K.isCell_hub s hs)] at har
      change G.Adj (F (J.center k (K.hub s))) (F (J.short k ⟨K.hub s,_⟩))
      rwa [atHub,har]
    · change G.Adj (F (K.liftRole hs k i (K.center k d.val))) (F (K.liftRole hs k i (K.short k d)))
      rw [old,old]; exact (f i).toHom.map_adj (K.adj_short k d)
  let hom : J.phys k →g G := ⟨F,by
    intro u v h
    rcases (J.phys_adj_iff_spoke_or_step k _ _).mp h with ⟨c, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨x,y,l,hxy,rfl,rfl⟩
    · exact spokes c
    · exact (spokes c).symm
    · obtain ⟨i,a',b',hab,rfl,rfl⟩ := (K.joinGraph_adj_iff x y).1 hxy
      rw [← K.liftRole_fromEnd hs hk i hab,← K.liftRole_fromEnd hs hk i hab,old,old]
      exact (f i).toHom.map_adj ((K.fromEndCopy k hab).toHom.map_adj (pathGraph_adj.mpr (Or.inl rfl)))⟩
  refine ⟨hom.toCopy (val_inj.comp (K.coordEquiv hs hk).symm.injective),atRoot,?_⟩
  intro x hx
  change F x ∉ ban
  obtain ⟨a' | (⟨⟩ | t),rfl⟩ := (K.coordEquiv hs hk).surjective x
  · exact (hx ⟨a',rfl⟩).elim
  · change F (K.coordRole hs k (.inr (.inl ()))) ∉ ban; rw [atCoord]; exact hz
  · change F (K.coordRole hs k (.inr (.inr t))) ∉ ban; rw [atCoord]; exact fun h => away t (mem_union_left _ h)

end Erdos571.Upper.Kernel
