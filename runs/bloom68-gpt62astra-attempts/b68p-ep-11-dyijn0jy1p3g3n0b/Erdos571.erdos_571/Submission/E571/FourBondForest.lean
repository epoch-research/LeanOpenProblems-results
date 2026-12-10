import Submission.E571.FourBondTree
import Submission.E571.FourBondMove

/-! Grow the physical four-bond tree, with its roots prescribed *before*
the avoidance test. Each internal transition spends an actual labelled arm
in each direction. Leaves use a fresh actual edge and a full three-link.
Rooting at `tip0` also handles a kernel consisting of just one bond. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper.FourBond
variable (K : Kernel) {V : Type*} {G : SimpleGraph V}

/-- Turn the incoming packets into paths in the stored bond orientations and
splice using the physical API. Freshness uses physical footprints, including
the newly placed center of a cell in its incoming packet. -/
private theorem splice (v : K.A ↪ V) (y : K.A → V) (ban : Finset V) (foot : K.A → Finset V)
    (term : ∀ x, ¬ K.IsCell x → y x = v x) (spoke : ∀ c : K.Cell, G.Adj (y c.val) (v c.val))
    (fc : ∀ c : K.Cell, y c.val ∈ foot c.val) (apart : Pairwise (fun x z => Disjoint (foot x) (foot z)))
    (hr : ∀ x u, u ∈ foot x → ∀ a, u ≠ v a) (hf : ∀ x, Disjoint (foot x) ban)
    (f : Child K → (Path 4).Copy G) (ends : ∀ x, f x 0 = y (parent K x.val) ∧ f x (Fin.last 4) = y x.val)
    (fm : ∀ x (i : PathTools.Cut 4), f x i.val ∈ foot x.val) :
    ∃ p : (K.phys 4).Copy G, (∀ x, p (K.anchor 4 x) = v x) ∧
      ∀ x, x ∉ Set.range (K.anchor 4) → p x ∉ ban := by
  classical
  have y_inj : Injective y := by
    intro x z eq
    by_cases hx : K.IsCell x <;> by_cases hz : K.IsCell z
    · by_contra ne; exact disjoint_iff_ne.mp (apart ne) _ (fc ⟨x,hx⟩) _ (fc ⟨z,hz⟩) eq
    · exact (hr x _ (fc ⟨x,hx⟩) z (eq.trans (term z hz))).elim
    · exact (hr z _ (fc ⟨z,hz⟩) x (eq.symm.trans (term x hx))).elim
    · exact v.injective ((term x hx).symm.trans (eq.trans (term z hz)))
  let b : K.Branch ↪ V := ⟨Sum.elim y (fun c => v c.val),Sum.elim_injective.mpr ⟨y_inj,
    v.injective.comp Subtype.val_injective,fun x c eq => by
      by_cases h : K.IsCell x
      · exact hr _ _ (fc ⟨x,h⟩) _ eq
      · exact h ((v.injective ((term x h).symm.trans eq)).symm ▸ c.prop)⟩⟩
  let child := (edgeOfChild K).symm
  have routes (e : K.D.edgeSet) : ∃ p : (Path 4).Copy G,
      (p 0 = y e.val.out.1 ∧ p (Fin.last 4) = y e.val.out.2) ∧
      ∀ j : PathTools.Cut 4, ∃ k : PathTools.Cut 4, p j.val = f (child e) k.val := by
    let x := child e
    obtain ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ := orientation K e x ((edgeOfChild K).apply_symm_apply e)
    · exact ⟨f x,⟨(ends x).1.trans (congrArg y h₁),(ends x).2.trans (congrArg y h₂)⟩,fun j => ⟨j,rfl⟩⟩
    · refine ⟨(f x).comp (PathTools.revIso 4).toCopy,⟨?_,?_⟩,fun j => ⟨⟨j.val.rev,?_,?_⟩,rfl⟩⟩
      · exact (ends x).2.trans (congrArg y h₂)
      · exact (ends x).1.trans (congrArg y h₁)
      · intro h; exact j.prop.2 (by simpa using congrArg Fin.rev h)
      · intro h; exact j.prop.1 (by simpa using congrArg Fin.rev h)
  choose q he hmap using routes
  have mid (e) (j : PathTools.Cut 4) : q e j.val ∈ foot (child e).val := by
    obtain ⟨k,hk⟩ := hmap e j; rw [hk]; exact fm _ k
  have inj : Injective (fun p : K.D.edgeSet × PathTools.Cut 4 => q p.1 p.2.val) := by
    rintro ⟨e,i⟩ ⟨e',j⟩ eq
    obtain rfl : e = e' := by
      by_contra h
      have hn : (child e).val ≠ (child e').val := fun hh => h (child.injective (Subtype.ext hh))
      exact disjoint_iff_ne.mp (apart hn) _ (mid e i) _ (mid e' j) eq
    exact Prod.ext rfl (Subtype.ext ((q e).injective eq))
  have away (e) (j : PathTools.Cut 4) (x : K.Branch) : q e j.val ≠ b x := by
    rcases x with x | c
    · change q e j.val ≠ y x
      by_cases hx : K.IsCell x
      · by_cases hc : (child e).val = x
        · obtain ⟨k,hk⟩ := hmap e j
          rw [hk,← hc,← (ends (child e)).2]; exact (f _).injective.ne k.prop.2
        · exact disjoint_iff_ne.mp (apart hc) _ (mid e j) _ (fc ⟨x,hx⟩)
      · rw [term x hx]; exact hr _ _ (mid e j) x
    · exact hr _ _ (mid e j) c.val
  let p := K.copyOfBranchPaths b spoke q he inj away
  have named (x : K.Branch) : p (K.branchPos 4 x) = b x := K.copyOfBranchPaths_branch ..
  refine ⟨p,?_,?_⟩
  · intro x; by_cases h : K.IsCell x
    · rw [K.anchor_of_cell 4 h]; exact named (.inr ⟨x,h⟩)
    · rw [K.anchor_of_not_cell 4 h]; exact (named (.inl x)).trans (term x h)
  · intro x hx
    obtain ⟨c | ⟨e,j⟩,rfl⟩ := K.exists_private_of_notMem_range_anchor hx
    · exact (named (.inl c.val)).symm ▸ disjoint_left.mp (hf _) (fc c)
    · exact disjoint_left.mp (hf _) (mid e j)

/-- Enough room for the incoming packets (at most four private vertices per
node), all fixed true roots, and the external ban. -/
def forestBudget (N : ℕ) := N + 6 * Fintype.card K.A + 1

/-- Actual four-bond ampleness. `tip0` is a *shared* state, picked once.
All other non-cell terminals are fixed reserved tags. A single-row growth
for each ban is exactly `FullAmple`; it is not necessary to guess an order
on petals or to assume repeated copies have the same private centers. -/
theorem fullAmple_of_moves {N P : ℕ} (M : Moves K.A G P) (big : forestBudget K N ≤ P) :
    ∃ v, K.FullAmple 4 G N v := by
  classical
  let A := univ.image M.anchor ∪ univ.image M.terminal
  have size : A.card ≤ 2*Fintype.card K.A := (card_union_le ..).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by simp; omega))
  dsimp only [forestBudget] at big
  obtain ⟨y₀,hout,active⟩ := M.start K.tip0 A (by omega)
  have newA (x) : y₀ ≠ M.anchor x := fun eq => hout (mem_union_left _ (eq ▸ mem_image_of_mem _ (mem_univ x)))
  have newT (x) : y₀ ≠ M.terminal x := fun eq => hout (mem_union_right _ (eq ▸ mem_image_of_mem _ (mem_univ x)))
  let v (x : K.A) := if x = K.tip0 then y₀ else if K.IsCell x then M.anchor x else M.terminal x
  have v₀ : v K.tip0 = y₀ := by simp [v]
  have vc (c : K.Cell) : v c.val = M.anchor c.val := by
    have ne : c.val ≠ K.tip0 := fun h => K.not_cell_tip0 (h ▸ c.prop)
    simp [v,ne,c.prop]
  have vt {x : K.A} (hn : x ≠ K.tip0) (hc : ¬K.IsCell x) : v x = M.terminal x := by simp [v,hn,hc]
  have vi : Injective v := by
    intro x y eq
    by_cases hx : x = K.tip0 <;> by_cases hy : y = K.tip0
    · exact hx.trans hy.symm
    · subst x; rw [v₀] at eq; by_cases h : K.IsCell y
      · exact (newA y (eq.trans (vc ⟨y,h⟩))).elim
      · exact (newT y (eq.trans (vt hy h))).elim
    · subst y; rw [v₀] at eq; by_cases h : K.IsCell x
      · exact (newA x (eq.symm.trans (vc ⟨x,h⟩))).elim
      · exact (newT x (eq.symm.trans (vt hx h))).elim
    · by_cases h : K.IsCell x <;> by_cases h' : K.IsCell y
      · exact M.anchor.injective ((vc ⟨x,h⟩).symm.trans (eq.trans (vc ⟨y,h'⟩)))
      · exact (M.separate x y ((vc ⟨x,h⟩).symm.trans (eq.trans (vt hy h')))).elim
      · exact (M.separate y x ((vc ⟨y,h'⟩).symm.trans (eq.symm.trans (vt hx h)))).elim
      · exact M.terminal.injective ((vt hx h).symm.trans (eq.trans (vt hy h')))
  refine ⟨v,?_⟩
  intro ban hb
  let S₀ := ban ∪ univ.image v
  have roots (x) : v x ∈ S₀ := mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  have bound : S₀.card + Fintype.card K.A * 5 ≤ P := by
    have hs : S₀.card ≤ ban.card + Fintype.card K.A := (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans_eq card_univ) _)
    omega
  let C := (Path 4).Copy G
  obtain ⟨dummy,_,_,_⟩ := M.step K.tip0 K.tip0 y₀ active ∅ (by simp)
  have : Nonempty C := ⟨dummy⟩
  let center (x : K.A) (c : C) := if x = K.tip0 then y₀ else c (Fin.last 4)
  let ok (x : K.A) (c : C) := (x = K.tip0 ∨ K.IsCell x → M.live x (center x c)) ∧
    (¬K.IsCell x → center x c = v x)
  let foot (x : K.A) (c : C) := if x = K.tip0 then ∅ else
    if K.IsCell x then insert (c (Fin.last 4)) (pathInterior c) else pathInterior c
  let join (x : K.A) (prev c : C) := c 0 = center (parent K x) prev
  have sz (x) (c : C) : (foot x c).card ≤ 5 := by
    have sz' : (pathInterior c).card ≤ 3 := card_image_le.trans (by rw [card_univ,← Nat.card_eq_fintype_card,Kernel.card_cut])
    by_cases h : x = K.tip0
    · simp [foot,h]
    by_cases h' : K.IsCell x
    · simp only [foot,if_neg h,if_pos h']
      exact (card_insert_le ..).trans (by omega)
    · simpa only [foot,if_neg h,if_neg h'] using (show (pathInterior c).card ≤ 5 by omega)
  let valid (x : K.A) (c : C) := ok x c ∧ (K.IsCell x → ∀ z, center x c ≠ v z)
  obtain ⟨f,hf,hj,dis⟩ := packets K foot valid join S₀ 5 P sz bound (by
    intro x prev S hs sub hp
    by_cases hx : x = K.tip0
    · subst x
      exact ⟨dummy,⟨⟨fun _ => by simpa [center] using active,fun _ => by simp [center,v]⟩,
        fun hc => (K.not_cell_tip0 hc).elim⟩,by simp,by simp [foot]⟩
    let t := parent K x
    let y := center t prev
    have parentOK := hp hx
    have activeP : M.live t y := parentOK.1.1 (or_iff_not_imp_left.mpr (fun h => parent_cell K hx h))
    by_cases hc : K.IsCell x
    · obtain ⟨p,at₀,live,clean⟩ := M.step t x y activeP S hs
      have atEnd : center x p = p (Fin.last 4) := if_neg hx
      have free := clean (Fin.last 4) (by decide)
      refine ⟨p,⟨⟨fun _ => atEnd.symm ▸ live,fun h => (h hc).elim⟩,fun _ z eq => free (atEnd ▸ eq ▸ sub (roots z))⟩,
        fun _ => at₀,disjoint_left.mpr ?_⟩
      intro a ha; simp only [foot,if_neg hx,if_pos hc,mem_insert] at ha
      rcases ha with rfl | ha
      · exact free
      · obtain ⟨i,rfl⟩ := mem_pathInterior.mp ha; exact clean i.val i.prop.1
    · have endNe : y ≠ M.terminal x := by
        by_cases ht : t = K.tip0
        · simpa only [y,center,if_pos ht] using newT x
        · exact fun eq => parentOK.2 (parent_cell K hx ht) x (eq.trans (vt hx hc).symm)
      obtain ⟨p,at₀,at₄,clean⟩ := M.finish t y activeP x endNe S hs
      refine ⟨p,⟨⟨fun h => (h.elim hx hc).elim,fun _ => (if_neg hx).trans (at₄.trans (vt hx hc).symm)⟩,
        fun h => (hc h).elim⟩,fun _ => at₀,disjoint_left.mpr ?_⟩
      intro a ha; simp only [foot,if_neg hx,if_neg hc] at ha
      obtain ⟨i,rfl⟩ := mem_pathInterior.mp ha; exact clean i.val i.prop.1 i.prop.2)
  let y (x : K.A) := center x (f x)
  have cell_ne (c : K.Cell) : c.val ≠ K.tip0 := fun h => K.not_cell_tip0 (h ▸ c.prop)
  apply splice K ⟨v,vi⟩ y ban (fun x => foot x (f x)) (fun x => (hf x).1.1.2)
    (fun c => by change G.Adj (y c.val) (v c.val); rw [vc c]; exact M.spoke c.val _ ((hf c.val).1.1.1 (Or.inr c.prop)))
    (fun c => by simp [foot,cell_ne c,c.prop,y,center]) dis
    (fun x u hu z eq => disjoint_left.mp (hf x).2 hu (eq ▸ roots z))
    (fun x => disjoint_of_subset_right subset_union_left (hf x).2) (fun x => f x.val)
    (fun x => ⟨hj x.val x.prop,(if_neg x.prop).symm⟩)
  intro x i
  have h : f x.val i.val ∈ pathInterior (f x.val) := mem_pathInterior.mpr ⟨i,rfl⟩
  simp only [foot,if_neg x.prop]; split_ifs
  · exact mem_insert_of_mem h
  · exact h

end Erdos571.Upper.FourBond
