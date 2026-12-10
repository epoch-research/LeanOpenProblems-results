import Submission.E571.PhysicalPower

/-! Physical bookkeeping for one restart. The joined label set is the new
roots, one private hub, and a separate copy of every old private list. A
copied bond is traversed from the copied first endpoint of the old bond,
not necessarily the first endpoint of its chosen new representative. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel
variable (K : Kernel) {s k : ℕ} (hs : 2 ≤ s)

/-- Embedding of old labels into one physical row, respecting path orientation. -/
def liftRole (k : ℕ) (i : Fin s) : K.Role k → (K.join s hs).Role k
  | .inl x => (K.join s hs).center k (K.copyV i x)
  | .inr (.inl c) => (K.join s hs).short k ⟨K.copyV i c.val,(K.isCell_copyV_iff hs i _).2 (.inr c.prop)⟩
  | .inr (.inr (e,j)) => (K.join s hs).fromEnd k (K.copyV i e.val.out.1) (K.copyV i e.val.out.2) j.val

@[simp] theorem liftRole_center (k : ℕ) (i : Fin s) (x : K.A) :
    K.liftRole hs k i (K.center k x) = (K.join s hs).center k (K.copyV i x) := rfl
@[simp] theorem liftRole_short (k : ℕ) (i : Fin s) (c : {x // K.IsCell x}) :
    K.liftRole hs k i (K.short k c) = (K.join s hs).short k ⟨K.copyV i c.val,(K.isCell_copyV_iff hs i _).2 (.inr c.prop)⟩ := rfl

theorem liftRole_atBond (hk : 0 < k) (i : Fin s) (e : K.D.edgeSet) (j : Fin (k+1)) :
    K.liftRole hs k i (K.atBond k e j) =
      (K.join s hs).fromEnd k (K.copyV i e.val.out.1) (K.copyV i e.val.out.2) j := by
  have h : (K.join s hs).D.Adj (K.copyV i e.val.out.1) (K.copyV i e.val.out.2) :=
    (K.joinGraph_adj_copyV ..).mpr (K.bond_out_adj e)
  by_cases h₀ : j = 0
  · subst j; rw [atBond_zero,liftRole_center,(K.join s hs).fromEnd_zero hk h]
  by_cases h₁ : j = Fin.last k
  · subst j; rw [K.atBond_last hk,liftRole_center,(K.join s hs).fromEnd_last hk h]
  · rw [atBond,dif_neg h₀,dif_neg h₁]; rfl

@[simp] theorem liftRole_fromEnd (hk : 0 < k) (i : Fin s) {x y : K.A} (h : K.D.Adj x y) (j : Fin (k+1)) :
    K.liftRole hs k i (K.fromEnd k x y j) = (K.join s hs).fromEnd k (K.copyV i x) (K.copyV i y) j := by
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := K.adj_out_cases h
  · rw [fromEnd_out,K.liftRole_atBond hs hk]
  · rw [fromEnd_out_swap,K.liftRole_atBond hs hk, (K.join s hs).fromEnd_rev k ((K.joinGraph_adj_copyV i _ _).mpr h.symm)]

theorem liftRole_adj (hk : 0 < k) (i : Fin s) {u v : K.Role k} (h : (K.phys k).Adj u v) :
    ((K.join s hs).phys k).Adj (K.liftRole hs k i u) (K.liftRole hs k i v) := by
  rcases (K.phys_adj_iff k _ _).mp h with ⟨c, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨e,a,b,hab,rfl,rfl⟩
  · exact (K.join s hs).adj_short k ⟨_,(K.isCell_copyV_iff hs i _).2 (.inr c.prop)⟩
  · exact ((K.join s hs).adj_short k ⟨_,(K.isCell_copyV_iff hs i _).2 (.inr c.prop)⟩).symm
  · rw [K.liftRole_atBond hs hk,K.liftRole_atBond hs hk]
    exact ((K.join s hs).fromEndCopy k ((K.joinGraph_adj_copyV ..).mpr (K.bond_out_adj e))).toHom.map_adj hab

/-- Coordinates used to splice a join. The `Unit` is the private center,
not its shared short root (which is in the first summand). -/
abbrev JoinCoord (s k : ℕ) := K.JoinVertex s ⊕ (Unit ⊕ Fin s × K.Private k)

def coordRole (k : ℕ) : K.JoinCoord s k → (K.join s hs).Role k
  | .inl x => (K.join s hs).anchor k x
  | .inr (.inl _) => (K.join s hs).center k (K.hub s)
  | .inr (.inr (i,t)) => K.liftRole hs k i (K.privatePos k t)

def rootCoord (k : ℕ) (i : Fin s) (x : K.A) : K.JoinCoord s k :=
  if x = K.tip0 then .inr (.inl ()) else .inl (K.copyV i x)

def oldCoord (k : ℕ) (i : Fin s) : K.Role k → K.JoinCoord s k :=
  Sum.elim (K.rootCoord k i) (fun t => .inr (.inr (i,t))) ∘ (K.roleEquiv k).symm

@[simp] theorem oldCoord_anchor (k : ℕ) (i : Fin s) (x : K.A) :
    K.oldCoord k i (K.anchor k x) = K.rootCoord k i x := by
  rw [← K.roleEquiv_inl k x]; simp only [oldCoord,comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
@[simp] theorem oldCoord_private (k : ℕ) (i : Fin s) (t : K.Private k) :
    K.oldCoord k i (K.privatePos k t) = .inr (.inr (i,t)) := by
  rw [← K.roleEquiv_inr k t]; simp only [oldCoord,comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]

@[simp] theorem coordRole_oldCoord (k : ℕ) (i : Fin s) (x : K.Role k) :
    K.coordRole hs k (K.oldCoord k i x) = K.liftRole hs k i x := by
  obtain ⟨a | t,rfl⟩ := (K.roleEquiv k).surjective x
  · simp only [roleEquiv_inl,oldCoord_anchor,rootCoord]
    split
    next h => subst a; simp [coordRole]
    next h =>
      change (K.join s hs).anchor k (K.copyV i a) = _
      by_cases hc : K.IsCell a
      · rw [(K.join s hs).anchor_of_cell k ((K.isCell_copyV_iff hs i a).2 (.inr hc)),K.anchor_of_cell k hc]; rfl
      · rw [(K.join s hs).anchor_of_not_cell k (fun he => ((K.isCell_copyV_iff hs i a).1 he).elim h hc),K.anchor_of_not_cell k hc]; rfl
  · simp [coordRole]

private theorem coordRole_surj (hk : 0 < k) : Surjective (K.coordRole hs k) := by
  let J := K.join s hs
  intro x
  obtain ⟨a | (c | ⟨e,j⟩),rfl⟩ := (J.roleEquiv k).surjective x
  · exact ⟨.inl a,rfl⟩
  · obtain ⟨⟨⟩ | ⟨i,d⟩,rfl⟩ := (K.cellEquiv s hs).surjective c
    · exact ⟨.inr (.inl ()),rfl⟩
    · exact ⟨.inr (.inr (i,.inl d)),rfl⟩
  · obtain ⟨i,a,b,hab,ha,hb⟩ := (K.joinGraph_adj_iff ..).mp (J.bond_out_adj e)
    refine ⟨K.oldCoord k i (K.fromEnd k a b j.val),?_⟩
    simp only [coordRole_oldCoord,K.liftRole_fromEnd hs hk i hab,ha,hb,fromEnd_out,atBond_cut]; rfl

/-- Bijective on the literal physical labels, including all reversed interiors. -/
def coordEquiv (hk : 0 < k) : K.JoinCoord s k ≃ (K.join s hs).Role k :=
  Equiv.ofBijective _ ((Nat.bijective_iff_surjective_and_card _).2 ⟨K.coordRole_surj hs hk,by
    change Nat.card (K.JoinVertex s ⊕ (Unit ⊕ Fin s × K.Private k)) = _
    rw [Nat.card_sum, Nat.card_sum (α := Unit) (β := Fin s × K.Private k),Nat.card_prod (α := Fin s) (β := K.Private k),Nat.card_fin,K.card_private hk,Nat.card_unique (α := Unit),
      Nat.card_eq_fintype_card (α := K.JoinVertex s),K.card_joinVertex,(K.join s hs).card_role hk,K.physicalEdges_join]
    have hb : K.bonds ≤ K.physicalEdges k := by
      have := Nat.mul_le_mul_right K.bonds (show 1 ≤ k from hk)
      simp only [one_mul] at this; unfold physicalEdges; omega
    have ht := Nat.mul_le_mul_left s hb
    rw [Nat.mul_sub]; omega⟩)

@[simp] theorem coordEquiv_apply (hk : 0 < k) (x : K.JoinCoord s k) : K.coordEquiv hs hk x = K.coordRole hs k x := rfl

theorem oldCoord_injective (k : ℕ) (i : Fin s) : Injective (K.oldCoord k i) := by
  refine (Sum.elim_injective.mpr ⟨?_,?_,?_⟩).comp (K.roleEquiv k).symm.injective
  · intro a b hab
    by_cases ha : a = K.tip0 <;> by_cases hb : b = K.tip0 <;> simp_all [rootCoord, (K.copyV_injective i).eq_iff]
  · intro x y h; simpa using h
  · intro x y; simp [rootCoord]; split <;> simp

/-- Two physical row images intersect at exactly the consumed terminal. In
particular, subdivision labels never coincide across different rows. -/
theorem liftRole_eq_liftRole_iff (hk : 0 < k) {i j : Fin s} {x y : K.Role k} :
    K.liftRole hs k i x = K.liftRole hs k j y ↔ x = y ∧ (i = j ∨ x = K.anchor k K.tip0) := by
  rw [← K.coordRole_oldCoord hs k i x,← K.coordRole_oldCoord hs k j y]
  change K.coordEquiv hs hk _ = K.coordEquiv hs hk _ ↔ _
  rw [(K.coordEquiv hs hk).injective.eq_iff]
  obtain ⟨a | t,rfl⟩ := (K.roleEquiv k).surjective x <;> obtain ⟨b | u,rfl⟩ := (K.roleEquiv k).surjective y
  · simp only [roleEquiv_inl,oldCoord_anchor,(K.anchor_injective k).eq_iff]
    by_cases ha : a = K.tip0 <;> by_cases hb : b = K.tip0 <;> simp_all [rootCoord,copyV_eq_copyV_iff]
    grind
  · simp only [roleEquiv_inl,roleEquiv_inr,oldCoord_anchor,oldCoord_private,K.anchor_ne_privatePos k a u,false_and,iff_false]
    by_cases ha : a = K.tip0 <;> simp [rootCoord,ha]
  · simp only [roleEquiv_inl,roleEquiv_inr,oldCoord_anchor,oldCoord_private,(K.anchor_ne_privatePos k b t).symm,false_and,iff_false]
    by_cases hb : b = K.tip0 <;> simp [rootCoord,hb]
  · simp only [roleEquiv_inr,oldCoord_private,Sum.inr.injEq,Prod.mk.injEq,(K.privatePos_injective k).eq_iff,
      (K.anchor_ne_privatePos k K.tip0 t).symm,or_false,and_comm]

def liftRoleCopy (hk : 0 < k) (i : Fin s) : (K.phys k).Copy ((K.join s hs).phys k) where
  toHom := ⟨K.liftRole hs k i, K.liftRole_adj hs hk i⟩
  injective' := by
    have he : K.liftRole hs k i = K.coordEquiv hs hk ∘ K.oldCoord k i := funext fun x => (K.coordRole_oldCoord hs k i x).symm
    change Injective (K.liftRole hs k i)
    rw [he]; exact (K.coordEquiv hs hk).injective.comp (K.oldCoord_injective k i)

end Erdos571.Upper.Kernel
