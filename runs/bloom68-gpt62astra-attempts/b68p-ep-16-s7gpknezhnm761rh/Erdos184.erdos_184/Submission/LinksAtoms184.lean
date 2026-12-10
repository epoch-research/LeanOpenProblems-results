import Submission.Network184
import Submission.SmoothMass184

/-! Geometry and raw physical-edge mass of the atoms. The class of an atom is
recovered from its two ends, before any palette test is imposed. -/
namespace EG184.Linking
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
open Finset Smoothing
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} (B : Smooth J)

structure Geometry (J : Scene V t) (B : Smooth J) (k : Key V) (a : Tri V) : Prop where
  cell : J.cell a.1 = k.1
  node : J.node B.H a.2.2 = k.2
  first : a.1 ∈ nb J.E J.core a.2.1
  last : a.2.2 ∈ nb J.E J.core a.2.1
  rightCell : ordinary k.2 → k.2 = .inl (J.cell a.2.2)
  distinct : a.1 ≠ a.2.1 ∧ a.2.1 ≠ a.2.2 ∧ a.1 ≠ a.2.2
  positive : 0 < J.wt a

theorem geometry {k : Key V} (hk : k ∈ J.keys B.H) {a : Tri V}
    (ha : a ∈ J.atoms B.Z B.H k) : Geometry J B k a := by
  obtain ⟨⟨hx, _, hy⟩, hne, hxl, hly⟩ := (atom_spec J).mp ha
  have hc := (mem_product.mp hk).1
  have hxc := (mem_sdiff.mp hx).1
  have hcell := J.cell_eq hc hxc
  have hfirst : a.1 ∈ nb J.E J.core a.2.1 := mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨_, hc, hxc⟩, Sym2.eq_swap (a := a.2.1) (b := a.1) ▸ hxl⟩
  have right : a.2.2 ∈ J.core ∧ J.node B.H a.2.2 = k.2 ∧
      (ordinary k.2 → k.2 = .inl (J.cell a.2.2)) := by
    rcases k with ⟨c, d | y⟩
    · have hd := ((key_inl J).mp hk).2
      obtain ⟨hyd, hyH⟩ := mem_sdiff.mp hy
      have he := J.cell_eq hd hyd
      exact ⟨mem_biUnion.mpr ⟨d, hd, hyd⟩, by simp [Scene.node, hyH, he], fun _ => by simp [he]⟩
    · have hyH := ((key_inr J).mp hk).2
      have he : a.2.2 = y := by simpa [Scene.right, hyH] using hy
      exact ⟨he ▸ (mem_inter.mp (B.hsub hyH)).2, by simp [he, Scene.node, hyH], fun h => h.elim⟩
  have hxH : a.1 ∉ B.H := fun h => (mem_sdiff.mp hx).2 (mem_inter.mp (B.hsub h)).1
  have hxy : a.1 ≠ a.2.2 := by
    intro e; apply hne
    rw [← right.2.1, ← e, Scene.node, if_neg hxH, hcell]
  exact ⟨hcell, right.2.1, hfirst, mem_filter.mpr ⟨right.1,hly⟩, right.2.2,
    ⟨(J.onE _ _ hxl).2.2, (J.onE _ _ hly).2.2, hxy⟩,
    inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨_,hfirst⟩))⟩

/-- The raw atoms in class `k` which could consume physical edge `e`. -/
def edgeAtoms (k : Key V) (e : Sym2 V) :=
  (J.atoms B.Z B.H k).filter (fun a => e ∈ linkEdges a)

private theorem classes_disjoint (e : Sym2 V) :
    (J.keys B.H : Set (Key V)).PairwiseDisjoint (fun k => edgeAtoms B k e) := by
  intro k hk k' hk' hne
  apply disjoint_left.mpr
  intro a h h'
  have g := geometry B hk (mem_filter.mp h).1
  have g' := geometry B hk' (mem_filter.mp h').1
  exact hne (Prod.ext (g.cell.symm.trans g'.cell) (g.node.symm.trans g'.node))

variable (J) in
private def arm (x l : V) (back : Bool) : Finset (Tri V) :=
  (nb J.E J.core l).image (fun y => if back then (y,l,x) else (x,l,y))

private theorem arm_mass (x l : V) (back : Bool) : J.mass (arm J x l back) ≤ 1 := by
  cases back <;> simp only [arm, Bool.false_eq_true, ↓reduceIte, Scene.mass] <;> rw [sum_image]
  · simpa [Scene.wt, Scene.d] using (mul_inv_le_one (a := ((nb J.E J.core l).card : ℝ)))
  · exact fun _ _ _ _ e => congrArg (fun a : Tri V => a.2.2) e
  · simpa [Scene.wt, Scene.d] using (mul_inv_le_one (a := ((nb J.E J.core l).card : ℝ)))
  · exact fun _ _ _ _ e => congrArg Prod.fst e

private theorem union_mass (s r : Finset (Tri V)) : J.mass (s ∪ r) ≤ J.mass s + J.mass r := by
  have h : J.mass (s ∪ r) + J.mass (s ∩ r) = _ := sum_union_inter (f := J.wt)
  exact (le_add_of_nonneg_right (mass_nonneg J (s ∩ r))).trans_eq h

/-- Four arms suffice: either end of `e` may be the center, and either
position in the triple may use the other end. Each remaining vertex ranges
over the *original* core neighborhood of that center, of size exactly `d`. -/
theorem raw_edge_bound (e : Sym2 V) :
    (∑ k ∈ J.keys B.H, J.mass (edgeAtoms B k e)) ≤ 4 := by
  rw [show (∑ k ∈ J.keys B.H, J.mass (edgeAtoms B k e)) =
      J.mass ((J.keys B.H).biUnion (fun k => edgeAtoms B k e)) from
    (sum_biUnion (f := J.wt) (classes_disjoint B e)).symm]
  induction e using Sym2.inductionOn with | _ u v =>
  let A := arm J u v false ∪ arm J v u false
  let C := arm J u v true ∪ arm J v u true
  have sub : (J.keys B.H).biUnion (fun k => edgeAtoms B k s(u,v)) ⊆ A ∪ C := by
    rintro ⟨x,l,y⟩ h
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp h
    obtain ⟨ha,he⟩ := mem_filter.mp h
    have g := geometry B hk ha
    change s(u,v) ∈ ({s(x,l),s(l,y)} : Finset (Sym2 V)) at he
    simp only [mem_insert, mem_singleton, Sym2.eq_iff] at he
    rcases he with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_, g.last, rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_, g.last, rfl⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_, g.first, rfl⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_, g.first, rfl⟩))
  have pair (b : Bool) : J.mass (arm J u v b ∪ arm J v u b) ≤ 2 :=
    (union_mass ..).trans (by linarith only [arm_mass (J := J) u v b, arm_mass (J := J) v u b])
  exact (mass_mono J sub).trans ((union_mass A C).trans (by linarith only [pair false, pair true]))

end
end EG184.Linking
