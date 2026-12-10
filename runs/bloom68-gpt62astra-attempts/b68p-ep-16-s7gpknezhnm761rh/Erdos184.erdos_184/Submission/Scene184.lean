import Submission.Router184

/-! Common data for a local high-degree patch. Ordinary nodes stand for
expanding clusters, and a special node stands for one particular port. -/
namespace EG184
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u

structure Scene (V : Type u) (t : ℕ) where
  U : Finset V
  S : Finset V
  E : Finset (Sym2 V)
  cl : Finset (Finset V)
  lo : t^1000 ≤ U.card
  hi : U.card ≤ 2*t^1000
  onE : On E U
  ssub : S ⊆ U
  sub : ∀ c ∈ cl, c ⊆ U
  disj : (cl : Set (Finset V)).PairwiseDisjoint id
  large : ∀ c ∈ cl, t^998 < c.card
  expand : ∀ c ∈ cl, Router.Expands E c (t^998)
  few : cl.card ≤ t^3
  cover : U.card ≤ 5*(S ∩ cl.biUnion id).card

variable {V : Type u} {t : ℕ}
namespace Scene
noncomputable def core (J : Scene V t) := J.cl.biUnion id
noncomputable def cell (J : Scene V t) (v : V) : Finset V :=
  if h : ∃ c ∈ J.cl, v ∈ c then h.choose else ∅

theorem cell_eq (J : Scene V t) {c : Finset V} (hc : c ∈ J.cl) {v : V} (hv : v ∈ c) : J.cell v = c := by
  have h : ∃ c ∈ J.cl, v ∈ c := ⟨_,hc,hv⟩
  rw [cell, dif_pos h]
  by_contra hn
  exact Finset.disjoint_left.mp (J.disj h.choose_spec.1 hc hn) h.choose_spec.2 hv

theorem core_spec (J : Scene V t) {v : V} (h : v ∈ J.core) : J.cell v ∈ J.cl ∧ v ∈ J.cell v := by
  obtain ⟨c,hc,hv⟩ := Finset.mem_biUnion.mp h
  rw [J.cell_eq hc hv]; exact ⟨hc,hv⟩

theorem core_sub (J : Scene V t) : J.core ⊆ J.U := by
  intro v h; obtain ⟨hc,hv⟩ := J.core_spec h; exact J.sub _ hc hv

noncomputable def d (J : Scene V t) (l : V) := (nb J.E J.core l).card
end Scene

abbrev Node (V : Type u) := Sum (Finset V) V
abbrev Key (V : Type u) := Finset V × Node V
abbrev Tri (V : Type u) := V × V × V -- (left anchor, center, right port)
namespace Scene
noncomputable def node (J : Scene V t) (H : Finset V) (y : V) : Node V :=
  if y ∈ H then .inr y else .inl (J.cell y)
noncomputable def keys (J : Scene V t) (H : Finset V) : Finset (Key V) :=
  J.cl ×ˢ (J.cl.image Sum.inl ∪ H.image Sum.inr)
noncomputable def right (H : Finset V) : Node V → Finset V
  | .inl c => c \ H
  | .inr y => if y ∈ H then {y} else ∅
noncomputable def atoms (J : Scene V t) (Z H : Finset V) (k : Key V) : Finset (Tri V) :=
  ((k.1 \ Z) ×ˢ ((J.U \ Z) ×ˢ right H k.2)).filter fun a =>
    k.2 ≠ .inl k.1 ∧ s(a.1,a.2.1) ∈ J.E ∧ s(a.2.1,a.2.2) ∈ J.E
noncomputable def wt (J : Scene V t) (a : Tri V) : ℝ := (J.d a.2.1 : ℝ)⁻¹
noncomputable def mass (J : Scene V t) (B : Finset (Tri V)) : ℝ := ∑ a ∈ B, J.wt a
noncomputable def W (J : Scene V t) (Z H : Finset V) (k : Key V) : ℝ := J.mass (J.atoms Z H k)
end Scene

def ordinary {V : Type*} : Node V → Prop | .inl _ => True | .inr _ => False

structure Smooth (J : Scene V t) where
  Z : Finset V
  H : Finset V
  zsub : Z ⊆ J.U
  hsub : H ⊆ Z ∩ J.core
  small : Z.card ≤ t^440
  count : (J.keys H).card ≤ t^220
  left : ∀ k ∈ J.keys H, ∀ v, (t : ℝ)^200 * J.mass ((J.atoms Z H k).filter (fun a => a.1 = v)) ≤ J.W Z H k
  middle : ∀ k ∈ J.keys H, ∀ v, (t : ℝ)^200 * J.mass ((J.atoms Z H k).filter (fun a => a.2.1 = v)) ≤ J.W Z H k
  last : ∀ k ∈ J.keys H, ordinary k.2 → ∀ v, (t : ℝ)^200 * J.mass ((J.atoms Z H k).filter (fun a => a.2.2 = v)) ≤ J.W Z H k

/-- Return colors for a Boolean side: the link color and the internal-routing color. -/
def Mcol (g : Bool) : Fin 5 := if g then 3 else 1
def Ycol (g : Bool) : Fin 5 := if g then 4 else 2
noncomputable def colorSet (J : Scene V t) (col : V → Fin 5) (i : Fin 5) := J.U.filter fun x => col x = i
noncomputable def active (J : Scene V t) (Z : Finset V) (col : V → Fin 5) :=
  (J.core \ Z).filter fun x => col x = 0
noncomputable def offers (J : Scene V t) (Z H : Finset V) (col : V → Fin 5) (k : Key V) (g : Bool) :=
  (J.atoms Z H k).filter fun a => col a.1 = Mcol g ∧ col a.2.1 = Mcol g ∧ (ordinary k.2 → col a.2.2 = Mcol g)

structure Painted (J : Scene V t) (B : Smooth J) where
  col : V → Fin 5
  rich : J.U.card ≤ 10^14 * (J.S ∩ active J B.Z col).card
  light : ∀ k ∈ J.keys B.H, 10^10 * J.mass ((J.atoms B.Z B.H k).filter (fun a => a.1 ∈ active J B.Z col)) ≤ J.W B.Z B.H k
  stock : ∀ k ∈ J.keys B.H, ∀ g, J.W B.Z B.H k ≤ 500 * J.mass (offers J B.Z B.H col k g)
  fans : ∀ c ∈ J.cl, ∀ x ∈ c, ∀ g, t^980 ≤ (nb J.E c x ∩ colorSet J col (Ycol g)).card
  layers : (c : Finset V) → c ∈ J.cl → Router.Layers J.E c t
  dense : ∀ c (hc : c ∈ J.cl) g, Router.PaletteDense (layers c hc) (colorSet J col (Ycol g))

abbrev cap184 : ℕ := 10^20
structure Fans (J : Scene V t) (B : Smooth J) (P : Painted J B) where
  fan : V → Bool → Finset V
  spec : ∀ x ∈ active J B.Z P.col, ∀ g, fan x g ⊆ (nb J.E (J.cell x) x ∩ colorSet J P.col (Ycol g)) \ B.Z
  size : ∀ x ∈ active J B.Z P.col, ∀ g, (fan x g).card = cap184
  load : ∀ y, ∑ g : Bool, ((active J B.Z P.col).filter fun x => y ∈ fan x g).card ≤ t^50

noncomputable def reserve {J : Scene V t} {B : Smooth J} {P : Painted J B} (F : Fans J B P) : Finset (Sym2 V) :=
  (active J B.Z P.col).biUnion fun x => Finset.univ.biUnion fun g => (F.fan x g).image (fun y => s(x,y))
end EG184
