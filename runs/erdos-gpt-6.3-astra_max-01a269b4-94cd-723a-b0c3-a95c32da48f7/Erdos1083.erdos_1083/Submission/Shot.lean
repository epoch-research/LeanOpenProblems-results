import Submission.Label
/-! # One-sided projection profiles -/
noncomputable section
namespace Erdos1083
open Module

variable {K : Type} [Field K]

/-- A point chosen from the left record, giving rank `i` over the right record
and rank `p+i` over the base. -/
def Shot (F : Subfield K) (x y : Finset K) (p i : ℕ) :=
  ∃ z : Finset K, (∀ w ∈ z, w ∈ acl (adj F x)) ∧
    0 < p ∧ rk F z = p+i ∧ rk (adj F y) z ≤ i

theorem Shot.pos {F : Subfield K} {x y : Finset K} {p i : ℕ} (h : Shot F x y p i) : 0 < p :=
  h.choose_spec.2.1

theorem Shot.block {F : Subfield K} {x y : Finset K} {a b p i q j : ℕ}
    (h : Shot F x y p i) (g : Shot F y x q j) (e : Pressure F x y a b) :
    (a-1)*p*j + (b-1)*q*i < i*j := by
  obtain ⟨z,hz,hp,hr,hi⟩ := h
  obtain ⟨w,hw,hq,hs,hj⟩ := g
  exact lt_of_not_ge (e.mix z w hz hw hp hq hr hs hi hj)

/-- Data attached to a generic pair in the balanced incidence problem. -/
structure Trial {I : Type} [Fintype I] (F : Subfield K) (B : LinearMap.BilinForm K (I → K))
    (X Y : Plane I K) (x y : Finset K) (d a b : ℕ) : Prop where
  dim : Fintype.card I = 2*d+2
  nd : B.Nondegenerate
  sym : B.IsSymm
  form : BOver F B
  closed : acl F = F
  big : Uncountable F
  ha : 2 ≤ a
  hb : 2 ≤ b
  ad : a ≤ d
  bd : b ≤ d
  left : Label B X (d-a)
  right : Label B Y (d-b)
  edge : Perp B X Y
  no : ¬Perp B (hull F X) (hull F Y)
  xdef : DefOver (adj F x) X
  ydef : DefOver (adj F y) Y
  xsmall : ∀ G : Subfield K, F ≤ G → DefOver G X → ∀ z ∈ x, z ∈ G
  ysmall : ∀ G : Subfield K, F ≤ G → DefOver G Y → ∀ z ∈ y, z ∈ G
  ban : Pressure F x y a b

variable {I : Type} [Fintype I] {F : Subfield K} {B : LinearMap.BilinForm K (I → K)}
  {X Y : Plane I K} {x y : Finset K} {d a b : ℕ}

theorem Trial.swap (h : Trial F B X Y x y d a b) : Trial F B Y X y x d b a :=
  ⟨h.dim,h.nd,h.sym,h.form,h.closed,h.big,h.hb,h.ha,h.bd,h.ad,h.right,h.left,
    h.edge.swap h.sym,fun H => h.no (H.swap h.sym),h.ydef,h.xdef,h.ysmall,h.xsmall,h.ban.swap⟩

end Erdos1083
