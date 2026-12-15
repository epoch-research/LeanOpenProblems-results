import Submission.ULabel
import Submission.MakeRidge
import Submission.ClosedCone
import Submission.ZoneMove
/-! # Fixed data on a band of edges -/
noncomputable section
namespace Erdos1083
open Module Filter

variable {K I E J : Type} [Field K] [Fintype I]
  {B : LinearMap.BilinForm K (I → K)} {X Y : Plane I K} {d a b : ℕ}

structure Split (B : LinearMap.BilinForm K (I → K)) (d : ℕ) : Prop where
  dim : Fintype.card I = 2*d+2
  nd : B.Nondegenerate
  sym : B.IsSymm
  max : ∃ M : Plane I K, IsoPlane B M ∧ finrank K M = d+1

omit [Fintype I] in
@[simp] lemma ann_neg (B : LinearMap.BilinForm K (I → K)) (A : Plane I K) :
    ann (-B) A = ann B A := by ext; simp
omit [Fintype I] in
@[simp] lemma perp_neg : Perp (-B) X Y ↔ Perp B X Y := by simp [Perp]
omit [Fintype I] in
@[simp] lemma iso_neg : IsoPlane (-B) X ↔ IsoPlane B X := perp_neg
omit [Fintype I] in
@[simp] lemma label_neg {s : ℕ} : Label (-B) X s ↔ Label B X s := by
  have e : rad (-B) X = rad B X := by rw [rad, ann_neg, rad]
  constructor
  · intro h; refine ⟨?_, by simpa using h.span⟩
    have := h.cases; rwa [iso_neg,e] at this
  · intro h; refine ⟨?_, by simpa using h.span⟩
    rw [iso_neg,e]; exact h.cases

lemma nd_neg (h : B.Nondegenerate) : (-B).Nondegenerate := by
  rwa [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,LinearMap.ker_neg,
    ← LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]

lemma Split.neg (h : Split B d) : Split (-B) d :=
  ⟨h.dim,nd_neg h.nd,h.sym.neg,by simpa using h.max⟩

lemma Trial.neg {F : Subfield K} {x y : Finset K} (h : Trial F B X Y x y d a b) :
    Trial F (-B) X Y x y d a b :=
  { h with
    nd := nd_neg h.nd, sym := h.sym.neg,
    form := fun x y hx hy => F.neg_mem (h.form x y hx hy),
    left := label_neg.mpr h.left, right := label_neg.mpr h.right,
    edge := perp_neg.mpr h.edge, no := fun e => h.no (perp_neg.mp e) }

def Stage (B : LinearMap.BilinForm K (I → K)) (G H W X Y : Plane I K) (d a b : ℕ) : Prop :=
  G ≤ X ∧ H ≤ Y ∧ H ≤ G ∧ finrank K G = d-a+1 ∧ finrank K H = d-b ∧
  ¬IsoPlane B X ∧ IsoPlane B Y ∧ Disjoint H W ∧ H ⊔ W = ann B G ∧
  Disjoint G W ∧ G ⊔ W = ann B H ∧ W ⊓ ann B W = ⊥

omit [Fintype I] in
lemma Stage.neg {G H W : Plane I K} (h : Stage B G H W X Y d a b) : Stage (-B) G H W X Y d a b := by
  simpa only [Stage, iso_neg, ann_neg] using h

lemma Stage.ridge [CharZero K] {G H W : Plane I K} {F : Subfield K} {x y : Finset K}
    (s : Stage B G H W X Y d a b) (h : Trial F B X Y x y d a b) (hab : a < b)
    (g : DefOver F G) (k : DefOver F H) : Ridge F B G H X Y x y d a b := by
  obtain ⟨hg,hk,hkg,dg,dk,ix,iy,_⟩ := s
  have gx : Core F X G := ⟨g,hg,by rw [dg,(h.left.quad ix).2]⟩
  have hy : Core F Y H := ⟨k,hk,by rw [dk,h.right.null iy]⟩
  have nn : Narrow F B X Y a b :=
    ⟨hab.le,iy,⟨H,hy,hkg.trans hg⟩,fun _ => ⟨hab,G,gx⟩⟩
  obtain ⟨A,C,r⟩ := h.ridge nn ix
  have e : A = G := Submodule.eq_of_le_of_finrank_le
    (gx.maximal h.not_def r.gx.1 r.gx.2.1) (by have := r.gdim; omega)
  have f : C = H := Submodule.eq_of_le_of_finrank_le
    (hy.maximal h.swap.not_def r.hy.1 r.hy.2.1) (by have := r.hdim; omega)
  rwa [e,f] at r

section Real
variable {Q : LinearMap.BilinForm ℝ (I → ℝ)}

lemma sform_neg (V : Ultrafilter J) (Q : LinearMap.BilinForm ℝ (I → ℝ)) :
    sform V (-Q) = -sform V Q := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  obtain ⟨u,rfl⟩ := vec_exists x
  obtain ⟨v,rfl⟩ := vec_exists y
  rw [sform_apply,LinearMap.neg_apply,LinearMap.neg_apply,sform_apply]
  rfl

lemma Split.fixed (h : Split Q d) (V : Ultrafilter (ℕ × E)) :
    ∃ M : Plane I (Star V), DefOver (base V) M ∧ IsoPlane (sform V Q) M ∧
      finrank (Star V) M = d+1 := by
  obtain ⟨P,hp,hd⟩ := h.max
  exact ⟨_,ul_base V (fun _ => P), (ul_iso ..).mpr (Eventually.of_forall fun _ => hp),
    (ul_dim ..).mpr (Eventually.of_forall fun _ => hd)⟩

lemma ul_stage (V : Ultrafilter J) (Q : LinearMap.BilinForm ℝ (I → ℝ))
    (G H W X Y : J → Plane I ℝ) :
    Stage (sform V Q) (ulPlane V G) (ulPlane V H) (ulPlane V W) (ulPlane V X) (ulPlane V Y) d a b ↔
      ∀ᶠ j in (V : Filter J), Stage Q (G j) (H j) (W j) (X j) (Y j) d a b := by
  simp only [Stage,eventually_and,ul_le,ul_dim,ul_iso,Ultrafilter.eventually_not,ul_disjoint,
    ← ul_ann, ← ul_sup, ← ul_inf, ← ul_bot V, ul_eq]

abbrev up (V : Ultrafilter (ℕ × E)) (α : E → Plane I ℝ) := ulPlane V (fun j => α j.2)
abbrev fixedP (V : Ultrafilter (ℕ × E)) (G : ℕ → Plane I ℝ) := ulPlane V (fun j => G j.1)

/-- A band around the current edge on which every wide choice has the
algebraic pressure and nondegeneracy of a trial. -/
structure Scene (Q : LinearMap.BilinForm ℝ (I → ℝ)) (α β : E → Plane I ℝ)
    (U : Ultrafilter ℕ) (s : ℕ → Finset E) (V : Ultrafilter (ℕ × E)) (d a b : ℕ) : Prop where
  space : Split Q d
  many : ∀ᶠ k in (U : Filter ℕ), (s k).Nonempty
  edge : Wide U s V
  band : ∃ S ∈ (V : Filter (ℕ × E)), ∀ W, Wide U s W → S ∈ (W : Filter (ℕ × E)) →
    ∃ x y, Trial (base W) (sform W Q) (up W α) (up W β) x y d a b

variable {α β : E → Plane I ℝ} {U : Ultrafilter ℕ} {s : ℕ → Finset E}
  {V : Ultrafilter (ℕ × E)}

lemma Scene.swap (r : Scene Q α β U s V d a b) : Scene Q β α U s V d b a := by
  obtain ⟨S,hS,h⟩ := r.band
  refine ⟨r.space,r.many,r.edge,S,hS,?_⟩
  intro W hw he
  obtain ⟨x,y,t⟩ := h W hw he
  exact ⟨y,x,t.swap⟩

lemma Scene.neg (r : Scene Q α β U s V d a b) : Scene (-Q) α β U s V d a b := by
  obtain ⟨S,hS,h⟩ := r.band
  refine ⟨r.space.neg,r.many,r.edge,S,hS,?_⟩
  intro W hw he
  obtain ⟨x,y,t⟩ := h W hw he
  rw [sform_neg]
  exact ⟨x,y,t.neg⟩
end Real
end Erdos1083
