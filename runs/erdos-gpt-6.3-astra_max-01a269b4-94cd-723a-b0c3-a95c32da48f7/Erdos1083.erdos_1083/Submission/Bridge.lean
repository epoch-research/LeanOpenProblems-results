import Submission.Bright
/-! # Low-rank null extensions -/
noncomputable section
namespace Erdos1083
open Module

variable {K I : Type} [Field K] [Fintype I]
    {F : Subfield K} {B : LinearMap.BilinForm K (I → K)} {A C M : Plane I K} {r : ℕ}

/-- A subspace needing at most `r` parameters. -/
def Short (F : Subfield K) (A : Plane I K) (r : ℕ) :=
  ∃ t : Finset K, rk F t ≤ r ∧ DefOver (adj F t) A

lemma Short.chart {J : Type} [Fintype J] (h : Short F A r) (p : Chart A J) :
    rk F (entries p.vec) ≤ r := by
  obtain ⟨t,ht,hd⟩ := h
  exact (rk_le_adj (p.def_entries.mp hd)).trans ht

omit [Fintype I] in
lemma Short.add_fixed (h : Short F A r) (hc : DefOver F C) : Short F (C ⊔ A) r := by
  obtain ⟨t,ht,hd⟩ := h
  exact ⟨t,ht,(hc.mono (le_adj F _)).sup hd⟩

/-- The parameters of a hyperplane containing a given fixed subspace, by duality. -/
lemma short_hyperplane [CharZero K] (hu : Uncountable F) (hb : BOver F B)
    (hs : B.IsSymm) (hnd : B.Nondegenerate)
    (ha : DefOver F A) (hc : DefOver F C) (hl : C ≤ M) (hm : M ≤ A)
    (hd : finrank K M + 1 = finrank K A) (hr : finrank K A ≤ finrank K C + r + 1) :
    Short F M r := by
  have h₁ := ann_finrank hnd A
  have h₂ := ann_finrank hnd M
  have h₃ := ann_finrank hnd C
  obtain ⟨q⟩ := exists_chart (ann B M) (Fintype.card_fin _)
  have := rank_extension hu (hc.ann hb) (ha.ann hb) (ann_anti _ hm) (ann_anti _ hl)
    (by omega) q
  refine ⟨entries q.vec,by omega,?_⟩
  simpa only [ann_ann hnd hs] using (q.defined F).ann (hb.mono (le_adj F _))

structure Bridge (F : Subfield K) (B : LinearMap.BilinForm K (I → K))
    (G H X Y : Plane I K) (a : ℕ) where
  A : Plane I K
  dim : finrank K A = finrank K H + a
  low : Short F A (a-1)
  iso : IsoPlane B A
  le : H ≤ A
  sub : A ≤ ann B G
  meets : ¬A ≤ ann B Y
  edge : A ⊓ ann B Y ≤ ann B X

open scoped Classical in
/-- Geometry and ranks of the projective point versus hyperplane case. -/
structure Ridge (F : Subfield K) (B : LinearMap.BilinForm K (I → K))
    (G H X Y : Plane I K) (x y : Finset K) (d a b : ℕ) : Prop extends Trial F B X Y x y d a b where
  ab : a < b
  gx : Core F X G
  hy : Core F Y H
  hg : H ≤ G
  gdim : finrank K G = d-a+1
  hdim : finrank K H = d-b
  notnull : ¬IsoPlane B X
  iso : IsoPlane B Y
  xrk : rk F x = a+b
  yrk : rk F y + 1 = a+b
  joint : rk F (x ∪ y) + 2 = 2*(a+b)
  yhull : hull F Y = ann B G
  xhull : hull F X = ann B H

end Erdos1083
