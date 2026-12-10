import Submission.ChainPath

/-! # Smaller satellites and the one-limb split

Deleting one ordinary arm means deleting its whole strand (choose the last
private label at that core). In the armless case delete the rightmost core,
its guard and its incident link. Its limb has length **k+1**, not k.
-/
namespace E571.Chain
open Finset SimpleGraph Piece

namespace PathIn
variable {S : Piece} {k m : ℕ}
/-- Exhaustion on *vertices and edges*, in the order of the oriented strand
positions. In particular a host `pathGraph (m+1)` copy supplies every edge. -/
structure Covers (p : PathIn S k m) : Prop where
  vertices : ∀ x ∈ S.verts k, ∃ d ≤ m, p.atPos d = x
  edges : ∀ s ∈ S, ∀ d < s.len k, ∃ e < m,
    p.atPos e = s.point k d ∧ p.atPos (e+1) = s.point k (d+1)

noncomputable def isoOfCovers {p : PathIn S k m} (hc : p.Covers) : pathGraph (m+1) ≃g S.graph k where
  toEquiv := Equiv.ofBijective p.copy ⟨p.copy.injective,fun x => by
    obtain ⟨d,hd,he⟩ := hc.vertices _ x.property
    exact ⟨⟨d,by omega⟩,Subtype.ext he⟩⟩
  map_rel_iff' := by
    intro u v; constructor
    · intro h; change Next S k (p.atPos u.val) (p.atPos v.val) at h
      rcases h with ⟨s,hs,d,hd,hu,hv⟩|⟨s,hs,d,hd,hv,hu⟩ <;> obtain ⟨e,he,h₁,h₂⟩ := hc.edges s hs d hd
      · have h₃ := p.simple he.le (Nat.le_of_lt_succ u.isLt) (h₁.trans hu)
        have h₄ := p.simple he (Nat.le_of_lt_succ v.isLt) (h₂.trans hv)
        rw [pathGraph_adj]; omega
      · have h₃ := p.simple he.le (Nat.le_of_lt_succ v.isLt) (h₁.trans hv)
        have h₄ := p.simple he (Nat.le_of_lt_succ u.isLt) (h₂.trans hu)
        rw [pathGraph_adj]; omega
    · exact p.copy.toHom.map_adj

theorem covers_single (k : ℕ) (s : Strand) : (strand (k := k) s (mem_singleton_self s)).Covers := by
  constructor
  · intro x hx; obtain ⟨q,hq,d,hd,rfl⟩ := mem_verts.mp hx; obtain rfl := mem_singleton.mp hq
    exact ⟨d,hd,rfl⟩
  · intro q hq d hd; obtain rfl := mem_singleton.mp hq; exact ⟨d,hd,rfl,rfl⟩
end PathIn

/-- The last link and the guard of its right endpoint. -/
def terminal (i : ℕ) : Piece := {Strand.link i,Strand.guard (i+1)}

def tipPoint (k i d : ℕ) := if d ≤ k then (Strand.link i).point k d else Role.guard (i+1)

private theorem link_ne_guard (k a d b : ℕ) : (Strand.link a).point k d ≠ .guard b := by
  unfold Strand.point; split_ifs <;> simp

def tipPath (k i : ℕ) (hk : 0 < k) : PathIn (terminal i) k (k+1) where
  atPos := tipPoint k i
  present d hd := by
    unfold tipPoint; split_ifs with he
    · exact point_mem (s := .link i) (by simp [terminal]) he
    · exact guard_mem.mpr (by simp [terminal])
  simple := by
    intro x hx y hy he; change x ≤ k+1 at hx; change y ≤ k+1 at hy
    unfold tipPoint at he; split_ifs at he with h₁ h₂ h₂
    · exact point_injOn (.link i) h₁ h₂ he
    · exact (link_ne_guard _ _ _ _ he).elim
    · exact (link_ne_guard _ _ _ _ he.symm).elim
    · omega
  next d hd := by
    by_cases he : d < k
    · simp only [tipPoint,if_pos he.le,if_pos (show d+1 ≤ k by omega)]; exact Or.inl ⟨.link i,by simp [terminal],d,he,rfl,rfl⟩
    · obtain rfl : d = k := by omega
      simp only [tipPoint,le_refl,ite_true,Nat.not_succ_le_self,ite_false,Strand.point_link_end hk]
      exact Or.inl ⟨.guard (i+1),by simp [terminal],0,Nat.zero_lt_one,rfl,rfl⟩

theorem tip_covers (k i : ℕ) (hk : 0 < k) : (tipPath k i hk).Covers := by
  have h₁ : (tipPath k i hk).atPos k = Role.core (i+1) := by simp [tipPath,tipPoint,Strand.point_link_end hk]
  have h₂ : (tipPath k i hk).atPos (k+1) = Role.guard (i+1) := by simp [tipPath,tipPoint]
  constructor
  · intro x hx
    obtain ⟨s,hs,d,hd,rfl⟩ := mem_verts.mp hx
    simp only [terminal,mem_insert,mem_singleton] at hs; rcases hs with rfl|rfl
    · exact ⟨d,by change d ≤ k at hd; omega,if_pos hd⟩
    · change d ≤ 1 at hd; interval_cases d
      · exact ⟨k,by omega,h₁⟩
      · exact ⟨k+1,le_rfl,h₂⟩
  · intro s hs d hd; simp only [terminal,mem_insert,mem_singleton] at hs; rcases hs with rfl|rfl
    · exact ⟨d,by change d < k at hd; omega,if_pos hd.le,if_pos hd⟩
    · have hh : d = 0 := by change d < 1 at hd; omega
      subst d; exact ⟨k,by omega,h₁,h₂⟩

namespace Word
variable {P B i l h : ℕ} (W : Word)

theorem restrict_smaller (ok : W.Valid l h) (proper : W.start < l ∨ h < W.stop) :
    (W.restrict l h ok).measure < W.measure := by
  have sub : Ico l h ⊆ Ico W.start W.stop := fun j hj =>
    mem_Ico.mpr ⟨ok.1.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2.trans_le ok.2.2⟩
  have ha : armSum W.arms l h ≤ armSum W.arms W.start W.stop := Finset.sum_le_sum_of_subset sub
  obtain ⟨h₁,h₂,h₃⟩ := ok
  apply Nat.add_lt_add_of_lt_of_le (by change h-l < W.stop-W.start; omega)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add ha (by change h-1-l ≤ W.stop-1-W.start; omega))

/-- Satellite after deleting the last ordinary arm at a chosen core. -/
def dropArm (i : ℕ) : Word := { W with arms := fun j => if j = i then W.arms i - 1 else W.arms j }

theorem armSum_drop (hi : 0 < W.arms i) (l h : ℕ) : armSum W.arms l h =
    armSum (W.dropArm i).arms l h + if i ∈ Ico l h then 1 else 0 := by
  have he (j : ℕ) : W.arms j = (W.dropArm i).arms j + if j = i then 1 else 0 := by
    by_cases h : j = i <;> simp [dropArm,h]; omega
  unfold armSum
  calc
    _ = ∑ j ∈ Ico l h, ((W.dropArm i).arms j + if j = i then 1 else 0) := sum_congr rfl fun j _ => he j
    _ = _ := by simp [sum_add_distrib]

theorem longs_drop (hi : 0 < W.arms i) (l h : ℕ) : longs W.arms l h =
    longs (W.dropArm i).arms l h + if i ∈ Ico l h then 1 else 0 := by
  unfold longs; rw [W.armSum_drop hi]; omega

theorem eligible_drop (el : W.Eligible P B) (hi : 0 < W.arms i) : (W.dropArm i).Eligible P B := by
  refine ⟨el.pos,el.short,fun l h ok => ?_⟩
  have orig := el.slack l h ok
  change B*longs (W.dropArm i).arms l h ≤ P * edges W.k (W.dropArm i).arms l h
  unfold edges at orig ⊢; rw [W.longs_drop hi] at orig
  split_ifs at orig <;> nlinarith only [orig,el.short]

theorem drop_measure (hi : 0 < W.arms i) (hc : W.start ≤ i ∧ i < W.stop) :
    W.measure = (W.dropArm i).measure + W.k := by
  change edges W.k W.arms W.start W.stop = edges W.k (W.dropArm i).arms W.start W.stop + W.k
  unfold edges; rw [W.longs_drop hi,if_pos (mem_Ico.mpr hc)]; ring

def armLimb (i : ℕ) : Piece := {.arm i (W.arms i-1)}

theorem split_arm (hi : 0 < W.arms i) (hc : W.start ≤ i ∧ i < W.stop) :
    (W.dropArm i).shape ∪ W.armLimb i = W.shape := by
  ext s; cases s <;> simp only [shape,armLimb,dropArm,mem_union,mem_singleton,mem_panel_guard,
    mem_panel_link,mem_panel_arm,reduceCtorEq,Strand.arm.injEq,or_false]; (try split_ifs) <;> grind

theorem arm_overlap (hi : 0 < W.arms i) (hc : W.start ≤ i ∧ i < W.stop) :
    (W.dropArm i).shape.verts W.k ∩ (W.armLimb i).verts W.k = {Role.core i} := by
  have hk : 0 < W.k := by have := W.hk; omega
  ext x; cases x with
  | core j => simp [core_mem_standalone hk,core_mem hk,armLimb,shape,dropArm]; grind
  | guard j => simp [armLimb]
  | link j d => simp [armLimb]
  | arm j a d =>
    simp only [mem_inter,arm_mem,dropArm,shape,mem_panel_arm,armLimb,mem_singleton,Strand.arm.injEq,reduceCtorEq,iff_false]
    rintro ⟨⟨⟨_,_,h⟩,_,_⟩,⟨rfl,rfl⟩,_,_⟩; simp at h

theorem split_terminal {j : ℕ} (stop : W.stop = j+2) (hj : W.start ≤ j) (unarmed : W.arms (j+1) = 0) :
    standalone W.arms W.start (j+1) ∪ terminal j = W.shape := by
  ext s; cases s with
  | guard i => simp only [mem_union,shape,mem_panel_guard,terminal,mem_insert,mem_singleton,reduceCtorEq,Strand.guard.injEq,false_or]; omega
  | link i => simp only [mem_union,shape,mem_panel_link,terminal,mem_insert,mem_singleton,reduceCtorEq,Strand.link.injEq,or_false]; omega
  | arm i a =>
    simp only [mem_union,shape,mem_panel_arm,terminal,mem_insert,mem_singleton,reduceCtorEq]
    by_cases he : i = j+1 <;> simp_all; omega

theorem terminal_overlap {j : ℕ} (hj : W.start ≤ j) :
    (standalone W.arms W.start (j+1)).verts W.k ∩ (terminal j).verts W.k = {Role.core j} := by
  have hk : 0 < W.k := by have := W.hk; omega
  ext x; cases x with
  | core i => simp [core_mem_standalone hk,core_mem hk,terminal]; omega
  | guard i => simp [terminal]; omega
  | link i d => simp [terminal]; omega
  | arm i a d => simp [terminal]

/-- Ports for the path-extension argument: the arm (or terminal core+guard)
and the satellite intersect only at the active core. The final permanent mark
is distinct from the satellite's guard, which stays in the satellite. -/
structure Limb where
  F : Word
  sameK : F.k = W.k
  inherits : ∀ {P B}, W.Eligible P B → F.Eligible P B
  smaller : F.measure < W.measure
  part : Piece
  len : ℕ
  length_choice : len = W.k ∨ len = W.k+1
  path : PathIn part W.k len
  covers : path.Covers
  center : ℕ
  center_mem : F.start ≤ center ∧ center < F.stop
  from_core : path.atPos 0 = .core center
  to_root : Permanent W.k (path.atPos len)
  only_end : ∀ d < len, ¬ Permanent W.k (path.atPos d)
  union_eq : F.shape ∪ part = W.shape
  meet : F.shape.verts W.k ∩ part.verts W.k = {.core center}

def ordinaryLimb (hc : W.start ≤ i ∧ i < W.stop) (hi : 0 < W.arms i) : W.Limb where
  F := W.dropArm i
  sameK := rfl
  inherits el := W.eligible_drop el hi
  smaller := by have := W.drop_measure hi hc; have := W.hk; omega
  part := W.armLimb i
  len := W.k
  length_choice := Or.inl rfl
  path := PathIn.strand (.arm i (W.arms i-1)) (mem_singleton_self _)
  covers := PathIn.covers_single ..
  center := i
  center_mem := hc
  from_core := rfl
  to_root := by change Permanent W.k ((Strand.arm i (W.arms i-1)).point W.k W.k)
                simp [Strand.point_arm_end (by have := W.hk; omega : 0 < W.k),Permanent]
  only_end := by intro d hd; change ¬ Permanent W.k ((Strand.arm i (W.arms i-1)).point W.k d)
                 by_cases he : d = 0 <;> simp [Strand.point,he,hd.ne,Permanent]
  union_eq := W.split_arm hi hc
  meet := W.arm_overlap hi hc

def terminalLimb {j : ℕ} (stop : W.stop = j+2) (hj : W.start ≤ j) (unarmed : W.arms (j+1) = 0) : W.Limb where
  F := W.restrict W.start (j+1) ⟨le_rfl,by omega,by omega⟩
  sameK := rfl
  inherits el := el.restrict _
  smaller := W.restrict_smaller _ (Or.inr (by omega))
  part := terminal j
  len := W.k+1
  length_choice := Or.inr rfl
  path := tipPath W.k j (by have := W.hk; omega)
  covers := tip_covers ..
  center := j
  center_mem := ⟨hj,by change j < j+1; omega⟩
  from_core := by simp [tipPath,tipPoint]
  to_root := by simp [tipPath,tipPoint,Permanent]
  only_end := by
    intro d hd; change ¬ Permanent W.k (tipPoint W.k j d)
    simp only [tipPoint,if_pos (show d ≤ W.k by omega),Strand.point]; split_ifs <;> simp [Permanent]
  union_eq := W.split_terminal stop hj unarmed
  meet := W.terminal_overlap hj

/-- Exhaustion of the cases in the satellite induction. The exception is
exactly the one guard edge with only that guard rooted. -/
theorem limb_or_single : Nonempty W.Limb ∨ W.shape = {Strand.guard W.start} := by
  by_cases he : ∃ i, (W.start ≤ i ∧ i < W.stop) ∧ 0 < W.arms i
  · obtain ⟨i,hc,hi⟩ := he; exact Or.inl ⟨W.ordinaryLimb hc hi⟩
  have zero (i : ℕ) (h : W.start ≤ i ∧ i < W.stop) : W.arms i = 0 := by
    by_contra! hh; exact he ⟨i,h,by omega⟩
  have hne := W.nonempty
  by_cases h : W.start+1 < W.stop
  · have hs : W.stop = (W.stop-2)+2 := by omega
    exact Or.inl ⟨W.terminalLimb hs (by omega) (zero _ ⟨by omega,by omega⟩)⟩
  · right; ext s; cases s <;> simp only [shape,mem_panel_guard,mem_panel_link,mem_panel_arm,mem_singleton,reduceCtorEq,Strand.guard.injEq] <;> grind

namespace Limb
variable {W : Word} (L : W.Limb)

theorem guard_stays : Strand.guard L.center ∈ L.F.shape := mem_panel_guard.mpr L.center_mem

def assemble {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (a : Placement G L.F.shape W.k (Permanent W.k) t) (b : Placement G L.part W.k (Permanent W.k) t)
    (m : a.Matches b) : Placement G W.shape W.k (Permanent W.k) t := L.union_eq ▸ a.glue b m
end Limb
end Word
end E571.Chain
