import Submission.ChainCounts
import Submission.ChainGlue

/-! # Exact tile/standalone-satellite decomposition

An empty complement is the empty piece, not a spurious rooted singleton.
An exiting core is a shared leaf for a *test*, and a private vertex shared
between two pieces **within a slice** when constructing the target.
-/
namespace E571.Chain
open Finset SimpleGraph Piece

@[simp] theorem standalone_empty {a : ℕ → ℕ} {u v : ℕ} (h : v ≤ u) : standalone a u v = ∅ := by
  ext s; cases s <;> simp <;> omega

theorem core_mem_standalone {k l h i : ℕ} (hk : 0 < k) (a : ℕ → ℕ) :
    Role.core i ∈ (standalone a l h).verts k ↔ l ≤ i ∧ i < h := by
  by_cases hh : l < h
  · exact core_mem_panel hk le_rfl hh le_rfl
  · rw [standalone_empty (by omega)]; simp; omega

namespace Word
variable (W : Word) {l h i j d : ℕ}

abbrev leftSat (l : ℕ) := standalone W.arms W.start l
abbrev rightSat (h : ℕ) := standalone W.arms h W.stop

theorem tile_core (ok : W.Valid l h) : Role.core i ∈ (W.tile l h).verts W.k ↔ W.left l ≤ i ∧ i < W.right h :=
  core_mem_panel (by have := W.hk; omega) (by unfold left; split <;> omega) ok.2.1 (by unfold right; split <;> omega)

theorem tile_subset {i j : ℕ} (hl : l ≤ i) (hh : j ≤ h) : W.tile i j ⊆ W.tile l h := by
  intro s hs; cases s <;> simp only [tile,mem_panel_guard,mem_panel_link,mem_panel_arm,left,right] at * <;>
    (try split_ifs at * ) <;> omega

theorem tile_subset_shape (ok : W.Valid l h) : W.tile l h ⊆ W.shape :=
  W.tile_full ▸ W.tile_subset ok.1 ok.2.2

theorem split_tile (ok : W.Valid l h) : (W.leftSat l ∪ W.tile l h) ∪ W.rightSat h = W.shape := by
  obtain ⟨h₁,h₂,h₃⟩ := ok
  ext s; cases s <;> simp only [tile,leftSat,rightSat,shape,mem_union,mem_panel_arm,mem_panel_guard,mem_panel_link,left,right] <;>
    (try split_ifs) <;> omega

theorem split_strands_disjoint (ok : W.Valid l h) :
    Disjoint (W.leftSat l) (W.tile l h) ∧ Disjoint (W.leftSat l ∪ W.tile l h) (W.rightSat h) := by
  obtain ⟨h₁,h₂,h₃⟩ := ok
  constructor <;> rw [Finset.disjoint_left] <;> intro s hs ht <;> cases s <;>
    simp only [tile,leftSat,rightSat,mem_union,mem_panel_guard,mem_panel_link,mem_panel_arm,left,right] at * <;>
    (try split_ifs at *) <;> omega

theorem split_left_overlap (ok : W.Valid l h) :
    (W.leftSat l).verts W.k ∩ (W.tile l h).verts W.k = if W.start < l then {Role.core (l-1)} else ∅ := by
  obtain ⟨ha,hb,hc⟩ := ok
  have ok : W.Valid l h := ⟨ha,hb,hc⟩
  have hk : 0 < W.k := by have := W.hk; omega
  ext v; cases v <;> simp only [mem_inter,leftSat,core_mem_standalone hk,W.tile_core ok,guard_mem,arm_mem,link_mem] <;>
    simp only [tile,mem_panel_guard,mem_panel_arm,mem_panel_link,left,right] <;>
    split_ifs <;> simp only [mem_singleton,notMem_empty,Role.core.injEq,reduceCtorEq] <;> constructor <;> intro HH <;> first | contradiction | omega

theorem split_right_overlap (ok : W.Valid l h) :
    (W.tile l h).verts W.k ∩ (W.rightSat h).verts W.k = if h < W.stop then {Role.core h} else ∅ := by
  obtain ⟨ha,hb,hc⟩ := ok
  have ok : W.Valid l h := ⟨ha,hb,hc⟩
  have hk : 0 < W.k := by have := W.hk; omega
  ext v; cases v <;> simp only [mem_inter,rightSat,core_mem_standalone hk,W.tile_core ok,guard_mem,arm_mem,link_mem] <;>
    simp only [tile,mem_panel_guard,mem_panel_arm,mem_panel_link,left,right] <;>
    split_ifs <;> simp only [mem_singleton,notMem_empty,Role.core.injEq,reduceCtorEq] <;> constructor <;> intro HH <;> first | contradiction | omega

theorem satellites_disjoint (ok : W.Valid l h) : Disjoint ((W.leftSat l).verts W.k) ((W.rightSat h).verts W.k) := by
  have hh := ok.2.1; have hk : 0 < W.k := by have := W.hk; omega
  rw [Finset.disjoint_left]; intro v hv hw; cases v <;>
    simp only [leftSat,rightSat,core_mem_standalone hk,guard_mem,link_mem,arm_mem,mem_panel_guard,mem_panel_link,mem_panel_arm] at * <;> omega

theorem tile_overlap (ok : W.Valid l h) :
    ((W.leftSat l ∪ W.rightSat h).verts W.k ∩ (W.tile l h).verts W.k) = W.active l h := by
  rw [verts_union,union_inter_distrib_right,W.split_left_overlap ok,inter_comm ((W.rightSat h).verts W.k),W.split_right_overlap ok,active]

/-- Either of the at most two ports of the tile. -/
inductive End | left | right deriving DecidableEq, Repr

def Exits (l h : ℕ) : End → Prop | .left => W.start < l | .right => h < W.stop
instance (l h : ℕ) (e : End) : Decidable (W.Exits l h e) := by cases e <;> unfold Exits <;> infer_instance

def port (l h : ℕ) : End → ℕ | .left => l-1 | .right => h

def penult (l h : ℕ) : End → Role | .left => .link (l-1) 1 | .right => .link (h-1) (W.k-1)

def sat (l h : ℕ) : End → Piece | .left => W.leftSat l | .right => W.rightSat h

theorem active_iff_port {x : Role} : x ∈ W.active l h ↔ ∃ e, W.Exits l h e ∧ x = .core (port l h e) := by
  rw [mem_active]; constructor
  · rintro (hx|hx); exacts [⟨.left,hx⟩,⟨.right,hx⟩]
  · rintro ⟨_|_,hc,hx⟩; exacts [Or.inl ⟨hc,hx⟩,Or.inr ⟨hc,hx⟩]

theorem ports_distinct (ok : W.Valid l h) : port l h .left ≠ port l h .right := by have := ok.2.1; change l-1 ≠ h; omega

theorem penults_distinct (ok : W.Valid l h) (he : W.Exits l h .left) : W.penult l h .left ≠ W.penult l h .right := by
  have hh := ok.2.1; change W.start < l at he; simp [penult]; omega

theorem penult_private (e : End) : ¬ Permanent W.k (W.penult l h e) := by cases e <;> simp [Permanent,penult]

theorem exposed_link (ok : W.Valid l h) (e : End) (he : W.Exits l h e) :
    Strand.link (match e with | .left => l-1 | .right => h-1) ∈ W.tile l h := by
  have hh := ok.2.1; cases e <;> simp only [Exits] at he <;>
    simp only [tile,mem_panel_link,left,right] <;> split_ifs <;> omega

/-- The last middle on the old frame is adjacent to the appropriate *outside*
core. Its side therefore agrees with the satellite's guard. -/
theorem port_edge (ok : W.Valid l h) (e : End) (he : W.Exits l h e) :
    Step (W.tile l h) W.k (.core (port l h e)) (W.penult l h e) ∨
    Step (W.tile l h) W.k (W.penult l h e) (.core (port l h e)) := by
  have hs := W.exposed_link ok e he
  have hk := W.hk; cases e with
  | left => exact Or.inl ⟨_,hs,0,by simp; omega,rfl,by simp [penult,Strand.point,show 1 ≠ W.k by omega]⟩
  | right =>
    refine Or.inr ⟨_,hs,W.k-1,by simp; omega,?_,?_⟩
    · simp [Strand.point,penult,show W.k-1 ≠ 0 by omega, show W.k-1 ≠ W.k by omega]
    · have := ok.2.1
      simp [port,show W.k-1+1 = W.k by omega,Strand.point_link_end (by omega : 0 < W.k),show h-1+1 = h by omega]

theorem port_guard (_ok : W.Valid l h) (e : End) (he : W.Exits l h e) :
    Strand.guard (port l h e) ∈ W.sat l h e := by
  cases e <;> simp only [Exits] at he <;> simp only [port,sat,leftSat,rightSat,mem_panel_guard] <;> omega

theorem penult_guard_side (ok : W.Valid l h) (e : End) (he : W.Exits l h e) (b : Bool) :
    side W.k b (W.penult l h e) = side W.k b (.guard (port l h e)) := by
  have h₁ : side W.k b (.core (port l h e)) ≠ side W.k b (W.penult l h e) := by
    rcases W.port_edge ok e he with ⟨s,_,d,hd,h₁,h₂⟩|⟨s,_,d,hd,h₁,h₂⟩ <;> rw [← h₁,← h₂]
    · exact side_step b hd
    · exact (side_step b hd).symm
  have h₂ := side_step (k := W.k) (s := .guard (port l h e)) b Nat.zero_lt_one
  exact (show ∀ x y z : Bool, x ≠ y → x ≠ z → y = z by decide) _ _ _ h₁ h₂

/-- Direct glue in the target power: two (possibly empty) satellites and
fresh tile slices. The inputs share *permanent* names only. `Matches` on a
port thus agrees slice-by-slice, not on a single common outside-core label. -/
def assembleTile {V : Type*} {G : SimpleGraph V} {t : ℕ} (ok : W.Valid l h)
    (a : Placement G (W.leftSat l) W.k (Permanent W.k) t)
    (q : Placement G (W.tile l h) W.k (Permanent W.k) t)
    (b : Placement G (W.rightSat h) W.k (Permanent W.k) t)
    (ha : a.Matches q) (hb : (a.glue q ha).Matches b) : Placement G W.shape W.k (Permanent W.k) t :=
  W.split_tile ok ▸ (a.glue q ha).glue b hb

end Word
end E571.Chain
