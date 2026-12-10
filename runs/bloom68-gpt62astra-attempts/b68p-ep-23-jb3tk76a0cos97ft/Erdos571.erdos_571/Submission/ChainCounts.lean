import Submission.ChainWord

/-! # Exact counts on standalone and saturated intervals -/
namespace E571.Chain
open Finset SimpleGraph Piece

/-- Number of ordinary branches on `[l,h)`. -/
def armSum (a : ℕ → ℕ) (l h : ℕ) := ∑ i ∈ Ico l h, a i
/-- Number of long strands, not counting exiting links. -/
def longs (a : ℕ → ℕ) (l h : ℕ) := armSum a l h + (h-1-l)
/-- Unpowered, standalone edge measure for induction. -/
def edges (k : ℕ) (a : ℕ → ℕ) (l h : ℕ) := (h-l) + k * longs a l h

private theorem guards_disjoint_ordinary (a : ℕ → ℕ) (l h : ℕ) : Disjoint (guards l h) (ordinary a l h) := by
  rw [Finset.disjoint_left]; rintro s hs ht; cases s <;> simp [guards,ordinary,armEmb] at *

private theorem disjoint_links (a : ℕ → ℕ) (l h u v : ℕ) :
    Disjoint (guards l h ∪ ordinary a l h) (links u v) := by
  rw [Finset.disjoint_left]; rintro s hs ht; cases s <;> simp [guards,ordinary,links,armEmb] at *

open scoped Classical in
theorem panel_edges (a : ℕ → ℕ) (k l h u v : ℕ) : ((panel a l h u v).graph k).edgeFinset.card =
    (h-l) + k * (armSum a l h + (v-1-u)) := by
  rw [edge_count, panel, sum_union (disjoint_links ..), sum_union (guards_disjoint_ordinary ..)]
  rw [guards,ordinary,links,sum_image (Function.Injective.injOn (f := Strand.guard) (fun _ _ h => Strand.guard.inj h)),sum_map,sum_image (Function.Injective.injOn (f := Strand.link) (fun _ _ h => Strand.link.inj h))]
  rw [Finset.sum_sigma]
  change (∑ _ ∈ Ico l h, 1) + (∑ i ∈ Ico l h, ∑ _ ∈ range (a i), k) +
    (∑ _ ∈ Ico u (v-1), k) = _
  simp [armSum,Nat.mul_add,Finset.mul_sum,Nat.mul_comm,add_assoc]

open scoped Classical in
theorem standalone_edges (a : ℕ → ℕ) (k l h : ℕ) :
    ((standalone a l h).graph k).edgeFinset.card = edges k a l h := panel_edges ..

namespace Piece
/-- Count root names directly in the common role type. -/
theorem card_roots_filter (S : Piece) (k : ℕ) (r : Role → Prop) [DecidablePred r] :
    (S.roots k r).card = ((S.verts k).filter r).card := by
  rw [← card_image_of_injective _ Subtype.val_injective]
  congr 1; ext x
  simp only [mem_image,mem_roots,mem_filter,Subtype.exists,exists_prop,exists_eq_right_right]
end Piece

private def leafArm (k : ℕ) : ((_:ℕ) × ℕ) ↪ Role := ⟨fun p => .arm p.1 p.2 k, by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h; cases h; rfl⟩

/-- Actual set of permanent root *names* of a panel, independent of the spine extension. -/
def leaves (k : ℕ) (a : ℕ → ℕ) (l h : ℕ) : Finset Role :=
  (Ico l h).image Role.guard ∪ ((Ico l h).sigma fun i => range (a i)).map (leafArm k)

theorem leaves_eq_filter {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (l h u v : ℕ) :
    ((panel a l h u v).verts k).filter (Permanent k) = leaves k a l h := by
  ext x; cases x with
  | core i => simp [leaves,leafArm,Permanent]
  | guard i => simp [leaves,leafArm,Permanent]
  | link i d => simp [leaves,leafArm,Permanent]
  | arm i j d =>
    simp only [mem_filter,arm_mem,mem_panel_arm,Permanent,leaves,mem_union,mem_image,mem_map]
    constructor
    · rintro ⟨⟨⟨h₁,h₂,h₃⟩,_,_⟩,rfl⟩
      exact Or.inr ⟨⟨i,j⟩,by simp [h₁,h₂,h₃],rfl⟩
    · rintro (⟨q,_,hh⟩|⟨⟨i',j'⟩,hij,hh⟩)
      · contradiction
      · cases hh; simpa [hk,and_assoc] using hij

theorem leaves_card (k : ℕ) (a : ℕ → ℕ) (l h : ℕ) : (leaves k a l h).card = h-l + armSum a l h := by
  rw [leaves,card_union_of_disjoint,card_image_of_injective _ (fun _ _ h => Role.guard.inj h),card_map,card_sigma,Nat.card_Ico]
  · simp [armSum]
  · rw [Finset.disjoint_left]; rintro _ hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j,d⟩,hj,he⟩ := mem_map.mp hy; contradiction

theorem panel_roots {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (l h u v : ℕ) :
    ((panel a l h u v).roots k (Permanent k)).card = h-l + armSum a l h := by
  rw [card_roots_filter,leaves_eq_filter hk,leaves_card]

namespace Word
variable (W : Word)
abbrev measure := edges W.k W.arms W.start W.stop
abbrev longCount := longs W.arms W.start W.stop
open scoped Classical in
theorem edge_count : W.graph.edgeFinset.card = W.measure := standalone_edges ..

theorem root_count : W.roots.card = W.longCount + 1 := by
  rw [roots,panel_roots (by have := W.hk; omega)]
  unfold longCount longs; have := W.nonempty; omega

theorem free_count : Fintype.card W.Vertex - W.roots.card = W.measure - W.longCount := by
  classical
  rw [← W.isTree.card_edgeFinset,W.edge_count,W.root_count]; omega

/-- Standalone interval slack in integer arithmetic. Bounds on the excess
are recorded here so the deletion lemmas carry them automatically. -/
structure Eligible (P B : ℕ) : Prop where
  pos : 0 < P
  short : W.k * P ≤ B
  slack : ∀ l h, W.Valid l h → B * longs W.arms l h ≤ P * edges W.k W.arms l h

theorem Eligible.restrict {W : Word} {P B l h : ℕ} (e : W.Eligible P B) (ok : W.Valid l h) :
    (W.restrict l h ok).Eligible P B := by
  refine ⟨e.pos,e.short,fun i j hij => e.slack i j ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hij; exact ⟨ok.1.trans h₁,h₂,h₃.trans ok.2.2⟩

/-- Number of exiting links (= number of active leaves). -/
def width (l h : ℕ) := (if W.start < l then 1 else 0) + (if h < W.stop then 1 else 0)

theorem width_le_two (l h : ℕ) : W.width l h ≤ 2 := by unfold width; split_ifs <;> decide

theorem mem_active {l h : ℕ} {x : Role} : x ∈ W.active l h ↔
    (W.start < l ∧ x = .core (l-1)) ∨ (h < W.stop ∧ x = .core h) := by
  unfold active; split_ifs <;> simp_all

theorem active_card {l h : ℕ} (ok : W.Valid l h) : (W.active l h).card = W.width l h := by
  have he : Role.core (l-1) ≠ Role.core h := fun hh => (by have := Role.core.inj hh; have := ok.2.1; omega)
  unfold active width; split_ifs <;> simp [he]

theorem active_mem_tile {l h : ℕ} (ok : W.Valid l h) {x : Role} (hx : x ∈ W.active l h) :
    x ∈ (W.tile l h).verts W.k := by
  rcases (W.mem_active.mp hx) with ⟨h₁,rfl⟩|⟨h₂,rfl⟩ <;>
    apply (core_mem_panel (by have := W.hk; omega) _ ok.2.1 _).mpr <;>
    simp only [left,right] <;> split_ifs <;> have := ok.2.1 <;> omega

theorem tile_root_names {l h : ℕ} (ok : W.Valid l h) :
    ((W.tile l h).verts W.k).filter (W.TestRoot l h) = leaves W.k W.arms l h ∪ W.active l h := by
  rw [← leaves_eq_filter (by have := W.hk; omega) _ _ _ (W.left l) (W.right h)]
  ext x; simp only [tile,mem_union,mem_filter,TestRoot]
  exact ⟨fun ⟨hm,hr⟩ => hr.elim (fun hp => Or.inl ⟨hm,hp⟩) Or.inr,
    fun hr => hr.elim (fun h => ⟨h.1,Or.inl h.2⟩) (fun h => ⟨W.active_mem_tile ok h,Or.inr h⟩)⟩

theorem tile_root_count {l h : ℕ} (ok : W.Valid l h) : (W.testRoots l h).card =
    longs W.arms l h + W.width l h + 1 := by
  rw [testRoots,card_roots_filter,W.tile_root_names ok,card_union_of_disjoint,leaves_card,W.active_card ok]
  · unfold longs; have := ok.2.1; omega
  · rw [Finset.disjoint_left]; intro x hx hy
    rcases W.mem_active.mp hy with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [leaves,leafArm] at hx

open scoped Classical in
theorem tile_edge_count {l h : ℕ} (ok : W.Valid l h) : (W.testGraph l h).edgeFinset.card =
    (h-l) + W.k * (longs W.arms l h + W.width l h) := by
  refine (panel_edges W.arms W.k l h (W.left l) (W.right h)).trans ?_
  congr 2; unfold longs width left right; have := ok.2.1; split_ifs <;> omega

end Word
end E571.Chain
