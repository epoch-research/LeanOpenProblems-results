import Submission.ChainShape

/-! # Labelled words, standalone intervals and saturated interval tests

All index intervals are half-open. A word keeps its *absolute* `start`. The
spine of a panel can extend past its payload on either side; those extra
cores do not acquire guards or ordinary arms.
-/
namespace E571.Chain
open Finset SimpleGraph
open Piece

namespace Piece
variable {S : Piece} {k i j d : ℕ}

theorem core_mem (hk : 0 < k) : Role.core i ∈ S.verts k ↔
    (∃ s ∈ S, s.index = i) ∨ ∃ a, Strand.link a ∈ S ∧ a+1 = i := by
  constructor
  · intro hx
    obtain ⟨s,hs,e,he,hv⟩ := mem_verts.mp hx
    by_cases hz : e = 0
    · subst e; exact Or.inl ⟨s,hs,Role.core.inj (by simpa only [Strand.point_zero] using hv)⟩
    cases s with
    | guard a => simp [Strand.point,hz] at hv
    | arm a b => simp [Strand.point,hz] at hv
    | link a => by_cases h : e = k
                · exact Or.inr ⟨a,hs,Role.core.inj (by simpa [Strand.point,hz,h,hk.ne'] using hv)⟩
                · simp [Strand.point,hz,h] at hv
  · rintro (⟨s,hs,rfl⟩ | ⟨a,hs,rfl⟩)
    · simpa only [Strand.point_zero] using point_mem hs (Nat.zero_le (s.len k))
    · simpa only [Strand.point_link_end hk] using point_mem hs (le_refl k)

@[simp] theorem guard_mem : Role.guard i ∈ S.verts k ↔ Strand.guard i ∈ S := by
  constructor
  · intro hv
    obtain ⟨s,hs,e,he,h⟩ := mem_verts.mp hv
    by_cases hz : e = 0
    · simp [hz] at h
    cases s <;> simp [Strand.point,hz] at h <;> (try split_ifs at h); simp_all
  · intro hs; exact point_mem hs (le_refl 1)

@[simp] theorem link_mem : Role.link i d ∈ S.verts k ↔ Strand.link i ∈ S ∧ 0 < d ∧ d < k := by
  constructor
  · intro hv
    obtain ⟨s,hs,e,he,h⟩ := mem_verts.mp hv
    by_cases hz : e = 0
    · simp [hz] at h
    cases s <;> simp [Strand.point,hz] at h; (try split_ifs at h); simp_all; omega
  · rintro ⟨hs,h₁,h₂⟩; simpa [Strand.point,h₁.ne',h₂.ne] using point_mem hs h₂.le

@[simp] theorem arm_mem : Role.arm i j d ∈ S.verts k ↔ Strand.arm i j ∈ S ∧ 0 < d ∧ d ≤ k := by
  constructor
  · intro hv
    obtain ⟨s,hs,e,he,h⟩ := mem_verts.mp hv
    by_cases hz : e = 0
    · simp [hz] at h
    cases s <;> simp [Strand.point,hz] at h <;> (try split_ifs at h); simp_all; omega
  · rintro ⟨hs,h₁,h₂⟩; simpa [Strand.point,h₁.ne'] using point_mem hs h₂

open scoped Classical in
/-- Even for an arbitrary collection of strands, connectedness suffices for
treeness. The heads of all forward edges are distinct and miss a minimum-depth vertex. -/
theorem isTree_of_connected (hc : (graph S k).Connected) : (graph S k).IsTree := by
  classical
  obtain ⟨v₀,hv₀,hmin⟩ := (S.verts k).exists_min_image (Role.depth k)
    (let ⟨v⟩ := hc.nonempty; ⟨v.val,v.property⟩)
  let D := ↥(S.steps k)
  have mem (p : D) : p.val.1 ∈ S ∧ p.val.2 < p.val.1.len k := by simpa [steps] using p.property
  let child (p : D) := pos p.val.1 (mem p).1 (p.val.2+1) (mem p).2
  have hi : Function.Injective child := by
    intro p q h
    obtain ⟨h₁,h₂⟩ := child_injective (mem p).2 (mem q).2 (congrArg Subtype.val h)
    exact Subtype.ext (Sigma.ext h₁ (heq_of_eq h₂))
  have hn (p : D) : (child p).val ≠ v₀ := by
    intro he
    have h := hmin _ (point_mem (mem p).1 (mem p).2.le)
    change p.val.1.point k (p.val.2+1) = v₀ at he
    rw [← he,depth_point (mem p).2,depth_point (mem p).2.le] at h; omega
  let f : Option D → Vertex S k := fun o => o.elim ⟨v₀,hv₀⟩ child
  have inj : Function.Injective f := by
    rintro (_|p) (_|q) h
    · rfl
    · exact (hn q (congrArg Subtype.val h).symm).elim
    · exact (hn p (congrArg Subtype.val h)).elim
    · exact congrArg some (hi h)
  have hd : Fintype.card D = ∑ s ∈ S, s.len k := (Fintype.card_coe _).trans (by simp [steps,card_sigma])
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_option,hd,← edge_count] at bound
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, Nat.le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  simpa only [Nat.card_eq_fintype_card,card_edgeSet] using bound

end Piece

/-- A word on `[start,stop)` (values of `arms` elsewhere are ignored). -/
structure Word where
  k : ℕ
  start : ℕ
  stop : ℕ
  arms : ℕ → ℕ
  hk : 2 ≤ k
  nonempty : start < stop

/-- Guard strand names on `[l,h)`. -/
def guards (l h : ℕ) : Piece := (Ico l h).image Strand.guard
/-- Link strand names for a spine on `[u,v)`. -/
def links (u v : ℕ) : Piece := (Ico u (v-1)).image Strand.link

def armEmb : ((_:ℕ) × ℕ) ↪ Strand := ⟨fun p => .arm p.1 p.2, by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h; cases h; rfl⟩
/-- Ordinary arm strand names with the original core and arm labels. -/
def ordinary (a : ℕ → ℕ) (l h : ℕ) : Piece := ((Ico l h).sigma fun i => range (a i)).map armEmb

def panel (a : ℕ → ℕ) (l h u v : ℕ) : Piece := (guards l h ∪ ordinary a l h) ∪ links u v
abbrev standalone (a : ℕ → ℕ) (l h : ℕ) : Piece := panel a l h l h

@[simp] theorem mem_panel_guard {a : ℕ → ℕ} {l h u v i : ℕ} :
    Strand.guard i ∈ panel a l h u v ↔ l ≤ i ∧ i < h := by
  simp [panel,guards,ordinary,links,armEmb]
@[simp] theorem mem_panel_link {a : ℕ → ℕ} {l h u v i : ℕ} :
    Strand.link i ∈ panel a l h u v ↔ u ≤ i ∧ i+1 < v := by
  simp [panel,guards,ordinary,links,armEmb]; omega
@[simp] theorem mem_panel_arm {a : ℕ → ℕ} {l h u v i j : ℕ} :
    Strand.arm i j ∈ panel a l h u v ↔ l ≤ i ∧ i < h ∧ j < a i := by
  simp [panel,guards,ordinary,links,armEmb,and_assoc]
  constructor
  · rintro ⟨z,hz,hz',e,he,rfl,rfl⟩; exact ⟨hz,hz',he⟩
  · rintro ⟨h₁,h₂,h₃⟩; exact ⟨i,h₁,h₂,j,h₃,rfl⟩

/-- Every position between occupied payload and the two ends of the spine is
really supported, even when one payload core has no ordinary arms. -/
theorem core_mem_panel {a : ℕ → ℕ} {l h u v k i : ℕ} (hk : 0 < k) (hu : u ≤ l)
    (hl : l < h) (hv : h ≤ v) : Role.core i ∈ (panel a l h u v).verts k ↔ u ≤ i ∧ i < v := by
  rw [core_mem hk]
  constructor
  · rintro (⟨s,hs,he⟩|⟨j,hs,he⟩)
    · cases s <;> simp only [Strand.index,mem_panel_link,mem_panel_arm,mem_panel_guard] at * <;> omega
    · simp only [mem_panel_link] at hs; omega
  · rintro ⟨h₁,h₂⟩
    by_cases hc : l ≤ i ∧ i < h
    · exact Or.inl ⟨.guard i,mem_panel_guard.mpr hc,rfl⟩
    by_cases hh : i+1 < v
    · exact Or.inl ⟨.link i,mem_panel_link.mpr ⟨h₁,hh⟩,rfl⟩
    · exact Or.inr ⟨i-1,mem_panel_link.mpr ⟨by omega,by omega⟩,by omega⟩

theorem panel_connected {a : ℕ → ℕ} {l h u v k : ℕ} (hk : 0 < k) (hu : u ≤ l)
    (hl : l < h) (hv : h ≤ v) : ((panel a l h u v).graph k).Connected := by
  let S := panel a l h u v
  let c (i : ℕ) (hi : u ≤ i ∧ i < v) : S.Vertex k := ⟨.core i,(core_mem_panel hk hu hl hv).mpr hi⟩
  let c₀ := c u ⟨le_rfl,by omega⟩
  have reach (i : ℕ) (hi : u ≤ i ∧ i < v) : (S.graph k).Reachable c₀ (c i hi) := by
    by_cases he : i = u
    · subst i; rfl
    induction i with
    | zero => omega
    | succ j ih =>
      have hs : Strand.link j ∈ S := mem_panel_link.mpr ⟨by omega,hi.2⟩
      have h₁ : c j ⟨by omega,by omega⟩ = pos (.link j) hs 0 (by simp) := Subtype.ext rfl
      have h₂ : c (j+1) hi = pos (.link j) hs k le_rfl := Subtype.ext (Strand.point_link_end hk j).symm
      rw [h₂]; apply Reachable.trans _ (reach_pos hs k le_rfl)
      rw [← h₁]; by_cases hj : j = u
      · subst j; rfl
      · exact ih ⟨by omega,by omega⟩ hj
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨c₀,fun x => ?_⟩
  obtain ⟨s,hs,d,hd,hx⟩ := mem_verts.mp x.property
  have hi : u ≤ s.index ∧ s.index < v := (core_mem_panel hk hu hl hv (a := a)).mp
    (by simpa only [Strand.point_zero] using point_mem hs (Nat.zero_le (s.len k)))
  have h₁ : c s.index hi = pos (k := k) s hs 0 (Nat.zero_le _) := Subtype.ext (Strand.point_zero k s).symm
  have h₂ : pos s hs d hd = x := Subtype.ext hx
  rw [← h₂]; exact (reach _ hi).trans (h₁.symm ▸ reach_pos hs d hd)

namespace Word
variable (W : Word)
abbrev shape := standalone W.arms W.start W.stop
abbrev Vertex := W.shape.Vertex W.k
abbrev graph := W.shape.graph W.k
abbrev roots := W.shape.roots W.k (Permanent W.k)
abbrev power (t : ℕ) := W.shape.Power W.k (Permanent W.k) t

def Valid (l h : ℕ) := W.start ≤ l ∧ l < h ∧ h ≤ W.stop
instance (l h : ℕ) : Decidable (W.Valid l h) := instDecidableAnd
@[simp] theorem valid_full : W.Valid W.start W.stop := ⟨le_rfl,W.nonempty,le_rfl⟩

/-- A smaller word retains the original natural-number labels. -/
def restrict (l h : ℕ) (ok : W.Valid l h) : Word := {W with start := l, stop := h, nonempty := ok.2.1}

/-- Extended spine endpoints of the saturated interval test. -/
def left (l : ℕ) := if W.start < l then l-1 else l
def right (h : ℕ) := if h < W.stop then h+1 else h

def tile (l h : ℕ) := panel W.arms l h (W.left l) (W.right h)
/-- Active roots of a saturated interval are outside *core* roles. -/
def active (l h : ℕ) : Finset Role :=
  (if W.start < l then {Role.core (l-1)} else ∅) ∪ (if h < W.stop then {Role.core h} else ∅)

def TestRoot (l h : ℕ) (x : Role) : Prop := Permanent W.k x ∨ x ∈ W.active l h
instance (l h : ℕ) : DecidablePred (W.TestRoot l h) := fun _ => instDecidableOr
abbrev testRoots (l h : ℕ) := (W.tile l h).roots W.k (W.TestRoot l h)
abbrev testGraph (l h : ℕ) := (W.tile l h).graph W.k

theorem tile_tree {l h : ℕ} (ok : W.Valid l h) : (W.testGraph l h).IsTree := by
  apply isTree_of_connected
  refine panel_connected (by have := W.hk; omega) ?_ ok.2.1 ?_
  · unfold left; split <;> omega
  · unfold right; split <;> omega

@[simp] theorem tile_full : W.tile W.start W.stop = W.shape := by simp [tile,left,right]
@[simp] theorem active_full : W.active W.start W.stop = ∅ := by simp [active]

theorem isTree : W.graph.IsTree := isTree_of_connected (panel_connected (by have := W.hk; omega) le_rfl W.nonempty le_rfl)
theorem connected : W.graph.Connected := W.isTree.connected
theorem bipartite : W.graph.IsBipartite := Piece.bipartite ..
theorem independent : W.graph.IsIndepSet W.roots := Piece.independent ..

def core (i : ℕ) (hi : W.start ≤ i ∧ i < W.stop) : W.Vertex :=
  ⟨.core i,(core_mem_panel (by have := W.hk; omega) le_rfl W.nonempty le_rfl).mpr hi⟩

def guard (i : ℕ) (hi : W.start ≤ i ∧ i < W.stop) : W.Vertex :=
  ⟨.guard i,guard_mem.mpr (mem_panel_guard.mpr hi)⟩

theorem guard_adj (i : ℕ) (hi : W.start ≤ i ∧ i < W.stop) : W.graph.Adj (W.core i hi) (W.guard i hi) :=
  Or.inl ⟨.guard i,mem_panel_guard.mpr hi,0,Nat.zero_lt_one,rfl,rfl⟩

theorem roots_nonempty : W.roots.Nonempty := ⟨W.guard W.start ⟨le_rfl,W.nonempty⟩,mem_roots.mpr trivial⟩
theorem roots_proper : W.roots ≠ univ := by
  intro he
  have h : W.core W.start ⟨le_rfl,W.nonempty⟩ ∈ W.roots := he ▸ mem_univ _
  exact mem_roots.mp h

/-- Oriented forcing records the part of **every** named role (also in the
powered graph), without imposing any extra adjacencies. -/
def Occurs {n : ℕ} (H : Host n) (base : Bool) (t : ℕ) := ∃ f : (W.power t).Copy H.G,
  ∀ v, H.side (f v) = side W.k base (Erdos571Clean.rootForget v).val

end Word
end E571.Chain
