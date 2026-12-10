import Submission.Apex
import Submission.PowerGraph

/-!
# The clean rooted two-apex transform

A `Good` labelled template has a bipartition with nonroots of both colors, covers its
vertices, and is generated from a root by traversing edges in either direction.
We replace every old edge by a path with `k` new internal vertices and add two new
roots with spokes **only to the old nonroots**. The clean powers of this template
embed in the ordinary two-apex subdivisions of the corresponding old powers.
-/

namespace Erdos571.Transform

open Function SimpleGraph PowerGraph
open Fin.NatCast

variable {r a b t k : ℕ}

/-- Rooted, connected, nondegenerate bipartite templates. `generate` is connectedness
written as an induction principle, so it glues directly across copies of the root. -/
structure Good {r a b : ℕ} (F : Template r a b) where
  color : Vertex r a → Fin 2
  proper : ∀ e, color (F.u e) ≠ color (F.v e)
  both : ∀ c : Fin 2, ∃ z : Fin a, color (.inr z) = c
  cover : ∀ x, ∃ e, x = F.u e ∨ x = F.v e
  root : Fin r
  generate : ∀ P : Vertex r a → Prop, P (.inl root) →
    (∀ e, P (F.u e) ↔ P (F.v e)) → ∀ x, P x

/-- Distinct copy/edge labels enumerate all edges, not merely a generating list. -/
theorem card_edgeFinset_G (F : Template r a b) (t : ℕ) [Fintype (F.G t).edgeSet] :
    (F.G t).edgeFinset.card = t * b := by
  let f : Fin t × Fin b → (F.G t).edgeSet := fun p ↦ ⟨F.copyEdge p, F.copy_adj p.1 p.2⟩
  have hf : Bijective f := by
    constructor
    · intro p q h
      exact F.copyEdge_injective (congrArg Subtype.val h)
    · rintro ⟨w,hw⟩
      induction w using Sym2.inductionOn with
      | _ x y =>
        rcases F.G_adj_iff.mp ((F.G t).mem_edgeSet.mp hw) with ⟨i,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
        · exact ⟨(i,e), Subtype.ext rfl⟩
        · exact ⟨(i,e), Subtype.ext Sym2.eq_swap⟩
  rw [edgeFinset_card, ← Fintype.card_congr (Equiv.ofBijective f hf)]
  simp

private theorem two_colors {x y : Fin 2} (h : x ≠ y) :
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  fin_cases x <;> fin_cases y <;> simp_all

namespace Good
variable {F : Template r a b} (g : Good F)

include g in
theorem root_pos : 0 < r := Nat.zero_lt_of_lt g.root.isLt

include g in
theorem interior_pos : 0 < a := by
  obtain ⟨z,_⟩ := g.both 0
  exact Nat.zero_lt_of_lt z.isLt

include g in
theorem edge_pos : 0 < b := by
  obtain ⟨e,_⟩ := g.cover (.inl g.root)
  exact Nat.zero_lt_of_lt e.isLt

private def oriented (e : Fin b) : Vertex r a × Vertex r a :=
  if g.color (F.u e) = 0 then (F.u e, F.v e) else (F.v e, F.u e)

private theorem oriented_edge (e : Fin b) :
    s((g.oriented e).1, (g.oriented e).2) = s(F.u e, F.v e) := by
  unfold oriented
  split
  · rfl
  · exact Sym2.eq_swap

/-- Orient the base labels from color zero to color one; no orientation is required
of the original template's input labels. -/
def basePattern : Apex.Pattern (Vertex r a) (Fin b) where
  left e := (g.oriented e).1
  right e := (g.oriented e).2
  cool := g.color
  hl e := by rcases two_colors (g.proper e) with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [oriented,h,h']
  hr e := by rcases two_colors (g.proper e) with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [oriented,h,h']
  sep := by
    intro i j h
    apply F.edge_injective
    exact (g.oriented_edge i).symm.trans
      ((congrArg (fun p : Vertex r a × Vertex r a ↦ s(p.1,p.2)) h).trans (g.oriented_edge j))

private theorem base_ends (e : Fin b) :
    (g.basePattern.left e = F.u e ∧ g.basePattern.right e = F.v e) ∨
    (g.basePattern.left e = F.v e ∧ g.basePattern.right e = F.u e) := by
  by_cases h : g.color (F.u e) = 0 <;> simp [basePattern,oriented,h]

/-- The consistently oriented labelled pattern of the old power. -/
def pattern (t : ℕ) : Apex.Pattern (PowerVertex r a t) (Fin t × Fin b) where
  left p := copyMap p.1 (g.basePattern.left p.2)
  right p := copyMap p.1 (g.basePattern.right p.2)
  cool z := g.basePattern.cool (forgetCopy z)
  hl p := by simpa only [forgetCopy_copyMap] using g.basePattern.hl p.2
  hr p := by simpa only [forgetCopy_copyMap] using g.basePattern.hr p.2
  sep := by
    have he (p : Fin t × Fin b) :
        s(copyMap p.1 (g.basePattern.left p.2), copyMap p.1 (g.basePattern.right p.2)) =
          F.copyEdge p := by
      rcases g.base_ends p.2 with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> rw [hl,hr]
      · rfl
      · exact Sym2.eq_swap
    intro p q h
    apply F.copyEdge_injective
    exact (he p).symm.trans
      ((congrArg (fun w : PowerVertex r a t × PowerVertex r a t ↦ s(w.1,w.2)) h).trans (he q))

private theorem pattern_ends (i : Fin t) (e : Fin b) :
    ((g.pattern t).left (i,e) = copyMap i (F.u e) ∧
     (g.pattern t).right (i,e) = copyMap i (F.v e)) ∨
    ((g.pattern t).left (i,e) = copyMap i (F.v e) ∧
     (g.pattern t).right (i,e) = copyMap i (F.u e)) := by
  rcases g.base_ends e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [pattern,h₁,h₂]

/-- Forgetting orientation in the pattern gives exactly the old power graph. -/
theorem pattern_graph (t : ℕ) : (g.pattern t).graph = F.G t := by
  let L := g.pattern t
  have hadj (i : Fin t) (e : Fin b) : (F.G t).Adj (L.left (i,e)) (L.right (i,e)) := by
    rcases g.pattern_ends i e with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact (hl ▸ hr ▸ F.copy_adj i e)
    · exact (hl ▸ hr ▸ (F.copy_adj i e).symm)
  have hbase (i : Fin t) (e : Fin b) : L.graph.Adj (copyMap i (F.u e)) (copyMap i (F.v e)) := by
    have h : L.graph.Adj (L.left (i,e)) (L.right (i,e)) :=
      ⟨(hadj i e).ne, Or.inl ⟨(i,e), rfl, rfl⟩⟩
    rcases g.pattern_ends i e with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · rwa [show L.left (i,e) = _ from hl, show L.right (i,e) = _ from hr] at h
    · exact (show L.graph.Adj _ _ from hl ▸ hr ▸ h).symm
  ext x y
  constructor
  · rintro ⟨_, ⟨⟨i,e⟩, rfl, rfl⟩ | ⟨⟨i,e⟩, rfl, rfl⟩⟩
    · exact hadj i e
    · exact (hadj i e).symm
  · intro h
    rcases F.G_adj_iff.mp h with ⟨i,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact hbase i e
    · exact (hbase i e).symm

include g in
/-- Every positive clean power is connected: every one of its copies is generated
from the *same* root. -/
theorem connected_G (ht : 0 < t) : (F.G t).Connected := by
  apply (F.G t).connected_iff_exists_forall_reachable.mpr
  refine ⟨.inl g.root, ?_⟩
  have allCopy (i : Fin t) (x : Vertex r a) : (F.G t).Reachable (.inl g.root) (copyMap i x) := by
    apply g.generate (fun y ↦ (F.G t).Reachable (.inl g.root) (copyMap i y)) Reachable.rfl
    intro e
    exact ⟨fun h ↦ h.trans (F.copy_adj i e).reachable, fun h ↦ h.trans (F.copy_adj i e).symm.reachable⟩
  rintro (x | ⟨i,y⟩)
  · exact allCopy ⟨0,ht⟩ (.inl x)
  · exact allCopy i (.inr y)

theorem pattern_connected (ht : 0 < t) : (g.pattern t).graph.Connected :=
  g.pattern_graph t ▸ g.connected_G ht

include g in
theorem bipartite_G (t : ℕ) : (F.G t).IsBipartite := F.isBipartite_G g.color g.proper t

end Good

/- ## The path labels before numbering the new template -/

private def sideLevel (k : ℕ) (c : Fin 2) : ℕ := if c = 0 then 0 else k+1

private def level {V E : Type*} (L : Apex.Pattern V E) (k : ℕ) : Apex.SubVertex V E k → ℕ
  | .inl (.inl c) => sideLevel k c + 1
  | .inl (.inr z) => sideLevel k (L.cool z)
  | .inr (_,j) => j.val + 1

section Path
variable {V E : Type*} (L : Apex.Pattern V E)

/-- The integer level actually recovers the index of every node of a labelled path. -/
private theorem level_node (k : ℕ) (e : E) (j : Fin (k+2)) :
    level L k (L.node k e j) = j.val := by
  induction j using Fin.cases with
  | zero => simp [level,sideLevel,L.hl]
  | succ j =>
    induction j using Fin.lastCases with
    | last => rw [show (Fin.last k).succ = Fin.last (k+1) by rfl]; simp [level,sideLevel,L.hr]
    | cast i => simp [level]

private theorem node_ne_apex (k : ℕ) (e : E) (j : Fin (k+2)) (c : Fin 2) :
    L.node k e j ≠ .inl (.inl c) := by
  induction j using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.lastCases with
    | last => rw [show (Fin.last k).succ = Fin.last (k+1) by rfl]; simp
    | cast i => simp

/-- A step is either the entire unsubdivided edge, or uses a labelled midpoint. -/
private theorem step_cases (i : Fin (k+1)) :
    (i.castSucc = 0 ∧ i.succ = Fin.last (k+1)) ∨
    ∃ j : Fin k, i.castSucc = j.castSucc.succ ∨ i.succ = j.castSucc.succ := by
  induction i using Fin.cases with
  | zero =>
    cases k with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ k => exact Or.inr ⟨0, Or.inr rfl⟩
  | succ i => exact Or.inr ⟨i, Or.inl rfl⟩

/-- The undecorated subdivision has no repeated undirected edge: levels forbid a
reversal and recover the step index. An internal tag then recovers the old edge;
when no internal tag is present, use separation of the original ordered pairs. -/
private theorem segment_injective (k : ℕ) : Injective (fun p : E × Fin (k+1) ↦
    s(L.node k p.1 p.2.castSucc, L.node k p.1 p.2.succ)) := by
  rintro ⟨e,i⟩ ⟨d,j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · dsimp only at h₀ h₁
    have hi : i = j := Fin.ext (by simpa only [level_node, Fin.val_castSucc] using congrArg (level L k) h₀)
    subst j
    refine Prod.ext ?_ rfl
    rcases step_cases i with ⟨h,h'⟩ | ⟨m,hm | hm⟩
    · simp only [h,h',Apex.Pattern.node_zero,Apex.Pattern.node_last,Sum.inl.injEq,Sum.inr.injEq]
        at h₀ h₁
      exact L.sep (Prod.ext h₀ h₁)
    · simpa only [hm,Apex.Pattern.node_mid,Sum.inr.injEq,Prod.mk.injEq,and_true] using h₀
    · simpa only [hm,Apex.Pattern.node_mid,Sum.inr.injEq,Prod.mk.injEq,and_true] using h₁
  · dsimp only at h₀ h₁
    have h := congrArg (level L k) h₀
    have h' := congrArg (level L k) h₁
    simp only [level_node,Fin.val_castSucc,Fin.val_succ] at h h'
    omega

private theorem segment_ne (k : ℕ) (e : E) (i : Fin (k+1)) :
    L.node k e i.castSucc ≠ L.node k e i.succ := by
  intro h
  have hh := congrArg (level L k) h
  simp only [level_node,Fin.val_castSucc,Fin.val_succ] at hh
  omega

end Path

/- Number the raw vertices and edges. The two sorts of roots remain roots, and
neither original interiors nor middle vertices are ever identified with a root. -/

private abbrev Raw (r a b k : ℕ) := Apex.SubVertex (Vertex r a) (Fin b) k
private abbrev RawEdge (a b k : ℕ) := Fin a ⊕ (Fin b × Fin (k+1))

/-- The new root labels (old roots first, then the two color poles). -/
def rootIndex (r : ℕ) : Fin r ⊕ Fin 2 ≃ Fin (r+2) := finSumFinEquiv

/-- The new interior labels (original nonroots, and `k` middle vertices per edge). -/
def interiorIndex (a b k : ℕ) : Fin a ⊕ (Fin b × Fin k) ≃ Fin (a+k*b) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans finSumFinEquiv

private def edgeIndex (a b k : ℕ) : RawEdge a b k ≃ Fin ((a+k*b)+b) :=
  (interiorIndex a b (k+1)).trans (finCongr (by ring))

private def groupBase (r a b k : ℕ) : Raw r a b k ≃
    (Fin r ⊕ Fin 2) ⊕ (Fin a ⊕ (Fin b × Fin k)) where
  toFun
    | .inl (.inr (.inl z)) => .inl (.inl z)
    | .inl (.inl c) => .inl (.inr c)
    | .inl (.inr (.inr z)) => .inr (.inl z)
    | .inr p => .inr (.inr p)
  invFun
    | .inl (.inl z) => .inl (.inr (.inl z))
    | .inl (.inr c) => .inl (.inl c)
    | .inr (.inl z) => .inl (.inr (.inr z))
    | .inr (.inr p) => .inr p
  left_inv := by rintro ((c | (r | z)) | p) <;> rfl
  right_inv := by rintro ((r | c) | (z | p)) <;> rfl

private def encode (r a b k : ℕ) : Raw r a b k ≃ Vertex (r+2) (a+k*b) :=
  (groupBase r a b k).trans (Equiv.sumCongr (rootIndex r) (interiorIndex a b k))

namespace Good
variable {F : Template r a b} (g : Good F)

private def src (k : ℕ) : RawEdge a b k → Raw r a b k
  | .inl z => .inl (.inl (g.basePattern.cool (.inr z)))
  | .inr (e,i) => g.basePattern.node k e i.castSucc

private def dst (k : ℕ) : RawEdge a b k → Raw r a b k
  | .inl z => .inl (.inr (.inr z))
  | .inr (e,i) => g.basePattern.node k e i.succ

private theorem raw_injective (k : ℕ) : Injective (fun e ↦ s(g.src k e, g.dst k e)) := by
  rintro (x | ⟨e,i⟩) (y | ⟨d,j⟩) h
  · rcases Sym2.eq_iff.mp h with ⟨_,hy⟩ | ⟨hy,_⟩
    · exact congrArg Sum.inl (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hy)))
    · simp [src,dst] at hy
  · rcases Sym2.eq_iff.mp h with ⟨ha,_⟩ | ⟨ha,_⟩
    · exact (node_ne_apex g.basePattern k d j.castSucc _ ha.symm).elim
    · exact (node_ne_apex g.basePattern k d j.succ _ ha.symm).elim
  · rcases Sym2.eq_iff.mp h with ⟨ha,_⟩ | ⟨_,ha⟩
    · exact (node_ne_apex g.basePattern k e i.castSucc _ ha).elim
    · exact (node_ne_apex g.basePattern k e i.succ _ ha).elim
  · exact congrArg Sum.inr (segment_injective g.basePattern k h)

private theorem parity_ne (n : ℕ) : (n : Fin 2) ≠ ((n+1 : ℕ) : Fin 2) := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_natCast] at h'
  omega

private def rawColor (k : ℕ) (x : Raw r a b k) : Fin 2 := (level g.basePattern k x : Fin 2)

private theorem raw_proper (k : ℕ) (e : RawEdge a b k) :
    g.rawColor k (g.src k e) ≠ g.rawColor k (g.dst k e) := by
  rcases e with z | ⟨e,i⟩
  · exact (parity_ne _).symm
  · simpa only [rawColor,src,dst,level_node,Fin.val_succ,Fin.val_castSucc] using parity_ne i.val

private theorem old_isRight (k : ℕ) (v : Vertex r a) :
    ((encode r a b k) (.inl (.inr v))).isRight = v.isRight := by cases v <;> rfl

private theorem raw_nonroot (k : ℕ) (s : RawEdge a b k) :
    (encode r a b k (g.src k s)).isRight ∨ (encode r a b k (g.dst k s)).isRight := by
  rcases s with z | ⟨e,i⟩
  · exact Or.inr rfl
  · rcases step_cases i with ⟨h,h'⟩ | ⟨m,hm | hm⟩
    · simp only [src,dst,h,h',Apex.Pattern.node_zero,Apex.Pattern.node_last,old_isRight]
      rcases g.base_ends e with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> rw [hl,hr]
      · exact F.has_nonroot e
      · exact (F.has_nonroot e).symm
    · exact Or.inl (by simp only [src,hm,Apex.Pattern.node_mid]; rfl)
    · exact Or.inr (by simp only [dst,hm,Apex.Pattern.node_mid]; rfl)

/-- Replace each old edge by a `(k+1)`-edge path and add one spoke per original
nonroot. The type records the exact root, interior, and edge counts, also at `k=0`. -/
def next (k : ℕ) : Template (r+2) (a+k*b) ((a+k*b)+b) where
  u d := encode r a b k (g.src k ((edgeIndex a b k).symm d))
  v d := encode r a b k (g.dst k ((edgeIndex a b k).symm d))
  loopless d := (encode r a b k).injective.ne fun h ↦ g.raw_proper k _ (congrArg (g.rawColor k) h)
  edge_injective := by
    intro i j h
    apply (edgeIndex a b k).symm.injective
    apply g.raw_injective k
    exact Sym2.map.injective (encode r a b k).injective h
  has_nonroot d := g.raw_nonroot k _

private theorem next_src (k : ℕ) (e : RawEdge a b k) :
    (g.next k).u (edgeIndex a b k e) = encode r a b k (g.src k e) := by simp [next]

private theorem next_dst (k : ℕ) (e : RawEdge a b k) :
    (g.next k).v (edgeIndex a b k e) = encode r a b k (g.dst k e) := by simp [next]

end Good

/- Cover, both colors, and generation all survive the transform. -/
namespace Good
variable {F : Template r a b} (g : Good F)

private theorem raw_cover (k : ℕ) (x : Raw r a b k) :
    ∃ d, x = g.src k d ∨ x = g.dst k d := by
  rcases x with (c | z) | ⟨e,j⟩
  · obtain ⟨z,hz⟩ := g.both c
    exact ⟨.inl z, Or.inl (congrArg (fun c ↦ Sum.inl (Sum.inl c)) hz.symm)⟩
  · obtain ⟨e,he⟩ := g.cover z
    have hz : z = g.basePattern.left e ∨ z = g.basePattern.right e := by
      rcases g.base_ends e with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> rw [hl,hr]
      · exact he
      · exact he.symm
    rcases hz with rfl | rfl
    · exact ⟨.inr (e,0), Or.inl (by simp [src])⟩
    · exact ⟨.inr (e,Fin.last k), Or.inr (by simp [dst])⟩
  · exact ⟨.inr (e,j.castSucc), Or.inr (by simp [dst])⟩

private theorem raw_generate (k : ℕ) (P : Raw r a b k → Prop)
    (hroot : P (.inl (.inr (.inl g.root)))) (he : ∀ d, P (g.src k d) ↔ P (g.dst k d)) :
    ∀ x, P x := by
  have along (e : Fin b) (i : Fin (k+2)) : P (.inl (.inr (g.basePattern.left e))) ↔
      P (g.basePattern.node k e i) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i h => exact h.trans (he (.inr (e,i)))
  have old (z : Vertex r a) : P (.inl (.inr z)) := by
    apply g.generate (fun v ↦ P (.inl (.inr v))) hroot _ z
    intro e
    have h := along e (Fin.last (k+1))
    rw [Apex.Pattern.node_last] at h
    rcases g.base_ends e with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> rw [hl,hr] at h
    · exact h
    · exact h.symm
  rintro ((c | z) | ⟨e,i⟩)
  · obtain ⟨z,rfl⟩ := g.both c
    exact (he (.inl z)).mpr (old (.inr z))
  · exact old z
  · simpa only [Apex.Pattern.node_mid] using (along e i.castSucc.succ).mp (old _)

private def nextColor (k : ℕ) (x : Vertex (r+2) (a+k*b)) : Fin 2 :=
  g.rawColor k ((encode r a b k).symm x)

private theorem nextColor_encode (k : ℕ) (x : Raw r a b k) :
    g.nextColor k (encode r a b k x) = g.rawColor k x := by simp [nextColor]

private theorem next_both (k : ℕ) (c : Fin 2) : ∃ z : Fin (a+k*b), g.nextColor k (.inr z) = c := by
  fin_cases c
  · obtain ⟨z,hz⟩ := g.both 0
    refine ⟨interiorIndex a b k (.inl z), ?_⟩
    change g.nextColor k (encode _ _ _ _ (.inl (.inr (.inr z)))) = 0
    rw [g.nextColor_encode]
    change (sideLevel k (g.color (.inr z)) : Fin 2) = 0
    simp [hz,sideLevel]
  · cases k with
    | zero =>
      obtain ⟨z,hz⟩ := g.both 1
      refine ⟨interiorIndex a b 0 (.inl z), ?_⟩
      change g.nextColor 0 (encode _ _ _ _ (.inl (.inr (.inr z)))) = 1
      rw [g.nextColor_encode]
      change (sideLevel 0 (g.color (.inr z)) : Fin 2) = 1
      simp [hz,sideLevel]
    | succ k =>
      obtain ⟨e,_⟩ := g.cover (.inl g.root)
      refine ⟨interiorIndex a b (k+1) (.inr (e,0)), ?_⟩
      change g.nextColor (k+1) (encode _ _ _ _ (.inr (e,0))) = 1
      rw [g.nextColor_encode]
      rfl

/-- Certificate for the transformed template. On subdivided routes the new coloring
is the parity of the position, even when both old sides acquire the same new color. -/
def nextGood (k : ℕ) : Good (g.next k) where
  color := g.nextColor k
  proper d := by
    obtain ⟨e,rfl⟩ := (edgeIndex a b k).surjective d
    rw [g.next_src,g.next_dst,g.nextColor_encode,g.nextColor_encode]
    exact g.raw_proper k e
  both := g.next_both k
  cover x := by
    obtain ⟨v,rfl⟩ := (encode r a b k).surjective x
    obtain ⟨d,h | h⟩ := g.raw_cover k v
    · exact ⟨edgeIndex a b k d, Or.inl ((congrArg (encode r a b k) h).trans (g.next_src k d).symm)⟩
    · exact ⟨edgeIndex a b k d, Or.inr ((congrArg (encode r a b k) h).trans (g.next_dst k d).symm)⟩
  root := rootIndex r (.inl g.root)
  generate P hroot he x := by
    obtain ⟨v,rfl⟩ := (encode r a b k).surjective x
    apply g.raw_generate k (fun w ↦ P (encode r a b k w)) hroot _ v
    intro d
    simpa only [g.next_src,g.next_dst] using he (edgeIndex a b k d)

end Good

/- Taking powers commutes with tagging middle vertices: a triple `(copy,edge,step)`
is here regrouped as `((copy,edge),step)`. All old roots and both apices stay global. -/
private def groupPower (r a b t k : ℕ) :
    (Fin r ⊕ Fin 2) ⊕ (Fin t × (Fin a ⊕ (Fin b × Fin k))) ≃
      Apex.SubVertex (PowerVertex r a t) (Fin t × Fin b) k where
  toFun
    | .inl (.inl z) => .inl (.inr (.inl z))
    | .inl (.inr c) => .inl (.inl c)
    | .inr (i,.inl z) => .inl (.inr (.inr (i,z)))
    | .inr (i,.inr (e,j)) => .inr ((i,e),j)
  invFun
    | .inl (.inr (.inl z)) => .inl (.inl z)
    | .inl (.inl c) => .inl (.inr c)
    | .inl (.inr (.inr (i,z))) => .inr (i,.inl z)
    | .inr ((i,e),j) => .inr (i,.inr (e,j))
  left_inv := by rintro ((z | c) | ⟨i, z | ⟨e,j⟩⟩) <;> rfl
  right_inv := by rintro ((c | (z | ⟨i,z⟩)) | ⟨⟨i,e⟩,j⟩) <;> rfl

/-- Natural vertex bijection between the transformed power and the two-apex
subdivision of the old power. The former is a *spanning* (not induced) subgraph. -/
def powerEquiv (r a b t k : ℕ) : PowerVertex (r+2) (a+k*b) t ≃
    Apex.SubVertex (PowerVertex r a t) (Fin t × Fin b) k :=
  (Equiv.sumCongr (rootIndex r).symm
    (Equiv.prodCongr (Equiv.refl _) (interiorIndex a b k).symm)).trans (groupPower r a b t k)

private def copyRaw (i : Fin t) : Raw r a b k → Apex.SubVertex (PowerVertex r a t) (Fin t × Fin b) k
  | .inl (.inl c) => .inl (.inl c)
  | .inl (.inr z) => .inl (.inr (copyMap i z))
  | .inr (e,j) => .inr ((i,e),j)

private theorem powerEquiv_copy (i : Fin t) (x : Raw r a b k) :
    powerEquiv r a b t k (copyMap i (encode r a b k x)) = copyRaw i x := by
  rcases x with (c | (z | z)) | ⟨e,j⟩ <;>
    simp [copyMap,encode,groupBase,powerEquiv,groupPower,copyRaw]

namespace Good
variable {F : Template r a b} (g : Good F)

private theorem copyRaw_node (i : Fin t) (e : Fin b) (j : Fin (k+2)) :
    copyRaw i (g.basePattern.node k e j) = (g.pattern t).node k (i,e) j := by
  induction j using Fin.cases with
  | zero => simp only [Apex.Pattern.node_zero]; rfl
  | succ j =>
    induction j using Fin.lastCases with
    | last => rw [Fin.succ_last]; simp only [Apex.Pattern.node_last]; rfl
    | cast m => simp only [Apex.Pattern.node_mid]; rfl

private theorem copyRaw_edge (k : ℕ) (i : Fin t) (d : RawEdge a b k) :
    ((g.pattern t).subGraph k).Adj (copyRaw i (g.src k d)) (copyRaw i (g.dst k d)) := by
  rcases d with z | ⟨e,j⟩
  · refine ⟨by simp [src,dst,copyRaw], Or.inl (Or.inl ⟨copyMap i (.inr z), ?_, rfl⟩)⟩
    rfl
  · simp only [src,dst,g.copyRaw_node]
    exact ⟨segment_ne (g.pattern t) k (i,e) j, Or.inl (Or.inr ⟨(i,e),j,rfl,rfl⟩)⟩

/-- The canonical vertex bijection maps each clean edge to a spoke or a segment of
one of the labelled subdivided power edges. No spoke to an old root is requested. -/
theorem next_power_adj (t k : ℕ) {x y : PowerVertex (r+2) (a+k*b) t}
    (h : ((g.next k).G t).Adj x y) :
    ((g.pattern t).subGraph k).Adj (powerEquiv r a b t k x) (powerEquiv r a b t k y) := by
  have edge (i : Fin t) (d : Fin ((a+k*b)+b)) :
      ((g.pattern t).subGraph k).Adj (powerEquiv r a b t k (copyMap i ((g.next k).u d)))
        (powerEquiv r a b t k (copyMap i ((g.next k).v d))) := by
    obtain ⟨e,rfl⟩ := (edgeIndex a b k).surjective d
    rw [g.next_src,g.next_dst,powerEquiv_copy,powerEquiv_copy]
    exact g.copyRaw_edge k i e
  rcases (g.next k).G_adj_iff.mp h with ⟨i,d,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact edge i d
  · exact (edge i d).symm

/-- Clean power containment, with no positivity requirement on `t` or `k`. -/
theorem next_power_isContained (t k : ℕ) : (g.next k).G t ⊑ (g.pattern t).subGraph k :=
  ⟨⟨⟨powerEquiv r a b t k, fun h ↦ g.next_power_adj t k h⟩, (powerEquiv r a b t k).injective⟩⟩

/-- Actual edge count of the simple graph: `a` spokes and `(k+1)*b` path segments
per copy, without repetitions even after the roots are glued. -/
theorem card_next_power_edges (t k : ℕ) [Fintype ((g.next k).G t).edgeSet] :
    ((g.next k).G t).edgeFinset.card = t * (a + (k+1)*b) := by
  rw [card_edgeFinset_G]
  ring

end Good

end Erdos571.Transform
