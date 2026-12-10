import Submission.AssembleLinks
import Submission.SoupForest

/-!
# Extending a forest by prescribed pendant paths

A link `e` contributes exactly `r` new vertices, regardless of the other links
with the same source. `TailForest.pos src e` enumerates its path starting at
`src e`; at length zero the tip is that source. The destination is a label in
the original forest, **not** an extra edge of this auxiliary graph.

* `TailForest.isAcyclic` proves acyclicity; `TailForest.coloring` extends any
  proper Boolean coloring on the old labels.
* `SoupCore.embed_tailForest_avoiding` and `exists_tailForest_embedding_of_rich_of_proportion`
  produce one `TailEmbedding`. Its `.base`, `.prefixSystem`, `.tip_mem_true`,
  `.base_avoids` and `.prefix_avoids` can be passed to link assembly directly.
* `SoupCore.embed_star_tips_avoiding` is the residual one-star specialization;
  `TailEmbedding.footprint` reserves a previous placement in a second soup.
-/

namespace Erdos571.SP
open SimpleGraph Finset Function

namespace TailForest

/-- The left summand consists of all original labels, including isolated ones. -/
abbrev Vertex (W E : Type*) (r : ℕ) := W ⊕ (E × Fin r)

variable {W E : Type*} {r : ℕ}

@[simp] theorem card_vertex [Finite W] [Finite E] (r : ℕ) :
    Nat.card (Vertex W E r) = Nat.card W + Nat.card E * r := by
  rw [Vertex, Nat.card_sum, Nat.card_prod, Nat.card_fin]

/-- Coordinate `0` is the common attachment label. All other coordinates are
private to their link. In particular this definition does not need `0 < r`. -/
def pos (src : E → W) (e : E) : Fin (r+1) → Vertex W E r :=
  Fin.cases (.inl (src e)) (fun i => .inr (e,i))

@[simp] theorem pos_zero (src : E → W) (e : E) :
    pos (r := r) src e 0 = .inl (src e) := rfl

@[simp] theorem pos_succ (src : E → W) (e : E) (i : Fin r) :
    pos src e i.succ = .inr (e,i) := Fin.cases_succ i

/-- Position along the path from its attachment label (zero on the old graph). -/
def depth : Vertex W E r → ℕ
  | .inl _ => 0
  | .inr (_,i) => i.val+1

@[simp] theorem depth_pos (src : E → W) (e : E) (i : Fin (r+1)) :
    depth (pos src e i) = i.val := by
  cases i using Fin.cases <;> simp [depth]

theorem pos_injective (src : E → W) (e : E) : Injective (pos (r := r) src e) := by
  intro i j hij
  exact Fin.ext (by simpa only [depth_pos] using congrArg depth hij)

theorem pos_ne_inl (src : E → W) (e : E) (i : Fin (r+1)) (hi : 0 < i.val) (w : W) :
    pos src e i ≠ Sum.inl w := by
  cases i using Fin.cases <;> simp_all

theorem pos_ne_of_ne (src : E → W) {a b : E} (hab : a ≠ b) (i j : Fin (r+1))
    (hi : 0 < i.val) (hj : 0 < j.val) : pos src a i ≠ pos src b j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all

@[simp] theorem inl_eq_pos_iff (src : E → W) (w : W) (e : E) (i : Fin (r+1)) :
    Sum.inl w = pos src e i ↔ w = src e ∧ i.val = 0 := by
  cases i using Fin.cases <;> simp

@[simp] theorem inr_eq_pos_iff (src : E → W) (a : E) (i : Fin r) (b : E) (j : Fin (r+1)) :
    Sum.inr (a,i) = pos src b j ↔ a = b ∧ i.val+1 = j.val := by
  cases j using Fin.cases <;> simp [Fin.ext_iff]

/-- An outward step, specified by the child, which determines its parent uniquely. -/
private def Step (src : E → W) (a : Vertex W E r) : Vertex W E r → Prop
  | .inl _ => False
  | .inr (e,i) => a = pos src e i.castSucc

private theorem depth_step {src : E → W} {a b : Vertex W E r} (h : Step src a b) :
    depth b = depth a + 1 := by
  rcases b with w | ⟨e,i⟩
  · exact False.elim h
  · rw [show a = pos src e i.castSucc from h, depth_pos]
    rfl

/-- Old edges and successive coordinates in either direction, with no other edges. -/
def graph (F : SimpleGraph W) (src : E → W) (r : ℕ) : SimpleGraph (Vertex W E r) where
  Adj a b := (F.sum ⊥).Adj a b ∨ Step src a b ∨ Step src b a
  symm := ⟨by rintro a b (h | h | h)
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by rintro a (h | h | h)
                  · exact h.ne rfl
                  all_goals have := depth_step h; omega⟩

@[simp] theorem adj_inl_inl (F : SimpleGraph W) (src : E → W) {u v : W} :
    (graph F src r).Adj (.inl u) (.inl v) ↔ F.Adj u v := by simp [graph, Step]

@[simp] theorem adj_inl_inr (F : SimpleGraph W) (src : E → W) (w : W) (e : E) (i : Fin r) :
    (graph F src r).Adj (.inl w) (.inr (e,i)) ↔ w = src e ∧ i.val = 0 := by
  simp [graph, Step]

@[simp] theorem adj_inr_inl (F : SimpleGraph W) (src : E → W) (e : E) (i : Fin r) (w : W) :
    (graph F src r).Adj (.inr (e,i)) (.inl w) ↔ w = src e ∧ i.val = 0 := by
  rw [(graph F src r).adj_comm, adj_inl_inr]

@[simp] theorem adj_inr_inr (F : SimpleGraph W) (src : E → W) (a b : E) (i j : Fin r) :
    (graph F src r).Adj (.inr (a,i)) (.inr (b,j)) ↔
      a = b ∧ (i.val+1 = j.val ∨ j.val+1 = i.val) := by
  simp [graph, Step, eq_comm (a := b) (b := a), and_or_left]

instance instDecidableAdj (F : SimpleGraph W) (src : E → W) (r : ℕ)
    [DecidableEq W] [DecidableEq E] [DecidableRel F.Adj] : DecidableRel (graph F src r).Adj := by
  rintro (w | ⟨e,i⟩) (z | ⟨d,j⟩)
  · exact decidable_of_iff _ (adj_inl_inl F src).symm
  · exact decidable_of_iff _ (adj_inl_inr F src w d j).symm
  · exact decidable_of_iff _ (adj_inr_inl F src e i z).symm
  · exact decidable_of_iff _ (adj_inr_inr F src e d i j).symm

/-- The original forest is induced on the old labels. -/
def inlEmbedding (F : SimpleGraph W) (src : E → W) (r : ℕ) : F ↪g graph F src r where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := adj_inl_inl F src

theorem adj_pos (F : SimpleGraph W) (src : E → W) (e : E) (i : Fin r) :
    (graph F src r).Adj (pos src e i.castSucc) (pos src e i.succ) := by
  rw [pos_succ]
  exact Or.inr (Or.inl rfl)

/-- If no step increasing the depth is available at a new vertex, the only
possible neighbor is the preceding coordinate. -/
private theorem eq_parent (F : SimpleGraph W) {src : E → W} {e : E} {i : Fin r}
    {a : Vertex W E r} (ha : (graph F src r).Adj (.inr (e,i)) a)
    (hle : depth a ≤ depth (Sum.inr (e,i) : Vertex W E r)) : a = pos src e i.castSucc := by
  rcases ha with h | h | h
  · cases a <;> simp at h
  · have := depth_step h
    omega
  · exact h

/-- No finiteness hypothesis on the labels is needed: in a hypothetical cycle,
choose a vertex of maximum depth. At positive depth both neighbors would have
to be its unique parent; at depth zero the whole cycle is in `F`. -/
theorem isAcyclic (F : SimpleGraph W) (src : E → W) (r : ℕ) (hF : F.IsAcyclic) :
    (graph F src r).IsAcyclic := by
  classical
  apply isAcyclic_iff_free_cycleGraph.mpr
  rintro n hn ⟨c⟩
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  obtain ⟨t, _, hmax⟩ := univ.exists_max_image (fun i => depth (c i)) univ_nonempty
  have hd (i) : depth (c i) ≤ depth (c t) := hmax i (mem_univ _)
  cases ht : c t with
  | inl w =>
    have hbase (i) : ∃ w, c i = Sum.inl w := by
      have h := hd i
      cases hi : c i with
      | inl z => exact ⟨z,rfl⟩
      | inr p => simp [ht, hi, depth] at h
    choose f hf using hbase
    apply isAcyclic_iff_free_cycleGraph.mp hF (m+3) hn
    refine ⟨⟨⟨f, fun {a b} h => (adj_inl_inl F src (r := r)).mp ?_⟩, ?_⟩⟩
    · simpa only [Copy.toHom_apply, ← hf] using c.toHom.map_adj h
    · intro a b hab
      change f a = f b at hab
      apply c.injective
      change c a = c b
      rw [hf a, hf b, hab]
  | inr p =>
    obtain ⟨e,i⟩ := p
    have hprev (q) (hq : (cycleGraph (m+3)).Adj t q) : c q = pos src e i.castSucc := by
      apply eq_parent F (src := src)
      · simpa only [Copy.toHom_apply, ht] using c.toHom.map_adj hq
      · simpa only [ht] using hd q
    have htwo : 1 < ((cycleGraph (m+3)).neighborFinset t).card := by
      rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
      decide
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp htwo
    exact hab (c.injective ((hprev a ((mem_neighborFinset ..).mp ha)).trans
      (hprev b ((mem_neighborFinset ..).mp hb)).symm))

theorem isAcyclic_iff (F : SimpleGraph W) (src : E → W) (r : ℕ) :
    (graph F src r).IsAcyclic ↔ F.IsAcyclic :=
  ⟨fun h => h.embedding (inlEmbedding F src r), isAcyclic F src r⟩

/-- Boolean color after walking `n` edges starting at color `b`. -/
def advance (b : Bool) (n : ℕ) : Bool := if Even n then b else !b

@[simp] theorem advance_zero (b : Bool) : advance b 0 = b := by simp [advance]

theorem advance_succ (b : Bool) (n : ℕ) : advance b (n+1) = !(advance b n) := by
  by_cases hn : Even n <;> simp [advance, Nat.even_add_one, hn]

theorem advance_eq_true_iff (b : Bool) (n : ℕ) :
    advance b n = true ↔ b = (if Even n then true else false) := by
  cases b <;> by_cases hn : Even n <;> simp [advance, hn]

/-- Extend `col` by alternating along each private path. -/
def color (col : W → Bool) (src : E → W) : Vertex W E r → Bool
  | .inl w => col w
  | .inr (e,i) => advance (col (src e)) (i.val+1)

@[simp] theorem color_inl (col : W → Bool) (src : E → W) (w : W) :
    color (r := r) col src (.inl w) = col w := rfl

@[simp] theorem color_pos (col : W → Bool) (src : E → W) (e : E) (i : Fin (r+1)) :
    color col src (pos src e i) = advance (col (src e)) i.val := by
  cases i using Fin.cases <;> simp [color]

private theorem color_step (col : W → Bool) {src : E → W} {a b : Vertex W E r}
    (h : Step src a b) : color col src b = !(color col src a) := by
  rcases b with w | ⟨e,i⟩
  · exact False.elim h
  · rw [show a = pos src e i.castSucc from h, color_pos]
    exact advance_succ ..

theorem color_proper (F : SimpleGraph W) (src : E → W) (r : ℕ) (col : W → Bool)
    (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v) :
    ∀ ⦃a b⦄, (graph F src r).Adj a b → color col src a ≠ color col src b := by
  rintro a b (h | h | h)
  · cases a <;> cases b <;> simp_all [color]
  · rw [color_step col h]
    exact (Bool.not_ne_self _).symm
  · rw [color_step col h]
    exact Bool.not_ne_self _

/-- Bundled version of the extension, keeping the actual colors on old vertices. -/
def coloring (F : SimpleGraph W) (src : E → W) (r : ℕ) (c : F.Coloring Bool) :
    (graph F src r).Coloring Bool :=
  Coloring.mk (color c src) (fun {_ _} h => color_proper F src r c (fun {_ _} h => c.valid h) h)

@[simp] theorem coloring_inl (F : SimpleGraph W) (src : E → W) (r : ℕ)
    (c : F.Coloring Bool) (w : W) : coloring F src r c (.inl w) = c w := rfl

theorem colorable_two (F : SimpleGraph W) (src : E → W) (r : ℕ) (col : W → Bool)
    (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v) : (graph F src r).Colorable 2 :=
  ⟨Coloring.mk (fun a => finTwoEquiv.symm (color col src a))
    (fun h he => color_proper F src r col hc h (finTwoEquiv.symm.injective he))⟩

/-- The tip has the original color at even lengths, the opposite color at odd lengths. -/
def tip (src : E → W) (r : ℕ) (e : E) : Vertex W E r := pos src e (Fin.last r)

@[simp] theorem tip_zero (src : E → W) (e : E) : tip src 0 e = .inl (src e) := rfl

@[simp] theorem color_tip (col : W → Bool) (src : E → W) (r : ℕ) (e : E) :
    color col src (tip src r e) = advance (col (src e)) r := color_pos ..

theorem color_tip_eq_true_iff (col : W → Bool) (src : E → W) (r : ℕ) (e : E) :
    color col src (tip src r e) = true ↔ col (src e) = (if Even r then true else false) := by
  rw [color_tip, advance_eq_true_iff]

theorem tip_injective (src : E → W) (hr : 0 < r) : Injective (tip src r) := by
  intro a b he
  by_contra hab
  exact pos_ne_of_ne src hab (Fin.last r) (Fin.last r) hr hr he

theorem tip_ne_inl (src : E → W) (hr : 0 < r) (e : E) (w : W) : tip src r e ≠ Sum.inl w :=
  pos_ne_inl src e (Fin.last r) hr w

section Copy
variable {V : Type*} {G : SimpleGraph V} {F : SimpleGraph W} {src : E → W}
    (c : (graph F src r).Copy G)

/-- Restrict any injective homomorphism of the auxiliary graph to the old labels. -/
def baseMap : W ↪ V := Function.Embedding.inl.trans c.toEmbedding

@[simp] theorem baseMap_apply (w : W) : baseMap c w = c (.inl w) := rfl

theorem baseMap_adj {u v : W} (h : F.Adj u v) : G.Adj (baseMap c u) (baseMap c v) :=
  c.toHom.map_adj ((adj_inl_inl F src).mpr h)

/-- Read the labelled paths from the *same* copy. Positive positions across all
links remain disjoint because they came from the product summand of `Vertex`. -/
def prefixes : PrefixSystem G (baseMap c) src r where
  tail e := ⟨⟨fun i => c (pos src e i), fun _ _ h => pos_injective src e (c.injective h)⟩,
    fun i => c.toHom.map_adj (adj_pos F src e i)⟩
  start _ := rfl
  fresh e i hi w h := pos_ne_inl src e i hi w (c.injective h)
  sep := fun {_ _} hab i j hi hj h => pos_ne_of_ne src hab i j hi hj (c.injective h)

@[simp] theorem prefixes_apply (e : E) (i : Fin (r+1)) :
    ((prefixes c).tail e).val i = c (pos src e i) := rfl

@[simp] theorem prefixes_finish (e : E) :
    ((prefixes c).tail e).finish = c (tip src r e) := rfl

end Copy

/-- The abstract paths before embedding in a host. -/
def nativePrefixes (F : SimpleGraph W) (src : E → W) (r : ℕ) :
    PrefixSystem (graph F src r) Function.Embedding.inl src r := prefixes (Copy.id _)

@[simp] theorem nativePrefixes_apply (F : SimpleGraph W) (src : E → W) (r : ℕ) (e : E)
    (i : Fin (r+1)) : ((nativePrefixes F src r).tail e).val i = pos src e i := rfl

@[simp] theorem nativePrefixes_finish (F : SimpleGraph W) (src : E → W) (r : ℕ) (e : E) :
    ((nativePrefixes F src r).tail e).finish = tip src r e := rfl

@[simp] theorem advance_not (b : Bool) (n : ℕ) : advance (!b) n = !(advance b n) := by
  by_cases h : Even n <;> simp [advance, h]

@[simp] theorem color_not (col : W → Bool) (src : E → W) (v : Vertex W E r) :
    color (fun w => !(col w)) src v = !(color col src v) := by
  rcases v with w | ⟨e,i⟩ <;> simp [color]

open scoped Classical in
/-- Assign a prescribed color to every leaf of a star, and its opposite to the center. -/
noncomputable def starColor (center : W) (leafColor : Bool) (w : W) : Bool :=
  if w = center then !leafColor else leafColor

@[simp] theorem starColor_center (center : W) (b : Bool) : starColor center b center = !b := by
  simp [starColor]

theorem starColor_leaf {center w : W} (b : Bool) (hw : w ≠ center) : starColor center b w = b := by
  simp [starColor, hw]

theorem starColor_proper (center : W) (b : Bool) :
    ∀ ⦃u v⦄, (starGraph center).Adj u v → starColor center b u ≠ starColor center b v := by
  intro u v huv
  obtain ⟨hne,hu | hv⟩ := starGraph_adj.mp huv
  · subst u
    rw [starColor_center, starColor_leaf b hne.symm]
    exact Bool.not_ne_self b
  · subst v
    rw [starColor_center, starColor_leaf b hne]
    exact (Bool.not_ne_self b).symm

end TailForest

variable {V W E : Type*} {G : SimpleGraph V} {F : SimpleGraph W} {src : E → W} {r : ℕ}
    {col : W → Bool} {Y B X : Finset V}

/-- A single oriented, forbidden-set-avoiding placement of the entire forest.
There is deliberately no destination in this structure: it can also be used as
a residual star or a suffix, or with several choices of destination. -/
structure TailEmbedding (G : SimpleGraph V) (F : SimpleGraph W) (src : E → W) (r : ℕ)
    (col : W → Bool) (Y B X : Finset V) where
  toCopy : (TailForest.graph F src r).Copy G
  avoids : ∀ v, toCopy v ∉ X
  mem_true : ∀ v, TailForest.color col src v = true → toCopy v ∈ Y
  mem_false : ∀ v, TailForest.color col src v = false → toCopy v ∈ B

namespace TailEmbedding
open TailForest

/-- Turn a soup forest embedding with its three pointwise specifications into
oriented tail data, without making any new choices. -/
def ofEmbedding (f : Vertex W E r ↪ V) (hX : ∀ v, f v ∉ X)
    (hY : ∀ v, color col src v = true → f v ∈ Y)
    (hB : ∀ v, color col src v = false → f v ∈ B)
    (he : ∀ ⦃u v⦄, (graph F src r).Adj u v → G.Adj (f u) (f v)) :
    TailEmbedding G F src r col Y B X where
  toCopy := ⟨⟨f, fun {_ _} h => he h⟩, f.injective⟩
  avoids := hX
  mem_true := hY
  mem_false := hB

variable (T : TailEmbedding G F src r col Y B X)

/-- The old-vertex injection. It preserves adjacency but need not reflect
adjacency in the host graph. -/
def base : W ↪ V := baseMap T.toCopy

theorem base_adj {u v : W} (h : F.Adj u v) : G.Adj (T.base u) (T.base v) := baseMap_adj _ h

/-- The corresponding bundled copy of the original forest. -/
def baseCopy : F.Copy G := ⟨⟨T.base, fun {_ _} h => T.base_adj h⟩, T.base.injective⟩

/-- The exact `PrefixSystem` used by `assemble_doubleRich` and by the one-hop
assemblers. Its labelled vertices are `T.base`. -/
def prefixSystem : PrefixSystem G T.base src r := prefixes T.toCopy

@[simp] theorem base_apply (w : W) : T.base w = T.toCopy (.inl w) := rfl

@[simp] theorem prefix_apply (e : E) (i : Fin (r+1)) :
    (T.prefixSystem.tail e).val i = T.toCopy (pos src e i) := rfl

@[simp] theorem prefix_finish (e : E) :
    (T.prefixSystem.tail e).finish = T.toCopy (tip src r e) := rfl

theorem base_avoids (w : W) : T.base w ∉ X := T.avoids _

theorem prefix_avoids (e : E) (i : Fin (r+1)) : (T.prefixSystem.tail e).val i ∉ X := T.avoids _

theorem base_mem_true (w : W) (hw : col w = true) : T.base w ∈ Y := T.mem_true _ hw

theorem base_mem_false (w : W) (hw : col w = false) : T.base w ∈ B := T.mem_false _ hw

theorem prefix_mem_true (e : E) (i : Fin (r+1)) (hi : advance (col (src e)) i.val = true) :
    (T.prefixSystem.tail e).val i ∈ Y := T.mem_true _ ((color_pos ..).trans hi)

theorem prefix_mem_false (e : E) (i : Fin (r+1)) (hi : advance (col (src e)) i.val = false) :
    (T.prefixSystem.tail e).val i ∈ B := T.mem_false _ ((color_pos ..).trans hi)

theorem tip_mem_true (e : E) (hs : col (src e) = (if Even r then true else false)) :
    (T.prefixSystem.tail e).finish ∈ Y := T.mem_true _ ((color_tip_eq_true_iff ..).mpr hs)

theorem dst_mem_true (dst : E → W) (hd : ∀ e, col (dst e) = true) (e : E) :
    T.base (dst e) ∈ Y := T.base_mem_true _ (hd e)

/-- Enlarge shores and/or forget part of the forbidden set, retaining the very same copy. -/
def mono {Y' B' X' : Finset V} (hY : Y ⊆ Y') (hB : B ⊆ B') (hX : X' ⊆ X) :
    TailEmbedding G F src r col Y' B' X' where
  toCopy := T.toCopy
  avoids v hv := T.avoids v (hX hv)
  mem_true v hv := hY (T.mem_true v hv)
  mem_false v hv := hB (T.mem_false v hv)

/-- Exchange the names of the shores and complement the prescribed coloring.
No re-embedding or choice of new vertices is involved. -/
def flip : TailEmbedding G F src r (fun w => !(col w)) B Y X where
  toCopy := T.toCopy
  avoids := T.avoids
  mem_true v hv := T.mem_false v (by simpa only [color_not, Bool.not_eq_true'] using hv)
  mem_false v hv := T.mem_true v (by simpa only [color_not, Bool.not_eq_false'] using hv)

/-- All occupied vertices, ready to add to the forbidden set of the next placement. -/
noncomputable def footprint [Finite W] [Finite E] : Finset V :=
  letI := Fintype.ofFinite (Vertex W E r)
  univ.map T.toCopy.toEmbedding

@[simp] theorem mem_footprint [Finite W] [Finite E] (v : V) :
    v ∈ T.footprint ↔ ∃ a, T.toCopy a = v := by
  classical simp [footprint, Copy.toEmbedding]

@[simp] theorem card_footprint [Finite W] [Finite E] :
    T.footprint.card = Nat.card W + Nat.card E * r := by
  classical simp only [footprint, card_map, card_univ, ← Nat.card_eq_fintype_card, card_vertex]

theorem footprint_disjoint [Finite W] [Finite E] : Disjoint T.footprint X := by
  refine disjoint_left.mpr ?_
  intro v hv
  obtain ⟨a,rfl⟩ := (T.mem_footprint v).mp hv
  exact T.avoids a

theorem base_mem_footprint [Finite W] [Finite E] (w : W) : T.base w ∈ T.footprint :=
  (T.mem_footprint _).mpr ⟨.inl w, rfl⟩

theorem prefix_mem_footprint [Finite W] [Finite E] (e : E) (i : Fin (r+1)) :
    (T.prefixSystem.tail e).val i ∈ T.footprint := (T.mem_footprint _).mpr ⟨pos src e i,rfl⟩

include T in
/-- Project out just the data for prescribed links. The only parity test is on
each source. Destinations do not determine or constrain the auxiliary forest. -/
theorem exists_prefixSystem (dst : E → W) (hs : ∀ e, col (src e) = (if Even r then true else false))
    (hd : ∀ e, col (dst e) = true) :
    ∃ (f : W ↪ V) (P : PrefixSystem G f src r),
      (∀ ⦃u v⦄, F.Adj u v → G.Adj (f u) (f v)) ∧ (∀ e, (P.tail e).finish ∈ Y) ∧
      (∀ e, f (dst e) ∈ Y) ∧ (∀ w, f w ∉ X) ∧ ∀ e (i : Fin (r+1)), (P.tail e).val i ∉ X :=
  ⟨T.base, T.prefixSystem, fun {_ _} h => T.base_adj h, fun e => T.tip_mem_true e (hs e),
    T.dst_mem_true dst hd, T.base_avoids, T.prefix_avoids⟩

end TailEmbedding

/-- An already-pruned oriented soup. Its cross-degree budget is exactly the
order of the auxiliary forest, `#W + #E * r`; the host need not be finite. -/
theorem SoupCore.embed_tailForest_avoiding [Finite W] [Finite E] {h : ℕ} (C : SoupCore G h Y B)
    (hYX : Disjoint Y X) (hBX : Disjoint B X) (F : SimpleGraph W) (hF : F.IsAcyclic)
    (src : E → W) (r : ℕ) (col : W → Bool) (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v)
    (hs : Nat.card W + Nat.card E * r ≤ h) : Nonempty (TailEmbedding G F src r col Y B X) := by
  obtain ⟨f,hX,hY,hB,he⟩ := C.embed_forest_avoiding hYX hBX (TailForest.graph F src r)
    (TailForest.isAcyclic F src r hF) (TailForest.color col src)
    (fun {_ _} ha => TailForest.color_proper F src r col hc ha) (by rwa [TailForest.card_vertex])
  exact ⟨TailEmbedding.ofEmbedding f hX hY hB (fun {_ _} ha => he ha)⟩

/-- The same result if `X` has not yet been removed. This version pays for it
in the degree bound and returns membership in the *original* named shores. -/
theorem SoupCore.embed_tailForest_sdiff [Finite W] [Finite E] {h : ℕ} (C : SoupCore G h Y B)
    (X : Finset V) (F : SimpleGraph W) (hF : F.IsAcyclic) (src : E → W) (r : ℕ)
    (col : W → Bool) (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v)
    (hs : Nat.card W + Nat.card E * r + X.card + 1 ≤ h) :
    Nonempty (TailEmbedding G F src r col Y B X) := by
  classical
  let n := Nat.card W + Nat.card E * r
  have C' : SoupCore G (n+X.card+1) Y B :=
    { C with left_degree := fun y hy => hs.trans (C.left_degree y hy),
             right_degree := fun b hb => hs.trans (C.right_degree b hb) }
  obtain ⟨T⟩ := (C'.sdiff X).embed_tailForest_avoiding sdiff_disjoint sdiff_disjoint
    F hF src r col hc le_rfl
  exact ⟨T.mono sdiff_subset sdiff_subset Subset.rfl⟩

/-- Direct input from a positive-proportion reservoir of rich `j`-links. All
old vertices and all tail positions avoid `X`; every true tip lands in the
prescribed `Y`, not just somewhere on its host bipartition side. -/
theorem exists_tailForest_embedding_of_rich_of_proportion [Fintype V] [DecidableRel G.Adj]
    [Finite W] [Finite E] (hG : G.IsBipartite) {j A Δ M r : ℕ} {c : ℝ} {x : V}
    (X : Finset V) (hj : 2 ≤ j) (hΔ : G.maxDegree ≤ Δ) (hr : ∀ y ∈ Y, Rich G j A x y)
    (hM : 0 < M) (hY : Y.card ≤ M) (hB : Δ^(j-1) ≤ M) (hcY : c * M ≤ Y.card)
    (hA : (2 : ℝ) * (Nat.card W + Nat.card E * r + X.card) < A * c)
    (F : SimpleGraph W) (hF : F.IsAcyclic) (src : E → W) (col : W → Bool)
    (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v) :
    Nonempty (TailEmbedding G F src r col Y (pathEnds G (j-1) x) X) := by
  obtain ⟨f,hX,hY',hB',he⟩ := exists_forest_embedding_of_rich_of_proportion hG X hj hΔ hr hM
    hY hB hcY (by simpa only [TailForest.card_vertex, Nat.cast_add, Nat.cast_mul] using hA)
    (TailForest.graph F src r) (TailForest.isAcyclic F src r hF) (TailForest.color col src)
    (fun {_ _} ha => TailForest.color_proper F src r col hc ha)
  exact ⟨TailEmbedding.ofEmbedding f hX hY' hB' (fun {_ _} ha => he ha)⟩

/-- Direct unbundled interface for assembling prescribed links in an already-pruned soup.
For a rich reservoir apply `TailEmbedding.exists_prefixSystem` to a witness of
`exists_tailForest_embedding_of_rich_of_proportion` to get the identical output. -/
theorem SoupCore.exists_prefixes_avoiding [Finite W] [Finite E] {h : ℕ} (C : SoupCore G h Y B)
    (hYX : Disjoint Y X) (hBX : Disjoint B X) (F : SimpleGraph W) (hF : F.IsAcyclic)
    (src dst : E → W) (r : ℕ) (col : W → Bool) (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v)
    (hsize : Nat.card W + Nat.card E * r ≤ h)
    (hs : ∀ e, col (src e) = (if Even r then true else false)) (hd : ∀ e, col (dst e) = true) :
    ∃ (f : W ↪ V) (P : PrefixSystem G f src r),
      (∀ ⦃u v⦄, F.Adj u v → G.Adj (f u) (f v)) ∧ (∀ e, (P.tail e).finish ∈ Y) ∧
      (∀ e, f (dst e) ∈ Y) ∧ (∀ w, f w ∉ X) ∧ ∀ e (i : Fin (r+1)), (P.tail e).val i ∉ X := by
  obtain ⟨T⟩ := C.embed_tailForest_avoiding hYX hBX F hF src r col hc hsize
  exact T.exists_prefixSystem dst hs hd

/-- Residual star for a transition: give each chosen leaf an arbitrary number
of private `r`-edge paths, with every tip in `Y`. A noncenter old label is a
leaf even if it has no link; all actual anchor adjacencies are in `T.base_adj`.
No destinations, external endpoints or link richness are required here. -/
theorem SoupCore.embed_star_tips_avoiding [Finite W] [Finite E] {h : ℕ} (C : SoupCore G h Y B)
    (hYX : Disjoint Y X) (hBX : Disjoint B X) (center : W) (src : E → W) (r : ℕ)
    (hleaf : ∀ e, src e ≠ center) (hsize : Nat.card W + Nat.card E * r ≤ h) :
    ∃ T : TailEmbedding G (starGraph center) src r
        (TailForest.starColor center (if Even r then true else false)) Y B X,
      ∀ e, (T.prefixSystem.tail e).finish ∈ Y := by
  obtain ⟨T⟩ := C.embed_tailForest_avoiding hYX hBX (starGraph center) (isAcyclic_starGraph _)
    src r _ (fun {_ _} h => TailForest.starColor_proper center _ h) hsize
  exact ⟨T, fun e => T.tip_mem_true e (TailForest.starColor_leaf _ (hleaf e))⟩

/-- Plug the placement directly into the two-rich-link assembler. The centers
are any injective choice from `X`, which the entire placement already avoids.
This keeps the original prefix and records the actual center on each link.
The avoidance of `X` refers to the scaffold, not to completed links (which
intentionally visit their centers). -/
theorem TailEmbedding.complete_doubleRich [Finite W] [Finite E]
    (T : TailEmbedding G F src r col Y B X) {j A : ℕ} (dst : E → W) (m : E ↪ V)
    (hm : ∀ e, m e ∈ X) (hne : ∀ e, src e ≠ dst e)
    (hs : ∀ e, col (src e) = (if Even r then true else false)) (hd : ∀ e, col (dst e) = true)
    (hA : Nat.card W + Nat.card E * (r+2*j+4) ≤ A) (hr : ∀ x ∈ X, ∀ y ∈ Y, Rich G j A x y) :
    ∃ L : LinkSystem G T.base src dst (r+j+j), (∀ e, (T.prefixSystem.tail e).IsPrefix (L.path e)) ∧
      ∀ e, (L.path e).val ⟨r+j, by omega⟩ = m e := by
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite E
  apply assemble_doubleRich_extending T.prefixSystem m hne
  · intro e w he
    exact T.base_avoids w (he ▸ hm e)
  · intro e a i _ he
    exact T.prefix_avoids a i (he ▸ hm e)
  · simpa only [Nat.card_eq_fintype_card] using hA
  · intro e; exact (hr _ (hm e) _ (T.tip_mem_true e (hs e))).symm
  · intro e; exact hr _ (hm e) _ (T.dst_mem_true dst hd e)

end Erdos571.SP
