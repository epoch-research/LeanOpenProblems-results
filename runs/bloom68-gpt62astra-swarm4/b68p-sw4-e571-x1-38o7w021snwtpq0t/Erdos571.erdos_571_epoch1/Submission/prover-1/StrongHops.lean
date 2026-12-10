import Submission.TailForest
import Submission.ActivePaths

/-!
# Strong hops from a finite rectangle of rich paths

A complete rectangle `X × Y` of rich `j`-links can supply not only one chosen
link but a new family of endpoints, each `k`-rich to **every** parent in `X`.
We place a finite forest with `B+1` private tails at each designated end. For
any later taboo of size `B`, one whole tail survives after its start. Only one
rich `j`-link then needs to be chosen, with that tail reserved.

`StrongHopRectangle.of_pathEnds` accepts the cross-multiplied reservoir bound
in a prescribed `Γ_{j-1}(v)`. The forest, star and singleton conclusions live
in the original graph. The pairwise `Rich` statements do not require all
completed paths, over all choices of parents and ends, to coexist.
-/

namespace Erdos571.SP
open SimpleGraph Finset Function

variable {V W : Type*} {G : SimpleGraph V}

theorem Rich.mono_budget {j n B : ℕ} {x y : V} (h : Rich G j n x y) (hB : B ≤ n) :
    Rich G j B x y := fun S hS => h S (hS.trans hB)

/-- The physical shore of a rich endpoint is forced by the exact link length,
regardless of the amplitude. -/
theorem Rich.color_finish {k B : ℕ} {x y : V} (h : Rich G k B x y) (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) : c y = if Even k then c x else !(c x) := by
  obtain ⟨p, hx, hy, _⟩ := h ∅ (by simp)
  have e : c p.finish = if Even k then c p.start else !(c p.start) := p.color_at c hc (Fin.last k)
  simpa only [hx, hy] using e

/-- A taboo of size `B` cannot hit all `B+1` pairwise disjoint finite sets.
This also covers empty sets and an infinite ambient type. -/
private theorem exists_tail_disjoint {B : ℕ} (T : Fin (B+1) → Finset V)
    (hsep : ∀ ⦃i l⦄, i ≠ l → Disjoint (T i) (T l)) (S : Finset V) (hS : S.card ≤ B) :
    ∃ i, Disjoint (T i) S := by
  classical
  by_contra! h
  choose x hx hxS using fun i => not_disjoint_iff.mp (h i)
  let f (i : Fin (B+1)) : S := ⟨x i, hxS i⟩
  have hinj : Injective f := by
    intro i l he
    by_contra hne
    have he' : x i = x l := congrArg Subtype.val he
    exact disjoint_left.mp (hsep hne) (hx i) (he' ▸ hx l)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- A fan of separate `r`-tails with rich tips gives richness at its common
start, with ordered ends `a,z`. The assumption excluding `a` is on the whole
tail, including its start. Nothing requires `a` or `z` to avoid the later
taboo; only the interior of a `Rich` link has to avoid it. -/
theorem rich_of_separated_tails {r j n B : ℕ} {a z : V} (p : Fin (B+1) → Path G r)
    (start : ∀ i, (p i).start = z)
    (sep : ∀ ⦃i l⦄, i ≠ l → Disjoint (p i).afterStart (p l).afterStart)
    (away : ∀ i, a ∉ (p i).vertices) (tips : ∀ i, Rich G j n a (p i).finish)
    (budget : B + r + 1 ≤ n) : Rich G (r+j) B a z := by
  classical
  cases r with
  | zero =>
    rw [Nat.zero_add, ← start 0]
    exact (tips 0).mono_budget (by omega)
  | succ r =>
    apply Rich.symm
    intro S hS
    obtain ⟨i, hi⟩ := exists_tail_disjoint (fun i => (p i).afterStart) sep S hS
    have hsize : (S ∪ (p i).vertices).card ≤ n :=
      (card_union_le ..).trans (by rw [Path.card_vertices]; omega)
    obtain ⟨q, hq, ha, hf⟩ := (tips i).symm _ hsize
    have hd : Disjoint (p i).vertices q.afterStart := by
      refine disjoint_left.mpr ?_
      intro v hv hv'
      rcases Path.eq_finish_or_inside hv' with he | hinside
      · exact away i ((he.trans ha) ▸ hv)
      · exact disjoint_left.mp hf.disjoint_inside hinside (mem_union_right _ hv)
    let L := (p i).append q hq.symm hd
    refine ⟨L, (Path.append_start ..).trans (start i), (Path.append_finish ..).trans ha, ?_⟩
    intro t ht ht'
    obtain hp | hq' := Path.inside_append_left _ _ _ _ ((L.mem_inside _).mpr ⟨t, ht, ht', rfl⟩)
    · exact disjoint_left.mp hi hp
    · exact fun hv => disjoint_left.mp hf.disjoint_inside hq' (mem_union_left _ hv)

section Rectangle
variable [Fintype V] [DecidableRel G.Adj]

/-- Purely finite input for a hop. `n` is the input richness amplitude (not the
number of host vertices). The reservoir occupies at least a `1/C` proportion
of the degree scale; only its cardinal upper bound is needed after extraction. -/
structure StrongHopRectangle (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (b : Bool)
    (j n Δ C : ℕ) (X Y : Finset V) : Prop where
  proper : ∀ u v, G.Adj u v → c u ≠ c v
  two_le : 2 ≤ j
  deg_le : G.maxDegree ≤ Δ
  degree_pos : 0 < Δ
  cost_pos : 0 < C
  nonempty : X.Nonempty
  parent_color : ∀ a ∈ X, c a = b
  upper : Y.card ≤ Δ^(j-1)
  proportion : Δ^(j-1) ≤ C * Y.card
  rich : ∀ a ∈ X, ∀ y ∈ Y, Rich G j n a y

namespace StrongHopRectangle
variable {c : V → Bool} {b : Bool} {j n Δ C : ℕ} {X Y : Finset V}

/-- Construct the rectangle directly from a reservoir in `Γ_{j-1}(v)`.
The vertex `v` need not belong to `X` or avoid the eventual taboo. -/
theorem of_pathEnds {v : V} (hcol : ∀ u v, G.Adj u v → c u ≠ c v) (hj : 2 ≤ j)
    (hΔ : G.maxDegree ≤ Δ) (hΔpos : 0 < Δ) (hC : 0 < C) (hX : X.Nonempty)
    (hb : ∀ a ∈ X, c a = b) (hY : Y ⊆ pathEnds G (j-1) v) (hprop : Δ^(j-1) ≤ C * Y.card)
    (hrich : ∀ a ∈ X, ∀ y ∈ Y, Rich G j n a y) : StrongHopRectangle G c b j n Δ C X Y :=
  ⟨hcol, hj, hΔ, hΔpos, hC, hX, hb, (card_le_card hY).trans (card_pathEnds_le_of_maxDegree hΔ _ _),
    hprop, hrich⟩

variable (R : StrongHopRectangle G c b j n Δ C X Y)
include R

open scoped Classical in
/-- The tail placement before completing any rich links. Both base and tails
avoid `D ∪ X`, and the reciprocal-proportion bound uses only natural numbers.
Any member `x` of the complete rectangle can supply this soup. -/
theorem embed_tailForest {E : Type*} [Finite W] [Finite E] (x : V) (hx : x ∈ X) (D : Finset V)
    (F : SimpleGraph W) (hF : F.IsAcyclic) (src : E → W) (r : ℕ) (col : W → Bool)
    (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v)
    (hmass : 2 * (Nat.card W + Nat.card E * r + D.card + X.card) * C < n) :
    Nonempty (TailEmbedding G F src r col Y (pathEnds G (j-1) x) (D ∪ X)) := by
  classical
  have hG : G.IsBipartite := ⟨Coloring.mk (fun v => finTwoEquiv.symm (c v))
    (fun h he => R.proper _ _ h (finTwoEquiv.symm.injective he))⟩
  have hCr : 0 < (C : ℝ) := by exact_mod_cast R.cost_pos
  have prop : 1/(C : ℝ) * ((Δ^(j-1) : ℕ) : ℝ) ≤ Y.card := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hCr, mul_comm]
    exact_mod_cast R.proportion
  have hb : 2 * (Nat.card W + Nat.card E * r + (D ∪ X).card) * C < n := by
    apply lt_of_le_of_lt _ hmass
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    have := card_union_le D X
    omega
  have mass : (2 : ℝ) * (Nat.card W + Nat.card E * r + (D ∪ X).card) < n * (1/(C : ℝ)) := by
    rw [← mul_div_assoc, mul_one, lt_div_iff₀ hCr]
    exact_mod_cast hb
  exact exists_tailForest_embedding_of_rich_of_proportion hG (D ∪ X) R.two_le R.deg_le (R.rich x hx)
    (Nat.pow_pos R.degree_pos (n := j-1)) R.upper le_rfl prop mass F hF src col hc

/-- Embed a finite forest avoiding every parent and the given taboo. Only
roles in `A` need private tails; each of those roles is `k`-rich to every
parent, at the specified **output** cutoff `B`. Colors `col` name the two
soup shores, while `c` is the original physical host coloring. -/
theorem forest [Finite W] {k B : ℕ} (D : Finset V) (F : SimpleGraph W) (hF : F.IsAcyclic)
    (A : Finset W) (col : W → Bool) (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v)
    (hjk : j ≤ k) (hends : ∀ w ∈ A, col w = (if Even (k-j) then true else false))
    (hmass : 2 * (Nat.card W + A.card * (B+1) * (k-j) + D.card + X.card) * C < n)
    (havoid : B + (k-j) + 1 ≤ n) :
    ∃ f : W ↪ V, (∀ ⦃u v⦄, F.Adj u v → G.Adj (f u) (f v)) ∧ (∀ w, f w ∉ D) ∧
      (∀ w, f w ∉ X) ∧ (∀ w ∈ A, c (f w) = (if Even k then b else !b)) ∧
      ∀ a ∈ X, ∀ w ∈ A, Rich G k B a (f w) := by
  classical
  obtain ⟨x, hx⟩ := R.nonempty
  let r := k-j
  let E := ↥A × Fin (B+1)
  let src (e : E) : W := e.1.val
  have hE : Nat.card E = A.card * (B+1) := by
    simp only [E, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨T⟩ := R.embed_tailForest x hx D F hF src r col hc (by simpa only [hE] using hmass)
  have links (a : V) (ha : a ∈ X) (w : W) (hw : w ∈ A) : Rich G k B a (T.base w) := by
    let e (i : Fin (B+1)) : E := (⟨w, hw⟩, i)
    have h : Rich G (r+j) B a (T.base w) := by
      apply rich_of_separated_tails (fun i => T.prefixSystem.tail (e i))
      · intro i; exact T.prefixSystem.start _
      · intro i l hil
        exact T.prefixSystem.afterStart_sep (fun he => hil (congrArg Prod.snd he))
      · intro i hi
        obtain ⟨t, he⟩ := (Path.mem_vertices ..).mp hi
        exact T.prefix_avoids _ t (he ▸ mem_union_right D ha)
      · intro i; exact R.rich a ha _ (T.tip_mem_true (e i) (hends w hw))
      · exact havoid
    simpa only [show r+j = k by dsimp [r]; omega] using h
  refine ⟨T.base, fun {_ _} h => T.base_adj h, fun w hw => T.base_avoids w (mem_union_left _ hw),
    fun w hw => T.base_avoids w (mem_union_right _ hw), ?_, links⟩
  intro w hw
  simpa only [R.parent_color x hx] using (links x hx w hw).color_finish c R.proper

/-- A fresh common anchor with exactly `N` ordered, distinct leaves. The
anchor and all leaves avoid both taboos. Each leaf is `k`-rich to every
parent; adjacency also ensures no leaf equals the anchor. -/
theorem star {k B : ℕ} (D : Finset V) (N : ℕ) (hjk : j ≤ k)
    (hmass : 2 * (N+1 + N * (B+1) * (k-j) + D.card + X.card) * C < n)
    (havoid : B + (k-j) + 1 ≤ n) :
    ∃ (w' : V) (leaf : Fin N ↪ V), w' ∉ D ∧ w' ∉ X ∧ (∀ i, G.Adj w' (leaf i)) ∧
      (∀ i, leaf i ∉ D) ∧ (∀ i, leaf i ∉ X) ∧
      (∀ i, c (leaf i) = (if Even k then b else !b)) ∧ ∀ a ∈ X, ∀ i, Rich G k B a (leaf i) := by
  let A := univ.map (Fin.succEmb N)
  let col := TailForest.starColor (0 : Fin (N+1)) (if Even (k-j) then true else false)
  have hA : A.card = N := by simp [A]
  have hi (i : Fin N) : i.succ ∈ A := mem_map_of_mem _ (mem_univ i)
  have hends (u : Fin (N+1)) (hu : u ∈ A) : col u = (if Even (k-j) then true else false) := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hu
    exact TailForest.starColor_leaf _ i.succ_ne_zero
  obtain ⟨f, hedge, hD, hX, hcolor, links⟩ := R.forest D (starGraph (0 : Fin (N+1)))
    (isAcyclic_starGraph _) A col (TailForest.starColor_proper ..) hjk hends
    (by simpa only [hA, Nat.card_fin] using hmass) havoid
  exact ⟨f 0, (Fin.succEmb N).trans f, hD _, hX _,
    fun i => hedge (starGraph_adj_center_iff.mpr i.succ_ne_zero.symm), fun i => hD _, fun i => hX _,
    fun i => hcolor _ (hi i), fun a ha i => links a ha _ (hi i)⟩

/-- Finset form of `star`, for use as a new reservoir of leaves in the
original neighborhood. This is the same placement, not a second selection. -/
theorem star_finset {k B : ℕ} (D : Finset V) (N : ℕ) (hjk : j ≤ k)
    (hmass : 2 * (N+1 + N * (B+1) * (k-j) + D.card + X.card) * C < n)
    (havoid : B + (k-j) + 1 ≤ n) :
    ∃ (w' : V) (L : Finset V), w' ∉ D ∧ w' ∉ X ∧ L.card = N ∧ L ⊆ G.neighborFinset w' ∧
      Disjoint L D ∧ Disjoint L X ∧ (∀ z ∈ L, c z = (if Even k then b else !b)) ∧
      ∀ a ∈ X, ∀ z ∈ L, Rich G k B a z := by
  obtain ⟨w', leaf, hwD, hwX, hedge, hD, hX, hcolor, links⟩ := R.star D N hjk hmass havoid
  let L := univ.map leaf
  have onL {P : V → Prop} (h : ∀ i, P (leaf i)) : ∀ z ∈ L, P z := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    exact h i
  exact ⟨w', L, hwD, hwX, by simp [L], fun z hz => (G.mem_neighborFinset w' z).mpr (onL (P := G.Adj w') hedge z hz),
    disjoint_left.mpr (fun {z} => onL (P := (· ∉ D)) hD z),
    disjoint_left.mpr (fun {z} => onL (P := (· ∉ X)) hX z),
    onL hcolor, fun a ha => onL (links a ha)⟩

/-- A single fresh terminal; no artificial anchor, or budget for one, is needed. -/
theorem singleton {k B : ℕ} (D : Finset V) (hjk : j ≤ k)
    (hmass : 2 * (1 + (B+1) * (k-j) + D.card + X.card) * C < n)
    (havoid : B + (k-j) + 1 ≤ n) :
    ∃ z : V, z ∉ D ∧ z ∉ X ∧ c z = (if Even k then b else !b) ∧ ∀ a ∈ X, Rich G k B a z := by
  let col (_ : Fin 1) := if Even (k-j) then true else false
  obtain ⟨f, _, hD, hX, hcolor, links⟩ := R.forest D (⊥ : SimpleGraph (Fin 1)) isAcyclic_bot
    univ col (fun {_ _} h => h.elim) hjk (fun _ _ => rfl)
    (by simpa only [Nat.card_fin, card_univ, Fintype.card_fin, one_mul] using hmass) havoid
  exact ⟨f 0, hD _, hX _, hcolor _ (mem_univ _), fun a ha => links a ha _ (mem_univ _)⟩

end StrongHopRectangle
end Rectangle
end Erdos571.SP
