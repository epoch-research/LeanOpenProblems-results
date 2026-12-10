import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic

/-!
# Apex path extraction

Write `m = k - 1`: a tuple has the order `a,u,z₀,…,zₘ₋₁,v,b`, so that the
path from `u` to `v` has `m+1 = k` edges. All counts are of *ordered* tuples.
The input is an arbitrary finite family of good paths; no assertion that paths
failing a lightness condition are negligible is needed here.

* `exists_anchors`, `exists_role_coloring` and `greedy_packing` are independent
  finitary counting lemmas.
* `exists_extraction` uses just per-anchor bounds `FiberBounds`. Alternatively
  `exists_extraction_of_lightSlices` gets these by splitting at a private vertex.
* `exists_graph_of_lightSlices` gives the integral count;
  `exists_dense_graph` gives the normalized `d^(k+2)/n` bound.
* For an `Extraction X`, `X.lift` sends each shadow edge to its ordered tuple.
  `X.exists_routing_of_connected` upgrades an unoriented copy of a connected
  bipartite graph to a global injection of the apices, tips and private vertices.
  `Routing.chain_on` supplies edge preservation for an external graph template.
-/

namespace Erdos571.ApexCount

open Finset SimpleGraph Function
open Fintype (card)
open scoped BigOperators Sym2

variable {V : Type*} {m : ℕ}

/-- The coordinates of a path of `m+3` edges, including both apices. -/
abbrev Pos (m : ℕ) := Fin (m + 4)

/-- The order of the vertices is `a,u, (m private interiors), v,b`. -/
abbrev Tuple (m : ℕ) (V : Type*) := Pos m → V

def firstPos (m : ℕ) : Pos m := ⟨0, by omega⟩
def leftPos (m : ℕ) : Pos m := ⟨1, by omega⟩
def midPos (i : Fin m) : Pos m := ⟨i.val + 2, by omega⟩
def rightPos (m : ℕ) : Pos m := ⟨m + 2, by omega⟩
def lastPos (m : ℕ) : Pos m := ⟨m + 3, by omega⟩

def ends (p : Tuple m V) : V × V := (p (firstPos m), p (lastPos m))
def tips (p : Tuple m V) : V × V := (p (leftPos m), p (rightPos m))

/-- An injective tuple with all the specified consecutive adjacencies. -/
structure IsPath (G : SimpleGraph V) (p : Tuple m V) : Prop where
  injective : Injective p
  chain (i : Fin (m + 3)) : G.Adj (p i.castSucc) (p i.succ)

theorem IsPath.left_adj {G : SimpleGraph V} {p : Tuple m V} (hp : IsPath G p) :
    G.Adj (p (firstPos m)) (p (leftPos m)) := hp.chain ⟨0, by omega⟩

theorem IsPath.right_adj {G : SimpleGraph V} {p : Tuple m V} (hp : IsPath G p) :
    G.Adj (p (lastPos m)) (p (rightPos m)) := (hp.chain ⟨m + 2, by omega⟩).symm

/-- A fibre within a finset (with no decidability assumptions in its interface). -/
noncomputable def fiber {A B : Type*} (S : Finset A) (f : A → B) (y : B) : Finset A := by
  classical exact S.filter (fun x ↦ f x = y)

@[simp] theorem mem_fiber {A B : Type*} {S : Finset A} {f : A → B} {x : A} {y : B} :
    x ∈ fiber S f y ↔ x ∈ S ∧ f x = y := by classical simp [fiber]

theorem fiber_subset {A B : Type*} (S : Finset A) (f : A → B) (y : B) : fiber S f y ⊆ S :=
  fun _ hx ↦ (mem_fiber.mp hx).1

theorem fiber_mono {A B : Type*} {S T : Finset A} (h : S ⊆ T) (f : A → B) (y : B) :
    fiber S f y ⊆ fiber T f y := fun _ hx ↦ by simpa using (mem_fiber.mp hx).imp_left (@h _)

/-- Exact pigeonhole inequality, without a floor or a rounding loss. The chosen
fibre is nonempty even without a `Nonempty B` instance. -/
theorem exists_large_fiber {A B : Type*} [Fintype B] (S : Finset A) (f : A → B)
    (hS : S.Nonempty) : ∃ y, (fiber S f y).Nonempty ∧ S.card ≤ card B * (fiber S f y).card := by
  classical
  obtain ⟨y, hy, hmax⟩ := exists_max_image (S.image f) (fun y ↦ (fiber S f y).card)
    (hS.image f)
  obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
  refine ⟨y, ⟨x, mem_fiber.mpr ⟨hx, hxy⟩⟩, ?_⟩
  calc
    S.card ≤ (fiber S f y).card * (S.image f).card :=
      card_le_mul_card_image S _ (fun z hz ↦ hmax z hz)
    _ ≤ (fiber S f y).card * card B := Nat.mul_le_mul_left _ (card_le_univ _)
    _ = _ := Nat.mul_comm _ _

/-- Fix a distinct pair of anchors, losing at most `n²` in the path count. -/
theorem exists_anchors [Fintype V] {P : Finset (Tuple m V)} (hne : P.Nonempty)
    (hinj : ∀ p ∈ P, Injective p) :
    ∃ a b : V, a ≠ b ∧ (fiber P ends (a,b)).Nonempty ∧
      P.card ≤ card V ^ 2 * (fiber P ends (a,b)).card := by
  obtain ⟨⟨a,b⟩, h, hcard⟩ := exists_large_fiber P ends hne
  obtain ⟨p, hp⟩ := h
  obtain ⟨hp', hends⟩ := mem_fiber.mp hp
  refine ⟨a, b, ?_, ⟨p, hp⟩, by simpa [Fintype.card_prod, sq] using hcard⟩
  intro hab
  have hh := hinj p hp' (((congrArg Prod.fst hends).trans hab).trans (congrArg Prod.snd hends).symm)
  have := congrArg Fin.val hh
  simp [firstPos, lastPos] at this

section Color

variable {A I C : Type*} [Fintype V] [Fintype I] [Fintype C]

open Classical in
/-- On an injective tuple, imposing prescribed colors costs at most `|C|^|I|`.
To see this without any division, store the old colors of the overwritten vertices. -/
private theorem coloring_fiber_bound (p : I → V) (hp : Injective p) (role : I → C) :
    card (V → C) ≤ card (I → C) * (fiber univ (fun c : V → C ↦ c ∘ p) role).card := by
  classical
  let code (c : V → C) := (c ∘ p, Function.extend p role c)
  have h := card_le_card_of_injOn (s := (univ : Finset (V → C)))
    (t := (univ : Finset (I → C)) ×ˢ (fiber univ (fun c : V → C ↦ c ∘ p) role)) code
    (by
      intro c _
      exact mem_product.mpr ⟨mem_univ _, mem_fiber.mpr ⟨mem_univ _, funext (fun i ↦ hp.extend_apply role c i)⟩⟩)
    (by
      intro c _ d _ h
      funext v
      by_cases hv : ∃ i, p i = v
      · obtain ⟨i, rfl⟩ := hv
        exact congrFun (congrArg Prod.fst h) i
      · simpa only [code, Function.extend_apply' _ _ _ hv] using congrFun (congrArg Prod.snd h) v)
  simpa only [card_product, card_univ] using h

/-- Finite random coloring for *any* family of injective tuples. There is one
coloring realizing all prescribed roles on at least a `1/|C|^|I|` fraction of
the family. No independence between tuples is required. -/
theorem exists_role_coloring [Nonempty C] (S : Finset A) (tuple : A → I → V)
    (hinj : ∀ x ∈ S, Injective (tuple x)) (role : I → C) :
    ∃ c : V → C, S.card ≤ card C ^ card I * (fiber S (fun x ↦ c ∘ tuple x) role).card := by
  classical
  let colors : Finset (V → C) := univ
  let fits (x : A) (c : V → C) := c ∘ tuple x = role
  obtain ⟨c, _, hmax⟩ := exists_max_image colors (fun c ↦ (S.bipartiteBelow fits c).card)
    univ_nonempty
  refine ⟨c, ?_⟩
  have hdouble := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := colors) fits
  have htotal : colors.card * S.card ≤ colors.card * (card (I → C) * (S.bipartiteBelow fits c).card) := calc
    colors.card * S.card = ∑ _x ∈ S, colors.card := by simp [mul_comm]
    _ ≤ ∑ x ∈ S, card (I → C) * (colors.bipartiteAbove fits x).card :=
      sum_le_sum (fun x hx ↦ by
        simpa only [colors, card_univ, fiber, bipartiteAbove, fits] using
          coloring_fiber_bound _ (hinj x hx) role)
    _ = card (I → C) * ∑ b ∈ colors, (S.bipartiteBelow fits b).card := by rw [← hdouble, mul_sum]
    _ ≤ card (I → C) * ∑ _b ∈ colors, (S.bipartiteBelow fits c).card :=
      Nat.mul_le_mul_left _ (sum_le_sum hmax)
    _ = _ := by simp [Nat.mul_left_comm]
  have hpos : 0 < colors.card := card_pos.mpr univ_nonempty
  simpa only [Fintype.card_fun, bipartiteBelow, fits, fiber] using Nat.le_of_mul_le_mul_left htotal hpos

end Color

/-- Greedy packing with a bounded *closed* conflict neighbourhood. At each
step, keep one object and delete everything conflicting with it, including itself. -/
theorem greedy_packing {A : Type*} (r : A → A → Prop) [DecidableRel r]
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y → r y x) (D : ℕ) (S : Finset A)
    (hdeg : ∀ x ∈ S, (S.filter (r x)).card ≤ D) :
    ∃ T ⊆ S, (T : Set A).Pairwise (fun x y ↦ ¬ r x y) ∧ S.card ≤ D * T.card := by
  classical
  induction S using Finset.strongInductionOn with | _ S ih
  obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · exact ⟨∅, Subset.rfl, by simp, by simp⟩
  let R := S.filter (fun y ↦ ¬r x y)
  have hR : R ⊂ S := filter_ssubset.mpr ⟨x, hx, not_not_intro (hrefl x)⟩
  obtain ⟨T, hT, hind, hcard⟩ := ih R hR (fun y hy ↦
    (card_le_card (filter_subset_filter (r y) hR.le)).trans (hdeg y (hR.le hy)))
  have havoid {y} (hy : y ∈ T) : ¬r x y := (mem_filter.mp (hT hy)).2
  have hxT : x ∉ T := fun h ↦ havoid h (hrefl x)
  refine ⟨insert x T, insert_subset hx (hT.trans hR.le), ?_, ?_⟩
  · rw [coe_insert, Set.pairwise_insert_of_notMem hxT]
    exact ⟨hind, fun y hy ↦ ⟨havoid hy, fun h ↦ havoid hy (hsymm h)⟩⟩
  · rw [card_insert_of_notMem hxT, Nat.mul_succ]
    have hsplit := card_filter_add_card_filter_not (s := S) (p := r x)
    change (S.filter (r x)).card + R.card = S.card at hsplit
    have := hdeg x hx
    omega

/-- Pair fibres and one-position interior fibres, *after fixing the anchors*.
These are bounds on paths, not on vertices of the host. -/
structure FiberBounds (Q : Finset (Tuple m V)) (B C : ℕ) : Prop where
  pair (xy : V × V) : (fiber Q tips xy).card ≤ B
  middle (i : Fin m) (z : V) : (fiber Q (fun p ↦ p (midPos i)) z).card ≤ C

/-- Two tuples compete for the same tip-pair or for a vertex in the same private
position. After role separation, different positions cannot share a vertex. -/
def Conflict (p q : Tuple m V) : Prop := tips q = tips p ∨ ∃ i : Fin m, q (midPos i) = p (midPos i)

open Classical in
private theorem card_conflicts_le {Q S : Finset (Tuple m V)} (hS : S ⊆ Q) {B C : ℕ}
    (hb : FiberBounds Q B C) (p : Tuple m V) : (S.filter (Conflict p)).card ≤ B + m*C := by
  let hit (i : Fin m) := fiber Q (fun q ↦ q (midPos i)) (p (midPos i))
  have hs : S.filter (Conflict p) ⊆ fiber Q tips (tips p) ∪ univ.biUnion hit := by
    intro q hq
    obtain ⟨hq, hconf⟩ := mem_filter.mp hq
    rcases hconf with he | ⟨i, hi⟩
    · exact mem_union_left _ (mem_fiber.mpr ⟨hS hq, he⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_fiber.mpr ⟨hS hq, hi⟩⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (hb.pair _) ?_))
  simpa using card_biUnion_le_card_mul univ hit C (fun i _ ↦ hb.middle i _)

/-- One color per coordinate. The `middle_injective` field is joint injectivity
on *path × interior index*, not just within one path. -/
structure Packing (Q : Finset (Tuple m V)) where
  paths : Finset (Tuple m V)
  subset : paths ⊆ Q
  color : V → Pos m
  colored : ∀ p ∈ paths, ∀ j, color (p j) = j
  tips_injective : (paths : Set (Tuple m V)).InjOn tips
  middle_injective : Injective (fun s : paths × Fin m ↦ s.1.val (midPos s.2))

/-- Total multiplicative loss after fixing the anchors. -/
def loss (m B C : ℕ) : ℕ := (m+4)^(m+4) * (B + m*C)

/-- From bounded fibres, pack a constant fraction of a fixed-anchor family. -/
theorem exists_packing [Fintype V] (Q : Finset (Tuple m V)) (hinj : ∀ p ∈ Q, Injective p)
    {B C : ℕ} (hb : FiberBounds Q B C) :
    ∃ X : Packing Q, Q.card ≤ loss m B C * X.paths.card := by
  classical
  obtain ⟨c, hc⟩ := exists_role_coloring Q id hinj (id : Pos m → Pos m)
  let S := fiber Q (fun p ↦ c ∘ p) id
  have hcol {p : Tuple m V} (hp : p ∈ S) (j : Pos m) : c (p j) = j :=
    congrFun (mem_fiber.mp hp).2 j
  have hSQ : S ⊆ Q := fiber_subset ..
  obtain ⟨T, hTS, hT, hcard⟩ := greedy_packing (Conflict (V := V) (m := m))
    (fun _ ↦ Or.inl rfl) (by
      rintro p q (h | ⟨i, h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, h.symm⟩) _ S (fun p _ ↦ card_conflicts_le hSQ hb p)
  have hsep {p q : Tuple m V} (hp : p ∈ T) (hq : q ∈ T) {i j} (he : p i = q j) : i = j :=
    (hcol (hTS hp) i).symm.trans ((congrArg c he).trans (hcol (hTS hq) j))
  refine ⟨⟨T, hTS.trans hSQ, c, fun p hp j ↦ hcol (hTS hp) j, ?_, ?_⟩, ?_⟩
  · intro p hp q hq he
    by_contra hn
    exact hT hp hq hn (Or.inl he.symm)
  · rintro ⟨⟨p,hp⟩,i⟩ ⟨⟨q,hq⟩,j⟩ he
    change p (midPos i) = q (midPos j) at he
    have hij : i = j := Fin.ext (Nat.add_right_cancel (congrArg Fin.val (hsep hp hq he)))
    subst j
    have hpq : p = q := by
      by_contra hn
      exact hT hp hq hn (Or.inr ⟨i, he.symm⟩)
    subst q
    rfl
  · change Q.card ≤ loss m B C * T.card
    have h₁ : Q.card ≤ (m+4)^(m+4) * S.card := by simpa [Pos, S] using hc
    exact h₁.trans (by simpa only [loss, Nat.mul_assoc] using Nat.mul_le_mul_left ((m+4)^(m+4)) hcard)

/-- A common-anchor packing of actual paths. The nonempty field ensures the two
anchors and their colors are determined even when there are no private positions. -/
structure Extraction (G : SimpleGraph V) (P : Finset (Tuple m V)) (a b : V)
    extends Packing (fiber P ends (a,b)) where
  nonempty : paths.Nonempty
  isPath : ∀ p ∈ paths, IsPath G p

/-- Anchor averaging followed by the independent role-coloring and packing steps.
The exact inequality is `|P| ≤ n² · loss · |selected|`. -/
theorem exists_extraction [Fintype V] {G : SimpleGraph V} {P : Finset (Tuple m V)}
    (hne : P.Nonempty) (hg : ∀ p ∈ P, IsPath G p) {B C : ℕ}
    (hb : ∀ a b, a ≠ b → FiberBounds (fiber P ends (a,b)) B C) :
    ∃ a b : V, ∃ X : Extraction G P a b,
      P.card ≤ card V ^ 2 * loss m B C * X.paths.card := by
  obtain ⟨a,b,hab,ha,hsize⟩ := exists_anchors hne (fun p hp ↦ (hg p hp).injective)
  obtain ⟨q, hq⟩ := exists_packing (fiber P ends (a,b))
    (fun p hp ↦ (hg p (mem_fiber.mp hp).1).injective) (hb a b hab)
  have hn : q.paths.Nonempty := by
    by_contra! he
    simp [he, ha.ne_empty] at hq
  refine ⟨a, b, ⟨q, hn, fun p hp ↦ hg p (mem_fiber.mp (q.subset hp)).1⟩, ?_⟩
  exact hsize.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (card V ^ 2) hq)

section Slices

/-- The ordered consecutive slice of `l` edges starting at index `s`. -/
def slice (s l : ℕ) (hs : s+l < m+4) (p : Tuple m V) (j : Fin (l+1)) : V :=
  p ⟨s + j.val, by omega⟩

def sliceEnds (s l : ℕ) (hs : s+l < m+4) (p : Tuple m V) : V × V :=
  (p ⟨s, by omega⟩, p ⟨s+l, hs⟩)

/-- Distinct slices, *not* the number of extensions of slices to full paths. -/
noncomputable def slices (P : Finset (Tuple m V)) (s l : ℕ) (hs : s+l < m+4) (xy : V × V) :
    Finset (Fin (l+1) → V) := by
  classical exact (fiber P (sliceEnds s l hs) xy).image (slice s l hs)

theorem slice_mem {P : Finset (Tuple m V)} {p : Tuple m V} (hp : p ∈ P) (s l : ℕ)
    (hs : s+l < m+4) {xy : V × V} (he : sliceEnds s l hs p = xy) :
    slice s l hs p ∈ slices P s l hs xy := by
  classical exact mem_image_of_mem _ (mem_fiber.mpr ⟨hp, he⟩)

theorem slices_mono {P Q : Finset (Tuple m V)} (h : P ⊆ Q) (s l : ℕ) (hs : s+l < m+4)
    (xy : V × V) : slices P s l hs xy ⊆ slices Q s l hs xy := by
  classical exact image_mono _ (fiber_mono h _ _)

theorem card_slices_le (P : Finset (Tuple m V)) (s l : ℕ) (hs : s+l < m+4) (xy : V × V) :
    (slices P s l hs xy).card ≤ P.card := by
  classical exact card_image_le.trans (card_le_card (fiber_subset P _ _))

private theorem eq_on_slice {p q : Tuple m V} {s l : ℕ} {hs : s+l < m+4}
    (he : slice s l hs p = slice s l hs q) (j : Pos m) (h₁ : s ≤ j.val) (h₂ : j.val ≤ s+l) :
    p j = q j := by
  have e : (⟨s + (j.val-s), by omega⟩ : Pos m) = j := Fin.ext (by change s + (j.val-s) = j.val; omega)
  simpa only [slice, e] using congrFun he ⟨j.val - s, by omega⟩

/-- A lightness hypothesis *only on the supplied paths*, for lengths `2..k`.
It holds, for example, if each of these slices belongs to a bounded family of
allowed walks for its length and endpoints. The families need not bound walks
at endpoint pairs that occur on no supplied path. -/
def LightSlices (P : Finset (Tuple m V)) (L : ℕ) : Prop :=
  ∀ s l (hs : s+l < m+4), 2 ≤ l → l ≤ m+1 → ∀ xy, (slices P s l hs xy).card ≤ L

theorem LightSlices.mono {P Q : Finset (Tuple m V)} {L : ℕ} (h : LightSlices P L) (hQ : Q ⊆ P) :
    LightSlices Q L := fun s l hs h₂ hk xy ↦ (card_le_card (slices_mono hQ ..)).trans (h s l hs h₂ hk xy)

/-- Bridge from usual endpoint-indexed families of allowed subpaths. The size
bound on an allowed family is needed only when a supplied path uses that fibre. -/
theorem lightSlices_of_allowed {P : Finset (Tuple m V)} {L : ℕ}
    (allowed : (l : ℕ) → V × V → Finset (Fin (l+1) → V))
    (h : ∀ p ∈ P, ∀ s l (hs : s+l < m+4), 2 ≤ l → l ≤ m+1 →
      slice s l hs p ∈ allowed l (sliceEnds s l hs p) ∧ (allowed l (sliceEnds s l hs p)).card ≤ L) :
    LightSlices P L := by
  classical
  intro s l hs h₂ hk xy
  let T := fiber P (sliceEnds s l hs) xy
  change (T.image _).card ≤ L
  obtain he | ⟨p, hp⟩ := T.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨hp', hxy⟩ := mem_fiber.mp hp
  refine (card_le_card (t := allowed l xy) ?_).trans (hxy ▸ (h p hp' s l hs h₂ hk).2)
  rintro _ hmem
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hmem
  obtain ⟨hq', hxy'⟩ := mem_fiber.mp hq
  exact hxy' ▸ (h q hq' s l hs h₂ hk).1

/-- A one-edge tuple has no choices once its endpoints are specified. -/
theorem card_slices_one_le (P : Finset (Tuple m V)) (s : ℕ) (hs : s+1 < m+4) (xy : V × V) :
    (slices P s 1 hs xy).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro f hf g hg
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hg
  have he := (mem_fiber.mp hp).2.trans (mem_fiber.mp hq).2.symm
  funext j
  fin_cases j
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

/-- For fixed anchors, the middle slice determines a path with prescribed tips. -/
theorem card_pair_fiber_le_slices {Q : Finset (Tuple m V)} {a b : V}
    (hQ : ∀ p ∈ Q, ends p = (a,b)) (xy : V × V) :
    (fiber Q tips xy).card ≤ (slices Q 1 (m+1) (by omega) xy).card := by
  apply card_le_card_of_injOn (slice 1 (m+1) (by omega))
  · intro p hp
    obtain ⟨hp, hxy⟩ := mem_fiber.mp hp
    apply slice_mem hp
    simpa [sliceEnds, tips, leftPos, rightPos, Nat.add_comm 1] using hxy
  · intro p hp q hq he
    have ha := (hQ p (mem_fiber.mp hp).1).trans (hQ q (mem_fiber.mp hq).1).symm
    funext j
    by_cases h₁ : j.val = 0
    · have hj : j = firstPos m := Fin.ext h₁
      rw [hj]; exact congrArg Prod.fst ha
    by_cases h₂ : j.val = m+3
    · have hj : j = lastPos m := Fin.ext h₂
      rw [hj]; exact congrArg Prod.snd ha
    exact eq_on_slice he j (by omega) (by have := j.isLt; unfold Pos at j; omega)

/-- At a specified private position, splitting a path at `z` injects its fibre
into the product of prefix and suffix families. Neither family counts extensions. -/
theorem card_middle_fiber_le_slices {Q : Finset (Tuple m V)} {a b : V}
    (hQ : ∀ p ∈ Q, ends p = (a,b)) (i : Fin m) (z : V) :
    (fiber Q (fun p ↦ p (midPos i)) z).card ≤
      (slices Q 0 (i.val+2) (by omega) (a,z)).card *
      (slices Q (i.val+2) (m+1-i.val) (by omega) (z,b)).card := by
  classical
  let pre := slice (V := V) (m := m) 0 (i.val+2) (by omega)
  let suf := slice (V := V) (m := m) (i.val+2) (m+1-i.val) (by omega)
  rw [← card_product]
  apply card_le_card_of_injOn (fun p ↦ (pre p, suf p))
  · intro p hp
    obtain ⟨hp, hz⟩ := mem_fiber.mp hp
    have ha : p (firstPos m) = a := congrArg Prod.fst (hQ p hp)
    have hb : p (lastPos m) = b := congrArg Prod.snd (hQ p hp)
    have hl : i.val + 2 + (m + 1 - i.val) = m + 3 := by omega
    apply mem_product.mpr
    constructor
    · apply slice_mem hp
      exact Prod.ext ha (by simpa [sliceEnds, midPos] using hz)
    · apply slice_mem hp
      exact Prod.ext hz (by simpa [sliceEnds, lastPos, hl] using hb)
  · intro p _ q _ he
    funext j
    by_cases hj : j.val ≤ i.val+2
    · exact eq_on_slice (s := 0) (l := i.val+2) (hs := by omega) (congrArg Prod.fst he) j (Nat.zero_le _) (by omega)
    · exact eq_on_slice (s := i.val+2) (l := m+1-i.val) (hs := by omega)
        (congrArg Prod.snd he) j (by omega) (by have := j.isLt; unfold Pos at j; omega)

/-- Light slices imply the needed bounded fibres: `max 1 L` for a pair, `L²`
for a prescribed interior position and vertex. This also handles `k=1` (`m=0`). -/
theorem fiberBounds_of_lightSlices {Q : Finset (Tuple m V)} {a b : V} {L : ℕ}
    (hQ : ∀ p ∈ Q, ends p = (a,b)) (hl : LightSlices Q L) :
    FiberBounds Q (max 1 L) (L*L) where
  pair xy := by
    refine (card_pair_fiber_le_slices hQ xy).trans ?_
    cases m with
    | zero => exact (card_slices_one_le ..).trans (le_max_left 1 L)
    | succ e => exact (hl _ _ _ (by omega) le_rfl xy).trans (le_max_right 1 L)
  middle i z := (card_middle_fiber_le_slices hQ i z).trans (Nat.mul_le_mul
    (hl _ _ _ (by omega) (by omega) (a,z)) (hl _ _ _ (by omega) (by omega) (z,b)))

/-- Main tuple selection with only the bounded `2..k` slice assumption. -/
theorem exists_extraction_of_lightSlices [Fintype V] {G : SimpleGraph V}
    {P : Finset (Tuple m V)} (hne : P.Nonempty) (hg : ∀ p ∈ P, IsPath G p) {L : ℕ}
    (hl : LightSlices P L) : ∃ a b : V, ∃ X : Extraction G P a b,
      P.card ≤ card V ^ 2 * loss m (max 1 L) (L*L) * X.paths.card :=
  exists_extraction hne hg (fun a b _ ↦ fiberBounds_of_lightSlices
    (fun _ hp ↦ (mem_fiber.mp hp).2) (hl.mono (fiber_subset P ends (a,b))))

end Slices

namespace Extraction

variable {G : SimpleGraph V} {P : Finset (Tuple m V)} {a b : V} (X : Extraction G P a b)

theorem ends_eq {p} (hp : p ∈ X.paths) : ends p = (a,b) := (mem_fiber.mp (X.subset hp)).2
theorem mem_good {p} (hp : p ∈ X.paths) : p ∈ P := (mem_fiber.mp (X.subset hp)).1

theorem first_eq {p} (hp : p ∈ X.paths) : p (firstPos m) = a := congrArg Prod.fst (X.ends_eq hp)
theorem last_eq {p} (hp : p ∈ X.paths) : p (lastPos m) = b := congrArg Prod.snd (X.ends_eq hp)

@[simp] theorem color_a : X.color a = firstPos m := by
  obtain ⟨p, hp⟩ := X.nonempty
  simpa only [X.first_eq hp] using X.colored p hp (firstPos m)

@[simp] theorem color_b : X.color b = lastPos m := by
  obtain ⟨p, hp⟩ := X.nonempty
  simpa only [X.last_eq hp] using X.colored p hp (lastPos m)

include X in
theorem anchors_ne : a ≠ b := by
  intro he
  have h := congrArg X.color he
  rw [X.color_a, X.color_b] at h
  simp [firstPos, lastPos] at h

/-- The two shores consist only of *used* tips, not duplicated or isolated
neighbourhood vertices. They are disjoint as subsets of the original host. -/
noncomputable def lefts : Finset V := by classical exact X.paths.image (fun p ↦ p (leftPos m))
noncomputable def rights : Finset V := by classical exact X.paths.image (fun p ↦ p (rightPos m))
noncomputable def vertices : Finset V := by classical exact X.lefts ∪ X.rights
abbrev Vertex := ↥X.vertices

theorem color_of_mem_lefts {u} (hu : u ∈ X.lefts) : X.color u = leftPos m := by
  classical obtain ⟨p, hp, rfl⟩ := mem_image.mp hu; exact X.colored p hp _

theorem color_of_mem_rights {v} (hv : v ∈ X.rights) : X.color v = rightPos m := by
  classical obtain ⟨p, hp, rfl⟩ := mem_image.mp hv; exact X.colored p hp _

theorem vertex_color (v : X.Vertex) : X.color v.val = leftPos m ∨ X.color v.val = rightPos m := by
  classical exact (mem_union.mp v.property).imp X.color_of_mem_lefts X.color_of_mem_rights

theorem left_ne_right {u v} (hu : u ∈ X.lefts) (hv : v ∈ X.rights) : u ≠ v := by
  intro h
  have he := (X.color_of_mem_lefts hu).symm.trans ((congrArg X.color h).trans (X.color_of_mem_rights hv))
  simp [leftPos, rightPos] at he

theorem adj_left_of_mem {u} (hu : u ∈ X.lefts) : G.Adj a u := by
  classical
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  simpa only [X.first_eq hp] using (X.isPath p hp).left_adj

theorem adj_right_of_mem {v} (hv : v ∈ X.rights) : G.Adj b v := by
  classical
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  simpa only [X.last_eq hp] using (X.isPath p hp).right_adj

theorem card_vertex_le [Fintype V] [DecidableRel G.Adj] : card X.Vertex ≤ G.degree a + G.degree b := by
  classical
  rw [Fintype.card_coe, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_le_card (fun u hu ↦ (G.mem_neighborFinset a u).mpr (X.adj_left_of_mem hu)))
    (card_le_card (fun v hv ↦ (G.mem_neighborFinset b v).mpr (X.adj_right_of_mem hv))))

theorem card_vertex_le_twice_maxDegree [Fintype V] [DecidableRel G.Adj] :
    card X.Vertex ≤ 2 * G.maxDegree := by
  rw [two_mul]; exact X.card_vertex_le.trans (Nat.add_le_add (G.degree_le_maxDegree _) (G.degree_le_maxDegree _))

def leftVertex (p : X.paths) : X.Vertex := by
  classical exact ⟨p.val (leftPos m), mem_union_left _ (mem_image_of_mem _ p.property)⟩

def rightVertex (p : X.paths) : X.Vertex := by
  classical exact ⟨p.val (rightPos m), mem_union_right _ (mem_image_of_mem _ p.property)⟩

theorem leftVertex_mem (p : X.paths) : (X.leftVertex p).val ∈ X.lefts := by
  classical exact mem_image_of_mem (fun q : Tuple m V ↦ q (leftPos m)) p.property

theorem rightVertex_mem (p : X.paths) : (X.rightVertex p).val ∈ X.rights := by
  classical exact mem_image_of_mem (fun q : Tuple m V ↦ q (rightPos m)) p.property

private theorem leftVertex_ne_rightVertex (p q : X.paths) : X.leftVertex p ≠ X.rightVertex q := by
  classical
  exact fun h ↦ X.left_ne_right (mem_image_of_mem _ p.property) (mem_image_of_mem _ q.property)
    (congrArg Subtype.val h)

/-- The edge defined by a selected tuple. -/
def edgeOf (p : X.paths) : Sym2 X.Vertex := s(X.leftVertex p, X.rightVertex p)

theorem edgeOf_injective : Injective X.edgeOf := by
  intro p q h
  rcases Sym2.eq_iff.mp h with ⟨hl,hr⟩ | ⟨hl,_⟩
  · exact Subtype.ext (X.tips_injective p.property q.property
      (Prod.ext (congrArg Subtype.val hl) (congrArg Subtype.val hr)))
  · exact (X.leftVertex_ne_rightVertex p q hl).elim

/-- The ordinary undirected graph whose edges are exactly the selected tip pairs. -/
def graph : SimpleGraph X.Vertex := fromEdgeSet (Set.range X.edgeOf)

theorem graph_edgeSet : X.graph.edgeSet = Set.range X.edgeOf := by
  rw [graph, edgeSet_fromEdgeSet]
  ext e
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro ⟨p, rfl⟩
  exact ⟨⟨p,rfl⟩, fun h ↦ X.leftVertex_ne_rightVertex p p (Sym2.mk_isDiag_iff.mp h)⟩

theorem graph_adj_iff {v w : X.Vertex} : X.graph.Adj v w ↔
    ∃ p : X.paths, (X.leftVertex p = v ∧ X.rightVertex p = w) ∨
                    (X.leftVertex p = w ∧ X.rightVertex p = v) := by
  rw [← mem_edgeSet, X.graph_edgeSet]
  simp only [Set.mem_range, edgeOf, Sym2.eq_iff]

theorem graph_isBipartiteWith : X.graph.IsBipartiteWith {v | v.val ∈ X.lefts} {w | w.val ∈ X.rights} where
  disjoint := Set.disjoint_left.mpr (fun _ hl hr ↦ X.left_ne_right hl hr rfl)
  mem_of_adj := by
    classical
    intro v w h
    obtain ⟨p, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := X.graph_adj_iff.mp h
    · exact Or.inl ⟨X.leftVertex_mem p, X.rightVertex_mem p⟩
    · exact Or.inr ⟨X.rightVertex_mem p, X.leftVertex_mem p⟩

theorem graph_isBipartite : X.graph.IsBipartite := X.graph_isBipartiteWith.isBipartite

/-- Each (unordered!) edge corresponds to exactly one selected *ordered* path. -/
noncomputable def edgeEquiv : X.paths ≃ X.graph.edgeSet :=
  Equiv.ofBijective (fun p ↦ ⟨X.edgeOf p, X.graph_edgeSet ▸ ⟨p,rfl⟩⟩)
    ⟨fun _ _ h ↦ X.edgeOf_injective (congrArg Subtype.val h), by
      rintro ⟨e, he⟩
      rw [X.graph_edgeSet] at he
      obtain ⟨p,rfl⟩ := he
      exact ⟨p,rfl⟩⟩

theorem natCard_edges : Nat.card X.graph.edgeSet = X.paths.card := by
  rw [← Nat.card_congr X.edgeEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem card_edgeFinset [Fintype X.graph.edgeSet] : X.graph.edgeFinset.card = X.paths.card := by
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, X.natCard_edges]

/-- Specified injective path lift, oriented from the `a` shore to the `b` shore. -/
noncomputable def lift : X.graph.edgeSet ↪ Tuple m V :=
  X.edgeEquiv.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem lift_mem (e : X.graph.edgeSet) : X.lift e ∈ X.paths := (X.edgeEquiv.symm e).property
theorem lift_mem_good (e : X.graph.edgeSet) : X.lift e ∈ P := X.mem_good (X.lift_mem e)
theorem lift_isPath (e : X.graph.edgeSet) : IsPath G (X.lift e) := X.isPath _ (X.lift_mem e)
theorem lift_ends (e : X.graph.edgeSet) : ends (X.lift e) = (a,b) := X.ends_eq (X.lift_mem e)

/-- The middle path has exactly the endpoints of the undirected shadow edge,
with their actual identities in `V` (not just an isomorphism of index sets). -/
theorem lift_tips (e : X.graph.edgeSet) :
    e.val.map Subtype.val = s(X.lift e (leftPos m), X.lift e (rightPos m)) := by
  have h := congrArg (fun t : X.graph.edgeSet ↦ t.val.map Subtype.val) (X.edgeEquiv.apply_symm_apply e)
  exact h.symm

/-- Private vertices are globally injective on `edge × position`. -/
noncomputable def interior : X.graph.edgeSet × Fin m ↪ V :=
  (X.edgeEquiv.symm.toEmbedding.prodMap (Function.Embedding.refl _)).trans ⟨_, X.middle_injective⟩

@[simp] theorem interior_apply (e : X.graph.edgeSet) (i : Fin m) :
    X.interior (e,i) = X.lift e (midPos i) := rfl

/-- The actual `k`-edge lift between the tips, without its two apex edges. -/
noncomputable def middlePath (e : X.graph.edgeSet) : Fin (m+2) → V :=
  slice 1 (m+1) (by omega) (X.lift e)

theorem middlePath_injective (e : X.graph.edgeSet) : Injective (X.middlePath e) := by
  intro i j hij
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val ((X.lift_isPath e).injective hij))

theorem middlePath_adj (e : X.graph.edgeSet) (j : Fin (m+1)) :
    G.Adj (X.middlePath e j.castSucc) (X.middlePath e j.succ) :=
  (X.lift_isPath e).chain ⟨1+j.val, by omega⟩

theorem middlePath_first (e : X.graph.edgeSet) : X.middlePath e 0 = X.lift e (leftPos m) := rfl

theorem middlePath_last (e : X.graph.edgeSet) : X.middlePath e (Fin.last (m+1)) = X.lift e (rightPos m) :=
  congrArg (X.lift e) (Fin.ext (by change 1+(m+1) = m+2; omega))

theorem middlePath_private (e : X.graph.edgeSet) (i : Fin m) :
    X.middlePath e i.succ.castSucc = X.interior (e,i) :=
  congrArg (X.lift e) (Fin.ext (by change 1+(i.val+1) = i.val+2; omega))

/-- Convention for the two apices: `false` is on the left (`a`), `true` on the right (`b`). -/
def anchor (a b : V) : Bool → V | false => a | true => b

theorem vertex_ne_interior (v : X.Vertex) (e : X.graph.edgeSet) (i : Fin m) :
    v.val ≠ X.interior (e,i) := by
  intro h
  have he := (congrArg X.color h).trans (X.colored _ (X.lift_mem e) (midPos i))
  rcases X.vertex_color v with hv | hv <;> rw [hv] at he <;>
    have hh := congrArg Fin.val he <;> simp only [leftPos, rightPos, midPos] at hh <;> omega

theorem anchor_ne_vertex (s : Bool) (v : X.Vertex) : anchor a b s ≠ v.val := by
  intro h
  rcases X.vertex_color v with hv | hv <;> have he := (congrArg X.color h).trans hv <;>
    cases s <;> simp only [anchor, X.color_a, X.color_b, firstPos, lastPos, leftPos, rightPos,
      Fin.mk.injEq] at he <;> omega

theorem anchor_ne_interior (s : Bool) (e : X.graph.edgeSet) (i : Fin m) :
    anchor a b s ≠ X.interior (e,i) := by
  intro h
  have he := (congrArg X.color h).trans (X.colored _ (X.lift_mem e) (midPos i))
  cases s <;> simp only [anchor, X.color_a, X.color_b, firstPos, lastPos, midPos, Fin.mk.injEq] at he <;>
    omega

/-- A **single injection** allocating the two apices, all branch vertices, and
all private vertices of all edge paths. Thus no extra avoidance conditions
need be checked when using a shadow embedding. -/
noncomputable def sites : (Bool ⊕ X.Vertex ⊕ (X.graph.edgeSet × Fin m)) ↪ V where
  toFun := Sum.elim (anchor a b) (Sum.elim Subtype.val X.interior)
  inj' := by
    apply Injective.sumElim
    · intro s t h
      cases s <;> cases t <;> simp_all only [anchor, X.anchors_ne, Ne.symm X.anchors_ne]
    · exact Subtype.val_injective.sumElim X.interior.injective (fun v ⟨e,i⟩ ↦ X.vertex_ne_interior v e i)
    · intro s t
      rcases t with v | ⟨e,i⟩
      · exact X.anchor_ne_vertex s v
      · exact X.anchor_ne_interior s e i

section Copy

variable {U : Type*} {F : SimpleGraph U}

/-- Allocate resources for any **not necessarily induced** copy of `F` in the
shadow. The bipartition to use is the pullback of the two shores of `X.graph`;
for prescribed shores use a shore-respecting copy (or swap both apices). -/
noncomputable def copySites (f : F.Copy X.graph) : (Bool ⊕ U ⊕ (F.edgeSet × Fin m)) ↪ V :=
  ((Function.Embedding.refl Bool).sumMap
    (f.toEmbedding.sumMap (f.mapEdgeSet.prodMap (Function.Embedding.refl _)))).trans X.sites

@[simp] theorem copySites_anchor (f : F.Copy X.graph) (s : Bool) :
    X.copySites f (.inl s) = anchor a b s := rfl

@[simp] theorem copySites_vertex (f : F.Copy X.graph) (u : U) :
    X.copySites f (.inr (.inl u)) = (f u).val := rfl

@[simp] theorem copySites_private (f : F.Copy X.graph) (e : F.edgeSet) (i : Fin m) :
    X.copySites f (.inr (.inr (e,i))) = X.lift (f.mapEdgeSet e) (midPos i) := rfl

theorem copySites_left_adj (f : F.Copy X.graph) {u : U} (hu : (f u).val ∈ X.lefts) :
    G.Adj (X.copySites f (.inl false)) (X.copySites f (.inr (.inl u))) := X.adj_left_of_mem hu

theorem copySites_right_adj (f : F.Copy X.graph) {u : U} (hu : (f u).val ∈ X.rights) :
    G.Adj (X.copySites f (.inl true)) (X.copySites f (.inr (.inl u))) := X.adj_right_of_mem hu

/-- The endpoints of the lifted middle path are the images of the actual
endpoints of `e`. This statement uses unordered pairs so needs no edge orientation. -/
theorem copy_lift_tips (f : F.Copy X.graph) (e : F.edgeSet) :
    e.val.map (fun u ↦ (f u).val) = s(X.lift (f.mapEdgeSet e) (leftPos m), X.lift (f.mapEdgeSet e) (rightPos m)) := by
  have h := X.lift_tips (f.mapEdgeSet e)
  change (e.val.map f).map Subtype.val = _ at h
  simpa only [Sym2.map_map, Function.comp_def] using h

end Copy
end Extraction

/-! ### Using a copy with prescribed shores

`Routing` is a tuple-level interface to the apex subdivision of a bipartite
pattern. It does not define another graph template. A connected pattern may
enter the shadow in the reverse orientation: in that case we interchange the
apices **and reverse the private index of every edge**.
-/

def switchSide : Bool → Equiv.Perm Bool
  | false => Equiv.refl _
  | true => Equiv.boolNot

private def switchOrder (n : ℕ) : Bool → Equiv.Perm (Fin n)
  | false => Equiv.refl _
  | true => Fin.revPerm

/-- Two proper Boolean colorings of a connected graph differ by one global switch. -/
theorem exists_side_switch {U : Type*} {F : SimpleGraph U} (hconn : F.Connected) (s t : U → Bool)
    (hs : ∀ {x y}, F.Adj x y → s x ≠ s y) (ht : ∀ {x y}, F.Adj x y → t x ≠ t y) :
    ∃ sw : Bool, ∀ v, t v = switchSide sw (s v) := by
  obtain ⟨base⟩ := hconn.nonempty
  obtain ⟨sw,hbase⟩ : ∃ sw, t base = switchSide sw (s base) := by
    cases t base <;> cases s base <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  refine ⟨sw, fun v ↦ ?_⟩
  have h := (F.reachable_iff_reflTransGen base v).mp (hconn base v)
  induction h with
  | refl => exact hbase
  | @tail x y _ hxy ih =>
    have h₁ := Bool.eq_not_of_ne (ht hxy).symm
    have h₂ := Bool.eq_not_of_ne ((switchSide sw).injective.ne (hs hxy)).symm
    exact h₁.trans ((congrArg Bool.not ih).trans h₂.symm)

/-- `sites` names all the distinct resources; `path e` reads them as a chain
from `src e` to `dst e`. No graph on the resource sum type is imposed. -/
structure Routing (G : SimpleGraph V) (m : ℕ) {U E : Type*} (s : U → Bool) (src dst : E → U) where
  sites : (Bool ⊕ U ⊕ (E × Fin m)) ↪ V
  path : E → Fin (m+2) → V
  apex_adj (x : U) : G.Adj (sites (.inl (s x))) (sites (.inr (.inl x)))
  first (e : E) : path e 0 = sites (.inr (.inl (src e)))
  last (e : E) : path e (Fin.last (m+1)) = sites (.inr (.inl (dst e)))
  private_eq (e : E) (i : Fin m) : path e i.succ.castSucc = sites (.inr (.inr (e,i)))
  chain (e : E) (j : Fin (m+1)) : G.Adj (path e j.castSucc) (path e j.succ)

/-- Turn a template's own position enumeration into adjacency along the routed
edge. Only its formulas at the two tips and at each private position are needed. -/
theorem Routing.chain_on {U E : Type*} {G : SimpleGraph V} {s : U → Bool} {src dst : E → U}
    (R : Routing G m s src dst) (pos : E → Fin (m+2) → Bool ⊕ U ⊕ (E × Fin m))
    (h₀ : ∀ e, pos e 0 = .inr (.inl (src e)))
    (hl : ∀ e, pos e (Fin.last (m+1)) = .inr (.inl (dst e)))
    (hi : ∀ e (i : Fin m), pos e i.castSucc.succ = .inr (.inr (e,i)))
    (e : E) (j : Fin (m+1)) : G.Adj (R.sites (pos e j.castSucc)) (R.sites (pos e j.succ)) := by
  have hp (q : Fin (m+2)) : R.path e q = R.sites (pos e q) := by
    refine Fin.cases ?_ (fun t ↦ ?_) q
    · rw [h₀, R.first]
    refine Fin.lastCases ?_ (fun i ↦ ?_) t
    · rw [Fin.succ_last, hl, R.last]
    · rw [hi]; exact R.private_eq e i
  simpa only [← hp] using R.chain e j

/-- The oriented edge subtype of a prescribed Boolean partition. -/
abbrev OrientedEdge {U : Type*} (F : SimpleGraph U) (s : U → Bool) :=
  {p : U × U // F.Adj p.1 p.2 ∧ s p.1 = false}

namespace Extraction

variable {G : SimpleGraph V} {P : Finset (Tuple m V)} {a b : V} (X : Extraction G P a b)

/-- The canonical two-coloring of the graph of selected edges. -/
noncomputable def shore (v : X.Vertex) : Bool := by classical exact decide (v.val ∈ X.rights)

@[simp] theorem shore_left (p : X.paths) : X.shore (X.leftVertex p) = false := by
  classical
  have h : (X.leftVertex p).val ∉ X.rights := fun hr ↦ X.left_ne_right (X.leftVertex_mem p) hr rfl
  simp [shore, h]

@[simp] theorem shore_right (p : X.paths) : X.shore (X.rightVertex p) = true := by
  classical simp [shore, X.rightVertex_mem p]

theorem shore_proper {x y : X.Vertex} (h : X.graph.Adj x y) : X.shore x ≠ X.shore y := by
  obtain ⟨p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := X.graph_adj_iff.mp h <;> simp

theorem shore_adj (v : X.Vertex) : G.Adj (anchor a b (X.shore v)) v.val := by
  classical
  rcases mem_union.mp v.property with h | h
  · have hv : v.val ∉ X.rights := fun h' ↦ X.left_ne_right h h' rfl
    simpa [shore, hv, anchor] using X.adj_left_of_mem h
  · simpa [shore, h, anchor] using X.adj_right_of_mem h

private theorem ordered_ends (e : X.graph.edgeSet) {u v : X.Vertex} (he : e.val = s(u,v)) :
    X.middlePath e (switchOrder _ (X.shore u) 0) = u.val ∧
    X.middlePath e (switchOrder _ (X.shore u) (Fin.last (m+1))) = v.val := by
  let p := X.edgeEquiv.symm e
  have hed : s(X.leftVertex p, X.rightVertex p) = s(u,v) :=
    (congrArg Subtype.val (X.edgeEquiv.apply_symm_apply e)).trans he
  rcases Sym2.eq_iff.mp hed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [X.shore_left]
    exact ⟨X.middlePath_first e, X.middlePath_last e⟩
  · rw [X.shore_right]
    change X.middlePath e (Fin.rev 0) = _ ∧ X.middlePath e (Fin.last (m+1)).rev = _
    rw [Fin.rev_zero, Fin.rev_last]
    exact ⟨X.middlePath_last e, X.middlePath_first e⟩

/-- Lift a copy for which the orientations are given, possibly with a global
switch. `edge` is any injective indexing of the edges to be routed. -/
theorem exists_routing_of_switch {U E : Type*} {F : SimpleGraph U} (f : F.Copy X.graph)
    (s : U → Bool) (src dst : E → U) (edge : E ↪ F.edgeSet)
    (hend : ∀ e, (edge e).val = s(src e, dst e)) (hsrc : ∀ e, s (src e) = false)
    (sw : Bool) (hsw : ∀ x, X.shore (f x) = switchSide sw (s x)) :
    ∃ R : Routing G m s src dst, ∀ x, R.sites (.inr (.inl x)) = (f x).val := by
  let alloc := ((switchSide sw).toEmbedding.sumMap
    ((Function.Embedding.refl U).sumMap (edge.prodMap (switchOrder m sw).toEmbedding))).trans (X.copySites f)
  let ee (e : E) := f.mapEdgeSet (edge e)
  let route (e : E) (j : Fin (m+2)) := X.middlePath (ee e) (switchOrder _ sw j)
  have hends (e : E) : route e 0 = (f (src e)).val ∧ route e (Fin.last (m+1)) = (f (dst e)).val := by
    have he : (ee e).val = s(f (src e), f (dst e)) := by
      change (edge e).val.map f = _
      rw [hend e]; rfl
    have h := X.ordered_ends (ee e) he
    have hs : X.shore (f (src e)) = sw := by rw [hsw, hsrc]; cases sw <;> rfl
    rwa [hs] at h
  refine ⟨⟨alloc, route, ?_, fun e ↦ (hends e).1, fun e ↦ (hends e).2, ?_, ?_⟩, fun _ ↦ rfl⟩
  · intro x
    change G.Adj (anchor a b (switchSide sw (s x))) (f x).val
    rw [← hsw]; exact X.shore_adj _
  · intro e i
    cases sw with
    | false => exact X.middlePath_private (ee e) i
    | true =>
      change X.middlePath (ee e) i.succ.castSucc.rev = X.interior (ee e,i.rev)
      rw [Fin.rev_castSucc, Fin.rev_succ]
      exact X.middlePath_private (ee e) i.rev
  · intro e j
    cases sw with
    | false => exact X.middlePath_adj (ee e) j
    | true =>
      change G.Adj (X.middlePath (ee e) j.castSucc.rev) (X.middlePath (ee e) j.succ.rev)
      rw [Fin.rev_castSucc, Fin.rev_succ]
      exact (X.middlePath_adj (ee e) j.rev).symm

/-- The ordinary edge-set embedding for ordered edges whose sources are on the
`false` shore. The orientation condition rules out the reversed pair. -/
def orderedEdgeEmbedding {U : Type*} (F : SimpleGraph U) (s : U → Bool)
    (hs : ∀ {x y}, F.Adj x y → s x ≠ s y) :
    OrientedEdge F s ↪ F.edgeSet where
  toFun e := ⟨s(e.val.1,e.val.2), e.property.1⟩
  inj' := by
    intro e f h
    have hp : s(e.val.1,e.val.2) = s(f.val.1,f.val.2) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hp with ⟨h₁,h₂⟩ | ⟨_,h₂⟩
    · exact Subtype.ext (Prod.ext h₁ h₂)
    · exact (hs e.property.1 (e.property.2.trans ((f.property.2).symm.trans (congrArg s h₂.symm)))).elim

/-- **Resource reduction for connected patterns.** An ordinary (unoriented)
copy in the shadow gives the two apices, all branch vertices, and every ordered
edge's full chain, via a single injection with the prescribed apex adjacencies.
The edge index subtype is the oriented edge of the supplied proper coloring. -/
theorem exists_routing_of_connected {U : Type*} {F : SimpleGraph U} (f : F.Copy X.graph)
    (hconn : F.Connected) (s : U → Bool) (hs : ∀ {x y}, F.Adj x y → s x ≠ s y) :
    ∃ R : Routing G m s (fun e : OrientedEdge F s ↦ e.val.1)
                          (fun e ↦ e.val.2), ∀ x, R.sites (.inr (.inl x)) = (f x).val := by
  obtain ⟨sw, hsw⟩ := exists_side_switch hconn s (fun x ↦ X.shore (f x)) hs
    (fun h ↦ X.shore_proper (f.toHom.map_adj h))
  exact X.exists_routing_of_switch f s _ _ (orderedEdgeEmbedding F s hs) (fun _ ↦ rfl)
    (fun e ↦ e.property.2) sw hsw

/-- Contrapositive form for upper bounds in a forbidden host. -/
theorem free_of_noRouting {U : Type*} {F : SimpleGraph U} (hconn : F.Connected) (s : U → Bool)
    (hs : ∀ {x y}, F.Adj x y → s x ≠ s y)
    (hno : ¬ Nonempty (Routing G m s (fun e : OrientedEdge F s ↦ e.val.1) (fun e ↦ e.val.2))) :
    F.Free X.graph := by
  rintro ⟨f⟩
  obtain ⟨R,_⟩ := X.exists_routing_of_connected f hconn s hs
  exact hno ⟨R⟩

end Extraction

/-- Extract the shadow with ordinary graph statistics. The edge count is
`Nat.card graph.edgeSet`, equal to `edgeFinset.card` with any finite enumeration. -/
theorem exists_graph_of_lightSlices [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Tuple m V)} (hne : P.Nonempty) (hg : ∀ p ∈ P, IsPath G p) {L : ℕ}
    (hl : LightSlices P L) : ∃ a b : V, ∃ X : Extraction G P a b,
      X.graph.IsBipartite ∧ card X.Vertex ≤ 2 * G.maxDegree ∧
      P.card ≤ card V ^ 2 * loss m (max 1 L) (L*L) * Nat.card X.graph.edgeSet := by
  obtain ⟨a,b,X,h⟩ := exists_extraction_of_lightSlices hne hg hl
  exact ⟨a,b,X,X.graph_isBipartite,X.card_vertex_le_twice_maxDegree, X.natCard_edges ▸ h⟩

/-- If there are at least `c n d^(k+2)` supplied good paths, the extracted graph
has at least `c d^(k+2) / (n · loss)` edges. Only the supplied paths are assumed
light. Almost-regularity, when available, bounds `maxDegree` in the conclusion. -/
theorem exists_dense_graph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Tuple m V)} (hne : P.Nonempty) (hg : ∀ p ∈ P, IsPath G p) {L : ℕ}
    (hl : LightSlices P L) {c d : ℝ} (hcount : c * card V * d^(m+3) ≤ (P.card : ℝ)) :
    ∃ a b : V, ∃ X : Extraction G P a b, X.graph.IsBipartite ∧ card X.Vertex ≤ 2 * G.maxDegree ∧
      c * d^(m+3) / ((card V : ℝ) * loss m (max 1 L) (L*L)) ≤ (Nat.card X.graph.edgeSet : ℝ) := by
  obtain ⟨a,b,X,hb,hv,he⟩ := exists_graph_of_lightSlices hne hg hl
  let : Nonempty V := ⟨a⟩
  have hn : 0 < (card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let D := loss m (max 1 L) (L*L)
  have hD : 0 < D := by
    dsimp [D, loss]
    have : 0 < max 1 L := (by decide : 0 < 1).trans_le (le_max_left ..)
    positivity
  have ht : (P.card : ℝ) ≤ (card V : ℝ)^2 * D * (Nat.card X.graph.edgeSet : ℝ) := by exact_mod_cast he
  refine ⟨a,b,X,hb,hv,(div_le_iff₀ (mul_pos hn (Nat.cast_pos.mpr hD))).mpr ?_⟩
  apply le_of_mul_le_mul_left (a := (card V : ℝ)) _ hn
  calc
    (card V : ℝ) * (c * d^(m+3)) = c * card V * d^(m+3) := by ring
    _ ≤ (card V : ℝ)^2 * D * (Nat.card X.graph.edgeSet : ℝ) := hcount.trans ht
    _ = _ := by ring

end Erdos571.ApexCount
