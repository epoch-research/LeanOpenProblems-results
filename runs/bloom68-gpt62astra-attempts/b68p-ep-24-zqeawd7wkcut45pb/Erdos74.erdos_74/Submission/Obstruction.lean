import Mathlib

/-!
# A local edge-deletion bound forcing four-colorability

`slow` is a particular divergent function. A graph satisfying `LocalEdits G slow`
can be four-colored. The proof uses three observations:

* Failure to hit all short odd walks with `k` edges has a bounded finite witness.
* In a graph without short odd walks, a set covered by few small balls is bipartite.
* Neighborhoods around the endpoints of the hitting sets give bipartite layers.
  An edge crosses at most one layer boundary, so two palettes suffice.
-/

namespace Erdos74.Obstruction

open Finset SimpleGraph Filter

variable {α V : Type*} {G : SimpleGraph V}

/-! ## Finite certificates for hitting sets -/

def Hits (T : Finset α) (A : Set (Finset α)) := ∀ s ∈ A, ∃ x ∈ s, x ∈ T

private lemma nonempty_of_no_hitting_set {A : Set (Finset α)} {k : ℕ}
    (h : ¬ ∃ T, T.card ≤ k ∧ Hits T A) : A.Nonempty := by
  classical
  by_contra! hA
  exact h ⟨∅, by simp, by simp [Hits, hA]⟩

/-- The maximum size of an `L`-branching witness tree of depth `k`. -/
def treeBound (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + L * treeBound L k

/-- If no `k` elements hit every member of `A`, the same holds for a bounded subfamily.
Branch on which element of a chosen root set is used to hit that set. -/
theorem hittingSet_certificate {L k : ℕ} {A : Set (Finset α)}
    (hL : ∀ s ∈ A, s.card ≤ L) (hn : ¬ ∃ T, T.card ≤ k ∧ Hits T A) :
    ∃ B : Finset (Finset α), (∀ s ∈ B, s ∈ A) ∧ B.card ≤ treeBound L k ∧
      ¬ ∃ T, T.card ≤ k ∧ Hits T (↑B : Set (Finset α)) := by
  classical
  induction k generalizing A with
  | zero =>
    obtain ⟨s, hs⟩ := nonempty_of_no_hitting_set hn
    refine ⟨{s}, by simpa, by simp [treeBound], ?_⟩
    rintro ⟨T, hT, hhit⟩
    have he : T = ∅ := by simpa using hT
    obtain ⟨x, _, hx⟩ := hhit s (by simp)
    simp [he] at hx
  | succ k ih =>
    obtain ⟨s, hs⟩ := nonempty_of_no_hitting_set hn
    have aux (x : α) : ∃ C : Finset (Finset α),
        (∀ t ∈ C, t ∈ A ∧ x ∉ t) ∧ C.card ≤ treeBound L k ∧
        ¬ ∃ T, T.card ≤ k ∧ Hits T (↑C : Set (Finset α)) := by
      let A' : Set (Finset α) := { t | t ∈ A ∧ x ∉ t }
      have h' : ¬ ∃ T, T.card ≤ k ∧ Hits T A' := by
        rintro ⟨T, hT, hc⟩
        apply hn
        refine ⟨insert x T, (card_insert_le ..).trans (by omega), ?_⟩
        intro t ht
        by_cases hxt : x ∈ t
        · exact ⟨x, hxt, by simp⟩
        · obtain ⟨y, hy, hy'⟩ := hc t ⟨ht, hxt⟩
          exact ⟨y, hy, mem_insert_of_mem hy'⟩
      exact ih (A := A') (fun t ht => hL _ ht.1) h'
    choose C hC using aux
    refine ⟨insert s (s.biUnion C), ?_, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact hs
      · obtain ⟨x, hx, ht⟩ := mem_biUnion.mp ht
        exact ((hC x).1 t ht).1
    · calc
        _ ≤ (s.biUnion C).card + 1 := card_insert_le ..
        _ ≤ (∑ x ∈ s, (C x).card) + 1 := Nat.add_le_add_right card_biUnion_le _
        _ ≤ (∑ _x ∈ s, treeBound L k) + 1 := Nat.add_le_add_right
            (Finset.sum_le_sum (fun x hx => (hC x).2.1)) _
        _ = s.card * treeBound L k + 1 := by simp
        _ ≤ L * treeBound L k + 1 := by gcongr; exact hL _ hs
        _ = treeBound L (k + 1) := by simp [treeBound, Nat.add_comm]
    · rintro ⟨T, hT, hc⟩
      obtain ⟨x, hx, hxT⟩ := hc s (by simp)
      apply (hC x).2.2
      refine ⟨T.erase x, by rw [card_erase_of_mem hxT]; omega, ?_⟩
      intro t ht
      have ht' : t ∈ C x := ht
      obtain ⟨y, hy, hyT⟩ := hc t (mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, ht'⟩))
      exact ⟨y, hy, mem_erase.mpr ⟨fun h => ((hC x).1 t ht').2 (h ▸ hy), hyT⟩⟩

/-! ## Two-coloring sets covered by balls -/

def NoShortOddWalk (H : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (x : V) (w : H.Walk x x), w.length ≤ L → w.length % 2 = 0

/-- Existence of a short walk, without any convention for distance between components. -/
def Near (H : SimpleGraph V) (r : ℕ) (x y : V) : Prop := ∃ p : H.Walk x y, p.length ≤ r

lemma Near.refl (G : SimpleGraph V) (r : ℕ) (x : V) : Near G r x x :=
  ⟨.nil, Nat.zero_le r⟩

lemma Near.rev {r : ℕ} {x y : V} (h : Near G r x y) : Near G r y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

lemma Near.cat {r s : ℕ} {x y z : V} (a : Near G r x y) (b : Near G s y z) : Near G (r + s) x z := by
  obtain ⟨p, hp⟩ := a
  obtain ⟨q, hq⟩ := b
  exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩

lemma Near.monoR {r s : ℕ} {x y : V} (a : Near G r x y) (h : r ≤ s) : Near G s x y := by
  obtain ⟨p, hp⟩ := a
  exact ⟨p, hp.trans h⟩

def BipartiteOn (H : SimpleGraph V) (S : Set V) : Prop :=
  ∃ c : V → Fin 2, ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y

private lemma dist_bit_ne {L R : ℕ} (hs : NoShortOddWalk G L) (hR : 2 * R + 1 ≤ L)
    {o x y : V} (hx : Near G R o x) (hy : Near G R o y) (hxy : G.Adj x y) :
    G.dist o x % 2 ≠ G.dist o y % 2 := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  have dx := (G.dist_le p).trans hp
  have dy := (G.dist_le q).trans hq
  obtain ⟨p', hp'⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
  let w := p'.append (.cons hxy q'.reverse)
  have hw : w.length = p'.length + (q'.length + 1) := by simp [w]
  have he := hs o w (by omega)
  omega

/-- Centers of radius-`r` balls that contain adjacent points are at distance at most `2 * r + 1`. -/
private def centerGraph (H : SimpleGraph V) (C : Finset V) (r : ℕ) : SimpleGraph C where
  Adj u v := u ≠ v ∧ Near H (2 * r + 1) u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.rev⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma centerWalkNear {H : SimpleGraph V} {C : Finset V} {r : ℕ}
    {a b : C} (p : (centerGraph H C r).Walk a b) : Near H (p.length * (2 * r + 1)) a b := by
  induction p with
  | nil => exact Near.refl ..
  | cons h p ih =>
    exact (Near.cat h.2 ih).monoR (by simp [Nat.add_mul, Nat.add_comm])

/-- Choose one root per component of the center graph. Adjacent covered vertices have
the same root, and a short walk from that root, so distance parity gives a coloring. -/
lemma biOn_cover {L r : ℕ} {H : SimpleGraph V} (hs : NoShortOddWalk H L) {C : Finset V} {S : Set V}
    (hc : ∀ v ∈ S, ∃ z ∈ C, Near H r z v)
    (hL : 2 * (C.card * (2 * r + 1) + r) + 1 ≤ L) : BipartiteOn H S := by
  classical
  let A := centerGraph H C r
  have sel (v : S) : ∃ z : C, Near H r z v := by
    obtain ⟨z, hz, h⟩ := hc v v.property
    exact ⟨⟨z, hz⟩, h⟩
  choose z hz using sel
  let comp (v : S) := A.connectedComponentMk (z v)
  let root (v : S) : C := (comp v).out
  let R := C.card * (2 * r + 1) + r
  have hroot (v : S) : Near H R (root v) v := by
    have hr : A.Reachable (root v) (z v) := ConnectedComponent.exact (comp v).out_eq
    obtain ⟨p, hp, hp'⟩ := hr.exists_path_of_dist
    have plen : p.length ≤ C.card := by simpa using (hp.length_lt).le
    exact (Near.cat (centerWalkNear p) (hz v)).monoR (Nat.add_le_add_right (Nat.mul_le_mul_right _ plen) _)
  have eroot {x y : S} (hxy : H.Adj x y) : root x = root y := by
    by_cases he : z x = z y
    · simp [root, comp, he]
    · have hcc : Near H (2 * r + 1) (z x) (z y) :=
        ((hz x).cat ((show Near H 1 x y from ⟨hxy.toWalk, by simp⟩).cat (hz y).rev)).monoR (by omega)
      have hc' : A.Adj (z x) (z y) := ⟨he, hcc⟩
      exact congrArg (fun c : A.ConnectedComponent => c.out) (ConnectedComponent.sound hc'.reachable)
  let c (x : V) : Fin 2 := if hx : x ∈ S then ⟨H.dist (root ⟨x, hx⟩) x % 2, by omega⟩ else 0
  refine ⟨c, ?_⟩
  intro x hx y hy hxy he
  let xx : S := ⟨x, hx⟩
  let yy : S := ⟨y, hy⟩
  have hr' : root xx = root yy := eroot hxy
  have he' := congrArg Fin.val he
  simp only [c, dif_pos hx, dif_pos hy] at he'
  exact dist_bit_ne hs hL (hroot xx) (hr' ▸ hroot yy) hxy (by simpa only [xx, yy, ← hr'] using he')

/-! ## From local edits to global cuts at each scale -/

/-- A cut of size at most `f S.card` hits all odd closed walks supported in `S`. -/
def LocalEdits (H : SimpleGraph V) (f : ℕ → ℕ) := ∀ S : Finset V,
    ∃ T : Finset (Sym2 V), T.card ≤ f S.card ∧ ∀ x (p : H.Walk x x),
      (∀ y ∈ p.support, y ∈ S) → (∀ e ∈ p.edges, e ∉ T) → p.length % 2 = 0

structure BadLoop (H : SimpleGraph V) (L : ℕ) where
  v : V
  w : H.Walk v v
  short : w.length ≤ L
  odd : w.length % 2 ≠ 0

noncomputable def edgePack {H : SimpleGraph V} {L : ℕ} (d : BadLoop H L) : Finset (Sym2 V) := by
  classical exact d.w.edges.toFinset

/-- A finite obstruction to a single global cut would fit in a vertex set on which the
local edit bound is at most `k`. -/
lemma exists_global_cut {f : ℕ → ℕ} (hloc : LocalEdits G f) {L k : ℕ}
    (hf : ∀ n ≤ treeBound L k * (L + 1), f n ≤ k) :
    ∃ T : Finset (Sym2 V), T.card ≤ k ∧ NoShortOddWalk (G.deleteEdges (↑T : Set _)) L := by
  classical
  let A : Set (Finset (Sym2 V)) := Set.range (edgePack (H := G) (L := L))
  have hL (s) (hs : s ∈ A) : s.card ≤ L := by
    obtain ⟨d, rfl⟩ := hs
    exact (List.toFinset_card_le _).trans ((d.w.length_edges).le.trans d.short)
  have hw : ∃ T, T.card ≤ k ∧ Hits T A := by
    by_contra hn
    obtain ⟨B, hB, hBcard, hfail⟩ := hittingSet_certificate hL hn
    have rep (s : B) : ∃ d : BadLoop G L, edgePack d = s.val := hB s s.property
    choose d hd using rep
    let S := B.attach.biUnion (fun s => (d s).w.support.toFinset)
    have hS : S.card ≤ treeBound L k * (L + 1) := calc
      S.card ≤ ∑ s ∈ B.attach, (d s).w.support.toFinset.card := card_biUnion_le
      _ ≤ ∑ _s ∈ B.attach, (L + 1) := sum_le_sum (fun s _ => (List.toFinset_card_le _).trans
            (by simpa using Nat.succ_le_succ (d s).short))
      _ = B.card * (L + 1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hBcard
    obtain ⟨T, hT, hfix⟩ := hloc S
    apply hfail
    refine ⟨T, hT.trans (hf _ hS), ?_⟩
    intro s hs
    let b : B := ⟨s, hs⟩
    by_contra! hz
    apply (d b).odd
    apply hfix
    · intro y hy
      exact mem_biUnion.mpr ⟨b, by simp, List.mem_toFinset.mpr hy⟩
    · intro e he
      apply hz
      change e ∈ b.val
      rw [← hd b]
      exact List.mem_toFinset.mpr he
  obtain ⟨T, hT, hh⟩ := hw
  refine ⟨T, hT, ?_⟩
  intro x p hp
  by_contra hodd
  let w := p.map (Hom.ofLE (G.deleteEdges_le (↑T : Set _)))
  let d : BadLoop G L := ⟨x, w, by simpa [w] using hp, by simpa [w] using hodd⟩
  obtain ⟨e, he, he'⟩ := hh (edgePack d) ⟨d, rfl⟩
  have he'' : e ∈ p.edges := by simpa [edgePack, d, w, Walk.edges_map, Hom.ofLE_apply] using he
  exact (show e ∉ (↑T : Set _) from (edgeSet_deleteEdges _ ▸ p.edges_subset_edgeSet he'').2) he'

def lenAt (i : ℕ) := 100 * (i + 2) ^ 3

def cutoff (i : ℕ) := treeBound (lenAt i) i * (lenAt i + 1) + i

lemma eventuallyCovered (n : ℕ) : ∃ i, n ≤ cutoff i := ⟨n, Nat.le_add_left ..⟩

/-- Inverse to the cutoffs: below the size needed for the scale-`i` witness, allow at most `i` edits. -/
noncomputable def slow (n : ℕ) : ℕ := Nat.find (eventuallyCovered n)

lemma slow_small {i n : ℕ} (h : n ≤ cutoff i) : slow n ≤ i := Nat.find_min' (eventuallyCovered n) h

lemma slow_tendsto : Tendsto slow atTop atTop := by
  refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(∑ i ∈ range b, cutoff i) + 1, ?_⟩
  intro n hn
  by_contra! hh
  have h1 : cutoff (slow n) ≤ ∑ i ∈ range b, cutoff i :=
    single_le_sum (f := cutoff) (fun i _ => Nat.zero_le _) (mem_range.mpr hh)
  have h2 : n ≤ cutoff (slow n) := Nat.find_spec (eventuallyCovered n)
  omega

lemma cuts_at_scale (h : LocalEdits G slow) (i : ℕ) : ∃ T : Finset (Sym2 V),
    T.card ≤ i ∧ NoShortOddWalk (G.deleteEdges (↑T : Set _)) (lenAt i) :=
  exists_global_cut h (fun _ hn => slow_small (i := i) (hn.trans (Nat.le_add_right ..)))

/-! ## Layers around the endpoints of the cuts -/

noncomputable def ends (T : Finset (Sym2 V)) : Finset V := by
  classical exact T.biUnion fun e => e.toFinset

lemma ends_card (T : Finset (Sym2 V)) : (ends T).card ≤ T.card * 2 := by
  classical
  calc
    _ ≤ ∑ e ∈ T, e.toFinset.card := card_biUnion_le
    _ ≤ ∑ _e ∈ T, 2 := sum_le_sum (fun e _ => by simp [Sym2.card_toFinset]; split <;> omega)
    _ = _ := by simp

lemma end_mem {x y : V} {T : Finset (Sym2 V)} (h : s(x, y) ∈ T) : x ∈ ends T := by
  classical exact mem_biUnion.mpr ⟨_, h, by simp⟩

/-- A walk of length at most `r + 1` starting outside the radius-`r` neighborhood of all
cut endpoints cannot traverse a cut edge, not even as its last edge. -/
lemma near_clean {T : Finset (Sym2 V)} {W : Finset V} (hw : ends T ⊆ W)
    {r : ℕ} {x y : V} (hn : Near G (r + 1) x y) (hfar : ∀ v ∈ W, ¬ Near G r x v) :
    Near (G.deleteEdges (↑T : Set _)) (r + 1) x y := by
  classical
  obtain ⟨p, hp⟩ := hn
  have hav : ∀ e ∈ p.edges, e ∉ (↑T : Set _) := by
    intro e he hT
    induction e with | h a b =>
      obtain ⟨j, hj, heq⟩ := ((p.mk_mem_edges_iff_exists).mp he)
      have hW := hw (end_mem (x := p.getVert j) (y := p.getVert (j + 1)) (heq ▸ hT))
      exact hfar _ hW ⟨p.take j, by simp; omega⟩
  exact ⟨p.toDeleteEdges _ hav, by simpa [Walk.toDeleteEdges] using hp⟩

/-- Let `B i` be the radius-`i` neighborhood of all endpoints accumulated through scale `i`.
Each new layer can still reach its covering centers after the scale-`i` cut. -/
lemma makeLayers {L : ℕ → ℕ} (T : ℕ → Finset (Sym2 V)) (tcard : ∀ i, (T i).card ≤ i)
    (tclean : ∀ i, NoShortOddWalk (G.deleteEdges (↑(T i) : Set _)) (L i))
    (hnum : ∀ i, 2 * (((i + 2) * (i + 2) * 2) * (2 * (i + 1) + 1) + (i + 1)) + 1 ≤ L i) :
    ∃ B : ℕ → Set V, B 0 = ∅ ∧ (∀ i, B i ⊆ B (i + 1)) ∧
      (∀ i x, x ∈ B i → ∀ y, G.Adj x y → y ∈ B (i + 1)) ∧
      (∀ i, BipartiteOn G (B (i + 1) \ B i)) ∧ (∀ i, (↑(ends (T i)) : Set V) ⊆ B i) := by
  classical
  -- Only T_i, not the cumulative union, needs to be removed. Accumulate centers.
  let W (i : ℕ) := (range (i + 1)).biUnion (fun j => ends (T j))
  have wc (i : ℕ) : (W i).card ≤ (i + 1) * (i + 1) * 2 := calc
    (W i).card ≤ ∑ j ∈ range (i + 1), (ends (T j)).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range (i + 1), ((i + 1) * 2) := sum_le_sum (fun j hj =>
          (ends_card _).trans (Nat.mul_le_mul_right 2 ((tcard j).trans (by simpa using (mem_range.mp hj).le))))
    _ = _ := by simp [Nat.mul_assoc]
  have wmem (i : ℕ) : ends (T i) ⊆ W i := fun x hx => mem_biUnion.mpr ⟨i, by simp, hx⟩
  have wm (i : ℕ) : W i ⊆ W (i + 1) := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j, mem_range.mpr (by have := mem_range.mp hj; omega), hx⟩
  let B (i : ℕ) : Set V := { x | ∃ z ∈ W i, Near G i x z }
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · have hT : T 0 = ∅ := by simpa using tcard 0
    ext x
    simp [B, W, hT, ends]
  · rintro i x ⟨z, hz, h⟩
    exact ⟨z, wm i hz, h.monoR (by omega)⟩
  · rintro i x ⟨z, hz, h⟩ y hxy
    refine ⟨z, wm i hz, ((show Near G 1 y x from ⟨hxy.symm.toWalk, by simp⟩).cat h).monoR (by omega)⟩
  · intro i
    let S := B (i + 1) \ B i
    let H := G.deleteEdges (↑(T i) : Set _)
    have hS : BipartiteOn H S := by
      apply biOn_cover (tclean i) (C := W (i + 1)) (r := i + 1)
      · rintro x ⟨⟨z, hz, h⟩, hfar⟩
        exact ⟨z, hz, (near_clean (wmem i) h (fun v hv q => hfar ⟨v, hv, q⟩)).rev⟩
      · exact le_trans (by gcongr; exact wc (i + 1)) (hnum i)
    obtain ⟨c, hc⟩ := hS
    refine ⟨c, fun x hx y hy hxy => hc x hx y hy (deleteEdges_adj.mpr ⟨hxy, ?_⟩)⟩
    intro he
    exact hx.2 ⟨x, wmem i (end_mem he), Near.refl ..⟩
  · intro i x hx
    exact ⟨x, wmem i hx, Near.refl ..⟩

/-! ## Four-coloring the graph -/

noncomputable def slice (B : ℕ → Set V) (x : V) : ℕ := sInf { i | x ∈ B (i + 1) }

lemma slice_le {B : ℕ → Set V} {x : V} {i : ℕ} (h : x ∈ B (i + 1)) : slice B x ≤ i :=
  csInf_le (OrderBot.bddBelow _) h

lemma slice_mem {B : ℕ → Set V} {x : V} (B0 : B 0 = ∅) (hu : ∃ i, x ∈ B (i + 1)) :
    x ∈ B (slice B x + 1) \ B (slice B x) := by
  have hmem := csInf_mem (s := {i | x ∈ B (i + 1)}) hu
  refine ⟨hmem, ?_⟩
  intro h
  cases hi : slice B x with
  | zero => simp [hi, B0] at h
  | succ k => have h' := slice_le (i := k) (hi ▸ h); omega

/-- All layers are bipartite, and no edge skips a layer. The remaining graph is bipartite too. -/
theorem colorable_four (hloc : LocalEdits G slow) : G.Colorable 4 := by
  classical
  choose T tcard tclean using cuts_at_scale hloc
  obtain ⟨B, B0, nested, neighbor, layers, ends_mem⟩ :=
    makeLayers T tcard tclean (by intro i; dsimp [lenAt]; nlinarith)
  choose color hc using layers
  let U : Set V := { x | ∃ i, x ∈ B (i + 1) }
  have Uadj {x y : V} (hx : x ∈ U) (hxy : G.Adj x y) : y ∈ U := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i + 1, neighbor (i + 1) x hi y hxy⟩
  have step {x y : V} (hx : x ∈ U) (hxy : G.Adj x y) : slice B y ≤ slice B x + 1 :=
    slice_le (neighbor (slice B x + 1) x (slice_mem B0 hx).1 y hxy)
  -- Off the union of the layers, *every* closed walk is even. For a given walk,
  -- choose the scale using its length. All edges of this induced graph survive the cut.
  have outside : (G.induce Uᶜ).Colorable 2 := by
    apply two_colorable_iff_forall_loop_even.mpr
    intro x p
    let i := p.length
    let H := G.deleteEdges (↑(T i) : Set _)
    let lift : G.induce Uᶜ →g H := {
      toFun := Subtype.val
      map_rel' := by
        intro x y hxy
        refine deleteEdges_adj.mpr ⟨hxy, ?_⟩
        intro he
        exact x.property ⟨i, nested i (ends_mem i (end_mem he))⟩ }
    have hlen : (p.map lift).length ≤ lenAt i := by
      rw [Walk.length_map]
      dsimp [lenAt, i]
      ring_nf
      omega
    exact Nat.even_iff.mpr (by simpa using tclean i _ (p.map lift) hlen)
  obtain ⟨outer⟩ := outside
  -- The layer parity chooses the palette, and the layer coloring chooses its entry.
  let col (x : V) : Fin 4 := if hx : x ∈ U then
      ⟨2 * (slice B x % 2) + (color (slice B x) x).val, by omega⟩ else
      ⟨(outer ⟨x, hx⟩).val, by omega⟩
  refine ⟨Coloring.mk col ?_⟩
  intro x y hxy he
  by_cases hx : x ∈ U
  · have hy := Uadj hx hxy
    have he' := congrArg Fin.val he
    simp only [col, dif_pos hx, dif_pos hy] at he'
    have h₁ := step hx hxy
    have h₂ := step hy hxy.symm
    have hi : slice B x = slice B y := by omega
    exact hc _ _ (slice_mem B0 hx) _ (hi ▸ slice_mem B0 hy) hxy
      (Fin.ext (by simpa only [hi, Nat.add_left_cancel_iff] using he'))
  · have hy : y ∉ U := fun h => hx (Uadj h hxy.symm)
    have he' := congrArg Fin.val he
    simp only [col, dif_neg hx, dif_neg hy] at he'
    exact outer.valid (show (G.induce Uᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) (Fin.ext he')

end Erdos74.Obstruction
