import Submission.MooreDirections
import Submission.LatinFrame

/-!
# Quantitative extraction of a dense Latin frame

The input is an ordinary finite simple graph, after any degree trimming. There
is no forbidden-subgraph assumption. All coordinate and cell labels are in the
original vertex type. `extract_frame` is the aggregate-defect entry point;
`frame_of_directions` allows other methods of selecting the three directions.
-/

namespace Erdos713.Moore

open Finset SimpleGraph Erdos713.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Extra geometric information on top of `Geom.Frame`: the three directions
join uniquely, the palettes are the entire punctured neighborhoods minus the named
labels, and a cell's coordinate is its unique common neighbor with the direction,
even before restricting to the palette. -/
structure ExactAxes (F : Frame G) : Prop where
  uv : codeg G F.u F.v = 1
  uw : codeg G F.u F.w = 1
  vw : codeg G F.v F.w = 1
  Xeq : F.X = G.neighborFinset F.u \ {F.l, F.u, F.v, F.w}
  Yeq : F.Y = G.neighborFinset F.v \ {F.l, F.u, F.v, F.w}
  Zeq : F.Z = G.neighborFinset F.w \ {F.l, F.u, F.v, F.w}
  uniqueX : ∀ (a : F.S) (i : V), G.Adj F.u i → G.Adj (a : V) i → i = (F.x a : V)
  uniqueY : ∀ (a : F.S) (i : V), G.Adj F.v i → G.Adj (a : V) i → i = (F.y a : V)
  uniqueZ : ∀ (a : F.S) (i : V), G.Adj F.w i → G.Adj (a : V) i → i = (F.z a : V)

/-- All three palette sizes lie in `[lo,hi]`, and at most `loss` vertices were
removed from the set of possible cell labels. -/
structure Sizes (F : Frame G) (lo hi loss : ℕ) : Prop where
  Xbounds : lo ≤ F.X.card ∧ F.X.card ≤ hi
  Ybounds : lo ≤ F.Y.card ∧ F.Y.card ≤ hi
  Zbounds : lo ≤ F.Z.card ∧ F.Z.card ≤ hi
  coverage : Fintype.card V ≤ F.S.card + loss

omit [DecidableRel G.Adj] in
/-- Padded alphabet size. -/
theorem Sizes.K_bounds {F : Frame G} {lo hi loss : ℕ} (h : Sizes G F lo hi loss) :
    lo ≤ F.K ∧ F.K ≤ hi :=
  ⟨h.Xbounds.1.trans F.card_X_le_K,
   max_le (max_le h.Xbounds.2 h.Ybounds.2) h.Zbounds.2⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- A coordinate pair determines a cell, also after padding. -/
theorem card_T_le_sq (F : Frame G) : F.T.card ≤ F.K ^ 2 := by
  let f (a : F.S) : F.X × F.Y := (F.x a, F.y a)
  have hf : Function.Injective f := fun _ _ h => F.xy (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [F.card_T]
  calc
    _ ≤ F.X.card * F.Y.card := by simpa using Fintype.card_le_of_injective f hf
    _ ≤ _ := by simpa [sq] using Nat.mul_le_mul F.card_X_le_K F.card_Y_le_K

omit [DecidableRel G.Adj] in
/-- Direct hole bound for the downstream Latin theorem. The scale mismatch is
explicit so `n` need not be a square. -/
theorem Sizes.holes_le {F : Frame G} {lo hi loss : ℕ} (h : Sizes G F lo hi loss) :
    F.K ^ 2 - F.T.card ≤ (hi ^ 2 - Fintype.card V) + loss := by
  rw [F.card_T]
  have := Nat.pow_le_pow_left (h.K_bounds.2) 2
  have := h.coverage
  omega

/-- Every point paying for a repeated pair of palette coordinates. -/
private def repeatCells (X Y : Finset V) : Finset V :=
  X.biUnion fun x => Y.biUnion fun y => repeats G x y

private theorem card_repeatCells_le (X Y : Finset V) :
    (repeatCells G X Y).card ≤ cost G X Y :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)

/-- Deleting `L` and all its neighbors both separates the label palettes from
cells and prevents any join of a cell to a direction from using a deleted label. -/
private def excludedArea (L : Finset V) : Finset V := L ∪ L.biUnion (fun d => G.neighborFinset d)

private theorem card_area_le (L : Finset V) {D : ℕ} (hd : ∀ u, G.degree u ≤ D) :
    (excludedArea G L).card ≤ L.card + L.card * D :=
  (card_union_le ..).trans <| Nat.add_le_add_left
    (card_biUnion_le_card_mul L _ D (fun u _ => hd u)) _

private theorem pencils {l u v : V} {L : Finset V} {t : ℕ} (hl : l ∈ L)
    (hu : G.Adj l u) (hv : G.Adj l v) (h : Clean G t u v) :
    Disjoint (G.neighborFinset u \ L) (G.neighborFinset v \ L) ∧
    cost G (G.neighborFinset u \ L) (G.neighborFinset v \ L) ≤ t := by
  have only_l {i : V} (hiu : i ∈ G.neighborFinset u) (hiv : i ∈ G.neighborFinset v) : i = l :=
    card_le_one.mp h.one.le _ (mem_inter.mpr ⟨hiu, hiv⟩) l ((mem_common G).mpr ⟨hu.symm, hv.symm⟩)
  have sub1 : G.neighborFinset u \ L ⊆ G.neighborFinset u \ G.neighborFinset v := by
    intro i hi
    obtain ⟨hiu, hiL⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hiu, fun hiv => hiL ((only_l hiu hiv).symm ▸ hl)⟩
  have sub2 : G.neighborFinset v \ L ⊆ G.neighborFinset v \ G.neighborFinset u := by
    intro i hi
    obtain ⟨hiv, hiL⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hiv, fun hiu => hiL ((only_l hiu hiv).symm ▸ hl)⟩
  exact ⟨disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp (sub1 hi)).2 (mem_sdiff.mp hj).1),
    (cost_mono G sub1 sub2).trans h.cheap⟩

private theorem axis {S L : Finset V} {u : V} (hu : u ∈ L)
    (harea : ∀ a : S, (a : V) ∉ excludedArea G L) (hok : ∀ a : S, (a : V) ∉ misses G u) :
    ∃ f : S → ↥(G.neighborFinset u \ L), (∀ a : S, G.Adj (a : V) (f a : V)) ∧
      (∀ (a : S) (i : V), G.Adj u i → G.Adj (a : V) i → i = (f a : V)) := by
  have hex (a : S) : ∃ i : ↥(G.neighborFinset u \ L), G.Adj (a : V) (i : V) ∧
      ∀ j : V, G.Adj u j → G.Adj (a : V) j → j = (i : V) := by
    have hau : (a : V) ≠ u := fun h => harea a (mem_union_left _ (h.symm ▸ hu))
    have hc : codeg G u a = 1 := by
      by_contra h
      exact hok a (mem_filter.mpr ⟨mem_univ _, hau, h⟩)
    obtain ⟨i, heq⟩ := card_eq_one.mp hc
    have hi : i ∈ common G u a := by simp [heq]
    obtain ⟨hui, hai⟩ := (mem_common G).mp hi
    have hL : i ∉ L := fun h => harea a <| mem_union_right _
      (mem_biUnion.mpr ⟨i, h, (G.mem_neighborFinset i a).mpr hai.symm⟩)
    refine ⟨⟨i, mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hui, hL⟩⟩, hai, ?_⟩
    intro j huj haj
    have hj : j ∈ common G u a := (mem_common G).mpr ⟨huj, haj⟩
    simpa [heq] using hj
  exact ⟨fun a => (hex a).choose, fun a => (hex a).choose_spec.1, fun a => (hex a).choose_spec.2⟩

private theorem pair_inj {X Y S : Finset V} (hdis : Disjoint X Y) (f : S → X) (g : S → Y)
    (hf : ∀ a : S, G.Adj (a : V) (f a : V)) (hg : ∀ a : S, G.Adj (a : V) (g a : V))
    (havoid : ∀ a : S, (a : V) ∉ repeatCells G X Y) :
    ∀ {a b : S}, f a = f b → g a = g b → a = b := by
  intro a b h1 h2
  have hmem (c : S) : (c : V) ∈ common G (f c) (g c) :=
    (mem_common G).mpr ⟨(hf c).symm, (hg c).symm⟩
  have hne : (f a : V) ≠ (g a : V) := fun h =>
    disjoint_left.mp hdis (f a).2 (h.symm ▸ (g a).2)
  have hle : codeg G (f a) (g a) ≤ 1 := by
    by_contra! hgt
    apply havoid a
    exact mem_biUnion.mpr ⟨f a, (f a).2, mem_biUnion.mpr ⟨g a, (g a).2,
      by simpa [repeats, hne, hgt] using hmem a⟩⟩
  exact Subtype.ext (card_le_one.mp hle _ (hmem a) _ (by rw [h1, h2]; exact hmem b))

omit [Fintype V] in
private theorem union3_le (A B C : Finset V) :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card :=
  (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)

/-- Build a frame from one sampled star. Puncturing costs at most four vertices
per palette. The losses from the cell set are the four labels, their neighborhoods,
three miss sets, and the three repeated-join costs. -/
theorem frame_of_directions {B : Finset V} {t : ℕ} (C : Directions G B t)
    {lo hi D m : ℕ} (hd : ∀ u, G.degree u ≤ D)
    (hgood : ∀ u ∉ B, lo ≤ G.degree u ∧ G.degree u ≤ hi ∧ (misses G u).card ≤ m) :
    ∃ F : Frame G, ExactAxes G F ∧ Sizes G F (lo-4) hi (4 + 4*D + 3*m + 3*t) := by
  let L : Finset V := {C.l, C.u, C.v, C.w}
  let X := G.neighborFinset C.u \ L
  let Y := G.neighborFinset C.v \ L
  let Z := G.neighborFinset C.w \ L
  have nodup : [C.l, C.u, C.v, C.w].Nodup := by
    simp [C.lu.ne, C.lv.ne, C.lw.ne, C.uv.ne, C.uw.ne, C.vw.ne]
  have cardL : L.card = 4 := by simp [L, C.lu.ne, C.lv.ne, C.lw.ne, C.uv.ne, C.uw.ne, C.vw.ne]
  have hl : C.l ∈ L := by simp [L]
  obtain ⟨(dxy : Disjoint X Y), (cxy : cost G X Y ≤ t)⟩ := pencils G hl C.lu C.lv C.uv
  obtain ⟨(dxz : Disjoint X Z), (cxz : cost G X Z ≤ t)⟩ := pencils G hl C.lu C.lw C.uw
  obtain ⟨(dyz : Disjoint Y Z), (cyz : cost G Y Z ≤ t)⟩ := pencils G hl C.lv C.lw C.vw
  let M := misses G C.u ∪ misses G C.v ∪ misses G C.w
  let P := repeatCells G X Y ∪ repeatCells G X Z ∪ repeatCells G Y Z
  let S := univ \ (excludedArea G L ∪ M ∪ P)
  have avoid (a : S) : (a : V) ∉ excludedArea G L ∧ (a : V) ∉ M ∧ (a : V) ∉ P := by
    simpa [S, not_or, and_assoc] using a.2
  have miss (a : S) : (a : V) ∉ misses G C.u ∧ (a : V) ∉ misses G C.v ∧ (a : V) ∉ misses G C.w := by
    simpa [M, not_or, and_assoc] using (avoid a).2.1
  have rep (a : S) : (a : V) ∉ repeatCells G X Y ∧ (a : V) ∉ repeatCells G X Z ∧
      (a : V) ∉ repeatCells G Y Z := by simpa [P, not_or, and_assoc] using (avoid a).2.2
  obtain ⟨x, ax, ux⟩ := axis G (S := S) (show C.u ∈ L by simp [L])
    (fun a => (avoid a).1) (fun a => (miss a).1)
  obtain ⟨y, ay, uy⟩ := axis G (S := S) (show C.v ∈ L by simp [L])
    (fun a => (avoid a).1) (fun a => (miss a).2.1)
  obtain ⟨z, az, uz⟩ := axis G (S := S) (show C.w ∈ L by simp [L])
    (fun a => (avoid a).1) (fun a => (miss a).2.2)
  have palArea {d : V} (h : d ∈ L) : G.neighborFinset d \ L ⊆ excludedArea G L :=
    fun _ hi => mem_union_right _ (mem_biUnion.mpr ⟨d, h, (mem_sdiff.mp hi).1⟩)
  have scope : L ∪ X ∪ Y ∪ Z ⊆ excludedArea G L := union_subset (union_subset
    (union_subset subset_union_left (palArea (by simp [L] : C.u ∈ L)))
    (palArea (by simp [L] : C.v ∈ L))) (palArea (by simp [L] : C.w ∈ L))
  let F : Frame G := {
    l := C.l, u := C.u, v := C.v, w := C.w, labels_nodup := nodup,
    lu := C.lu, lv := C.lv, lw := C.lw,
    X := X, Y := Y, Z := Z, S := S, disjXY := dxy, disjXZ := dxz, disjYZ := dyz,
    coord_labels := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨sdiff_disjoint, sdiff_disjoint⟩,
      sdiff_disjoint⟩,
    cells_disjoint := disjoint_left.mpr (fun a ha h => (avoid ⟨a, ha⟩).1 (scope h)),
    uX := fun _ h => (G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1,
    vY := fun _ h => (G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1,
    wZ := fun _ h => (G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1,
    x := x, y := y, z := z, ax := ax, ay := ay, az := az,
    xy := pair_inj G dxy x y ax ay (fun a => (rep a).1),
    xz := pair_inj G dxz x z ax az (fun a => (rep a).2.1),
    yz := pair_inj G dyz y z ay az (fun a => (rep a).2.2) }
  have boundAxis (d : V) (h : d ∉ B) : lo-4 ≤ (G.neighborFinset d \ L).card ∧
      (G.neighborFinset d \ L).card ≤ hi := by
    have h1 := card_le_card_sdiff_add_card (s := G.neighborFinset d) (t := L)
    rw [card_neighborFinset_eq_degree, cardL] at h1
    exact ⟨by have := (hgood d h).1; omega, (card_le_card sdiff_subset).trans (hgood d h).2.1⟩
  refine ⟨F, ⟨C.uv.one, C.uw.one, C.vw.one, rfl, rfl, rfl, ux, uy, uz⟩,
    ⟨boundAxis _ C.gu, boundAxis _ C.gv, boundAxis _ C.gw, ?_⟩⟩
  have hM : M.card ≤ 3*m := by
    have := union3_le (misses G C.u) (misses G C.v) (misses G C.w)
    have := (hgood _ C.gu).2.2
    have := (hgood _ C.gv).2.2
    have := (hgood _ C.gw).2.2
    dsimp only [M]; omega
  have hP : P.card ≤ 3*t := by
    have := union3_le (repeatCells G X Y) (repeatCells G X Z) (repeatCells G Y Z)
    have := (card_repeatCells_le G X Y).trans cxy
    have := (card_repeatCells_le G X Z).trans cxz
    have := (card_repeatCells_le G Y Z).trans cyz
    dsimp only [P]; omega
  have hA := card_area_le G L hd
  rw [cardL] at hA
  have := union3_le (excludedArea G L) M P
  have hfull := card_sdiff_add_card_eq_card (subset_univ (excludedArea G L ∪ M ∪ P))
  rw [card_univ] at hfull
  change Fintype.card V ≤ S.card + _
  dsimp only [S]; omega

/-- **Aggregate graph-to-frame extraction.** Write `n = card V`, `J = missTotal G`
and `R = repeatMass G`. The lower threshold on `k` and the two numerical smallness
tests just ensure that the three-direction sampler succeeds. The output error is
`4 + 8k + 3⌊1000J/n⌋ + 3⌊1000R/n⌋`, not a fixed fraction of `n`.
Thus for `k² ~ n`, `a = o(k)`, and `J,R = o(n²)`, the alphabet has size
`(1+o(1))k` and all but `o(n)` cells survive. -/
theorem extract_frame (k a : ℕ) (hn : 0 < Fintype.card V) (hk : 100 ≤ k)
    (ha : 2*a ≤ k) (hd : ∀ u, G.degree u ≤ 2*k)
    (hb : 1000 * (degreeBad G k a).card ≤ Fintype.card V)
    (hr : 1000 * repeatMass G ≤ Fintype.card V * k^2) :
    ∃ F : Frame G, ExactAxes G F ∧ Sizes G F (k-a-4) (k+a)
      (4 + 8*k + 3*cutoff (Fintype.card V) (missTotal G) + 3*cutoff (Fintype.card V) (repeatMass G)) := by
  obtain ⟨C⟩ := sample_of_aggregates G k a hn hk ha hd hb hr
  simpa [← Nat.mul_assoc] using frame_of_directions G C hd (fun u hu => outside_rejected G hu)

end Erdos713.Moore
