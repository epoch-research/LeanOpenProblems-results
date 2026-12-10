import Submission.PathBounds

/-!
# Bipartite minimum-degree cores and forest embeddings

`exists_induced_soup_avoiding` prunes opposite shores away from a forbidden
set. `SoupCore.embed_forest_avoiding` embeds any forest of order at most the
minimum degree with its given two-coloring. The two results can be used
together via `exists_soupForest_embedding`. Only the shores must be finite.

For finite hosts, `rich_soup_data` derives the degree and shore hypotheses
from rich links; `exists_induced_soup_of_rich` and
`exists_forest_embedding_of_rich_of_proportion` are the resulting applications.
-/

namespace Erdos571.SP

open Finset Function

variable {V W : Type*} {G : SimpleGraph V}

open scoped Classical in
/-- The neighbors of `v` in a specified finite set (no local-finiteness instance). -/
noncomputable def neighborsIn (G : SimpleGraph V) (v : V) (S : Finset V) : Finset V :=
  S.filter (G.Adj v)

@[simp] theorem mem_neighborsIn {v w : V} {S : Finset V} :
    w ∈ neighborsIn G v S ↔ w ∈ S ∧ G.Adj v w := by
  classical exact mem_filter

theorem neighborsIn_subset (v : V) (S : Finset V) : neighborsIn G v S ⊆ S :=
  fun _ h => (mem_neighborsIn.mp h).1

/-- The two (nonempty) shores of a core have minimum degree at least `h`
    *across the shores*. If the original shores were opposite host colors,
    this bounds the minimum degree of the actual induced bipartite graph. -/
structure SoupCore (G : SimpleGraph V) (h : ℕ) (Y B : Finset V) : Prop where
  disjoint : Disjoint Y B
  left_nonempty : Y.Nonempty
  right_nonempty : B.Nonempty
  left_degree : ∀ y ∈ Y, h ≤ (neighborsIn G y B).card
  right_degree : ∀ b ∈ B, h ≤ (neighborsIn G b Y).card

private noncomputable def crossCount (G : SimpleGraph V) (Y B : Finset V) : ℕ :=
  ∑ y ∈ Y, (neighborsIn G y B).card

private theorem crossCount_comm (Y B : Finset V) : crossCount G Y B = crossCount G B Y := by
  classical
  calc
    crossCount G Y B = ∑ b ∈ B, (Y.bipartiteBelow G.Adj b).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ = crossCount G B Y := by
      apply sum_congr rfl; intro b _
      congr 1
      ext y
      simp only [mem_bipartiteBelow, mem_neighborsIn, G.adj_comm (u := y) (v := b)]

/-- Removing a vertex of degree at most `q` preserves positive edge surplus. -/
private theorem crossCount_erase [DecidableEq V] {Y B : Finset V} {y : V} {q : ℕ}
    (hy : y ∈ Y) (hlow : (neighborsIn G y B).card ≤ q)
    (hm : q * (Y.card + B.card) < crossCount G Y B) :
    q * ((Y.erase y).card + B.card) < crossCount G (Y.erase y) B := by
  have he : crossCount G (Y.erase y) B + (neighborsIn G y B).card = crossCount G Y B :=
    sum_erase_add Y _ hy
  have hs : Y.card + B.card = ((Y.erase y).card + B.card) + 1 := by
    have := card_erase_add_one hy; omega
  rw [hs, Nat.mul_succ, ← he] at hm
  omega

/-- Minimize the total number of vertices among pairs with positive surplus. -/
private theorem exists_core_of_surplus {Y B : Finset V} (hd : Disjoint Y B) {q : ℕ}
    (hm : q * (Y.card + B.card) < crossCount G Y B) :
    ∃ U T : Finset V, U ⊆ Y ∧ T ⊆ B ∧ SoupCore G (q+1) U T := by
  classical
  let P := (Y.powerset ×ˢ B.powerset).filter (fun z =>
    q * (z.1.card + z.2.card) < crossCount G z.1 z.2)
  have memP (U T : Finset V) : (U,T) ∈ P ↔
      U ⊆ Y ∧ T ⊆ B ∧ q * (U.card + T.card) < crossCount G U T := by
    simp [P, and_assoc]
  obtain ⟨⟨U,T⟩, hut, hmin⟩ := P.exists_min_image (fun z => z.1.card + z.2.card)
    ⟨(Y,B), (memP _ _).mpr ⟨Subset.rfl, Subset.rfl, hm⟩⟩
  obtain ⟨hu, ht, hpos⟩ := (memP _ _).mp hut
  refine ⟨U, T, hu, ht, hd.mono hu ht, ?_, ?_, ?_, ?_⟩
  · apply nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [crossCount] at hpos
  · apply nonempty_iff_ne_empty.mpr
    rintro rfl
    rw [crossCount_comm] at hpos
    simp [crossCount] at hpos
  · intro y hy
    by_contra! hlow
    have hs := crossCount_erase hy (Nat.le_of_lt_succ hlow) hpos
    have hlt := hmin (U.erase y,T) ((memP _ _).mpr ⟨(erase_subset _ _).trans hu, ht, hs⟩)
    change U.card + T.card ≤ (U.erase y).card + T.card at hlt
    have := card_erase_add_one hy; omega
  · intro b hb
    by_contra! hlow
    have hp : q * (T.card + U.card) < crossCount G T U := by
      rwa [add_comm T.card, crossCount_comm]
    have hs := crossCount_erase hb (Nat.le_of_lt_succ hlow) hp
    rw [add_comm, crossCount_comm] at hs
    have hlt := hmin (U,T.erase b) ((memP _ _).mpr ⟨hu, (erase_subset _ _).trans ht, hs⟩)
    change U.card + T.card ≤ U.card + (T.erase b).card at hlt
    have := card_erase_add_one hb; omega

theorem SoupCore.le_left_card {Y B : Finset V} {h : ℕ} (C : SoupCore G h Y B) :
    h ≤ Y.card := by
  obtain ⟨b,hb⟩ := C.right_nonempty
  exact (C.right_degree b hb).trans (card_le_card (neighborsIn_subset ..))

theorem SoupCore.le_right_card {Y B : Finset V} {h : ℕ} (C : SoupCore G h Y B) :
    h ≤ B.card := by
  obtain ⟨y,hy⟩ := C.left_nonempty
  exact (C.left_degree y hy).trans (card_le_card (neighborsIn_subset ..))

private theorem le_degree_sdiff [DecidableEq V] (v : V) (S D : Finset V) :
    (neighborsIn G v S).card ≤ (neighborsIn G v (S \ D)).card + D.card := by
  have he : neighborsIn G v (S \ D) = neighborsIn G v S \ D := by
    ext w
    simp [and_assoc, and_comm, and_left_comm]
  rw [he]
  exact card_le_card_sdiff_add_card

/-- Deleting the forbidden set costs at most `D.card` neighbors per vertex.
    The extra unit of slack guarantees both shores survive even for `h = 0`. -/
theorem SoupCore.sdiff [DecidableEq V] {U T : Finset V} (D : Finset V) {h : ℕ}
    (C : SoupCore G (h+D.card+1) U T) : SoupCore G h (U \ D) (T \ D) := by
  have hne (S : Finset V) (hs : h+D.card+1 ≤ S.card) : (S \ D).Nonempty := by
    obtain ⟨x, hx, hxD⟩ := exists_mem_notMem_of_card_lt_card (show D.card < S.card by omega)
    exact ⟨x, mem_sdiff.mpr ⟨hx,hxD⟩⟩
  refine ⟨C.disjoint.mono sdiff_subset sdiff_subset, hne U C.le_left_card,
    hne T C.le_right_card, ?_, ?_⟩
  · intro y hy
    have := C.left_degree y (sdiff_subset hy)
    have := le_degree_sdiff (G := G) y T D
    omega
  · intro b hb
    have := C.right_degree b (sdiff_subset hb)
    have := le_degree_sdiff (G := G) b U D
    omega

/-- Generic soup pruning. Only the edge-mass inequality is needed;
    no upper bound on the ambient graph, or even a finite ambient type, is needed. -/
theorem exists_soupCore_avoiding {Y B : Finset V} (D : Finset V) {A h : ℕ}
    (hd : Disjoint Y B) (hdeg : ∀ y ∈ Y, A ≤ (neighborsIn G y B).card)
    (hmass : (h+D.card) * (Y.card+B.card) < A * Y.card) :
    ∃ Y' B' : Finset V, Y' ⊆ Y ∧ B' ⊆ B ∧ Disjoint Y' D ∧ Disjoint B' D ∧
      SoupCore G h Y' B' := by
  classical
  have he : A * Y.card ≤ crossCount G Y B := by
    calc A * Y.card = ∑ _y ∈ Y, A := by simp [mul_comm]
         _ ≤ _ := sum_le_sum hdeg
  obtain ⟨U, T, hU, hT, C⟩ := exists_core_of_surplus hd (hmass.trans_le he)
  exact ⟨U \ D, T \ D, sdiff_subset.trans hU, sdiff_subset.trans hT,
    sdiff_disjoint, sdiff_disjoint, C.sdiff D⟩

/-- Convenient common-scale form: `large = 2 * (h + D.card)` suffices.
    A lower proportion bound on `Y.card` is not needed once the mass is given. -/
theorem exists_soupCore_avoiding_of_scale {Y B : Finset V} (D : Finset V) {A h M : ℕ}
    (hd : Disjoint Y B) (hY : Y.card ≤ M) (hB : B.card ≤ M)
    (hdeg : ∀ y ∈ Y, A ≤ (neighborsIn G y B).card)
    (hmass : 2 * (h+D.card) * (M+1) < A * Y.card) :
    ∃ Y' B' : Finset V, Y' ⊆ Y ∧ B' ⊆ B ∧ Disjoint Y' D ∧ Disjoint B' D ∧
      SoupCore G h Y' B' := by
  apply exists_soupCore_avoiding D hd hdeg
  apply lt_of_le_of_lt _ hmass
  calc
    (h+D.card) * (Y.card+B.card) ≤ (h+D.card) * (2*(M+1)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Positive-proportion version. If both shores have size at most `M` and
    `Y` has size at least `c*M`, it suffices that `A*c > 2*(h+|D|)`. -/
theorem exists_soupCore_avoiding_of_proportion {Y B : Finset V} (D : Finset V) {A h M : ℕ}
    {c : ℝ} (hd : Disjoint Y B) (hM : 0 < M) (hY : Y.card ≤ M) (hB : B.card ≤ M)
    (hc : c * M ≤ Y.card) (hA : (2 : ℝ) * (h + D.card) < A * c)
    (hdeg : ∀ y ∈ Y, A ≤ (neighborsIn G y B).card) :
    ∃ Y' B' : Finset V, Y' ⊆ Y ∧ B' ⊆ B ∧ Disjoint Y' D ∧ Disjoint B' D ∧
      SoupCore G h Y' B' := by
  apply exists_soupCore_avoiding D hd hdeg
  have hs : (Y.card : ℝ) + B.card ≤ 2 * M := by exact_mod_cast (show Y.card+B.card ≤ 2*M by omega)
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hm' : ((h : ℝ) + D.card) * (Y.card+B.card) < A * (Y.card : ℝ) := calc
    _ ≤ ((h : ℝ) + D.card) * (2*M) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (2 * ((h : ℝ) + D.card)) * M := by ring
    _ < (A*c)*M := mul_lt_mul_of_pos_right hA hm
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc (by positivity)
  exact_mod_cast hm'

open scoped Classical in
/-- The natural minimum degree of the graph induced on the union of the two shores.
    This conclusion only uses cross-neighbors, irrespective of edges within a shore. -/
theorem SoupCore.induced_minDegree {Y B : Finset V} {h : ℕ} (C : SoupCore G h Y B) :
    h ≤ (G.induce (↑(Y ∪ B) : Set V)).minDegree := by
  classical
  let S := Y ∪ B
  let H := G.induce (S : Set V)
  obtain ⟨y, hy⟩ := C.left_nonempty
  let : Nonempty (S : Set V) := ⟨⟨y, mem_union_left _ hy⟩⟩
  apply H.le_minDegree_of_forall_le_degree
  intro v
  have bound (T : Finset V) (hT : T ⊆ S) : (neighborsIn G v.val T).card ≤ H.degree v := by
    let f (z : neighborsIn G v.val T) : H.neighborSet v :=
      ⟨⟨z.val, hT (mem_neighborsIn.mp z.prop).1⟩, (mem_neighborsIn.mp z.prop).2⟩
    rw [← H.card_neighborSet_eq_degree, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective f (fun a b he => Subtype.ext
      (congrArg (fun z : H.neighborSet v => z.val.val) he))
  rcases mem_union.mp v.prop with hY | hB
  · exact (C.left_degree _ hY).trans (bound B subset_union_right)
  · exact (C.right_degree _ hB).trans (bound Y subset_union_left)

open scoped Classical in
/-- If `Y` and `B` come from opposite host shores, the induced graph really
    is bipartite *with the specified sides*, not just abstractly bipartite. -/
theorem isBipartiteWith_induce_shores {L R : Set V} (hG : G.IsBipartiteWith L R)
    {Y B : Finset V} (hY : (Y : Set V) ⊆ L) (hB : (B : Set V) ⊆ R) :
    (G.induce (↑(Y ∪ B) : Set V)).IsBipartiteWith {v | v.val ∈ Y} {v | v.val ∈ B} := by
  classical
  refine ⟨Set.disjoint_left.mpr (fun _ hy hb => Set.disjoint_left.mp hG.disjoint (hY hy) (hB hb)), ?_⟩
  intro v w hadj
  change G.Adj v.val w.val at hadj
  rcases mem_union.mp v.prop with hv | hv <;> rcases mem_union.mp w.prop with hw | hw
  · exact False.elim (Set.disjoint_left.mp hG.disjoint (hY hw) (hG.mem_of_mem_adj (hY hv) hadj))
  · exact Or.inl ⟨hv, hw⟩
  · exact Or.inr ⟨hv, hw⟩
  · exact False.elim (Set.disjoint_left.mp hG.disjoint (hG.mem_of_mem_adj' (hB hv) hadj.symm) (hB hw))

open scoped Classical in
/-- Prune opposite host shores away from `D`; the induced graph on their
    surviving union is bipartite with those shores and has minimum degree `≥ h`. -/
theorem exists_induced_soup_avoiding {L R : Set V} (hG : G.IsBipartiteWith L R)
    {Y B : Finset V} (D : Finset V) {A h M : ℕ}
    (hYL : (Y : Set V) ⊆ L) (hBR : (B : Set V) ⊆ R) (hY : Y.card ≤ M) (hB : B.card ≤ M)
    (hdeg : ∀ y ∈ Y, A ≤ (neighborsIn G y B).card)
    (hmass : 2 * (h+D.card) * (M+1) < A * Y.card) :
    ∃ Y' B' : Finset V, Y' ⊆ Y ∧ B' ⊆ B ∧ Disjoint Y' D ∧ Disjoint B' D ∧
      SoupCore G h Y' B' ∧
      (G.induce (↑(Y' ∪ B') : Set V)).IsBipartiteWith {v | v.val ∈ Y'} {v | v.val ∈ B'} ∧
      h ≤ (G.induce (↑(Y' ∪ B') : Set V)).minDegree := by
  have hd : Disjoint Y B := Finset.disjoint_left.mpr (fun _ hy hb =>
    Set.disjoint_left.mp hG.disjoint (hYL hy) (hBR hb))
  obtain ⟨U,T,hU,hT,huD,htD,C⟩ := exists_soupCore_avoiding_of_scale D hd hY hB hdeg hmass
  exact ⟨U,T,hU,hT,huD,htD,C,isBipartiteWith_induce_shores hG (Set.Subset.trans hU hYL)
    (Set.Subset.trans hT hBR),C.induced_minDegree⟩

section Forest

/-- Every nonempty finite part of a forest contains a vertex with at most one
    neighbor in that part. Extend the induced forest to a tree on the same
    vertices, and take a leaf of that tree. -/
private theorem exists_leaf_in (F : SimpleGraph W) (hF : F.IsAcyclic) (S : Finset W)
    (hS : S.Nonempty) : ∃ v ∈ S, ∀ u ∈ S, ∀ w ∈ S, F.Adj v u → F.Adj v w → u = w := by
  classical
  let : Nonempty S := hS.to_subtype
  rcases subsingleton_or_nontrivial S with hs | hn
  · obtain ⟨v,hv⟩ := hS
    exact ⟨v, hv, fun u hu w hw _ _ => congrArg Subtype.val (hs.elim ⟨u,hu⟩ ⟨w,hw⟩)⟩
  · let H := F.induce (S : Set W)
    obtain ⟨T,hHT,_,hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
      (show H ≤ ⊤ from le_top) (hF.induce S)
    obtain ⟨v,hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    have hcard : (T.neighborFinset v).card ≤ 1 := by rw [T.card_neighborFinset_eq_degree, hv]
    refine ⟨v, v.prop, fun u hu w hw hvu hvw => ?_⟩
    have mem (u : W) (hu : u ∈ S) (hvu : F.Adj v.val u) : (⟨u,hu⟩ : S) ∈ T.neighborFinset v :=
      (T.mem_neighborFinset ..).mpr (hHT (show H.Adj v ⟨u,hu⟩ from hvu))
    exact congrArg Subtype.val (card_le_one_iff.mp hcard (mem u hu hvu) (mem w hw hvw))

/-- Placement on a finite subset. Off that subset the function has no obligations. -/
private theorem embed_forestOn {h : ℕ} {Y B : Finset V} (C : SoupCore G h Y B)
    (F : SimpleGraph W) (hF : F.IsAcyclic) (col : W → Bool)
    (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v) (S : Finset W) (hs : S.card ≤ h) :
    ∃ f : W → V, Set.InjOn f S ∧ (∀ v ∈ S, f v ∈ (if col v then Y else B)) ∧
      ∀ u ∈ S, ∀ v ∈ S, F.Adj u v → G.Adj (f u) (f v) := by
  classical
  let side (b : Bool) := if b then Y else B
  have hside (b : Bool) : h ≤ (side b).card := by
    cases b with
    | false => exact C.le_right_card
    | true => exact C.le_left_card
  have hcross (b : Bool) (x : V) (hx : x ∈ side (!b)) : h ≤ (neighborsIn G x (side b)).card := by
    cases b with
    | false => exact C.left_degree _ hx
    | true => exact C.right_degree _ hx
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨z, _⟩ := C.left_nonempty
      exact ⟨fun _ => z, by simp, by simp, by simp⟩
    obtain ⟨v, hv, hleaf⟩ := exists_leaf_in F hF S hne
    let T := S.erase v
    have ht : T.card < S.card := card_erase_lt_of_mem hv
    obtain ⟨f, hfi, hfc, hfe⟩ := ih T (erase_ssubset hv) (ht.le.trans hs)
    let used := T.image f
    have fresh (P : Finset V) (hP : h ≤ P.card) : ∃ z ∈ P, z ∉ used :=
      exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt (ht.trans_le (hs.trans hP)))
    -- For a new component use its whole prescribed shore. Otherwise choose
    -- a neighbor of the image of the unique already placed neighbor.
    obtain ⟨z,hzc,hzu,hze⟩ : ∃ z ∈ side (col v), z ∉ used ∧
        ∀ u ∈ T, F.Adj v u → G.Adj z (f u) := by
      by_cases hp : ∃ u ∈ T, F.Adj v u
      · obtain ⟨u,hu,hvu⟩ := hp
        have hcu : col u = !(col v) := Bool.eq_not_of_ne (hc hvu).symm
        have hfu : f u ∈ side (!(col v)) := hcu ▸ hfc u hu
        obtain ⟨z,hz,hnew⟩ := fresh _ (hcross (col v) _ hfu)
        obtain ⟨hzc,hadj⟩ := mem_neighborsIn.mp hz
        refine ⟨z,hzc,hnew,fun w hw hvw => ?_⟩
        rw [hleaf w (mem_of_mem_erase hw) u (mem_of_mem_erase hu) hvw hvu]
        exact hadj.symm
      · obtain ⟨z,hz,hnew⟩ := fresh _ (hside (col v))
        exact ⟨z,hz,hnew,fun u hu hvu => (hp ⟨u,hu,hvu⟩).elim⟩
    let g := Function.update f v z
    have gv : g v = z := Function.update_self ..
    have gold (u : W) (hu : u ∈ T) : g u = f u := Function.update_of_ne (ne_of_mem_erase hu) ..
    have gne (u : W) (hu : u ∈ T) : g u ≠ g v := by
      rw [gold u hu, gv]
      exact fun e => hzu (mem_image.mpr ⟨u,hu,e⟩)
    refine ⟨g, ?_, ?_, ?_⟩
    · intro a ha b hb he
      by_cases ea : a = v
      · subst a
        by_contra en
        exact gne b (mem_erase_of_ne_of_mem (Ne.symm en) hb) he.symm
      · have haT : a ∈ T := mem_erase_of_ne_of_mem ea ha
        by_cases eb : b = v
        · subst b; exact (gne a haT he).elim
        · have hbT : b ∈ T := mem_erase_of_ne_of_mem eb hb
          rw [gold a haT, gold b hbT] at he
          exact hfi haT hbT he
    · intro a ha
      by_cases ea : a = v
      · subst a; rw [gv]; exact hzc
      · have haT : a ∈ T := mem_erase_of_ne_of_mem ea ha
        rw [gold a haT]; exact hfc a haT
    · intro a ha b hb hab
      by_cases ea : a = v
      · subst a
        have hbT : b ∈ T := mem_erase_of_ne_of_mem hab.ne.symm hb
        rw [gv, gold b hbT]; exact hze b hbT hab
      · have haT : a ∈ T := mem_erase_of_ne_of_mem ea ha
        by_cases eb : b = v
        · subst b; rw [gold a haT, gv]; exact (hze a haT hab.symm).symm
        · have hbT : b ∈ T := mem_erase_of_ne_of_mem eb hb
          rw [gold a haT, gold b hbT]; exact hfe a haT b hbT hab

/-- A soup of minimum degree `h` contains every forest on at most `h` vertices
    with its *chosen* proper two-coloring, including isolated vertices and the
    empty forest. No enumeration, ordering, or `Fintype` argument is needed. -/
theorem SoupCore.embed_forest [Finite W] {h : ℕ} {Y B : Finset V} (C : SoupCore G h Y B)
    (F : SimpleGraph W) (hF : F.IsAcyclic) (col : W → Bool)
    (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v) (hs : Nat.card W ≤ h) :
    ∃ f : W ↪ V, (∀ v, f v ∈ (if col v then Y else B)) ∧
      ∀ ⦃u v⦄, F.Adj u v → G.Adj (f u) (f v) := by
  classical
  let := Fintype.ofFinite W
  obtain ⟨f,hi,hc',he⟩ := embed_forestOn C F hF col hc univ (by simpa [Nat.card_eq_fintype_card] using hs)
  exact ⟨⟨f, fun _ _ e => hi (mem_univ _) (mem_univ _) e⟩, fun v => hc' v (mem_univ _),
    fun {_ _} e => he _ (mem_univ _) _ (mem_univ _) e⟩

/-- The embedding into a pruned soup explicitly avoids the forbidden vertices. -/
theorem SoupCore.embed_forest_avoiding [Finite W] {h : ℕ} {Y B D : Finset V} (C : SoupCore G h Y B)
    (hYD : Disjoint Y D) (hBD : Disjoint B D) (F : SimpleGraph W) (hF : F.IsAcyclic)
    (col : W → Bool) (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v) (hs : Nat.card W ≤ h) :
    ∃ f : W ↪ V, (∀ v, f v ∉ D) ∧ (∀ v, col v = true → f v ∈ Y) ∧
      (∀ v, col v = false → f v ∈ B) ∧ ∀ ⦃u v⦄, F.Adj u v → G.Adj (f u) (f v) := by
  obtain ⟨f,hcol,he⟩ := C.embed_forest F hF col hc hs
  have hY (v) (hv : col v = true) : f v ∈ Y := by simpa [hv] using hcol v
  have hB (v) (hv : col v = false) : f v ∈ B := by simpa [hv] using hcol v
  refine ⟨f, fun v => ?_, hY, hB, he⟩
  cases hv : col v with
  | false => exact Finset.disjoint_left.mp hBD (hB v hv)
  | true => exact Finset.disjoint_left.mp hYD (hY v hv)

/-- End-to-end finite API: the minimum-degree core and the colored, forbidden-set-
    avoiding embedding into that very core, starting from the original degree mass. -/
theorem exists_soupForest_embedding [Finite W] {Y B : Finset V} (D : Finset V) {A h M : ℕ}
    (hd : Disjoint Y B) (hY : Y.card ≤ M) (hB : B.card ≤ M)
    (hdeg : ∀ y ∈ Y, A ≤ (neighborsIn G y B).card)
    (hmass : 2 * (h+D.card) * (M+1) < A * Y.card)
    (F : SimpleGraph W) (hF : F.IsAcyclic) (col : W → Bool)
    (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v) (hs : Nat.card W ≤ h) :
    ∃ Y' B' : Finset V, Y' ⊆ Y ∧ B' ⊆ B ∧ Disjoint Y' D ∧ Disjoint B' D ∧ SoupCore G h Y' B' ∧
      ∃ f : W ↪ V, (∀ v, f v ∉ D) ∧ (∀ v, col v = true → f v ∈ Y') ∧
        (∀ v, col v = false → f v ∈ B') ∧ ∀ ⦃u v⦄, F.Adj u v → G.Adj (f u) (f v) := by
  obtain ⟨U,T,hU,hT,huD,htD,C⟩ := exists_soupCore_avoiding_of_scale D hd hY hB hdeg hmass
  exact ⟨U,T,hU,hT,huD,htD,C,C.embed_forest_avoiding huD htD F hF col hc hs⟩

end Forest

section RichLinks

/-- `Γ_j(x)`: ends of injective paths of **exactly** `j` edges from `x`.
    This is not required to be a sphere for shortest-path distance. -/
noncomputable def pathEnds [Finite V] (G : SimpleGraph V) (j : ℕ) (x : V) : Finset V :=
  (Set.toFinite {y : V | ∃ p : Path G j, p.start = x ∧ p.finish = y}).toFinset

@[simp] theorem mem_pathEnds [Finite V] {j : ℕ} {x y : V} :
    y ∈ pathEnds G j x ↔ ∃ p : Path G j, p.start = x ∧ p.finish = y :=
  Set.Finite.mem_toFinset _

/-- Count fixed-start paths before projecting to their ends. -/
theorem card_pathEnds_le_of_maxDegree [Fintype V] [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : G.maxDegree ≤ Δ) (j : ℕ) (x : V) : (pathEnds G j x).card ≤ Δ^j := by
  classical
  let P := univ.filter (fun p : Path G j => p.start = x)
  have he : pathEnds G j x = P.image Path.finish := by
    ext y
    simp [P]
  rw [he]
  exact card_image_le.trans (card_paths_through_le hΔ (0 : Fin (j+1)) x)

/-- Degree-bound interface using only `Finite V` and natural cardinalities. -/
theorem card_pathEnds_le [Finite V] {Δ : ℕ} (hΔ : ∀ v, Nat.card (G.neighborSet v) ≤ Δ)
    (j : ℕ) (x : V) : (pathEnds G j x).card ≤ Δ^j := by
  classical
  let := Fintype.ofFinite V
  apply card_pathEnds_le_of_maxDegree (G.maxDegree_le_of_forall_degree_le Δ ?_)
  intro v
  simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] using hΔ v

theorem Rich.mem_pathEnds [Finite V] {j A : ℕ} {x y : V} (hr : Rich G j A x y) :
    y ∈ pathEnds G j x := by
  obtain ⟨p,hx,hy,_⟩ := hr ∅ (by simp)
  exact SP.mem_pathEnds.mpr ⟨p,hx,hy⟩

/-- A rich link of length `j ≥ 2` gives **more than** `A` choices of final
    neighbor. Otherwise the set of all such neighbors would itself be an
    allowed forbidden set, yet every such path visits one internally. -/
theorem Rich.lt_card_neighborsIn_pathEnds [Finite V] {j A : ℕ} {x y : V}
    (hr : Rich G j A x y) (hj : 2 ≤ j) :
    A < (neighborsIn G y (pathEnds G (j-1) x)).card := by
  by_contra! h
  obtain ⟨p,hx,hy,hav⟩ := hr _ h
  let i : Fin j := ⟨j-1, by omega⟩
  let t := i.castSucc
  have ht₀ : 0 < t.val := by change 0 < j-1; omega
  have ht₁ : t.val < j := i.isLt
  have hlast : i.succ = Fin.last j := Fin.ext (by change j-1+1 = j; omega)
  have hed := (p.property i).symm
  rw [hlast] at hed
  apply hav t ht₀ ht₁
  refine mem_neighborsIn.mpr ⟨SP.mem_pathEnds.mpr ⟨p.take t, (p.take_start t).trans hx, p.take_finish t⟩, ?_⟩
  rw [← hy]; exact hed

private def hopColor (b : Bool) : ℕ → Bool
  | 0 => b
  | n+1 => !(hopColor b n)

private theorem color_path_finish {j : ℕ} (p : Path G j) (side : V → Bool)
    (hs : ∀ ⦃u v⦄, G.Adj u v → side u ≠ side v) :
    side p.finish = hopColor (side p.start) j := by
  have allPos (t : Fin (j+1)) : side (p.val t) = hopColor (side p.start) t.val := by
    induction t using Fin.induction with
    | zero => rfl
    | succ i ih =>
      change side (p.val i.succ) = !(hopColor (side p.start) i.castSucc.val)
      rw [← ih]
      exact Bool.eq_not_of_ne (hs (p.property i)).symm
  exact allPos (Fin.last j)

/-- In a bipartite host the two consecutive path-end sets lie on opposite
    actual host shores. No choice of host coloring is an input. -/
theorem pathEnds_opposite [Finite V] (hG : G.IsBipartite) (j : ℕ) (x : V) :
    ∃ L R : Set V, G.IsBipartiteWith L R ∧
      (pathEnds G (j+1) x : Set V) ⊆ L ∧ (pathEnds G j x : Set V) ⊆ R := by
  obtain ⟨c⟩ := hG
  let side (v : V) := finTwoEquiv (c v)
  have hs : ∀ ⦃u v⦄, G.Adj u v → side u ≠ side v :=
    fun {_ _} e he => c.valid e (finTwoEquiv.injective he)
  have color (n : ℕ) (y : V) (hy : y ∈ pathEnds G n x) : side y = hopColor (side x) n := by
    obtain ⟨p, hx, he⟩ := mem_pathEnds.mp hy
    simpa only [hx, he] using color_path_finish p side hs
  let a := hopColor (side x) j
  refine ⟨{v | side v = !a}, {v | side v = a}, ?_, fun y hy => color _ y hy, fun y hy => color _ y hy⟩
  refine ⟨Set.disjoint_left.mpr (fun v h₁ h₂ => Bool.not_ne_self a (Eq.trans (Eq.symm h₁) h₂)), ?_⟩
  intro u v e
  by_cases hu : side u = a
  · have hv : side v ≠ a := fun hv => hs e (hu.trans hv.symm)
    exact Or.inr ⟨hu,Bool.eq_not_of_ne hv⟩
  · have hu' := Bool.eq_not_of_ne hu
    have hv : side v = a := by
      by_contra hn
      exact hs e (hu'.trans (Bool.eq_not_of_ne hn).symm)
    exact Or.inl ⟨hu',hv⟩

/-- All soup input supplied by a family of rich pairs with a common start:
    opposite shores, the `Δ^(j-1)` size bound, and `A+1` cross-neighbors. -/
theorem rich_soup_data [Finite V] (hG : G.IsBipartite) {j A Δ : ℕ} {x : V} {Y : Finset V}
    (hj : 2 ≤ j) (hΔ : ∀ v, Nat.card (G.neighborSet v) ≤ Δ)
    (hr : ∀ y ∈ Y, Rich G j A x y) :
    ∃ L R : Set V, G.IsBipartiteWith L R ∧ (Y : Set V) ⊆ L ∧
      (pathEnds G (j-1) x : Set V) ⊆ R ∧ (pathEnds G (j-1) x).card ≤ Δ^(j-1) ∧
      ∀ y ∈ Y, A < (neighborsIn G y (pathEnds G (j-1) x)).card := by
  obtain ⟨L,R,hlr,hl,hb⟩ := pathEnds_opposite hG (j-1) x
  rw [show j-1+1 = j by omega] at hl
  exact ⟨L,R,hlr, fun y hy => hl (hr y hy).mem_pathEnds, hb, card_pathEnds_le hΔ _ _,
    fun y hy => (hr y hy).lt_card_neighborsIn_pathEnds hj⟩

open scoped Classical in
/-- Quantitative rich-link soup: all vertices of `Y` are `j`-rich to `x`.
    Use `B = Γ_{j-1}(x)` and prune. The output records the actual induced
    graph as well as the cross-degree API for `SoupCore.embed_forest_avoiding`. -/
theorem exists_induced_soup_of_rich [Finite V] (hG : G.IsBipartite) {j A Δ h M : ℕ}
    {x : V} {Y : Finset V} (D : Finset V) (hj : 2 ≤ j) (hΔ : ∀ v, Nat.card (G.neighborSet v) ≤ Δ)
    (hr : ∀ y ∈ Y, Rich G j A x y) (hY : Y.card ≤ M) (hM : Δ^(j-1) ≤ M)
    (hmass : 2 * (h+D.card) * (M+1) < A * Y.card) :
    ∃ Y' B' : Finset V, Y' ⊆ Y ∧ B' ⊆ pathEnds G (j-1) x ∧ Disjoint Y' D ∧ Disjoint B' D ∧
      SoupCore G h Y' B' ∧
      (G.induce (↑(Y' ∪ B') : Set V)).IsBipartiteWith {v | v.val ∈ Y'} {v | v.val ∈ B'} ∧
      h ≤ (G.induce (↑(Y' ∪ B') : Set V)).minDegree := by
  obtain ⟨L,R,hLR,hYL,hBR,hB,hdeg⟩ := rich_soup_data hG hj hΔ hr
  exact exists_induced_soup_avoiding hLR D hYL hBR hY (hB.trans hM)
    (fun y hy => (hdeg y hy).le) hmass

/-- Direct embedding from positive-proportion rich links. With `Y.card ≥ c*M`
    it is enough to take `A*c > 2*(Nat.card W + D.card)`; this threshold is
    independent of `M` and of the host order. The degree input here is mathlib's
    `maxDegree`. The returned map lands in the original prescribed shores. -/
theorem exists_forest_embedding_of_rich_of_proportion [Fintype V] [DecidableRel G.Adj] [Finite W]
    (hG : G.IsBipartite) {j A Δ M : ℕ} {c : ℝ} {x : V} {Y : Finset V} (D : Finset V)
    (hj : 2 ≤ j) (hΔ : G.maxDegree ≤ Δ) (hr : ∀ y ∈ Y, Rich G j A x y)
    (hM : 0 < M) (hY : Y.card ≤ M) (hB : Δ^(j-1) ≤ M) (hcY : c * M ≤ Y.card)
    (hA : (2 : ℝ) * (Nat.card W + D.card) < A * c)
    (F : SimpleGraph W) (hF : F.IsAcyclic) (col : W → Bool)
    (hc : ∀ ⦃u v⦄, F.Adj u v → col u ≠ col v) :
    ∃ f : W ↪ V, (∀ v, f v ∉ D) ∧ (∀ v, col v = true → f v ∈ Y) ∧
      (∀ v, col v = false → f v ∈ pathEnds G (j-1) x) ∧
      ∀ ⦃u v⦄, F.Adj u v → G.Adj (f u) (f v) := by
  have hΔ' (v : V) : Nat.card (G.neighborSet v) ≤ Δ := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact (G.degree_le_maxDegree v).trans hΔ
  obtain ⟨L,R,hLR,hYL,hBR,hsize,hdeg⟩ := rich_soup_data hG hj hΔ' hr
  have hd : Disjoint Y (pathEnds G (j-1) x) := Finset.disjoint_left.mpr (fun _ hy hb =>
    Set.disjoint_left.mp hLR.disjoint (hYL hy) (hBR hb))
  obtain ⟨U,T,hU,hT,hUD,hTD,C⟩ := exists_soupCore_avoiding_of_proportion D hd hM hY
    (hsize.trans hB) hcY hA (fun y hy => (hdeg y hy).le)
  obtain ⟨f,hfD,hfY,hfB,hfE⟩ := C.embed_forest_avoiding hUD hTD F hF col hc le_rfl
  exact ⟨f,hfD,fun v hv => hU (hfY v hv),fun v hv => hT (hfB v hv),hfE⟩

end RichLinks

end Erdos571.SP
