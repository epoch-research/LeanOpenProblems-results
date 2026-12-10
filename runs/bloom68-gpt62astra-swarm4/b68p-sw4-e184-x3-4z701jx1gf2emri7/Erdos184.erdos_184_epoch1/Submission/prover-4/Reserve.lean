import Submission.Base
import Submission.Grow

/-!
# Deterministic matching and reserve lemmas for a thick edge set

All edges live in the `E184` model (`Finset (Sym2 ℕ)`). The matching count can
use an actual degree bound rather than the order of the ambient vertex set.

* `decompose_matches` and `decompose_matches_of_degree_le` partition all edges.
* `choose_reserve` uses an integer saturation certificate; `choose_colored_reserve`
  applies it to candidates with both endpoints of a prescribed color.
* `decompose_matching_blocks` supplies disjoint 2-set families for the selector.
  `choose_colored_reserve_of_match_hits` turns the selector counts on the long
  families back into a reserve when the candidates have already been degree-capped.
-/

namespace E184

/-- In a graph on `v`, incident edges at `x` are in bijection with its neighbors. -/
theorem card_incident_eq_card_nbrs {v : Nodes} {M : Edges} (hg : IsGraph v M) (x : ℕ) :
    (M.filter (fun q => x ∈ q)).card = (nbrs v M x).card := by
  classical
  have heq : M.filter (fun q => x ∈ q) = (nbrs v M x).image (fun y => s(x,y)) := by
    ext q
    constructor
    · intro h
      obtain ⟨hq, hx⟩ := Finset.mem_filter.mp h
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
      exact Finset.mem_image.mpr ⟨y, mem_nbrs.mpr ⟨(hg hq).2.1, hq⟩, rfl⟩
    · intro h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(mem_nbrs.mp hy).2, Sym2.mem_mk_left ..⟩
  rw [heq]
  exact Finset.card_image_of_injective _ (fun _ _ h => Sym2.congr_right.mp h)

/-- Greedily color a new edge away from the colors at its two endpoints. -/
private theorem reserve_edge_coloring {v : Nodes} (M : Edges) {d : ℕ} (hg : IsGraph v M)
    (hd : ∀ x ∈ v, (nbrs v M x).card ≤ d) :
    ∃ c : Edge → Fin (2*d+1), ∀ a ∈ M, ∀ b ∈ M, c a = c b →
      (∃ z, z ∈ a ∧ z ∈ b) → a = b := by
  classical
  induction M using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert q M hq ih =>
    obtain ⟨x, y⟩ := q
    have hsub : M ⊆ insert s(x,y) M := Finset.subset_insert ..
    have hgM : IsGraph v M := fun _ _ h => hg (hsub h)
    have hdM (z) (hz : z ∈ v) : (nbrs v M z).card ≤ d :=
      (Finset.card_le_card (nbrs_mono (by rfl) hsub)).trans (hd z hz)
    obtain ⟨c, hc⟩ := ih hgM hdM
    have hxy := hg (Finset.mem_insert_self s(x,y) M)
    let star := fun z : ℕ => M.filter (fun e => z ∈ e)
    let used := (star x ∪ star y).image c
    have hstar (z) (hz : z ∈ v) : (star z).card ≤ d :=
      (card_incident_eq_card_nbrs hgM z).le.trans (hdM z hz)
    have hused : used.card < (Finset.univ : Finset (Fin (2*d+1))).card := calc
      _ ≤ (star x ∪ star y).card := Finset.card_image_le
      _ ≤ (star x).card + (star y).card := Finset.card_union_le ..
      _ ≤ d + d := Nat.add_le_add (hstar x hxy.1) (hstar y hxy.2.1)
      _ < _ := by simp [two_mul]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
    let c' := fun e => if e = s(x,y) then i else c e
    have hnew : c' s(x,y) = i := if_pos rfl
    have hold {e} (he : e ∈ M) : c' e = c e := by
      apply if_neg
      rintro rfl
      exact hq he
    have hfresh {e} (he : e ∈ M) (hit : ∃ z, z ∈ s(x,y) ∧ z ∈ e) : c e ≠ i := by
      rintro rfl
      apply hi
      apply Finset.mem_image.mpr
      refine ⟨e, Finset.mem_union.mpr ?_, rfl⟩
      obtain ⟨z, hz, hze⟩ := hit
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Or.inl (Finset.mem_filter.mpr ⟨he, hze⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨he, hze⟩)
    refine ⟨c', ?_⟩
    intro a ha b hb he hit
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · rfl
    · exact (hfresh hb hit ((hold hb).symm.trans (he.symm.trans hnew))).elim
    · obtain ⟨z, hza, hzb⟩ := hit
      exact (hfresh ha ⟨z, hzb, hza⟩ ((hold ha).symm.trans (he.trans hnew))).elim
    · exact hc _ ha _ hb ((hold ha).symm.trans (he.trans (hold hb))) hit

/-- A graph of maximum degree at most `d` splits into at most `2*d+1` matchings.
The tiles are edge-disjoint; their vertex sets need not be disjoint across tiles. -/
theorem decompose_matches_of_degree_le (v : Nodes) (M : Edges) {d : ℕ} (hg : IsGraph v M)
    (hd : ∀ x ∈ v, (nbrs v M x).card ≤ d) :
    ∃ ms : List Edges, Tiles ms M ∧ (∀ m ∈ ms, ∀ x ∈ v, (nbrs v m x).card ≤ 1) ∧
      ms.length ≤ 2*d+1 := by
  classical
  obtain ⟨c, hc⟩ := reserve_edge_coloring M hg hd
  let fiber := fun i => M.filter (fun e => c e = i)
  -- List only occupied colors, so the partition does not contain empty tiles.
  let is := (M.image c).toList
  have hlen : (is.map fiber).length ≤ 2*d+1 := by simpa [is] using (M.image c).card_le_univ
  refine ⟨is.map fiber, ⟨List.pairwise_map.mpr ?_, ?_⟩, ?_, hlen⟩
  · apply (M.image c).nodup_toList.imp
    intro i j hij
    exact Finset.disjoint_left.mpr fun e he he' =>
      hij ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp he').2)
  · ext q
    rw [mem_union_iff]
    constructor
    · rintro ⟨m, hm, hq⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact (Finset.mem_filter.mp hq).1
    · intro hq
      exact ⟨fiber (c q), List.mem_map.mpr ⟨c q, Finset.mem_toList.mpr (Finset.mem_image_of_mem c hq), rfl⟩,
        Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  · intro m hm x _
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    apply Finset.card_le_one_iff.mpr
    intro y z hy hz
    obtain ⟨hyM, hyi⟩ := Finset.mem_filter.mp (mem_nbrs.mp hy).2
    obtain ⟨hzM, hzi⟩ := Finset.mem_filter.mp (mem_nbrs.mp hz).2
    exact Sym2.congr_right.mp (hc _ hyM _ hzM (hyi.trans hzi.symm)
      ⟨x, Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩)

/-- The vertex-count version does not require a separate degree estimate. -/
theorem decompose_matches (v : Nodes) (M : Edges) (hg : IsGraph v M) :
    ∃ ms : List Edges, Tiles ms M ∧ (∀ m ∈ ms, ∀ x ∈ v, (nbrs v m x).card ≤ 1) ∧
      ms.length ≤ 2*v.card+1 :=
  decompose_matches_of_degree_le v M hg fun x _ => Finset.card_le_card (nbrs_subset v M x)

/-- A graph edge represents an actual two-element block contained in `v`. -/
theorem edge_toFinset_spec {v : Nodes} {M : Edges} (hg : IsGraph v M) {q : Edge} (hq : q ∈ M) :
    q.toFinset ⊆ v ∧ q.toFinset.card = 2 := by
  obtain ⟨x, y⟩ := q
  obtain ⟨hx, hy, hne⟩ := hg hq
  rw [Sym2.toFinset_mk_eq]
  exact ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), Finset.card_pair_eq_two_iff.mpr hne⟩

/-- The handshake identity, expressed in terms of `nbrs`. -/
theorem sum_card_nbrs_eq_twice {v : Nodes} {M : Edges} (hg : IsGraph v M) :
    (∑ x ∈ v, (nbrs v M x).card) = 2 * M.card := by
  classical
  let R := fun (x : ℕ) (q : Edge) => x ∈ q
  calc
    _ = ∑ x ∈ v, (M.bipartiteAbove R x).card :=
      Finset.sum_congr rfl fun x _ => (card_incident_eq_card_nbrs hg x).symm
    _ = ∑ q ∈ M, (v.bipartiteBelow R q).card := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = ∑ _q ∈ M, 2 := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hsub, hcard⟩ := edge_toFinset_spec hg hq
      have heq : v.bipartiteBelow R q = q.toFinset := by
        ext x
        rw [Finset.mem_bipartiteBelow]
        exact ⟨fun h => Sym2.mem_toFinset.mpr h.2, fun hx => ⟨hsub hx, Sym2.mem_toFinset.mp hx⟩⟩
      rw [heq, hcard]
    _ = _ := by simp [Nat.mul_comm]

/-- Saturated vertices spend at least `load` incidences each. No division or
positivity convention is needed for this counting inequality. -/
theorem card_saturated_mul_load_le {v : Nodes} {J : Edges} (hg : IsGraph v J) (load : ℕ) :
    (v.filter (fun x => load ≤ (nbrs v J x).card)).card * load ≤ 2*J.card := by
  let S := v.filter (fun x => load ≤ (nbrs v J x).card)
  calc
    S.card * load = ∑ _x ∈ S, load := by simp
    _ ≤ ∑ x ∈ S, (nbrs v J x).card := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ v, (nbrs v J x).card := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    _ = _ := sum_card_nbrs_eq_twice hg

/-- The common greedy selection argument. `hSat` turns the incidence budget into
an upper bound `k` on the number of saturated vertices. -/
private theorem choose_reserve_aux (v : Nodes) (M : Edges) (hg : IsGraph v M)
    {W needed k load : ℕ} (hW : ∀ x ∈ v, (nbrs v M x).card ≤ W)
    (hsize : needed + k*W ≤ M.card) (hSat : ∀ s, s*load ≤ 2*needed → s ≤ k) :
    ∃ J ⊆ M, J.card = needed ∧ ∀ x ∈ v, (nbrs v J x).card ≤ load := by
  classical
  induction needed with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp [nbrs]⟩
  | succ n ih =>
    obtain ⟨J, hJ, hcJ, hdJ⟩ := ih (by omega) (fun s hs => hSat s (by omega))
    have hgJ : IsGraph v J := fun _ _ h => hg (hJ h)
    let S := v.filter (fun x => load ≤ (nbrs v J x).card)
    have hcS : S.card ≤ k := by
      apply hSat
      have h := card_saturated_mul_load_le hgJ load
      change S.card * load ≤ 2 * J.card at h
      omega
    let blocked := S.biUnion (fun x => M.filter (fun q => x ∈ q))
    have hblocked : blocked.card ≤ k*W := calc
      _ ≤ ∑ x ∈ S, (M.filter (fun q => x ∈ q)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, W := Finset.sum_le_sum fun x hx =>
        (card_incident_eq_card_nbrs hg x).le.trans (hW x (Finset.mem_filter.mp hx).1)
      _ = S.card * W := by simp
      _ ≤ k*W := Nat.mul_le_mul_right _ hcS
    have hspace : (J ∪ blocked).card < M.card :=
      (Finset.card_union_le ..).trans_lt (by omega)
    obtain ⟨e, he, hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hspace
    have heJ : e ∉ J := fun h => hfresh (Finset.mem_union_left _ h)
    have hnext := Finset.insert_subset he hJ
    have hgnext : IsGraph v (insert e J) := fun _ _ h => hg (hnext h)
    refine ⟨insert e J, hnext, by rw [Finset.card_insert_of_notMem heJ, hcJ], ?_⟩
    intro x hx
    rw [← card_incident_eq_card_nbrs hgnext x, Finset.filter_insert]
    by_cases hxe : x ∈ e
    · have hlt : (nbrs v J x).card < load := by
        by_contra! hge
        exact hfresh (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_filter.mpr ⟨hx, hge⟩, Finset.mem_filter.mpr ⟨he, hxe⟩⟩))
      rw [if_pos hxe]
      refine (Finset.card_insert_le ..).trans ?_
      rw [card_incident_eq_card_nbrs hgJ x]
      exact hlt
    · rw [if_neg hxe, card_incident_eq_card_nbrs hgJ x]
      exact hdJ x hx

/-- Select an exact-size, degree-capped subset. `W` need only bound the degrees
of the candidate edge set. The certificate `k` bounds the number of saturated
vertices at every stage, so at most `k*W` candidates can meet one of them. -/
theorem choose_reserve_of_degree_le (v : Nodes) (M : Edges) (hg : IsGraph v M)
    {W needed k load : ℕ} (hW : ∀ x ∈ v, (nbrs v M x).card ≤ W)
    (hsize : needed + k*W ≤ M.card) (hpay : 2*needed ≤ k*load) (hload : 1 ≤ load) :
    ∃ J ⊆ M, J.card = needed ∧ ∀ x ∈ v, (nbrs v J x).card ≤ load :=
  choose_reserve_aux v M hg hW hsize (fun _ hs => Nat.le_of_mul_le_mul_right (hs.trans hpay) hload)

/-- Vertex-bound interface. Any restrictions (thick pair, allowed edges, given
endpoint colors, etc.) already imposed on `M` are retained by `J ⊆ M`. -/
theorem choose_reserve (v : Nodes) (M : Edges) (hg : IsGraph v M)
    {W needed k load : ℕ} (hW : v.card ≤ W) (hsize : needed + k*W < M.card)
    (hpay : 2*needed ≤ k*load) (hload : 1 ≤ load) :
    ∃ J ⊆ M, J.card = needed ∧ ∀ x ∈ v, (nbrs v J x).card ≤ load :=
  choose_reserve_of_degree_le v M hg (fun x _ => (Finset.card_le_card (nbrs_subset v M x)).trans hW)
    hsize.le hpay hload

/-- Literal natural-division version, with no rounding assumption on `load`.
Use the *floor* `k = (2*needed)/load` directly as a saturation bound. -/
theorem choose_reserve_of_div (v : Nodes) (M : Edges) (hg : IsGraph v M)
    {W needed load : ℕ} (hW : v.card ≤ W) (hsize : needed + 4*needed*W/load < M.card)
    (hload : 1 ≤ load) : ∃ J ⊆ M, J.card = needed ∧ ∀ x ∈ v, (nbrs v J x).card ≤ load := by
  let k := 2*needed/load
  have hk : k*load ≤ 2*needed := Nat.div_mul_le_self ..
  have hcost : k*W ≤ 4*needed*W/load := (Nat.le_div_iff_mul_le hload).mpr (calc
    k*W*load = k*load*W := by ac_rfl
    _ ≤ 4*needed*W := Nat.mul_le_mul_right _ (by omega))
  exact choose_reserve_aux v M hg (fun x _ => (Finset.card_le_card (nbrs_subset v M x)).trans hW)
    ((Nat.add_le_add_left hcost _).trans hsize.le) (fun _ hs => (Nat.le_div_iff_mul_le hload).mpr hs)

/-- Edges in `M` with both vertices of color `c`. The test uses the vertex block,
so it is the very same predicate as the selector's monochromatic-block test. -/
def monochromeEdges {α : Type*} [DecidableEq α] (M : Edges) (color : ℕ → α) (c : α) : Edges :=
  M.filter fun q => ∀ x ∈ q.toFinset, color x = c

@[simp] theorem mem_monochromeEdges {α : Type*} [DecidableEq α] {M : Edges} {color : ℕ → α}
    {c : α} {q : Edge} : q ∈ monochromeEdges M color c ↔ q ∈ M ∧ ∀ x ∈ q, color x = c := by
  simp [monochromeEdges]

@[simp] theorem mk_mem_monochromeEdges {α : Type*} [DecidableEq α] {M : Edges} {color : ℕ → α}
    {c : α} {x y : ℕ} : s(x,y) ∈ monochromeEdges M color c ↔ s(x,y) ∈ M ∧ color x = c ∧ color y = c := by
  rw [mem_monochromeEdges, Sym2.forall_mem_pair]

/-- The integer certificate applied after restricting to a fixed color. -/
theorem choose_colored_reserve {α : Type*} [DecidableEq α] (v : Nodes) (M : Edges)
    (hg : IsGraph v M) (color : ℕ → α) (c : α) {W needed k load : ℕ} (hW : v.card ≤ W)
    (hsize : needed + k*W < (monochromeEdges M color c).card)
    (hpay : 2*needed ≤ k*load) (hload : 1 ≤ load) :
    ∃ J ⊆ M, J.card = needed ∧ (∀ x ∈ v, (nbrs v J x).card ≤ load) ∧
      ∀ q ∈ J, ∀ x ∈ q, color x = c := by
  have hmono : monochromeEdges M color c ⊆ M := Finset.filter_subset ..
  obtain ⟨J, hJ, hcard, hdeg⟩ := choose_reserve v _ (fun _ _ he => hg (hmono he)) hW hsize hpay hload
  exact ⟨J, hJ.trans hmono, hcard, hdeg, fun q hq => (mem_monochromeEdges.mp (hJ hq)).2⟩

/-- Convert each unordered edge to the finite set of its endpoints. Apply this to
*one matching at a time*: different matchings may share vertices. -/
def matching_blocks (m : Edges) : Finset Nodes := m.image Sym2.toFinset

private theorem edge_toFinset_injective : Function.Injective (Sym2.toFinset : Edge → Nodes) := by
  intro q r heq
  apply Sym2.ext
  intro x
  simp only [← Sym2.mem_toFinset, heq]

theorem matching_blocks_injective : Function.Injective matching_blocks :=
  Finset.image_injective edge_toFinset_injective

theorem mem_matching_blocks {m : Edges} {b : Nodes} :
    b ∈ matching_blocks m ↔ ∃ q ∈ m, q.toFinset = b := Finset.mem_image

@[simp] theorem toFinset_mem_matching_blocks {m : Edges} {q : Edge} :
    q.toFinset ∈ matching_blocks m ↔ q ∈ m := by
  constructor
  · intro h
    obtain ⟨r, hr, heq⟩ := mem_matching_blocks.mp h
    rwa [← edge_toFinset_injective heq]
  · intro h
    exact mem_matching_blocks.mpr ⟨q, h, rfl⟩

@[simp] theorem pair_mem_matching_blocks {m : Edges} {x y : ℕ} :
    {x, y} ∈ matching_blocks m ↔ s(x,y) ∈ m := by
  rw [← Sym2.toFinset_mk_eq, toFinset_mem_matching_blocks]

@[simp] theorem card_matching_blocks (m : Edges) : (matching_blocks m).card = m.card :=
  Finset.card_image_of_injective _ edge_toFinset_injective

theorem matching_blocks_spec {v : Nodes} {m : Edges} (hg : IsGraph v m) {b : Nodes}
    (hb : b ∈ matching_blocks m) : b ⊆ v ∧ b.card = 2 := by
  obtain ⟨q, hq, rfl⟩ := mem_matching_blocks.mp hb
  exact edge_toFinset_spec hg hq

/-- Vertex-disjointness in the exact form required by block-selector demands. -/
theorem matching_blocks_pairwiseDisjoint {v : Nodes} {m : Edges} (hg : IsGraph v m)
    (hm : ∀ x ∈ v, (nbrs v m x).card ≤ 1) :
    (matching_blocks m : Set Nodes).PairwiseDisjoint id := by
  intro a ha b hb hab
  obtain ⟨q, hq, rfl⟩ := mem_matching_blocks.mp ha
  obtain ⟨r, hr, rfl⟩ := mem_matching_blocks.mp hb
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hx)
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hx')
  have hyz : y = z := Finset.card_le_one_iff.mp (hm x (hg hq).1)
    (mem_nbrs.mpr ⟨(hg hq).2.1, hq⟩) (mem_nbrs.mpr ⟨(hg hr).2.1, hr⟩)
  subst z
  exact hab rfl

/-- Counting selector hits counts precisely the monochromatic edges of the matching. -/
@[simp] theorem card_matching_blocks_filter_color {α : Type*} [DecidableEq α]
    (m : Edges) (color : ℕ → α) (c : α) :
    ((matching_blocks m).filter fun b => ∀ x ∈ b, color x = c).card = (monochromeEdges m color c).card := by
  change ((m.image Sym2.toFinset).filter _).card = _
  rw [Finset.filter_image]
  exact card_matching_blocks _

/-- The sublist kept for selector demands: at least `l` edges per matching. -/
def longMatches (ms : List Edges) (l : ℕ) : List Edges := ms.filter fun m => l ≤ m.card

@[simp] theorem mem_longMatches {ms : List Edges} {m : Edges} {l : ℕ} :
    m ∈ longMatches ms l ↔ m ∈ ms ∧ l ≤ m.card := by simp [longMatches]

/-- The short matchings contribute at most `ms.length*l` edges, including at
`l=0`. This elementary union bound does not require disjointness. -/
theorem card_short_matches_le (ms : List Edges) (l : ℕ) :
    (Union (ms.filter fun m => m.card < l)).card ≤ ms.length * l := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.length_cons, Nat.succ_mul]
    by_cases h : m.card < l
    · rw [List.filter_cons_of_pos (by simpa using h), union_cons]
      exact (Finset.card_union_le ..).trans (by omega)
    · rw [List.filter_cons_of_neg (by simpa using h)]
      omega

/-- Bound the *actual* missing edges, not just the sum of sizes of short tiles. -/
theorem card_sdiff_longMatches_le {ms : List Edges} {M : Edges} (ht : Tiles ms M) (l : ℕ) :
    (M \ Union (longMatches ms l)).card ≤ ms.length*l := by
  refine (Finset.card_le_card ?_).trans (card_short_matches_le ms l)
  intro q hq
  obtain ⟨hqM, hqnot⟩ := Finset.mem_sdiff.mp hq
  rw [← ht.2, mem_union_iff] at hqM
  obtain ⟨m, hm, hqm⟩ := hqM
  have hshort : m.card < l := lt_of_not_ge fun h =>
    hqnot (mem_union_iff.mpr ⟨m, mem_longMatches.mpr ⟨hm, h⟩, hqm⟩)
  exact mem_union_iff.mpr ⟨m, by simpa using And.intro hm hshort, hqm⟩

/-- A matching decomposition ready to use as selector demands. Keep the block
family `matching_blocks m` separately for each `m ∈ longMatches ms l`. Its
size equals `m.card`; the omitted edges cost at most `(2*W+1)*l` in total. -/
theorem decompose_matching_blocks (v : Nodes) (M : Edges) (hg : IsGraph v M) {W : ℕ}
    (hW : ∀ x ∈ v, (nbrs v M x).card ≤ W) (l : ℕ) :
    ∃ ms : List Edges, Tiles ms M ∧ ms.length ≤ 2*W+1 ∧
      (∀ m ∈ ms, (∀ b ∈ matching_blocks m, b ⊆ v ∧ b.card = 2) ∧
        (matching_blocks m : Set Nodes).PairwiseDisjoint id) ∧
      (M \ Union (longMatches ms l)).card ≤ (2*W+1)*l := by
  obtain ⟨ms, ht, hm, hlen⟩ := decompose_matches_of_degree_le v M hg hW
  refine ⟨ms, ht, hlen, ?_, (card_sdiff_longMatches_le ht l).trans (Nat.mul_le_mul_right _ hlen)⟩
  intro m hms
  have hsub : m ⊆ M := by
    intro q hq
    rw [← ht.2, mem_union_iff]
    exact ⟨m, hms, hq⟩
  have hg' : IsGraph v m := fun _ _ h => hg (hsub h)
  exact ⟨fun _ hb => matching_blocks_spec hg' hb, matching_blocks_pairwiseDisjoint hg' (hm m hms)⟩

/-- Add up the hits from **one fixed color** across all long matching demands.
If the selector promises a `1/p` fraction on each such demand, the only
additional loss is `ms.length*l`. This stays integral, even for tiny matchings. -/
theorem card_le_of_long_match_hits {α : Type*} [DecidableEq α] {ms : List Edges} {M : Edges}
    (ht : Tiles ms M) (color : ℕ → α) (c : α) (l p : ℕ)
    (hits : ∀ m ∈ longMatches ms l, (matching_blocks m).card ≤
      p * ((matching_blocks m).filter fun b => ∀ x ∈ b, color x = c).card) :
    M.card ≤ ms.length*l + p*(monochromeEdges M color c).card := by
  obtain ⟨hd, rfl⟩ := ht
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨hdm, hds⟩ := List.pairwise_cons.mp hd
    have hdis : Disjoint m (Union ms) := Finset.disjoint_left.mpr fun q hq hu => by
      obtain ⟨a, ha, hqa⟩ := mem_union_iff.mp hu
      exact Finset.disjoint_left.mp (hdm a ha) hq hqa
    have htail := ih (fun a ha => hits a (mem_longMatches.mpr
      ⟨List.mem_cons_of_mem _ (mem_longMatches.mp ha).1, (mem_longMatches.mp ha).2⟩)) hds
    have hhead : m.card ≤ l + p*(monochromeEdges m color c).card := by
      by_cases h : l ≤ m.card
      · have := hits m (mem_longMatches.mpr ⟨List.mem_cons_self .., h⟩)
        simp only [card_matching_blocks, card_matching_blocks_filter_color] at this
        omega
      · omega
    have hsplit : monochromeEdges (m ∪ Union ms) color c =
        monochromeEdges m color c ∪ monochromeEdges (Union ms) color c := Finset.filter_union ..
    have hdis' : Disjoint (monochromeEdges m color c) (monochromeEdges (Union ms) color c) :=
      Finset.disjoint_filter_filter hdis
    rw [union_cons, Finset.card_union_of_disjoint hdis, hsplit, Finset.card_union_of_disjoint hdis',
      List.length_cons, Nat.succ_mul, Nat.mul_add]
    omega

/-- Alternative order of operations: pretrim `M` to bounded degree, then use
long-matching selector hits to choose `needed` distinct edges of the desired
color. The degree cap is inherited; it is not paid for a second time. -/
theorem choose_colored_reserve_of_match_hits {α : Type*} [DecidableEq α] {v : Nodes}
    {ms : List Edges} {M : Edges} (ht : Tiles ms M) (color : ℕ → α) (c : α)
    {l p needed load : ℕ} (hp : 0 < p) (hd : ∀ x ∈ v, (nbrs v M x).card ≤ load)
    (hits : ∀ m ∈ longMatches ms l, (matching_blocks m).card ≤
      p * ((matching_blocks m).filter fun b => ∀ x ∈ b, color x = c).card)
    (hbudget : ms.length*l + p*needed ≤ M.card) :
    ∃ J ⊆ M, J.card = needed ∧ (∀ x ∈ v, (nbrs v J x).card ≤ load) ∧
      ∀ q ∈ J, ∀ x ∈ q, color x = c := by
  have h := hbudget.trans (card_le_of_long_match_hits ht color c l p hits)
  have hn : needed ≤ (monochromeEdges M color c).card :=
    Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) hp
  obtain ⟨J, hJ, hcard⟩ := Finset.exists_subset_card_eq hn
  have hsub : J ⊆ M := hJ.trans (Finset.filter_subset ..)
  exact ⟨J, hsub, hcard, fun x hx => (Finset.card_le_card (nbrs_mono (by rfl) hsub)).trans (hd x hx),
    fun _ hq => (mem_monochromeEdges.mp (hJ hq)).2⟩

end E184
