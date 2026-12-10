import Submission.Counting

/-!
# Joint routing of labelled four-edge requests (§4)

`EG184.joint_routing` takes `Fin n → Routing.Request`. The forbidden set is
indexed by the *label*, not by the request. Its size is only tested in `R`
(for the two common-neighbor choices) and in `R ∩ U` (for the relay).

All numerical bounds are natural numbers. With interior cap `B > 0`, put
`H = 3*n/B`. The two required strict supply margins are

* `H + A + 3*K < Z` for relays, and
* `H + C + 3*K + 4 + 2*(D + L + 2*B) < M` for common neighbors.

Here `A,C` bound the two forbidden-set intersections, `K` bounds requests
per label, `D` is the reserved link degree, and `L` bounds request ends per
vertex. The additive four lets us ensure simplicity without even assuming
that the endpoints were included in their label's forbidden set.
`Routing.section4_margins` verifies these inequalities at the paper's scales.
`EG184.joint_routing_of_request_supply` only needs common-neighbor supply
for the two pairs belonging to each actual relay candidate.
-/

namespace EG184.Routing

structure Request where
  label : ℕ
  x : ℕ
  y : ℕ
  U : Finset ℕ

/-- In path order. The middle vertex is the relay in the requested class. -/
structure Interior where
  w₁ : ℕ
  z : ℕ
  w₂ : ℕ
  deriving Inhabited

def Interior.vertices (t : Interior) : Finset ℕ := {t.w₁, t.z, t.w₂}

def Request.path (r : Request) (t : Interior) : List ℕ := [r.x, t.w₁, t.z, t.w₂, r.y]

def Request.edges (r : Request) (t : Interior) : Finset Edge := (pathEdges (r.path t)).toFinset

def Request.endsAt (r : Request) (v : ℕ) : ℕ :=
  (if r.x = v then 1 else 0) + (if r.y = v then 1 else 0)

def Interior.usesAt (t : Interior) (v : ℕ) : ℕ :=
  (if t.w₁ = v then 1 else 0) + (if t.z = v then 1 else 0) + (if t.w₂ = v then 1 else 0)

variable {ι : Type*}

/-- Counts with multiplicity, restricted to the requests in `I`. -/
def endLoad (I : Finset ι) (r : ι → Request) (v : ℕ) : ℕ := ∑ i ∈ I, (r i).endsAt v

def interiorLoad (I : Finset ι) (a : ι → Interior) (v : ℕ) : ℕ := ∑ i ∈ I, (a i).usesAt v

noncomputable section

/-- The link edges are occupied from the outset. -/
def occupied (I : Finset ι) (links : Finset Edge) (r : ι → Request) (a : ι → Interior) :
    Finset Edge := links ∪ I.biUnion (fun i => (r i).edges (a i))

/-- Only the two friend connections of an actual relay need common neighbors
in the reserve; no condition is imposed on the pair of original endpoints. -/
def Request.CommonSupply (r : Request) (F : Finset Edge) (W R : Finset ℕ) (q M : ℕ) : Prop :=
  ∀ z ∈ relays F W q (R ∩ r.U) r.x r.y,
    M ≤ (common F R r.x z).card ∧ M ≤ (common F R r.y z).card

theorem Request.commonSupply_of_bounds {r : Request} {F : Finset Edge} {W R : Finset ℕ} {q M : ℕ}
    (hR : R ⊆ W) (hx : r.x ∈ W) (hy : r.y ∈ W)
    (hM : ∀ x ∈ W, ∀ z ∈ W, q ≤ (common F W x z).card → M ≤ (common F R x z).card) :
    r.CommonSupply F W R q M := by
  intro z hz
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hz
  obtain ⟨hzRU, _, hxq⟩ := Finset.mem_filter.mp h₁
  have hzW := hR (Finset.mem_inter.mp hzRU).1
  exact ⟨hM _ hx z hzW hxq, hM _ hy z hzW (Finset.mem_filter.mp h₂).2.2⟩

/-- The local certificate uses the actual unordered edges of `F`. -/
structure PathOK (F used : Finset Edge) (W R : Finset ℕ) (q : ℕ) (bad : Finset ℕ)
    (r : Request) (a : Interior) : Prop where
  relay : a.z ∈ relays F W q (R ∩ r.U) r.x r.y
  inside : a.vertices ⊆ R
  avoids : Disjoint a.vertices bad
  simple : (r.path a).Nodup
  actual : r.edges a ⊆ F
  unused : Disjoint (r.edges a) used

/-- Complete simultaneous certificate. Vertex-disjointness of interiors is
only required within a label; edge-disjointness is unconditional. -/
structure Solution {n : ℕ} (F links : Finset Edge) (W R : Finset ℕ) (q B : ℕ)
    (r : Fin n → Request) (bad : ℕ → Finset ℕ) (a : Fin n → Interior) : Prop where
  path : ∀ i, PathOK F links W R q (bad (r i).label) (r i) (a i)
  edges_disjoint : Pairwise fun i j => Disjoint ((r i).edges (a i)) ((r j).edges (a j))
  interiors_disjoint : Pairwise fun i j => (r i).label = (r j).label →
    Disjoint (a i).vertices (a j).vertices
  load_le : ∀ v, interiorLoad Finset.univ a v ≤ B

/-- Convert the end-load API to two ordinary fiber cardinalities. -/
theorem endLoad_eq_cards (I : Finset ι) (r : ι → Request) (v : ℕ) :
    endLoad I r v = (I.filter fun i => (r i).x = v).card +
      (I.filter fun i => (r i).y = v).card := by
  simp only [endLoad, Request.endsAt, Finset.sum_add_distrib, Finset.card_filter]

/-- Useful for estimating `3*n/B` without a separate request-count hypothesis. -/
theorem two_mul_le_end_budget {n L : ℕ} {r : Fin n → Request} {W : Finset ℕ}
    (hendsW : ∀ i, (r i).x ∈ W ∧ (r i).y ∈ W)
    (hends : ∀ v ∈ W, endLoad Finset.univ r v ≤ L) : 2*n ≤ W.card * L := by
  have hsum (i : Fin n) : (∑ v ∈ W, (r i).endsAt v) = 2 := by
    simp [Request.endsAt, Finset.sum_add_distrib, (hendsW i).1, (hendsW i).2]
  calc
    2*n = ∑ i : Fin n, ∑ v ∈ W, (r i).endsAt v := by simp [hsum, Nat.mul_comm]
    _ = ∑ v ∈ W, endLoad Finset.univ r v := Finset.sum_comm
    _ ≤ W.card * L := W.sum_le_card_nsmul _ _ hends

/-- Saturated interior vertices in the reserve, before making the next choice. -/
private def capped (I : Finset ι) (a : ι → Interior) (R : Finset ℕ) (B : ℕ) :=
  R.filter fun v => B ≤ interiorLoad I a v

private theorem capped_card {n B : ℕ} (hB : 0 < B) (I : Finset (Fin n))
    (a : Fin n → Interior) (R : Finset ℕ) : (capped I a R B).card ≤ 3*n/B := by
  let C := capped I a R B
  have hthree (t : Interior) : (∑ v ∈ C, t.usesAt v) ≤ 3 := by
    simp only [Interior.usesAt, Finset.sum_add_distrib, Finset.sum_ite_eq]
    split_ifs <;> decide
  apply (Nat.le_div_iff_mul_le hB).mpr
  calc
    C.card * B ≤ ∑ v ∈ C, interiorLoad I a v :=
      C.card_nsmul_le_sum _ _ fun _ hv => (Finset.mem_filter.mp hv).2
    _ = ∑ i ∈ I, ∑ v ∈ C, (a i).usesAt v := Finset.sum_comm
    _ ≤ I.card * 3 := I.sum_le_card_nsmul _ _ fun i _ => hthree (a i)
    _ ≤ 3*n := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 3 (Finset.card_le_univ I)

/-- All previously introduced vertices for just one label. -/
private def introduced (I : Finset ι) (r : ι → Request) (a : ι → Interior) (l : ℕ) :=
  (I.filter fun i => (r i).label = l).biUnion fun i => (a i).vertices

private theorem introduced_card {n K : ℕ} (I : Finset (Fin n)) (r : Fin n → Request)
    (a : Fin n → Interior) (l : ℕ)
    (hl : (Finset.univ.filter fun i => (r i).label = l).card ≤ K) :
    (introduced I r a l).card ≤ 3*K := by
  let J := I.filter fun i => (r i).label = l
  have hj : J.card ≤ K := (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I))).trans hl
  calc
    _ ≤ J.card * 3 := J.card_biUnion_le_card_mul _ 3 fun _ _ => Finset.card_le_three
    _ ≤ 3*K := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 3 hj

private theorem degree_union (E G : Finset Edge) (W : Finset ℕ) (v : ℕ) :
    (N (E ∪ G) W v).card ≤ (N E W v).card + (N G W v).card := by
  refine (Finset.card_le_card (t := N E W v ∪ N G W v) ?_).trans (Finset.card_union_le ..)
  intro w hw
  simp only [N, Finset.mem_filter, Finset.mem_union] at hw ⊢
  tauto

private theorem degree_single (x y v : ℕ) (W : Finset ℕ) :
    (N {ed x y} W v).card ≤ (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  let dir (u w : ℕ) : Finset ℕ := if u = v then {w} else ∅
  have hc (u w : ℕ) : (dir u w).card = if u = v then 1 else 0 := by
    by_cases h : u = v <;> simp [dir, h]
  have hs : N {ed x y} W v ⊆ dir x y ∪ dir y x := by
    intro w hw
    have he : ed v w = ed x y := Finset.mem_singleton.mp (Finset.mem_filter.mp hw).2
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [dir]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans_eq (by rw [hc, hc]))

private theorem path_degree (r : Request) (a : Interior) (v : ℕ) (W : Finset ℕ) :
    (N (r.edges a) W v).card ≤ r.endsAt v + 2*a.usesAt v := by
  let e := ed r.x a.w₁
  let f := ed a.w₁ a.z
  let g := ed a.z a.w₂
  let h := ed a.w₂ r.y
  have he : r.edges a = ({e} ∪ {f}) ∪ ({g} ∪ {h}) := by
    ext k
    simp [Request.edges, Request.path, pathEdges, e, f, g, h]
    tauto
  calc
    _ ≤ (N ({e} ∪ {f}) W v).card + (N ({g} ∪ {h}) W v).card := he ▸ degree_union ..
    _ ≤ ((N {e} W v).card + (N {f} W v).card) + ((N {g} W v).card + (N {h} W v).card) :=
      Nat.add_le_add (degree_union ..) (degree_union ..)
    _ ≤ _ := by
      have H := Nat.add_le_add (Nat.add_le_add (degree_single r.x a.w₁ v W) (degree_single a.w₁ a.z v W))
        (Nat.add_le_add (degree_single a.z a.w₂ v W) (degree_single a.w₂ r.y v W))
      dsimp only [e, f, g, h, Request.endsAt, Interior.usesAt]
      omega

/-- The occupied-degree invariant for **every** partial assignment. It counts
forced endpoint uses separately from the capped interior uses. -/
theorem occupied_degree (I : Finset ι) (links : Finset Edge) (r : ι → Request)
    (a : ι → Interior) (W : Finset ℕ) (v : ℕ) :
    (N (occupied I links r a) W v).card ≤
      (N links W v).card + endLoad I r v + 2*interiorLoad I a v := by
  classical
  let E := fun i => (r i).edges (a i)
  have hs : N (I.biUnion E) W v ⊆ I.biUnion (fun i => N (E i) W v) := by
    intro w hw
    obtain ⟨hwW, he⟩ := Finset.mem_filter.mp hw
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hwW, he⟩⟩
  calc
    _ ≤ (N links W v).card + (N (I.biUnion E) W v).card := degree_union ..
    _ ≤ (N links W v).card + ∑ i ∈ I, (N (E i) W v).card :=
      Nat.add_le_add_left ((Finset.card_le_card hs).trans Finset.card_biUnion_le) _
    _ ≤ (N links W v).card + ∑ i ∈ I, ((r i).endsAt v + 2*(a i).usesAt v) :=
      Nat.add_le_add_left (Finset.sum_le_sum fun i _ => path_degree ..) _
    _ = _ := by simp only [endLoad, interiorLoad, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.add_assoc]

private theorem card_union₃ (X Y Z : Finset ℕ) :
    (X ∪ Y ∪ Z).card ≤ X.card + Y.card + Z.card :=
  (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)

/-- A common neighbor must leave both incident unordered edges unoccupied. -/
private theorem pick_neighbor {F used : Finset Edge} {R W barred : Finset ℕ} {x z E : ℕ}
    (hR : R ⊆ W) (hx : (N used W x).card ≤ E) (hz : (N used W z).card ≤ E)
    (hroom : barred.card + 2*E < (common F R x z).card) :
    ∃ w ∈ R, w ∉ barred ∧ ed x w ∈ F ∧ ed z w ∈ F ∧ ed x w ∉ used ∧ ed z w ∉ used := by
  have hc := card_union₃ barred (N used W x) (N used W z)
  obtain ⟨w, hw, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (barred ∪ N used W x ∪ N used W z).card < (common F R x z).card by omega)
  obtain ⟨hxw, hzw⟩ := Finset.mem_inter.mp hw
  obtain ⟨hwR, hxF⟩ := Finset.mem_filter.mp hxw
  simp only [Finset.mem_union, not_or] at hfree
  exact ⟨w, hwR, hfree.1.1, hxF, (Finset.mem_filter.mp hzw).2,
    fun he => hfree.1.2 (Finset.mem_filter.mpr ⟨hR hwR, he⟩),
    fun he => hfree.2 (Finset.mem_filter.mpr ⟨hR hwR, he⟩)⟩

/-- Route one more request. `blocked` consists of old interiors of this label
and capped vertices, whereas `bad` may be huge outside the tested region. -/
private theorem pick_path {F used : Finset Edge} {W R bad blocked : Finset ℕ}
    {q E M : ℕ} {r : Request} (hR : R ⊆ W)
    (hx : r.x ∈ W) (hy : r.y ∈ W) (hxy : r.x ≠ r.y)
    (hdeg : ∀ v ∈ W, (N used W v).card ≤ E)
    (hcom : r.CommonSupply F W R q M)
    (hzroom : blocked.card + ((R ∩ r.U) ∩ bad).card < (relays F W q (R ∩ r.U) r.x r.y).card)
    (hwroom : blocked.card + (R ∩ bad).card + 4 + 2*E < M) :
    ∃ t, PathOK F used W R q bad r t ∧ Disjoint t.vertices blocked := by
  obtain ⟨z, hz, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Finset.card_union_le blocked ((R ∩ r.U) ∩ bad)).trans_lt hzroom)
  obtain ⟨hxf, hyf⟩ := Finset.mem_inter.mp hz
  obtain ⟨hzRU, hxz, _⟩ := Finset.mem_filter.mp hxf
  obtain ⟨_, hyz, _⟩ := Finset.mem_filter.mp hyf
  obtain ⟨hxM, hyM⟩ := hcom z hz
  have hzR := (Finset.mem_inter.mp hzRU).1
  have hzW := hR hzR
  simp only [Finset.mem_union, not_or] at hfree
  have hzbad : z ∉ bad := fun h => hfree.2 (Finset.mem_inter.mpr ⟨hzRU, h⟩)
  -- `S` excludes the original endpoints and the vertices of the current
  -- path chosen so far. No intermediate degree update for this path is needed.
  have chooseW (x : ℕ) (hxW : x ∈ W) (hsupply : M ≤ (common F R x z).card)
      (S : Finset ℕ) (hS : S.card ≤ 4) :
      ∃ w ∈ R, w ∉ blocked ∧ w ∉ bad ∧ w ∉ S ∧ ed x w ∈ F ∧ ed z w ∈ F ∧
        ed x w ∉ used ∧ ed z w ∉ used := by
    have hc := card_union₃ blocked (R ∩ bad) S
    obtain ⟨w, hwR, hw, h₁, h₂, h₃, h₄⟩ := pick_neighbor hR (hdeg x hxW) (hdeg z hzW)
      (show (blocked ∪ (R ∩ bad) ∪ S).card + 2*E < (common F R x z).card by omega)
    simp only [Finset.mem_union, not_or] at hw
    exact ⟨w, hwR, hw.1.1, fun h => hw.1.2 (Finset.mem_inter.mpr ⟨hwR,h⟩), hw.2, h₁, h₂, h₃, h₄⟩
  obtain ⟨u, huR, hufree, hubad, hu, hxu, hzu, hxu', hzu'⟩ :=
    chooseW r.x hx hxM {r.x, r.y, z} (Finset.card_le_three.trans (by decide))
  obtain ⟨v, hvR, hvfree, hvbad, hv, hyv, hzv, hyv', hzv'⟩ :=
    chooseW r.y hy hyM {r.x, r.y, z, u} Finset.card_le_four
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
  let t : Interior := ⟨u,z,v⟩
  have hverts {P : ℕ → Prop} (pu : P u) (pz : P z) (pv : P v) : ∀ w ∈ t.vertices, P w := by
    intro w hw
    simp only [t, Interior.vertices, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have simple : (r.path t).Nodup := by
    simp [Request.path, t, hxy, hxz, hyz.symm, Ne.symm hu.1, hu.2.1, hu.2.2,
      Ne.symm hv.1, hv.2.1, Ne.symm hv.2.2.1, Ne.symm hv.2.2.2]
  have hedges (e : Edge) (he : e ∈ r.edges t) : e ∈ F ∧ e ∉ used := by
    simp only [Request.edges, Request.path, t, pathEdges, List.tail_cons, List.zipWith_cons_cons,
      List.zipWith_nil_right, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨hxu, hxu'⟩
    · rw [show ed u z = ed z u from Sym2.eq_swap]; exact ⟨hzu, hzu'⟩
    · exact ⟨hzv, hzv'⟩
    · rw [show ed v r.y = ed r.y v from Sym2.eq_swap]; exact ⟨hyv, hyv'⟩
  exact ⟨t, ⟨hz, fun {w} => hverts (P := (· ∈ R)) huR hzR hvR w,
    Finset.disjoint_left.mpr fun {w} => hverts (P := (· ∉ bad)) hubad hzbad hvbad w, simple,
    fun e he => (hedges e he).1, Finset.disjoint_left.mpr fun {e} he => (hedges e he).2⟩,
    Finset.disjoint_left.mpr fun {w} => hverts (P := (· ∉ blocked)) hufree hfree.1 hvfree w⟩

/-- Simplicity in the certificate also gives four distinct unordered edges
in the *list* `pathEdges`, before passing to the edge finset. -/
theorem Request.pathEdges_nodup {r : Request} {a : Interior} (h : (r.path a).Nodup) :
    (pathEdges (r.path a)).Nodup := by
  simp [Request.path] at h
  simp [pathEdges, Request.path, ed]
  tauto

theorem Request.card_edges {r : Request} {a : Interior} (h : (r.path a).Nodup) :
    (r.edges a).card = 4 := by
  rw [Request.edges, List.toFinset_card_of_nodup (Request.pathEdges_nodup h)]
  rfl

private theorem usesAt_le_one {r : Request} {a : Interior} (h : (r.path a).Nodup) (v : ℕ) :
    a.usesAt v ≤ 1 := by
  simp [Request.path] at h
  unfold Interior.usesAt
  split_ifs <;> omega

private theorem usesAt_zero {a : Interior} {v : ℕ} (hv : v ∉ a.vertices) : a.usesAt v = 0 := by
  simp only [Interior.vertices, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  simp [Interior.usesAt, Ne.symm hv.1, Ne.symm hv.2.1, Ne.symm hv.2.2]

private def Compatible (r : Request) (a : Interior) (s : Request) (b : Interior) : Prop :=
  Disjoint (r.edges a) (s.edges b) ∧ (r.label = s.label → Disjoint a.vertices b.vertices)

private theorem compat_symm {r s : Request} {a b : Interior} (h : Compatible r a s b) :
    Compatible s b r a := ⟨h.1.symm, fun he => (h.2 he.symm).symm⟩

/-- Only coordinates in `I` are committed. Degree and label-size bounds for
this state are consequences of `occupied_degree` and `introduced_card`. -/
private structure Partial {n : ℕ} (F links : Finset Edge) (W R : Finset ℕ) (q B : ℕ)
    (r : Fin n → Request) (bad : ℕ → Finset ℕ) (I : Finset (Fin n)) (a : Fin n → Interior) : Prop where
  path : ∀ i ∈ I, PathOK F links W R q (bad (r i).label) (r i) (a i)
  compat : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Compatible (r i) (a i) (r j) (a j)
  cap : ∀ v, interiorLoad I a v ≤ B

private theorem extend {n q B : ℕ} {F links : Finset Edge} {W R : Finset ℕ}
    {r : Fin n → Request} {bad : ℕ → Finset ℕ} {I : Finset (Fin n)} {a : Fin n → Interior}
    {i : Fin n} {t : Interior} (hi : i ∉ I) (st : Partial F links W R q B r bad I a)
    (ht : PathOK F (occupied I links r a) W R q (bad (r i).label) (r i) t)
    (hdis : Disjoint t.vertices (capped I a R B ∪ introduced I r a (r i).label)) :
    Partial F links W R q B r bad (insert i I) (Function.update a i t) := by
  classical
  obtain ⟨hcap, hold⟩ := Finset.disjoint_union_right.mp hdis
  have hlinks : PathOK F links W R q (bad (r i).label) (r i) t :=
    { ht with unused := ht.unused.mono_right Finset.subset_union_left }
  have hcomp (j : Fin n) (hj : j ∈ I) : Compatible (r i) t (r j) (a j) := by
    refine ⟨ht.unused.mono_right ((Finset.subset_biUnion_of_mem (fun k => (r k).edges (a k)) hj).trans
      Finset.subset_union_right), fun he => hold.mono_right ?_⟩
    exact Finset.subset_biUnion_of_mem (fun k => (a k).vertices) (Finset.mem_filter.mpr ⟨hj, he.symm⟩)
  have unchanged (j : Fin n) (hj : j ∈ I) : Function.update a i t j = a j :=
    Function.update_of_ne (by rintro rfl; exact hi hj) t a
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa only [Function.update_self] using hlinks
    · simpa only [unchanged j hj] using st.path j hj
  · intro j hj₀ k hk₀ hne
    rcases Finset.mem_insert.mp hj₀ with rfl | hj
    · rcases Finset.mem_insert.mp hk₀ with rfl | hk
      · exact (hne rfl).elim
      · simpa only [Function.update_self, unchanged k hk] using hcomp k hk
    · rcases Finset.mem_insert.mp hk₀ with rfl | hk
      · simpa only [unchanged j hj, Function.update_self] using compat_symm (hcomp j hj)
      · simpa only [unchanged j hj, unchanged k hk] using st.compat j hj k hk hne
  · intro v
    have hsum : interiorLoad (insert i I) (Function.update a i t) v = t.usesAt v + interiorLoad I a v := by
      simp only [interiorLoad, Finset.sum_insert hi, Function.update_self]
      exact congrArg (t.usesAt v + ·) (Finset.sum_congr rfl fun j hj => by rw [unchanged j hj])
    rw [hsum]
    by_cases hv : v ∈ t.vertices
    · have hlt : interiorLoad I a v < B := lt_of_not_ge fun hc =>
        Finset.disjoint_left.mp hcap hv (Finset.mem_filter.mpr ⟨ht.inside hv, hc⟩)
      have hone := usesAt_le_one ht.simple v
      omega
    · simpa only [usesAt_zero hv, Nat.zero_add] using st.cap v

/-- The degree corollary on the finished assignment includes the reserved links. -/
theorem Solution.occupied_degree_le {n q B D L : ℕ} {F links : Finset Edge} {W R : Finset ℕ}
    {r : Fin n → Request} {bad : ℕ → Finset ℕ} {a : Fin n → Interior}
    (s : Solution F links W R q B r bad a)
    (hlinks : ∀ v ∈ W, (N links W v).card ≤ D)
    (hends : ∀ v ∈ W, endLoad Finset.univ r v ≤ L) (v : ℕ) (hv : v ∈ W) :
    (N (occupied Finset.univ links r a) W v).card ≤ D + L + 2*B :=
  (occupied_degree ..).trans (Nat.add_le_add (Nat.add_le_add (hlinks v hv) (hends v hv))
    (Nat.mul_le_mul_left 2 (s.load_le v)))

private theorem scale_room {m p c k : ℕ} (e : ℕ) (hp : 0 < p) (hk : 0 < k) (h : c*k ≤ p) :
    c * (m/p^(e+1)) ≤ m/(k*p^e) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hk (pow_pos hp _))).mpr
  calc
    _ = (m/p^(e+1))*((c*k)*p^e) := by ring
    _ ≤ (m/p^(e+1))*(p*p^e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ ≤ m := by rw [← pow_succ']; exact Nat.div_mul_le_self ..

/-- One floor-safe instantiation of the strict margins at the scales of §4.
The hidden constants in `K = O(m/p^16)` and the `O(K)` forbidden counts can
all be as large as `p`. Use `B = m/p^6 + 1` or the ceiling. The request-count
hypothesis follows from `two_mul_le_end_budget` and `W.card ≤ m`. -/
theorem section4_margins {m p n B D L K A C : ℕ} (hp : 256 ≤ p) (hm : p^16 ≤ m)
    (hn : 2*n ≤ m*L) (hD : D ≤ m/p^16) (hL : L ≤ 3*D+6)
    (hK : K ≤ p*(m/p^16)) (hA : A ≤ p*K) (hC : C ≤ 3*m/p^5 + p*K)
    (hB₁ : m ≤ B*p^6) (hB₂ : B ≤ m/p^6+1) :
    0 < B ∧ 3*n/B + A + 3*K < m/(4*p^8) ∧
    3*n/B + C + 3*K + 4 + 2*(D+L+2*B) < m/(4*p^4) := by
  have hp0 : 0 < p := by omega
  have hm0 := (pow_pos hp0 16).trans_le hm
  have hB0 : 0 < B := Nat.pos_of_mul_pos_right (hm0.trans_le hB₁)
  let Q := fun e : ℕ => m/p^e
  have hpos : 0 < Q 16 := Nat.div_pos hm (pow_pos hp0 _)
  have hmono (e f : ℕ) (h : e ≤ f) : Q f ≤ Q e :=
    Nat.div_le_div_left (Nat.pow_le_pow_right hp0 h) (pow_pos hp0 e)
  have h9 := hmono 9 16 (by decide)
  have h5 := hmono 5 9 (by decide)
  have h6 := hmono 5 6 (by decide)
  have hL' : L ≤ 9*Q 16 := by change D ≤ Q 16 at hD; omega
  have hB' : B ≤ 2*Q 5 := by change B ≤ Q 6 + 1 at hB₂; omega
  have hc : 3*n/B ≤ 3*p^6*L := Nat.div_le_of_le_mul (by calc
    3*n ≤ 3*(m*L) := by omega
    _ ≤ 3*((B*p^6)*L) := by gcongr
    _ = B*(3*p^6*L) := by ring)
  -- At cap there are far fewer vertices than even the smaller relay supply.
  have hH : 3*n/B ≤ Q 9 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp0 9)).mpr
    calc
      _ ≤ (3*p^6*(9*Q 16))*p^9 := Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_left _ hL'))
      _ = Q 16*(27*p^15) := by ring
      _ ≤ Q 16*(p*p^15) := by gcongr; omega
      _ = Q 16*p^16 := by rw [pow_succ' p 15]
      _ ≤ m := Nat.div_mul_le_self ..
  -- The class-local forbidden budget has no contribution from the exception set.
  have hshort : p*K + 3*K ≤ Q 9 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp0 9)).mpr
    calc
      _ = ((p+3)*K)*p^9 := by ring
      _ ≤ ((2*p)*(p*Q 16))*p^9 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hK)
      _ = Q 16*(2*p^11) := by ring
      _ ≤ Q 16*(p*p^11) := by gcongr; omega
      _ = Q 16*p^12 := by rw [pow_succ' p 11]
      _ ≤ Q 16*p^16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 (by decide))
      _ ≤ m := Nat.div_mul_le_self ..
  have hT : 3*m/p^5 ≤ 6*Q 5 := calc
    _ ≤ 3*(Q 5+1) := Nat.div_le_of_le_mul (by calc
      3*m ≤ 3*(p^5*(Q 5+1)) := Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ m (pow_pos hp0 5)).le
      _ = p^5*(3*(Q 5+1)) := by ring)
    _ ≤ _ := by omega
  have hZ := scale_room (m := m) (c := 3) (k := 4) 8 hp0 (by decide) (by omega)
  have hM := scale_room (m := m) (c := 42) (k := 4) 4 hp0 (by decide) (by omega)
  change 3*Q 9 ≤ m/(4*p^8) at hZ
  change 42*Q 5 ≤ m/(4*p^4) at hM
  change D ≤ Q 16 at hD
  omega

/-- Request-local supply version of `EG184.joint_routing`: common-neighbor
lower bounds are needed only for the two pairs belonging to each candidate. -/
theorem _root_.EG184.joint_routing_of_request_supply {n q B D L K A C Z M : ℕ} {F links : Finset Edge}
    {W R : Finset ℕ} {r : Fin n → Request} {bad : ℕ → Finset ℕ}
    (hR : R ⊆ W) (hU : ∀ i, (r i).U ⊆ W)
    (hports : ∀ i, (r i).x ∈ (r i).U ∧ (r i).y ∈ (r i).U ∧ (r i).x ≠ (r i).y)
    (hlinks : ∀ v ∈ W, (N links W v).card ≤ D)
    (hends : ∀ v ∈ W, endLoad Finset.univ r v ≤ L)
    (hlabels : ∀ l, (Finset.univ.filter fun i => (r i).label = l).card ≤ K)
    (hbadU : ∀ i, ((R ∩ (r i).U) ∩ bad (r i).label).card ≤ A)
    (hbadR : ∀ l, (R ∩ bad l).card ≤ C)
    (hZ : ∀ i, Z ≤ (relays F W q (R ∩ (r i).U) (r i).x (r i).y).card)
    (hM : ∀ i, (r i).CommonSupply F W R q M)
    (hB : 0 < B) (hzroom : 3*n/B + A + 3*K < Z)
    (hwroom : 3*n/B + C + 3*K + 4 + 2*(D+L+2*B) < M) :
    ∃ a, Solution F links W R q B r bad a := by
  classical
  have route (I : Finset (Fin n)) : ∃ a, Partial F links W R q B r bad I a := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => default, by constructor <;> simp [interiorLoad]⟩
    | @insert i I hi ih =>
      obtain ⟨a, st⟩ := ih
      let blocked := capped I a R B ∪ introduced I r a (r i).label
      have hblock : blocked.card ≤ 3*n/B + 3*K := (Finset.card_union_le ..).trans
        (Nat.add_le_add (capped_card hB I a R) (introduced_card I r a _ (hlabels _)))
      have hdeg (v : ℕ) (hv : v ∈ W) : (N (occupied I links r a) W v).card ≤ D + L + 2*B := by
        have hmono : endLoad I r v ≤ endLoad Finset.univ r v := Finset.sum_le_sum_of_subset (Finset.subset_univ I)
        exact (occupied_degree ..).trans (Nat.add_le_add (Nat.add_le_add (hlinks v hv) (hmono.trans (hends v hv)))
          (Nat.mul_le_mul_left 2 (st.cap v)))
      obtain ⟨hx, hy, hxy⟩ := hports i
      obtain ⟨t, ht, hd⟩ := pick_path (r := r i) (blocked := blocked) (bad := bad (r i).label)
        hR (hU i hx) (hU i hy) hxy hdeg (hM i)
        (by have := hbadU i; have := hZ i; omega) (by have := hbadR (r i).label; omega)
      exact ⟨_, extend hi st ht hd⟩
  obtain ⟨a, st⟩ := route Finset.univ
  have hc {i j} (h : i ≠ j) := st.compat i (Finset.mem_univ _) j (Finset.mem_univ _) h
  exact ⟨a, fun i => st.path i (Finset.mem_univ _), fun _ _ h => (hc h).1,
    fun _ _ h => (hc h).2, st.cap⟩

/-- Jointly route all nontrivial requests. Take `Z,M` to be any lower bounds
on relay and common-neighbor supply, respectively. `links` and `bad` need not
be disjoint from any class, request endpoints, or the reserve. In particular
a capped vertex can still be used as a forced endpoint.

`Routing.two_mul_le_end_budget` gives `2*n ≤ W.card * L` if desired for
establishing the two strict numerical margins. -/
theorem _root_.EG184.joint_routing {n q B D L K A C Z M : ℕ} {F links : Finset Edge}
    {W R : Finset ℕ} {r : Fin n → Request} {bad : ℕ → Finset ℕ}
    (hR : R ⊆ W) (hU : ∀ i, (r i).U ⊆ W)
    (hports : ∀ i, (r i).x ∈ (r i).U ∧ (r i).y ∈ (r i).U ∧ (r i).x ≠ (r i).y)
    (hlinks : ∀ v ∈ W, (N links W v).card ≤ D)
    (hends : ∀ v ∈ W, endLoad Finset.univ r v ≤ L)
    (hlabels : ∀ l, (Finset.univ.filter fun i => (r i).label = l).card ≤ K)
    (hbadU : ∀ i, ((R ∩ (r i).U) ∩ bad (r i).label).card ≤ A)
    (hbadR : ∀ l, (R ∩ bad l).card ≤ C)
    (hZ : ∀ i, Z ≤ (relays F W q (R ∩ (r i).U) (r i).x (r i).y).card)
    (hM : ∀ x ∈ W, ∀ z ∈ W, q ≤ (common F W x z).card → M ≤ (common F R x z).card)
    (hB : 0 < B) (hzroom : 3*n/B + A + 3*K < Z)
    (hwroom : 3*n/B + C + 3*K + 4 + 2*(D+L+2*B) < M) :
    ∃ a, Solution F links W R q B r bad a :=
  joint_routing_of_request_supply hR hU hports hlinks hends hlabels hbadU hbadR hZ
    (fun i => Request.commonSupply_of_bounds hR (hU i (hports i).1) (hU i (hports i).2.1) hM)
    hB hzroom hwroom

end
end EG184.Routing
