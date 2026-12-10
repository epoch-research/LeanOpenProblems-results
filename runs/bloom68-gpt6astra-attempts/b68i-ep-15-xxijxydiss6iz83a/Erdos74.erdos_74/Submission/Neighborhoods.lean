import Submission.Basic

/-!
# Growing neighborhoods of exceptional edges

The region at time `i` is the union of the walk balls of radius
`2 * (i - j + 1)` about endpoints of the edges in `F j`, for `j ≤ i`.
The radii grow by two at each step.  In addition to the growth properties,
we bound the diameter of each connected component **in the induced graph**.

The geometric ingredient is `exists_short_walk_of_finite_cover`: a graph
covered by walks of length at most `R` from finitely many centers has
componentwise walk diameter at most `(2 * R + 1) * (number of centers + 1)`.
The ambient vertex type need not be finite; in particular all results apply
to finite graphs.
-/

namespace Erdos74Proof

universe u v
variable {V : Type u}

section Ends

variable [DecidableEq V]

/-- The endpoints of a finite set of ordered edges. -/
def ends (E : Finset (V × V)) : Finset V :=
  E.image Prod.fst ∪ E.image Prod.snd

lemma fst_mem_ends {E : Finset (V × V)} {x y : V} (h : (x, y) ∈ E) :
    x ∈ ends E :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst h)

lemma snd_mem_ends {E : Finset (V × V)} {x y : V} (h : (x, y) ∈ E) :
    y ∈ ends E :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd h)

lemma mem_ends_iff {E : Finset (V × V)} {x : V} :
    x ∈ ends E ↔ (∃ y, (x, y) ∈ E) ∨ (∃ y, (y, x) ∈ E) := by
  simp only [ends, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨⟨a, b⟩, h, rfl⟩ | ⟨⟨a, b⟩, h, rfl⟩)
    · exact Or.inl ⟨b, h⟩
    · exact Or.inr ⟨a, h⟩
  · rintro (⟨y, h⟩ | ⟨y, h⟩)
    · exact Or.inl ⟨(x, y), h, rfl⟩
    · exact Or.inr ⟨(y, x), h, rfl⟩

/-- There are at most two endpoints per ordered edge. -/
lemma card_ends_le (E : Finset (V × V)) : (ends E).card ≤ 2 * E.card := by
  calc
    (ends E).card ≤ (E.image Prod.fst).card + (E.image Prod.snd).card :=
      Finset.card_union_le _ _
    _ ≤ E.card + E.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * E.card := by omega

end Ends

section Regions

variable [DecidableEq V]

/-- The union of the growing walk balls around all endpoints born by time `i`. -/
def region (G : SimpleGraph V) (F : ℕ → Finset (V × V)) (i : ℕ) : Set V :=
  {v | ∃ j ≤ i, ∃ w ∈ ends (F j), ∃ p : G.Walk w v,
    p.length ≤ 2 * (i - j + 1)}

lemma mem_region_iff {G : SimpleGraph V} {F : ℕ → Finset (V × V)} {i : ℕ} {v : V} :
    v ∈ region G F i ↔ ∃ j ≤ i, ∃ w ∈ ends (F j), ∃ p : G.Walk w v,
      p.length ≤ 2 * (i - j + 1) := Iff.rfl

/-- An endpoint from any earlier stage is already in the region. -/
lemma mem_region_of_mem_ends {G : SimpleGraph V} {F : ℕ → Finset (V × V)}
    {j i : ℕ} (hji : j ≤ i) {w : V} (hw : w ∈ ends (F j)) :
    w ∈ region G F i :=
  ⟨j, hji, w, hw, .nil, Nat.zero_le _⟩

/-- In particular, all endpoints of `F i` belong to the region at time `i`. -/
lemma ends_subset_region (G : SimpleGraph V) (F : ℕ → Finset (V × V)) (i : ℕ) :
    (ends (F i) : Set V) ⊆ region G F i :=
  fun _ hw => mem_region_of_mem_ends le_rfl hw

lemma region_mono (G : SimpleGraph V) (F : ℕ → Finset (V × V)) :
    Monotone (region G F) := by
  intro i k hik v hv
  obtain ⟨j, hji, w, hw, p, hp⟩ := hv
  refine ⟨j, hji.trans hik, w, hw, p, ?_⟩
  omega

/-- The regions are nested. -/
lemma region_subset_succ (G : SimpleGraph V) (F : ℕ → Finset (V × V)) (i : ℕ) :
    region G F i ⊆ region G F (i + 1) :=
  region_mono G F (Nat.le_succ i)

/-- One step from the current region lies in the next region. -/
lemma region_adj {G : SimpleGraph V} {F : ℕ → Finset (V × V)} {i : ℕ}
    {v w : V} (hv : v ∈ region G F i) (hvw : G.Adj v w) :
    w ∈ region G F (i + 1) := by
  obtain ⟨j, hji, c, hc, p, hp⟩ := hv
  refine ⟨j, by omega, c, hc, p.concat hvw, ?_⟩
  simp only [SimpleGraph.Walk.length_concat]
  omega

/-- Two steps from the current region still lie in the next region. -/
lemma region_adj_adj {G : SimpleGraph V} {F : ℕ → Finset (V × V)} {i : ℕ}
    {v w x : V} (hv : v ∈ region G F i) (hvw : G.Adj v w) (hwx : G.Adj w x) :
    x ∈ region G F (i + 1) := by
  obtain ⟨j, hji, c, hc, p, hp⟩ := hv
  refine ⟨j, by omega, c, hc, (p.concat hvw).concat hwx, ?_⟩
  simp only [SimpleGraph.Walk.length_concat]
  omega

/-- A witnessing walk lies entirely inside the same region: every prefix
is another witnessing walk with the same center and radius. -/
lemma walk_support_subset_region {G : SimpleGraph V} {F : ℕ → Finset (V × V)}
    {j i : ℕ} (hji : j ≤ i) {c v : V} (hc : c ∈ ends (F j))
    (p : G.Walk c v) (hp : p.length ≤ 2 * (i - j + 1)) :
    ∀ z ∈ p.support, z ∈ region G F i := by
  intro z hz
  exact ⟨j, hji, c, hc, p.takeUntil z hz, (p.length_takeUntil_le_length hz).trans hp⟩

/-- The finite set of centers used in the region at time `i`. -/
def regionCenters (F : ℕ → Finset (V × V)) (i : ℕ) : Finset V :=
  (Finset.range (i + 1)).biUnion (fun j => ends (F j))

lemma mem_regionCenters_iff {F : ℕ → Finset (V × V)} {i : ℕ} {c : V} :
    c ∈ regionCenters F i ↔ ∃ j ≤ i, c ∈ ends (F j) := by
  simp only [regionCenters, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

lemma regionCenters_subset_region (G : SimpleGraph V) (F : ℕ → Finset (V × V))
    (i : ℕ) : (regionCenters F i : Set V) ⊆ region G F i := by
  intro c hc
  obtain ⟨j, hji, hc⟩ := mem_regionCenters_iff.mp hc
  exact mem_region_of_mem_ends hji hc

/-- A crude bound on the number of centers, sufficient for a cubic diameter bound. -/
lemma card_regionCenters_le {F : ℕ → Finset (V × V)}
    (hF : ∀ j, (F j).card ≤ j) (i : ℕ) :
    (regionCenters F i).card ≤ 2 * i * (i + 1) := by
  calc
    (regionCenters F i).card ≤ (Finset.range (i + 1)).card * (2 * i) := by
      apply Finset.card_biUnion_le_card_mul
      intro j hj
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (card_ends_le (F j)).trans (Nat.mul_le_mul_left 2 ((hF j).trans hji))
    _ = 2 * i * (i + 1) := by simp only [Finset.card_range]; ring

end Regions

/-- Inducing a walk on a set containing its support preserves its length. -/
lemma length_induce_walk {G : SimpleGraph V} {S : Set V} {x y : V}
    (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih =>
      simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.length_cons]
      exact congrArg (fun n : ℕ => n + 1) (ih _)

/-- A finite radius-`R` cover bounds the intrinsic walk diameter in each component.

Use an auxiliary graph on the centers, with an edge whenever the corresponding
vertices can be joined by a walk of length at most `2 * R + 1`.  Assigning a
center to each vertex transfers reachability to this graph.  A simple auxiliary
path has fewer edges than there are centers, and its edges lift to short walks
in the original graph.  The centers need not be distinct. -/
theorem exists_short_walk_of_finite_cover {A : Type v} [Fintype A]
    (H : SimpleGraph V) (center : A → V) (R : ℕ)
    (hcover : ∀ x : V, ∃ a : A, ∃ p : H.Walk (center a) x, p.length ≤ R)
    {x y : V} (hxy : H.Reachable x y) :
    ∃ p : H.Walk x y, p.length ≤ (2 * R + 1) * (Fintype.card A + 1) := by
  classical
  choose a p hp using hcover
  let K : SimpleGraph A := {
    Adj := fun b c => b ≠ c ∧ ∃ q : H.Walk (center b) (center c), q.length ≤ 2 * R + 1
    symm := ⟨by
      intro b c h
      obtain ⟨hne, q, hq⟩ := h
      exact ⟨hne.symm, q.reverse, by simpa only [SimpleGraph.Walk.length_reverse] using hq⟩⟩
    loopless := ⟨fun b h => h.1 rfl⟩ }
  have hedge {u v : V} (huv : H.Adj u v) : K.Reachable (a u) (a v) := by
    by_cases heq : a u = a v
    · rw [heq]
    · apply SimpleGraph.Adj.reachable
      refine ⟨heq, ((p u).concat huv).append (p v).reverse, ?_⟩
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
        SimpleGraph.Walk.length_reverse]
      have hu := hp u
      have hv := hp v
      omega
  have htransfer {u v : V} (q : H.Walk u v) : K.Reachable (a u) (a v) := by
    induction q with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons huv q ih => exact (hedge huv).trans ih
  have hlift {b c : A} (q : K.Walk b c) :
      ∃ q' : H.Walk (center b) (center c), q'.length ≤ (2 * R + 1) * q.length := by
    induction q with
    | nil => exact ⟨.nil, by simp⟩
    | @cons b d c hbd q ih =>
        obtain ⟨s, hs⟩ := hbd.2
        obtain ⟨t, ht⟩ := ih
        refine ⟨s.append t, ?_⟩
        simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        calc
          s.length + t.length ≤ (2 * R + 1) + (2 * R + 1) * q.length :=
            Nat.add_le_add hs ht
          _ = (2 * R + 1) * (q.length + 1) := by ring
  obtain ⟨q⟩ := hxy
  obtain ⟨s, hs⟩ := (htransfer q).exists_isPath
  obtain ⟨t, ht⟩ := hlift s
  refine ⟨(p x).reverse.append (t.append (p y)), ?_⟩
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  have hslen : s.length ≤ Fintype.card A := Nat.le_of_lt hs.length_lt
  calc
    (p x).length + (t.length + (p y).length) ≤ R + ((2 * R + 1) * s.length + R) :=
      Nat.add_le_add (hp x) (Nat.add_le_add ht (hp y))
    _ ≤ R + ((2 * R + 1) * Fintype.card A + R) := by gcongr
    _ ≤ (2 * R + 1) * (Fintype.card A + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- The finite-set version of `exists_short_walk_of_finite_cover`. -/
theorem exists_short_walk_of_finset_cover (H : SimpleGraph V) (C : Finset V) (R : ℕ)
    (hcover : ∀ x : V, ∃ c ∈ C, ∃ p : H.Walk c x, p.length ≤ R)
    {x y : V} (hxy : H.Reachable x y) :
    ∃ p : H.Walk x y, p.length ≤ (2 * R + 1) * (C.card + 1) := by
  classical
  have hc : ∀ x : V, ∃ c : C, ∃ p : H.Walk c.val x, p.length ≤ R := by
    intro x
    obtain ⟨c, hc, p, hp⟩ := hcover x
    exact ⟨⟨c, hc⟩, p, hp⟩
  simpa only [Fintype.card_coe] using
    exists_short_walk_of_finite_cover H (fun c : C => c.val) R hc hxy

section IntrinsicDiameter

variable [DecidableEq V]

/-- Regard a center as a vertex of the induced region. -/
def regionCenter (G : SimpleGraph V) (F : ℕ → Finset (V × V)) (i : ℕ)
    (c : regionCenters F i) : region G F i :=
  ⟨c.val, regionCenters_subset_region G F i c.property⟩

/-- Every vertex in a region has a short center-to-vertex walk entirely inside
that region.  Thus this is a cover in the intrinsic, not just ambient, metric. -/
lemma region_has_bounded_radius (G : SimpleGraph V) (F : ℕ → Finset (V × V))
    (i : ℕ) (v : region G F i) :
    ∃ c : regionCenters F i,
      ∃ p : (G.induce (region G F i)).Walk (regionCenter G F i c) v,
        p.length ≤ 2 * (i + 1) := by
  obtain ⟨j, hji, w, hw, p, hp⟩ := v.property
  have hc : w ∈ regionCenters F i := mem_regionCenters_iff.mpr ⟨j, hji, hw⟩
  have hs := walk_support_subset_region hji hw p hp
  refine ⟨⟨w, hc⟩, p.induce (region G F i) hs, ?_⟩
  exact (length_induce_walk p hs).le.trans (by omega)

/-- Intrinsic diameter bound in terms of the actual number of region centers.
No bound on the sizes of the exceptional-edge sets is needed here. -/
theorem region_walk_length_le (G : SimpleGraph V) (F : ℕ → Finset (V × V))
    (k : ℕ) {x y : region G F k}
    (hxy : (G.induce (region G F k)).Reachable x y) :
    ∃ p : (G.induce (region G F k)).Walk x y,
      p.length ≤ (4 * k + 5) * ((regionCenters F k).card + 1) := by
  have h := exists_short_walk_of_finite_cover (G.induce (region G F k))
    (regionCenter G F k) (2 * (k + 1)) (region_has_bounded_radius G F k) hxy
  have hR : 2 * (2 * (k + 1)) + 1 = 4 * k + 5 := by omega
  simpa only [Fintype.card_coe, hR] using h

private lemma cubic_region_bound (k : ℕ) (hk : 1 ≤ k) :
    (4 * k + 5) * (2 * k * (k + 1) + 1) ≤ 100 * k ^ 3 := by
  have h₁ : 4 * k + 5 ≤ 9 * k := by omega
  have hkk : k ≤ k * k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k hk
  have h₂ : 2 * k * (k + 1) + 1 ≤ 5 * k ^ 2 := by nlinarith
  calc
    (4 * k + 5) * (2 * k * (k + 1) + 1) ≤ (9 * k) * (5 * k ^ 2) :=
      Nat.mul_le_mul h₁ h₂
    _ = 45 * k ^ 3 := by ring
    _ ≤ 100 * k ^ 3 := Nat.mul_le_mul_right _ (by decide)

/-- If stage `j` has at most `j` exceptional edges, every connected pair in the
induced region at positive time `k` has an intrinsic walk of length at most
`100 * k ^ 3`. -/
theorem region_intrinsic_diameter_of_pos (G : SimpleGraph V)
    (F : ℕ → Finset (V × V)) (hF : ∀ j, (F j).card ≤ j)
    (k : ℕ) (hk : 1 ≤ k) (x y : region G F k)
    (hxy : (G.induce (region G F k)).Reachable x y) :
    ∃ p : (G.induce (region G F k)).Walk x y, p.length ≤ 100 * k ^ 3 := by
  obtain ⟨p, hp⟩ := region_walk_length_le G F k hxy
  refine ⟨p, hp.trans ?_⟩
  calc
    (4 * k + 5) * ((regionCenters F k).card + 1) ≤
        (4 * k + 5) * (2 * k * (k + 1) + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_regionCenters_le hF k) 1)
    _ ≤ 100 * k ^ 3 := cubic_region_bound k hk

/-- The cubic intrinsic diameter estimate at time `i + 1`.
All walks in the conclusion are walks of the induced graph itself. -/
theorem region_intrinsic_diameter (G : SimpleGraph V)
    (F : ℕ → Finset (V × V)) (hF : ∀ j, (F j).card ≤ j)
    (i : ℕ) (x y : region G F (i + 1))
    (hxy : (G.induce (region G F (i + 1))).Reachable x y) :
    ∃ p : (G.induce (region G F (i + 1))).Walk x y,
      p.length ≤ 100 * (i + 1) ^ 3 :=
  region_intrinsic_diameter_of_pos G F hF (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) x y hxy

end IntrinsicDiameter

end Erdos74Proof
