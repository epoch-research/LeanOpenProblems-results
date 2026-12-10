import Submission.Graph.Basic

/-!
# Neighbour counts and simple list paths for the within-part routers

Edges outside the part and loops are immaterial. `IsRoute E I x y m` represents
an `x`-to-`y` path by its *internal* list `m`; the full vertex list is
`x :: (m ++ [y])`. Thus its length in edges is exactly `m.length + 1`.
-/

namespace CyclePartition.Routes

open Finset

/-- The loopless graph of a finite set of unordered edges. -/
def graph (E : Edges) : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ s(a,b) ∈ E
  symm := ⟨fun a b h => ⟨h.1.symm, Sym2.eq_swap (a := a) (b := b) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Neighbours in `U`, excluding the vertex itself. -/
noncomputable def neighbors (U : Vertices) (E : Edges) (v : ℕ) : Vertices :=
  open scoped Classical in U.filter fun w => (graph E).Adj v w

@[simp] theorem mem_neighbors {U : Vertices} {E : Edges} {v w : ℕ} :
    w ∈ neighbors U E v ↔ w ∈ U ∧ (graph E).Adj v w := by
  classical
  exact mem_filter

theorem neighbors_subset (U : Vertices) (E : Edges) (v : ℕ) : neighbors U E v ⊆ U :=
  fun _ h => (mem_neighbors.mp h).1

/-- Maximum used degree *within* the part is bounded by `T`. -/
def DegreeLE (Q : Vertices) (F : Edges) (T : ℕ) : Prop :=
  ∀ v ∈ Q, (neighbors Q F v).card ≤ T

/-- Bounding all incident used edges is sufficient, even for an `F` with edges
outside the part. -/
theorem degreeLE_of_incident {Q : Vertices} {F : Edges} {T : ℕ}
    (h : ∀ v ∈ Q, (F.filter fun e => v ∈ e).card ≤ T) : DegreeLE Q F T := by
  intro v hv
  apply le_trans _ (h v hv)
  apply card_le_card_of_injOn (fun w => s(v,w))
  · intro w hw
    exact mem_filter.mpr ⟨(mem_neighbors.mp hw).2.2, Sym2.mem_mk_left ..⟩
  · intro a _ b _ hab
    exact Sym2.congr_right.mp hab

theorem cross_swap (A B : Vertices) (E : Edges) : cross A B E = cross B A E := by
  classical
  suffices h : ∀ U V : Vertices, cross U V E ⊆ cross V U E from
    Subset.antisymm (h A B) (h B A)
  intro U V e he
  obtain ⟨he, x, hx, y, hy, rfl⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, y, hy, x, hx, Sym2.eq_swap⟩

/-- Charge a crossing edge to its endpoint on the first side. Only the upper
bound is needed, so we need not select orientations of unordered pairs. -/
theorem card_cross_le_sum {A B : Vertices} (hAB : Disjoint A B) (E : Edges) :
    (cross A B E).card ≤ ∑ a ∈ A, (neighbors B E a).card := by
  classical
  let f := fun a => (neighbors B E a).image fun b => s(a,b)
  have h : cross A B E ⊆ A.biUnion f := by
    intro e he
    obtain ⟨he, x, hx, y, hy, rfl⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨y, mem_neighbors.mpr
      ⟨hy, fun heq => disjoint_left.mp hAB hx (heq ▸ hy), he⟩, rfl⟩⟩
  exact (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

/-- Expansion on singleton cuts bounds every internal degree in a nontrivial part. -/
theorem min_degree {Q : Vertices} {E : Edges} {s : ℝ} (he : Expands Q E s)
    (hQ : 2 ≤ Q.card) {v : ℕ} (hv : v ∈ Q) : s ≤ (neighbors Q E v).card := by
  classical
  have hsub : {v} ⊆ Q := singleton_subset_iff.mpr hv
  have hh := card_sdiff_add_card_eq_card hsub
  simp only [card_singleton] at hh
  have h1 : (1:ℝ) ≤ (Q \ {v}).card := by exact_mod_cast (show 1 ≤ (Q \ {v}).card by omega)
  have hex := he {v} hsub
  rw [card_singleton, Nat.cast_one, min_eq_left h1, mul_one] at hex
  apply hex.trans
  exact_mod_cast calc (cross {v} (Q \ {v}) E).card
      ≤ ∑ a ∈ ({v} : Vertices), (neighbors (Q \ {v}) E a).card := card_cross_le_sum disjoint_sdiff E
    _ = (neighbors (Q \ {v}) E v).card := sum_singleton ..
    _ ≤ (neighbors Q E v).card := card_le_card fun w hw =>
      mem_neighbors.mpr ⟨sdiff_subset (mem_neighbors.mp hw).1, (mem_neighbors.mp hw).2⟩

/-- Accumulate additive growth for as long as a downward-closed condition persists. -/
theorem grow_until {a : ℕ → ℝ} {g : ℝ} {P : ℕ → Prop}
    (down : ∀ i, P (i+1) → P i) (step : ∀ i, P (i+1) → a i + g ≤ a (i+1)) :
    ∀ i, P i → a 0 + i * g ≤ a i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have h := ih (down i hi)
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith only [h, step i hi]

/-- `m` lists the internal vertices, not the terminals. The edge guarantee
uses exactly the `pathEdges` representation of `Submission.Graph.Basic`. -/
structure IsRoute (E : Edges) (I : Vertices) (x y : ℕ) (m : List ℕ) : Prop where
  simple : (x :: (m ++ [y])).Nodup
  edges : pathEdges (x :: (m ++ [y])) ⊆ E
  internal : ∀ z ∈ m, z ∈ I

/-- A bounded walk, with *all* its vertices (including terminals) in `U`. -/
def Reaches (E : Edges) (U : Vertices) (x y k : ℕ) : Prop :=
  ∃ p : (graph E).Walk x y, p.length ≤ k ∧ ∀ z ∈ p.support, z ∈ U

theorem Reaches.refl {E : Edges} {U : Vertices} {x k : ℕ} (hx : x ∈ U) :
    Reaches E U x x k := ⟨.nil, Nat.zero_le _, by simpa using hx⟩

theorem Reaches.weaken {E : Edges} {U : Vertices} {x y k k' : ℕ}
    (h : Reaches E U x y k) (hk : k ≤ k') : Reaches E U x y k' :=
  let ⟨p, hl, hs⟩ := h; ⟨p, hl.trans hk, hs⟩

theorem Reaches.snoc {E : Edges} {U : Vertices} {x y z k : ℕ}
    (h : Reaches E U x y k) (he : (graph E).Adj y z) (hz : z ∈ U) :
    Reaches E U x z (k+1) := by
  obtain ⟨p, hl, hs⟩ := h
  refine ⟨p.concat he, by simpa using hl, ?_⟩
  intro w hw
  rcases List.mem_append.mp (p.support_concat he ▸ hw) with hw | hw
  · exact hs w hw
  · simpa using (List.mem_singleton.mp hw ▸ hz : w ∈ U)

theorem Reaches.meet {E : Edges} {U : Vertices} {x y z k j : ℕ}
    (hx : Reaches E U x z k) (hy : Reaches E U y z j) : Reaches E U x y (k+j) := by
  obtain ⟨p, hp, hps⟩ := hx
  obtain ⟨q, hq, hqs⟩ := hy
  refine ⟨p.append q.reverse, by simpa using Nat.add_le_add hp hq, ?_⟩
  intro w hw
  rcases (p.mem_support_append_iff _).mp hw with hw | hw
  · exact hps _ hw
  · exact hqs _ (by simpa using hw)

private theorem pathEdges_subset {E : Edges} {l : List ℕ} (h : l.IsChain (graph E).Adj) :
    pathEdges l ⊆ E := by
  induction h with
  | nil => simp [pathEdges]
  | singleton => simp [pathEdges]
  | cons_cons he _ ih => simpa [pathEdges, insert_subset_iff] using And.intro he.2 ih

/-- Erase loops; terminals are permitted anywhere in the walk, but disappear
from its internal list after simplification. -/
theorem Reaches.route {E : Edges} {I : Vertices} {x y k : ℕ} (hne : x ≠ y)
    (h : Reaches E (insert x (insert y I)) x y k) :
    ∃ m, IsRoute E I x y m ∧ m.length + 1 ≤ k := by
  obtain ⟨p, hl, hs⟩ := h
  let q := p.bypass
  obtain ⟨w, hw, t, heq⟩ := q.exists_eq_cons_of_ne hne
  let m := t.support.dropLast
  have hm : q.support = x :: (m ++ [y]) := by rw [heq]; simp [m]
  have hnd := p.bypass_isPath.support_nodup
  change q.support.Nodup at hnd
  rw [hm] at hnd
  refine ⟨m, ⟨hnd, hm ▸ pathEdges_subset q.isChain_adj_support, ?_⟩, ?_⟩
  · intro z hz
    have hzq : z ∈ q.support := hm ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hz)
    have hzU := hs z (p.support_bypass_subset_support hzq)
    have hzx : z ≠ x := fun hzx => (List.nodup_cons.mp hnd).1 (hzx ▸ List.mem_append_left _ hz)
    have hzy : z ≠ y := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 z hz y (by simp)
    simpa only [mem_insert, hzx, hzy, false_or] using hzU
  · have hlen := q.length_support
    rw [hm] at hlen
    simp only [List.length_cons, List.length_append] at hlen
    have hle : q.length ≤ k := p.length_bypass_le_length.trans hl
    omega

end CyclePartition.Routes
