import Submission.BezoutPlane104
import Submission.Rank3Popular104
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Polynomial labels for finite plane collisions

A collision retains its original witness, even when the same query/datum pair occurs many
times. We label it by an actual normalized irreducible factor of the query polynomial, not
by an associate class. The degree budget bounds the number of labels in a query; Bézout
bounds intersections of distinct carriers. Cross-evaluation is assumed on the product of
the two occurring projections, **not** just along the hit relation.
-/

namespace Erdos104.CollisionFactors

open MvPolynomial UniqueFactorizationMonoid
open Rank3Popular

noncomputable section

/-- One normalization, fixed across all queries. Activate with `open scoped
Erdos104.CollisionFactors` to refer to the very same `normalizedFactors` in a client. -/
scoped instance polyNormalization {σ K : Type*} [Field K] :
    StrongNormalizationMonoid (MvPolynomial σ K) :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

section Factors

variable {σ K : Type*} [Field K]

/-- A nonconstant factor costs at least one unit of total degree; over a field every
irreducible factor is nonconstant. -/
theorem totalDegree_pos_of_irreducible {p : MvPolynomial σ K} (hp : Irreducible p) :
    0 < p.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨c, rfl⟩ : ∃ c : K, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp h⟩
  exact hp.not_isUnit ((C_ne_zero.mp hp.ne_zero).isUnit.map C)

private theorem card_le_totalDegree_prod (s : Multiset (MvPolynomial σ K))
    (hs : ∀ l ∈ s, Irreducible l) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons l s ih =>
    have hl := hs l (Multiset.mem_cons_self ..)
    have ht (p) (hp : p ∈ s) := hs p (Multiset.mem_cons_of_mem hp)
    have hn : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => (ht 0 h).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hl.ne_zero hn]
    have := totalDegree_pos_of_irreducible hl
    have := ih ht
    omega

/-- This even counts repeated factors. The bound holds also at zero, whose chosen
factor multiset is empty. -/
theorem card_normalizedFactors_le_totalDegree (p : MvPolynomial σ K) :
    (normalizedFactors p).card ≤ p.totalDegree := by
  by_cases hp : p = 0
  · simp [hp]
  exact (card_le_totalDegree_prod _ irreducible_of_normalized_factor).trans
    (totalDegree_le_of_dvd_of_isDomain (prod_normalizedFactors hp).dvd hp)

/-- A zero of a nonzero polynomial is a zero of one of its actual normalized factors. -/
theorem exists_normalizedFactor_of_eval_eq_zero {p : MvPolynomial σ K} {x : σ → K}
    (hp : p ≠ 0) (hx : eval x p = 0) : ∃ l ∈ normalizedFactors p, eval x l = 0 := by
  have h := ((prod_normalizedFactors hp).map (eval x)).eq_zero_iff.mpr hx
  simpa only [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] using h

open scoped Classical in
/-- Total assignment on all inputs, with a harmless default outside true zeros. On a
true zero its value depends only on the polynomial and the point, not on a witness. -/
def factorAt (p : MvPolynomial σ K) (x : σ → K) : MvPolynomial σ K :=
  if h : p ≠ 0 ∧ eval x p = 0 then (exists_normalizedFactor_of_eval_eq_zero h.1 h.2).choose
  else 1

theorem factorAt_spec {p : MvPolynomial σ K} {x : σ → K} (hp : p ≠ 0) (hx : eval x p = 0) :
    factorAt p x ∈ normalizedFactors p ∧ eval x (factorAt p x) = 0 := by
  rw [factorAt, dif_pos (And.intro hp hx)]
  exact (exists_normalizedFactor_of_eval_eq_zero hp hx).choose_spec

/-- Algebraic properties of an occurring polynomial label. -/
structure Component (l : MvPolynomial σ K) (D : ℕ) : Prop where
  irreducible : Irreducible l
  normalized : normalize l = l
  degree_le : l.totalDegree ≤ D

theorem Component.ne_zero {l : MvPolynomial σ K} {D : ℕ} (h : Component l D) : l ≠ 0 :=
  h.irreducible.ne_zero

/-- Equality of labels is literal polynomial equality; distinct normalized irreducibles
cannot be associates. -/
theorem Component.isRelPrime {l l' : MvPolynomial σ K} {D E : ℕ} (h : Component l D)
    (h' : Component l' E) (hne : l ≠ l') : IsRelPrime l l' := by
  apply h.irreducible.isRelPrime_iff_not_dvd.mpr
  intro hd
  apply hne
  calc
    l = normalize l := h.normalized.symm
    _ = normalize l' := normalize_eq_normalize_iff_associated.mpr
      (h.irreducible.associated_of_dvd h'.irreducible hd)
    _ = l' := h'.normalized

end Factors

abbrev Plane (K : Type*) := Fin 2 → K
abbrev Poly (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K

/-- No conditions are imposed on polynomial fibers not occurring in `hits`. `cross_eval`
uses **independent** witnesses for the query and the datum. `box` is any function of the
datum, with no geometric or finiteness assumption on the box type. -/
structure Input (W K B : Type*) [Field K] (D : ℕ) where
  hits : Finset W
  query : W → Plane K
  point : W → Plane K
  box : Plane K → B
  left : Plane K → Poly K
  right : Plane K → Poly K
  left_ne_zero : ∀ w ∈ hits, left (query w) ≠ 0
  left_degree_le : ∀ w ∈ hits, (left (query w)).totalDegree ≤ D
  right_ne_zero : ∀ w ∈ hits, right (point w) ≠ 0
  right_degree_le : ∀ w ∈ hits, (right (point w)).totalDegree ≤ D
  cross_eval : ∀ u ∈ hits, ∀ v ∈ hits,
    eval (point v) (left (query u)) = eval (query u) (right (point v))
  hit_zero : ∀ w ∈ hits, eval (point w) (left (query w)) = 0

namespace Input

variable {W K B : Type*} [Field K] {D : ℕ} (I : Input W K B D)

/-- The actual polynomial assigned to the witness. -/
def label (w : W) : Poly K := factorAt (I.left (I.query w)) (I.point w)

/-- The hit finset and both projections are unchanged. -/
def family : Family W (Plane K) (Plane K) B (Poly K) where
  hits := I.hits
  query := I.query
  point := I.point
  box := I.box
  label := I.label

/-- Use the caller's decision procedure for the raw query image without changing the set. -/
theorem queries_eq_image [DecidableEq (Plane K)] : I.family.queries = I.hits.image I.query := by
  ext q
  simp only [Family.queries, Finset.mem_image, family]

theorem label_mem {w : W} (hw : w ∈ I.hits) :
    I.label w ∈ normalizedFactors (I.left (I.query w)) :=
  (factorAt_spec (I.left_ne_zero w hw) (I.hit_zero w hw)).1

theorem eval_label {w : W} (hw : w ∈ I.hits) : eval (I.point w) (I.label w) = 0 :=
  (factorAt_spec (I.left_ne_zero w hw) (I.hit_zero w hw)).2

theorem label_dvd {w : W} (hw : w ∈ I.hits) : I.label w ∣ I.left (I.query w) :=
  dvd_of_mem_normalizedFactors (I.label_mem hw)

theorem label_component {w : W} (hw : w ∈ I.hits) : Component (I.label w) D :=
  ⟨irreducible_of_normalized_factor _ (I.label_mem hw),
   normalize_normalized_factor _ (I.label_mem hw),
   (totalDegree_le_of_dvd_of_isDomain (I.label_dvd hw) (I.left_ne_zero w hw)).trans
     (I.left_degree_le w hw)⟩

/-- Sharp row bound, valid even at an unoccupied query. -/
theorem labels_le_totalDegree (q : Plane K) :
    (I.family.labels q).card ≤ (I.left q).totalDegree := by
  classical
  have hs : I.family.labels q ⊆ (normalizedFactors (I.left q)).toFinset := by
    intro l hl
    obtain ⟨w, hw, rfl, rfl⟩ := mem_row.mp hl
    exact Multiset.mem_toFinset.mpr (I.label_mem hw)
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    (card_normalizedFactors_le_totalDegree _))

theorem labels_le (q : Plane K) : (I.family.labels q).card ≤ D := by
  rcases (I.family.labels q).eq_empty_or_nonempty with h | ⟨l, hl⟩
  · simp [h]
  obtain ⟨w, hw, rfl, _⟩ := mem_row.mp hl
  exact (I.labels_le_totalDegree _).trans (I.left_degree_le w hw)

theorem component_of_mem_carrier {l : Poly K} {x : Plane K} (hx : x ∈ I.family.carrier l) :
    Component l D := by
  obtain ⟨w, hw, rfl, _⟩ := mem_row.mp hx
  exact I.label_component hw

theorem eval_of_mem_carrier {l : Poly K} {x : Plane K} (hx : x ∈ I.family.carrier l) :
    eval x l = 0 := by
  obtain ⟨w, hw, rfl, rfl⟩ := mem_row.mp hx
  exact I.eval_label hw

/-- Distinct labels have bounded overlap of *distinct data*, regardless of the number of
witnesses over a datum. Empty carriers require no algebraic properties of their label. -/
theorem overlap_le [DecidableEq (Plane K)] (l l' : Poly K) (hne : l ≠ l') :
    (I.family.carrier l ∩ I.family.carrier l').card ≤ D ^ 2 := by
  rcases (I.family.carrier l ∩ I.family.carrier l').eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  have h₁ := I.component_of_mem_carrier hx₁
  have h₂ := I.component_of_mem_carrier hx₂
  apply (BezoutPlane.card_le_totalDegree_mul _ h₁.ne_zero h₂.ne_zero (h₁.isRelPrime h₂ hne)
    (fun _ ht => ⟨I.eval_of_mem_carrier (Finset.mem_inter.mp ht).1,
                  I.eval_of_mem_carrier (Finset.mem_inter.mp ht).2⟩)).trans
  simpa only [pow_two] using Nat.mul_le_mul h₁.degree_le h₂.degree_le

/-- The only external collision budgets are visits, box population, and true witness
multiplicity. Neither the polynomial degree bound nor the Bézout bound counts witnesses. -/
theorem bounds [DecidableEq (Plane K)] {V H M : ℕ} (visits_le : ∀ q, (I.family.visits q).card ≤ V)
    (boxData_le : ∀ b, (I.family.boxData b).card ≤ H)
    (mult_le : ∀ q p, (I.hits.filter fun w => I.query w = q ∧ I.point w = p).card ≤ M) :
    I.family.Bounds D V H (D ^ 2) M := by
  refine ⟨I.labels_le, visits_le, boxData_le, ?_, ?_⟩
  · exact @overlap_le W K B _ D I (Classical.decEq _)
  · intro q p
    convert mult_le q p using 1
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Independent occurrences suffice: a root of *any* divisor at `point v` forces the
right polynomial at that datum to vanish at `query u`. No hit with both coordinates is
required. -/
theorem eval_right_of_dvd {u v : W} (hu : u ∈ I.hits) (hv : v ∈ I.hits) {l : Poly K}
    (hd : l ∣ I.left (I.query u)) (hz : eval (I.point v) l = 0) :
    eval (I.query u) (I.right (I.point v)) = 0 := by
  rw [← I.cross_eval u hu v hv]
  simpa only [hz, zero_dvd_iff] using map_dvd (eval (I.point v)) hd

/-- In particular, each label gives a rectangle of *zeros*, without asserting that the
crossed pairs are themselves hits. -/
theorem eval_right_of_same_label {u v : W} (hu : u ∈ I.hits) (hv : v ∈ I.hits)
    (he : I.label u = I.label v) : eval (I.query u) (I.right (I.point v)) = 0 :=
  I.eval_right_of_dvd hu hv (I.label_dvd hu) (he ▸ I.eval_label hv)

/-- A true representative and the certificate for its actual right fiber. `query_zero`
holds even for original witnesses outside the retained subfamily. -/
structure CompanionAt (l : Poly K) (a : W) : Prop where
  hit : a ∈ I.hits
  label_eq : I.label a = l
  component : Component l D
  datum_zero : eval (I.point a) l = 0
  right_ne_zero : I.right (I.point a) ≠ 0
  right_degree_le : (I.right (I.point a)).totalDegree ≤ D
  query_zero : ∀ w ∈ I.hits, I.label w = l → eval (I.query w) (I.right (I.point a)) = 0

theorem companionAt {a : W} (ha : a ∈ I.hits) : I.CompanionAt (I.label a) a :=
  ⟨ha, rfl, I.label_component ha, I.eval_label ha, I.right_ne_zero a ha,
   I.right_degree_le a ha, fun _ hw he => I.eval_right_of_same_label hw ha he⟩

variable {I} in
/-- The whole finite support whose cardinality is certified by the popularity bound
lies on the same companion polynomial. -/
theorem CompanionAt.eval_of_mem_querySupport {t : Finset W} {l : Poly K} {a : W}
    (h : I.CompanionAt l a) (ht : t ⊆ I.hits) {q : Plane K} (hq : q ∈ I.family.querySupport t l) :
    eval q (I.right (I.point a)) = 0 := by
  obtain ⟨w, hw, he, rfl⟩ := mem_row.mp hq
  exact h.query_zero w (ht hw) he

/-- Anchor the companion at a retained occurrence, even if the original pair has many
witnesses. -/
theorem exists_companionAt [DecidableEq (Poly K)] {t : Finset W} (ht : t ⊆ I.hits) {l : Poly K}
    (hl : l ∈ t.image I.label) : ∃ a ∈ t, I.CompanionAt l a := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
  exact ⟨a, ha, I.companionAt (ht ha)⟩

/-- Exact finite output, with inverse density `A` and popularity denominator `e`. Each
label in the palette has a companion anchored at a member of the retained finset. -/
abbrev Rank3Result [DecidableEq (Poly K)] (n A e : ℕ) : Prop :=
  ∃ t ⊆ I.hits, I.hits.card ≤ 2 * t.card ∧ n ^ 3 ≤ 2 * A * t.card ∧
    (t.image I.label).card ≤ D * e * n ∧ ∀ l ∈ t.image I.label,
      n / e < (I.family.querySupport t l).card ∧ ∃ a ∈ t, I.CompanionAt l a

/-- Polynomial realization of `Family.extract_rank3`, on already assembled budgets. -/
theorem extract_rank3_of_bounds [DecidableEq (Plane K)] [DecidableEq (Poly K)] {V M n A C k : ℕ}
    (h : I.family.Bounds D V (k ^ 2) (D ^ 2) M)
    (hn : 0 < n) (hq : I.family.queries.card ≤ n ^ 2) (hp : (I.hits.image I.point).card ≤ n ^ 2)
    (hdense : n ^ 3 ≤ A * I.hits.card) (hk : 4 * A * C * D * (D ^ 2 * M) < k)
    (hvis : k * V ≤ C * n) : I.Rank3Result n A (Family.popDen A (k ^ 2) M) := by
  obtain ⟨t, ht, hh, hd, hpal, hfreq⟩ := Family.extract_rank3 h
    hn hq (by convert hp using 1; exact congrArg Finset.card (Finset.ext fun _ => by simp [family]))
    hdense hk hvis
  refine ⟨t, ht, hh, hd, ?_, ?_⟩
  · convert hpal using 1
    exact congrArg Finset.card (Finset.ext fun _ => by simp [family])
  · intro l hl
    refine ⟨hfreq l ?_, I.exists_companionAt ht hl⟩
    simpa only [Finset.mem_image, family] using hl

/-- End-to-end extraction from the three external budgets. For every surviving factor we
get one *retained* witness `a`, hence a nonzero companion `I.right (I.point a)` of degree
at most `D`, vanishing on all retained queries for that factor. All sizes of hit sets
count original witnesses; no quotient by either projection is taken. -/
theorem extract_rank3 [DecidableEq (Plane K)] [DecidableEq (Poly K)] {V M n A C k : ℕ}
    (visits_le : ∀ q, (I.family.visits q).card ≤ V)
    (boxData_le : ∀ b, (I.family.boxData b).card ≤ k ^ 2)
    (mult_le : ∀ q p, (I.hits.filter fun w => I.query w = q ∧ I.point w = p).card ≤ M)
    (hn : 0 < n) (hq : I.family.queries.card ≤ n ^ 2) (hp : (I.hits.image I.point).card ≤ n ^ 2)
    (hdense : n ^ 3 ≤ A * I.hits.card) (hk : 4 * A * C * D * (D ^ 2 * M) < k)
    (hvis : k * V ≤ C * n) : I.Rank3Result n A (Family.popDen A (k ^ 2) M) :=
  I.extract_rank3_of_bounds (I.bounds visits_le boxData_le mult_le) hn hq hp hdense hk hvis

end Input
end
end Erdos104.CollisionFactors
