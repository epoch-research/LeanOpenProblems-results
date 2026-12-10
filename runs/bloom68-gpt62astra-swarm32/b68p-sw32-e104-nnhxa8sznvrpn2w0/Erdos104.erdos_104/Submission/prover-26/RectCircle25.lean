import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# The row endgame for the pinned rectangle (#580)

`stars i r : Finset S` is a set of **distinct true centers** in row `i`, window `r`,
not a multiset of triples. An `Endpoint` specifies one role's label at each mark,
its actual adjacency test, its label window, and its point coordinates (abstract type `A`).
`Endpoint.Classifies` is the *input* from FIP + generic-column classification.
`classified_of_cofinite` assembles its conclusion from a generic point and a row sequence.
It only sees distinct neighbor labels. Its test has the same `I → R × L → Prop`
shape as the generic-column prefix test; exclusion is of at most one fixed circle.
All density bounds are row-wise eventual bounds, with uniform **positive** density
written without division: `N r ≤ d * count`. At no point do we intersect infinitely
many events in the window ultrafilter.

`no_rectangle` needs neither a finite cover of the rows nor a bound on the number of
circles through a pair of pins. The first classification, on *all* rows, already gives
one circle supporting infinitely many rows. The `O(N)` bounds on the two label windows
belong to the proof of `Classifies`, not to this implication.
-/

namespace Erdos104.RectCircle25

open Filter

noncomputable section

variable {I R S A L B C : Type*}

/-- One endpoint role. `label` is only used at true marks; `adj` may be supplied in
its native form rather than defined by a projection/choice of witnesses. -/
structure Endpoint (I R S A L : Type*) where
  window : R → Finset L
  adj : I → R × L → Prop
  point : R × L → A
  label : I → R → S → L

/-- The fixed row IDs whose pins lie on `s`. -/
def rows (pin : I → A) (circle : S → Set A) (s : S) : Set I := pin ⁻¹' circle s

/-- Convert a positive real density into a uniform natural multiplicative denominator;
this also converts an input bound `ε * N ≤ #stars` to the `rich` premise below. -/
theorem exists_denominator {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ n m : ℕ, ε * n ≤ m → n ≤ d * m := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have h₁ : 1 ≤ (k + 1 : ℝ) * ε := ((div_lt_iff₀' k.cast_add_one_pos).mp hk).le
  refine ⟨k + 1, Nat.succ_pos _, fun n m hm => ?_⟩
  have hn : (n : ℝ) ≤ (k + 1 : ℝ) * m := calc
    _ = 1 * (n : ℝ) := (one_mul _).symm
    _ ≤ ((k + 1 : ℝ) * ε) * n := mul_le_mul_of_nonneg_right h₁ n.cast_nonneg
    _ = (k + 1 : ℝ) * (ε * n) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hm k.cast_add_one_pos.le
  exact_mod_cast hn

/-- If a lower bound was expressed using *truncated* natural division, it still gives
a fixed multiplicative denominator on the growing windows. -/
theorem dense_of_nat_div {F : Filter R} {N count : R → ℕ} {d : ℕ} (grow : Tendsto N F atTop)
    (hd : 0 < d) (h : ∀ᶠ r in F, N r / d ≤ count r) :
    ∀ᶠ r in F, N r ≤ (2 * d) * count r := by
  filter_upwards [h, grow.eventually_ge_atTop d] with r hr hn
  have hpos : 1 ≤ N r / d := (Nat.le_div_iff_mul_le hd).2 (by simpa using hn)
  have hlt := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_of_le hr)
  have hle : count r + 1 ≤ 2 * count r := by omega
  have hmul := Nat.mul_le_mul_right d hle
  exact hlt.le.trans (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul)

/-- Adapter for the *output* of generic-column classification. `onGeneric t` says the
one realized generic point is on `t` (possibly in an extension field). Its off-circle
test alone forces the returned circle not to be banned. The row conclusion need only
hold cofinitely on the injected sequence extracted by FIP, not on all of `T`. -/
theorem classified_of_cofinite {T : Set I} {ban : Option S} {pin : I → A} {circle : S → Set A}
    {seq : ℕ → I} (hinj : Function.Injective seq) (hT : ∀ n, seq n ∈ T)
    {s : S} (onGeneric : S → Prop) (hon : onGeneric s) (hoff : ∀ t ∈ ban, ¬onGeneric t)
    (hrow : ∀ᶠ n in cofinite, pin (seq n) ∈ circle s) :
    ∃ t, t ∉ ban ∧ (T ∩ rows pin circle t).Infinite := by
  refine ⟨s, fun hs => hoff s hs hon, ?_⟩
  exact Set.infinite_of_injOn_mapsTo hinj.injOn (fun n hn => ⟨hT n, hn⟩)
    (frequently_cofinite_iff_infinite.mp hrow.frequently)

namespace Endpoint

variable (E : Endpoint I R S A L) (circle : S → Set A)

/-- Actual row test on a label, optionally excluding one fixed circle. -/
def test (ban : Option S) (i : I) (x : R × L) : Prop :=
  E.adj i x ∧ ∀ s ∈ ban, E.point x ∉ circle s

@[simp] theorem test_none (i : I) (x : R × L) : E.test circle none i x ↔ E.adj i x := by
  simp [test]

@[simp] theorem test_some (s : S) (i : I) (x : R × L) :
    E.test circle (some s) i x ↔ E.adj i x ∧ E.point x ∉ circle s := by
  simp [test]

open scoped Classical in
/-- Distinct labels in the actual window passing `test`. -/
def neighbors (ban : Option S) (i : I) (r : R) : Finset L :=
  (E.window r).filter fun b => E.test circle ban i (r, b)

open scoped Classical in
@[simp] theorem mem_neighbors {ban i r b} : b ∈ E.neighbors circle ban i r ↔
    b ∈ E.window r ∧ E.test circle ban i (r, b) := Finset.mem_filter

/-- The abstract point at this mark in this role. -/
def atMark (i : I) (r : R) (q : S) : A := E.point (r, E.label i r q)

variable (stars : I → R → Finset S)

open scoped Classical in
/-- True marks passing the optional exclusion in this endpoint role. -/
def marks (ban : Option S) (i : I) (r : R) : Finset S :=
  (stars i r).filter fun q => ∀ s ∈ ban, E.atMark i r q ∉ circle s

@[simp] theorem marks_none (i : I) (r : R) : E.marks circle stars none i r = stars i r := by
  simp [marks]

@[simp] theorem mem_marks_some {s i r q} : q ∈ E.marks circle stars (some s) i r ↔
    q ∈ stars i r ∧ E.atMark i r q ∉ circle s := by
  simp [marks]

open scoped Classical in
/-- Actual marks give actual spokes in the window, with row/label codegree at most two.
There is no required uniformity in `i` of the windows on which this is true. -/
structure Valid (U : Ultrafilter R) : Prop where
  realized : ∀ i, ∀ᶠ r in U, ∀ q ∈ stars i r,
    E.label i r q ∈ E.window r ∧ E.adj i (r, E.label i r q)
  codegree : ∀ i, ∀ᶠ r in U, ∀ b ∈ E.window r,
    ((stars i r).filter fun q => E.label i r q = b).card ≤ 2

variable {E circle stars} {U : Ultrafilter R} {N : R → ℕ} {pin : I → A}

/-- The factor two applies to *restricted* marks as well as to unrestricted marks. -/
theorem Valid.card_marks_le (h : E.Valid stars U) (circle : S → Set A) (ban : Option S) (i : I) :
    ∀ᶠ r in U, (E.marks circle stars ban i r).card ≤ 2 * (E.neighbors circle ban i r).card := by
  classical
  filter_upwards [h.realized i, h.codegree i] with r hmem hcap
  refine Finset.card_le_mul_card_image_of_maps_to (f := E.label i r) ?_ 2 ?_
  · intro q hq
    obtain ⟨hq', ho⟩ := Finset.mem_filter.mp hq
    obtain ⟨hw, ha⟩ := hmem q hq'
    exact Finset.mem_filter.mpr ⟨hw, ha, ho⟩
  · intro b hb
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset ..))).trans
      (hcap b (Finset.mem_filter.mp hb).1)

/-- Black box from the upstream density and field arguments. `ban = none` is unrestricted.
For `some s`, we only ask for classification when the input pins already lie on `s`;
the returned circle differs from `s` because the classified generic column lies on the
returned circle and was required to be off `s`. No infinite-subset conclusion is assumed
for marks, nor any finite-cover conclusion. -/
def Classifies (E : Endpoint I R S A L) (U : Ultrafilter R) (N : R → ℕ)
    (pin : I → A) (circle : S → Set A) : Prop :=
  ∀ (T : Set I) (ban : Option S), T.Infinite → (∀ s ∈ ban, T ⊆ rows pin circle s) →
    ∀ d : ℕ, 0 < d → (∀ i ∈ T, ∀ᶠ r in U, N r ≤ d * (E.neighbors circle ban i r).card) →
    ∃ s, s ∉ ban ∧ (T ∩ rows pin circle s).Infinite

/-- Convert a row-wise restricted **star** lower bound to the actual classifier input. -/
theorem Classifies.of_marks (hc : E.Classifies U N pin circle) (h : E.Valid stars U)
    {T : Set I} {ban : Option S} (hT : T.Infinite) (hsub : ∀ s ∈ ban, T ⊆ rows pin circle s)
    {d : ℕ} (hd : 0 < d)
    (hm : ∀ i ∈ T, ∀ᶠ r in U, N r ≤ d * (E.marks circle stars ban i r).card) :
    ∃ s, s ∉ ban ∧ (T ∩ rows pin circle s).Infinite := by
  apply hc T ban hT hsub (d * 2) (by omega)
  intro i hi
  filter_upwards [hm i hi, h.card_marks_le circle ban i] with r hr hcard
  exact (hr.trans (Nat.mul_le_mul_left d hcard)).trans_eq (Nat.mul_assoc ..).symm

/-- Apply the classifier directly to the full set of rows. -/
theorem Classifies.exists_circle [Infinite I] (hc : E.Classifies U N pin circle)
    (h : E.Valid stars U) {K : ℕ} (hK : 0 < K)
    (rich : ∀ i, ∀ᶠ r in U, N r ≤ K * (stars i r).card) :
    ∃ s, (rows pin circle s).Infinite := by
  obtain ⟨s, _, hs⟩ := hc.of_marks h (ban := none) Set.infinite_univ (by simp) hK
    (fun i _ => by simpa using rich i)
  exact ⟨s, by simpa using hs⟩

/-- Rows on `s` having an eventually positive proportion (at least `1/d`) of off-`s`
marks, counted as a fraction of `N`, not as a fraction of the row's label window. -/
def badRows (E : Endpoint I R S A L) (U : Ultrafilter R) (N : R → ℕ)
    (pin : I → A) (circle : S → Set A) (stars : I → R → Finset S) (s : S) (d : ℕ) : Set I :=
  {i ∈ rows pin circle s | ∀ᶠ r in U, N r ≤ d * (E.marks circle stars (some s) i r).card}

/-- Every positive reciprocal threshold has only finitely many bad rows, on either role.
Only *finite* intersections of distinct circles on row IDs are needed. -/
theorem Classifies.badRows_finite (hc : E.Classifies U N pin circle) (h : E.Valid stars U)
    (sep : ∀ s t, s ≠ t → (rows pin circle s ∩ rows pin circle t).Finite)
    (s : S) {d : ℕ} (hd : 0 < d) : (E.badRows U N pin circle stars s d).Finite := by
  by_contra hinf
  have sub : E.badRows U N pin circle stars s d ⊆ rows pin circle s := fun _ hi => hi.1
  obtain ⟨t, ht, htInf⟩ := hc.of_marks h (ban := some s) hinf (by simpa using sub) hd
    (fun _ hi => hi.2)
  have hst : s ≠ t := by simpa using ht
  exact htInf ((sep s t hst).subset (Set.inter_subset_inter sub Set.Subset.rfl))

/-- The same finite-exception conclusion literally for **every** real `ε > 0`. -/
theorem Classifies.badRows_finite_real (hc : E.Classifies U N pin circle) (h : E.Valid stars U)
    (sep : ∀ s t, s ≠ t → (rows pin circle s ∩ rows pin circle t).Finite) (s : S)
    {ε : ℝ} (hε : 0 < ε) : {i ∈ rows pin circle s | ∀ᶠ r in U,
      ε * N r ≤ (E.marks circle stars (some s) i r).card}.Finite := by
  obtain ⟨d, hd, hden⟩ := exists_denominator hε
  apply (hc.badRows_finite h sep s hd).subset
  exact fun _ ⟨hi, hm⟩ => ⟨hi, hm.mono fun _ => hden _ _⟩

/-- On a good row the strict upper bound holds *eventually*, by ultrafilter dichotomy. -/
theorem eventually_small_of_not_bad {i s d} (hi : i ∈ rows pin circle s)
    (good : i ∉ E.badRows U N pin circle stars s d) :
    ∀ᶠ r in U, d * (E.marks circle stars (some s) i r).card < N r :=
  (Ultrafilter.eventually_not.mpr (fun h => good ⟨hi, h⟩)).mono fun _ => lt_of_not_ge

end Endpoint

variable (b : Endpoint I R S A B) (c : Endpoint I R S A C)
variable (circle : S → Set A) (stars : I → R → Finset S)

open scoped Classical in
/-- Marks with both endpoint points on the specified circle, counted by distinct centers. -/
def bothOn (s : S) (i : I) (r : R) : Finset S :=
  (stars i r).filter fun q => b.atMark i r q ∈ circle s ∧ c.atMark i r q ∈ circle s

private theorem card_le_three_counts (s : S) (i : I) (r : R) :
    (stars i r).card ≤ (bothOn b c circle stars s i r).card +
      (b.marks circle stars (some s) i r).card + (c.marks circle stars (some s) i r).card := by
  classical
  let G := bothOn b c circle stars s i r
  let X := b.marks circle stars (some s) i r
  let Y := c.marks circle stars (some s) i r
  have sub : stars i r ⊆ G ∪ X ∪ Y := by
    intro q hq
    by_cases hb : b.atMark i r q ∈ circle s
    · by_cases hc : c.atMark i r q ∈ circle s
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hb, hc⟩))
      · exact Finset.mem_union_right _ ((c.mem_marks_some circle stars).mpr ⟨hq, hc⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((b.mem_marks_some circle stars).mpr ⟨hq, hb⟩))
  exact ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_right (Finset.card_union_le G X) Y.card)

variable {b c circle stars} {U : Ultrafilter R} {N : R → ℕ} {pin : I → A} {K : ℕ}

/-- Quantitative endgame before using triple uniqueness. Take **one fixed row** on the
first circle outside the union of the two finite exceptional sets, at threshold `1/(4K)`.
At least `N/(2K)` marks survive on both sides on this row. -/
theorem exists_rich_bothOn [Infinite I] (hb : b.Valid stars U) (hc : c.Valid stars U)
    (cb : b.Classifies U N pin circle) (cc : c.Classifies U N pin circle)
    (sep : ∀ s t, s ≠ t → (rows pin circle s ∩ rows pin circle t).Finite)
    (hK : 0 < K) (rich : ∀ i, ∀ᶠ r in U, N r ≤ K * (stars i r).card) :
    ∃ s i, i ∈ rows pin circle s ∧
      ∀ᶠ r in U, N r ≤ (2 * K) * (bothOn b c circle stars s i r).card := by
  obtain ⟨s, hs⟩ := cb.exists_circle hb hK rich
  have h4 : 0 < 4 * K := by omega
  obtain ⟨i, hi, hg⟩ := hs.exists_notMem_finite
    ((cb.badRows_finite hb sep s h4).union (cc.badRows_finite hc sep s h4))
  refine ⟨s, i, hi, ?_⟩
  filter_upwards [rich i, Endpoint.eventually_small_of_not_bad hi (fun h => hg (Or.inl h)),
    Endpoint.eventually_small_of_not_bad hi (fun h => hg (Or.inr h))] with r hr hbr hcr
  have h := hr.trans (Nat.mul_le_mul_left K (card_le_three_counts b c circle stars s i r))
  simp only [Nat.mul_add] at h
  rw [Nat.mul_assoc] at hbr hcr ⊢
  omega

/-- A true star at `q` consists of three *distinct* primaries on `q`. -/
structure TrueStar (circle : S → Set A) (q : S) (a b c : A) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  hits : a ∈ circle q ∧ b ∈ circle q ∧ c ∈ circle q

/-- Uniqueness of the center of a true triple, stated just as incidence of sets. -/
def ThreeUnique (circle : S → Set A) : Prop := ∀ ⦃q s a b c⦄, TrueStar circle q a b c →
  a ∈ circle s → b ∈ circle s → c ∈ circle s → q = s

/-- Distinctly positioned pins and triple uniqueness already imply the needed finiteness;
in particular no bound on *how many circles contain a pair* is used. -/
theorem ThreeUnique.finite_inter (h : ThreeUnique circle) (hinj : Function.Injective pin)
    (s t : S) (hne : s ≠ t) : (rows pin circle s ∩ rows pin circle t).Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  have e : Function.Injective (fun n => pin (f n).val) :=
    hinj.comp (Subtype.val_injective.comp f.injective)
  exact hne (h ⟨e.ne (by decide : (0 : ℕ) ≠ 1), e.ne (by decide : (0 : ℕ) ≠ 2),
    e.ne (by decide : (1 : ℕ) ≠ 2), (f 0).property.1, (f 1).property.1, (f 2).property.1⟩
    (f 0).property.2 (f 1).property.2 (f 2).property.2)

/-- The two-mark obstruction is pointwise: any center of a fully-on-`s` true star is `s`.
Here `q` is the mark itself, so distinct marks cannot reuse that center. -/
theorem card_bothOn_le_one (h : ThreeUnique circle) {s i r} (hi : pin i ∈ circle s)
    (htrue : ∀ q ∈ stars i r, TrueStar circle q (pin i) (b.atMark i r q) (c.atMark i r q)) :
    (bothOn b c circle stars s i r).card ≤ 1 := by
  classical
  have sub : bothOn b c circle stars s i r ⊆ {s} := by
    intro q hq
    obtain ⟨hq', hb, hc⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_singleton.mpr (h (htrue q hq') hi hb hc)
  simpa using Finset.card_le_card sub

/-- Final row-level contradiction, conditional only on the two endpoint classifiers,
the true finite row data, and the abstract incidence hypotheses. -/
theorem no_rectangle [Infinite I] (hb : b.Valid stars U) (hc : c.Valid stars U)
    (cb : b.Classifies U N pin circle) (cc : c.Classifies U N pin circle)
    (hinj : Function.Injective pin) (hu : ThreeUnique circle)
    (proper : ∀ i, ∀ᶠ r in U, ∀ q ∈ stars i r,
      TrueStar circle q (pin i) (b.atMark i r q) (c.atMark i r q))
    (grow : Tendsto N U atTop) (hK : 0 < K)
    (rich : ∀ i, ∀ᶠ r in U, N r ≤ K * (stars i r).card) : False := by
  obtain ⟨s, i, hi, hg⟩ := exists_rich_bothOn hb hc cb cc (hu.finite_inter hinj) hK rich
  have htwo : ∀ᶠ r in U, 2 ≤ (bothOn b c circle stars s i r).card := by
    filter_upwards [grow.eventually_gt_atTop (2 * K), hg] with r hn hr
    by_contra! h
    have h₁ : (bothOn b c circle stars s i r).card ≤ 1 := by omega
    exact hn.not_ge (by simpa using hr.trans (Nat.mul_le_mul_left (2 * K) h₁))
  obtain ⟨r, h₂, ht⟩ := (htwo.and (proper i)).exists
  exact (by decide : ¬(2 : ℕ) ≤ 1) (h₂.trans (card_bothOn_le_one hu hi ht))

end

end Erdos104.RectCircle25
