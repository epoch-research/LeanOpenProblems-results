import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Popular components of a finite rank-three collision family

`Family` counts actual witnesses, not incidences of the ambient zero sets. Witnesses sharing
both a query and a datum need not agree in any other respect (even in their assigned label).
A rich visit is measured in **distinct data**, whereas loss and density are measured in
**witnesses**. No type is required to be finite, decidable, or inhabited.
-/

namespace Erdos104.Rank3Popular

open Finset
noncomputable section

variable {W Q P B L : Type*}

open scoped Classical in
/-- The distinct `g`-values on a fiber of `f` in `s`. -/
def row {A X Y : Type*} (s : Finset A) (f : A → X) (g : A → Y) (x : X) : Finset Y :=
  (s.filter fun a => f a = x).image g

theorem mem_row {A X Y : Type*} {s : Finset A} {f : A → X} {g : A → Y} {x : X} {y : Y} :
    y ∈ row s f g x ↔ ∃ a ∈ s, f a = x ∧ g a = y := by
  classical
  simp only [row, mem_image, mem_filter, and_assoc]

/-- `hits` can include auxiliary collision coordinates, e.g. the shared third scalar. -/
structure Family (W Q P B L : Type*) where
  hits : Finset W
  query : W → Q
  point : W → P
  box : P → B
  label : W → L

namespace Family

variable (I : Family W Q P B L)

abbrev hitBox (w : W) := I.box (I.point w)
abbrev key (w : W) := (I.query w, I.hitBox w, I.label w)
open scoped Classical in
abbrev queries := I.hits.image I.query
open scoped Classical in
abbrev boxes := I.hits.image I.hitBox
abbrev visits := row I.hits I.query I.hitBox
abbrev labels := row I.hits I.query I.label
abbrev boxData := row I.hits I.hitBox I.point
abbrev carrier := row I.hits I.label I.point
abbrev cellData (q : Q) (b : B) (l : L) := row I.hits I.key I.point (q, b, l)

open scoped Classical in
/-- `S` bounds the intersection of *distinct* component carriers; the cutoff is `S+1`.
`M` bounds true collision multiplicity at a query/datum pair. -/
structure Bounds (D V K S M : ℕ) : Prop where
  labels_le : ∀ q, (I.labels q).card ≤ D
  visits_le : ∀ q, (I.visits q).card ≤ V
  boxData_le : ∀ b, (I.boxData b).card ≤ K
  overlap_le : ∀ l l', l ≠ l' → (I.carrier l ∩ I.carrier l').card ≤ S
  mult_le : ∀ q p, (I.hits.filter fun w => I.query w = q ∧ I.point w = p).card ≤ M

open scoped Classical in
/-- Keep whole query/box/label visits containing strictly more than `S` distinct data. -/
def rich (S : ℕ) := I.hits.filter fun w => S < (row I.hits I.key I.point (I.key w)).card

abbrev richLabels (S : ℕ) := row (I.rich S) I.hitBox I.label
abbrev querySupport (s : Finset W) := row s I.label I.query

open scoped Classical in
/-- Of the rich hits keep exactly those labels occurring on strictly more than `r` queries. -/
def kept (S r : ℕ) :=
  (I.rich S).filter fun w => r < (I.querySupport (I.rich S) (I.label w)).card

open scoped Classical in
abbrev palette (S r : ℕ) := (I.kept S r).image I.label

theorem rich_subset (S : ℕ) : I.rich S ⊆ I.hits := filter_subset _ _
theorem kept_subset_rich (S r : ℕ) : I.kept S r ⊆ I.rich S := filter_subset _ _
theorem kept_subset (S r : ℕ) : I.kept S r ⊆ I.hits :=
  (I.kept_subset_rich S r).trans (I.rich_subset S)

theorem mem_rich {S : ℕ} {w : W} :
    w ∈ I.rich S ↔ w ∈ I.hits ∧ S < (row I.hits I.key I.point (I.key w)).card := mem_filter

theorem mem_kept {S r : ℕ} {w : W} : w ∈ I.kept S r ↔
    w ∈ I.rich S ∧ r < (I.querySupport (I.rich S) (I.label w)).card := mem_filter

/-- A surviving label is popular even **in the retained subfamily**. -/
theorem popular {S r : ℕ} {l : L} (hl : l ∈ I.palette S r) :
    r < (I.querySupport (I.kept S r) l).card := by
  classical
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
  have hc := ((I.mem_kept).mp ha).2
  apply hc.trans_le (card_le_card ?_)
  intro q hq
  obtain ⟨w, hw, he, hq⟩ := mem_row.mp hq
  exact mem_row.mpr ⟨w, I.mem_kept.mpr ⟨hw, he ▸ hc⟩, he, hq⟩

/-- No cherry-picking within a surviving visit: its entire original datum fiber is preserved. -/
theorem cell_preserved {S r : ℕ} {a : W} (ha : a ∈ I.kept S r) :
    row (I.kept S r) I.key I.point (I.key a) = row I.hits I.key I.point (I.key a) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨w, hw, ek, ep⟩ := mem_row.mp hp
    exact mem_row.mpr ⟨w, I.kept_subset S r hw, ek, ep⟩
  · intro hp
    obtain ⟨w, hw, ek, ep⟩ := mem_row.mp hp
    obtain ⟨hr, hf⟩ := I.mem_kept.mp ha
    have hl : I.label w = I.label a := congrArg (fun k : Q × B × L => k.2.2) ek
    have hr' := I.mem_rich.mpr ⟨hw, ek ▸ (I.mem_rich.mp hr).2⟩
    exact mem_row.mpr ⟨w, I.mem_kept.mpr ⟨hr', hl ▸ hf⟩, ek, ep⟩

private theorem count_key {A X : Type*} (s : Finset A) (f : A → X) (t : Finset X) (c : X → ℕ)
    (hm : ∀ a ∈ s, f a ∈ t)
    (hc : ∀ x ∈ t, ∀ u ⊆ s, u.Nonempty → (∀ a ∈ u, f a = x) → u.card ≤ c x) :
    s.card ≤ ∑ x ∈ t, c x := by
  classical
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro x hx
  by_cases h : (s.filter fun a => f a = x).Nonempty
  · exact hc x hx _ (filter_subset _ _) h (fun a ha => (mem_filter.mp ha).2)
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem count_uniform {A X : Type*} (s : Finset A) (f : A → X) (t : Finset X) (c : ℕ)
    (hm : ∀ a ∈ s, f a ∈ t)
    (hc : ∀ x ∈ t, ∀ u ⊆ s, u.Nonempty → (∀ a ∈ u, f a = x) → u.card ≤ c) :
    s.card ≤ t.card * c := by
  classical
  simpa using count_key s f t (fun _ => c) hm hc

variable {I} {D V K S M : ℕ}

/-- A rectangle with `qs` queries and `ps` data supports at most `#qs * #ps * M` witnesses. -/
theorem rectangle_le (h : I.Bounds D V K S M) (u : Finset W) (hu : u ⊆ I.hits)
    (qs : Finset Q) (ps : Finset P) (hq : ∀ w ∈ u, I.query w ∈ qs)
    (hp : ∀ w ∈ u, I.point w ∈ ps) : u.card ≤ qs.card * ps.card * M := by
  classical
  rw [← card_product]
  apply count_uniform u (fun w => (I.query w, I.point w)) (qs ×ˢ ps) M
    (fun w hw => mk_mem_product (hq w hw) (hp w hw))
  rintro ⟨q, p⟩ _ t ht _ hk
  apply le_trans (card_le_card ?_) (h.mult_le q p)
  intro w hw
  exact mem_filter.mpr ⟨hu (ht hw), Prod.mk.inj (hk w hw)⟩

open scoped Classical in
/-- Exact visit-sum upper bound for the loss at the first cutoff. -/
theorem light_le_sum (h : I.Bounds D V K S M) :
    (I.hits \ I.rich S).card ≤
      ∑ q ∈ I.queries, (I.visits q).card * (I.labels q).card * (S * M) := by
  apply count_key _ I.query I.queries _ (fun w hw => mem_image_of_mem _ (mem_sdiff.mp hw).1)
  intro q _ u hu _ hq
  rw [← card_product]
  apply count_uniform u (fun w => (I.hitBox w, I.label w)) (I.visits q ×ˢ I.labels q) (S * M)
  · intro w hw
    have ha := (mem_sdiff.mp (hu hw)).1
    exact mk_mem_product (mem_row.mpr ⟨w, ha, hq w hw, rfl⟩)
      (mem_row.mpr ⟨w, ha, hq w hw, rfl⟩)
  rintro ⟨b, l⟩ _ t ht ⟨a, hat⟩ hbl
  have hkey (w : W) (hw : w ∈ t) : I.key w = (q, b, l) :=
    Prod.ext (hq w (ht hw)) (hbl w hw)
  have ha := mem_sdiff.mp (hu (ht hat))
  have hsmall : (I.cellData q b l).card ≤ S := by
    by_contra! hlarge
    exact ha.2 (I.mem_rich.mpr ⟨ha.1, by rwa [hkey a hat]⟩)
  have H := rectangle_le h t (fun w hw => (mem_sdiff.mp (hu (ht hw))).1) {q} (I.cellData q b l)
    (fun w hw => mem_singleton.mpr (hq w (ht hw)))
    (fun w hw => mem_row.mpr ⟨w, (mem_sdiff.mp (hu (ht hw))).1, hkey w hw, rfl⟩)
  simpa using H.trans (Nat.mul_le_mul_right M (Nat.mul_le_mul_left ({q} : Finset Q).card hsmall))

open scoped Classical in
theorem light_le (h : I.Bounds D V K S M) :
    (I.hits \ I.rich S).card ≤ I.queries.card * (V * D * (S * M)) := by
  apply (light_le_sum h).trans
  calc
    _ ≤ ∑ _q ∈ I.queries, V * D * (S * M) := sum_le_sum fun q _ =>
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (h.visits_le q) (h.labels_le q))
    _ = _ := by simp

/-- Size-`S+1` signatures distinguish the rich labels in each box. -/
theorem richLabels_le_choose (h : I.Bounds D V K S M) (b : B) :
    (I.richLabels S b).card ≤ (I.boxData b).card.choose (S + 1) := by
  classical
  rw [← card_powersetCard]
  apply card_le_card_of_forall_subsingleton (fun l (t : Finset P) => t ⊆ I.carrier l)
  · intro l hl
    obtain ⟨a, ha, e₁, e₂⟩ := mem_row.mp hl
    obtain ⟨t, ht, hcard⟩ := exists_subset_card_eq (I.mem_rich.mp ha).2
    have hin {p : P} (hp : p ∈ t) : p ∈ I.boxData b ∧ p ∈ I.carrier l := by
      obtain ⟨w, hw, ek, ep⟩ := mem_row.mp (ht hp)
      exact ⟨mem_row.mpr ⟨w, hw, (congrArg (fun k : Q × B × L => k.2.1) ek).trans e₁, ep⟩,
             mem_row.mpr ⟨w, hw, (congrArg (fun k : Q × B × L => k.2.2) ek).trans e₂, ep⟩⟩
    exact ⟨t, mem_powersetCard.mpr ⟨fun _ hp => (hin hp).1, hcard⟩, fun _ hp => (hin hp).2⟩
  · intro t ht l hl l' hl'
    by_contra ene
    have hc := (card_le_card (show t ⊆ I.carrier l ∩ I.carrier l' from
      fun _ hp => mem_inter.mpr ⟨hl.2 hp, hl'.2 hp⟩)).trans (h.overlap_le l l' ene)
    have he := (mem_powersetCard.mp ht).2
    omega

theorem richLabels_le (h : I.Bounds D V K S M) (b : B) : (I.richLabels S b).card ≤ 2 ^ K := by
  classical
  apply (richLabels_le_choose h b).trans
  rw [← card_powersetCard]
  exact (card_le_card (show powersetCard (S + 1) (I.boxData b) ⊆ (I.boxData b).powerset from
    fun _ ht => mem_powerset.mpr (mem_powersetCard.mp ht).1)).trans
      (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) (h.boxData_le b))

open scoped Classical in
/-- Occupied box/component pairs after the rich-visit cutoff. -/
abbrev richPairs (I : Family W Q P B L) (s : ℕ) :=
  (I.rich s).image fun w => (I.hitBox w, I.label w)

theorem richPairs_le (h : I.Bounds D V K S M) : (I.richPairs S).card ≤ I.boxes.card * 2 ^ K := by
  classical
  apply count_uniform _ Prod.fst I.boxes (2 ^ K)
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (I.rich_subset S hw)
  intro b _ t ht _ hb
  apply (card_le_card_of_injOn Prod.snd (t := I.richLabels S b) ?_ ?_).trans (richLabels_le h b)
  · intro x hx
    obtain ⟨w, hw, e⟩ := mem_image.mp (ht hx)
    exact mem_row.mpr ⟨w, hw, (congrArg Prod.fst e).trans (hb x hx), congrArg Prod.snd e⟩
  · intro x hx y hy e
    exact Prod.ext ((hb x hx).trans (hb y hy).symm) e

open scoped Classical in
/-- Once `(b,l)` is fixed, discarded rich hits lie over at most `r` queries and `K` data. -/
theorem unpopular_le_pairs (h : I.Bounds D V K S M) (r : ℕ) :
    (I.rich S \ I.kept S r).card ≤ (I.richPairs S).card * (r * K * M) := by
  apply count_uniform _ (fun w => (I.hitBox w, I.label w)) (I.richPairs S) _
    (fun w hw => mem_image_of_mem _ (mem_sdiff.mp hw).1)
  rintro ⟨b, l⟩ _ t ht ⟨a, ha⟩ hk
  have ha' := mem_sdiff.mp (ht ha)
  have hq : (I.querySupport (I.rich S) l).card ≤ r := by
    by_contra! hpop
    exact ha'.2 (I.mem_kept.mpr ⟨ha'.1, by rwa [(Prod.mk.inj (hk a ha)).2]⟩)
  have hr (w : W) (hw : w ∈ t) : w ∈ I.rich S := (mem_sdiff.mp (ht hw)).1
  apply (rectangle_le h t (fun w hw => I.rich_subset S (hr w hw))
    (I.querySupport (I.rich S) l) (I.boxData b) ?_ ?_).trans
    (Nat.mul_le_mul_right M (Nat.mul_le_mul hq (h.boxData_le b)))
  · exact fun w hw => mem_row.mpr ⟨w, hr w hw, (Prod.mk.inj (hk w hw)).2, rfl⟩
  · exact fun w hw => mem_row.mpr
      ⟨w, I.rich_subset S (hr w hw), (Prod.mk.inj (hk w hw)).1, rfl⟩

open scoped Classical in
theorem unpopular_le (h : I.Bounds D V K S M) (r : ℕ) :
    (I.rich S \ I.kept S r).card ≤ I.boxes.card * 2 ^ K * (r * K * M) :=
  (unpopular_le_pairs h r).trans (Nat.mul_le_mul_right _ (richPairs_le h))

/-- Counting surviving `(query,label)` pairs bounds the number of popular labels. -/
theorem palette_le (h : I.Bounds D V K S M) (r : ℕ) :
    (I.palette S r).card * (r + 1) ≤ I.queries.card * D := by
  classical
  apply card_mul_le_card_mul (fun l q => q ∈ I.querySupport (I.kept S r) l)
  · intro l hl
    have hp : r + 1 ≤ (I.querySupport (I.kept S r) l).card := I.popular hl
    apply hp.trans (card_le_card ?_)
    intro q hq
    obtain ⟨w, hw, _, eq⟩ := mem_row.mp hq
    exact (mem_bipartiteAbove _).mpr ⟨mem_image.mpr ⟨w, I.kept_subset S r hw, eq⟩, hq⟩
  · intro q _
    apply (card_le_card ?_).trans (h.labels_le q)
    intro l hl
    obtain ⟨w, hw, el, eq⟩ := mem_row.mp ((mem_bipartiteBelow _).mp hl).2
    exact mem_row.mpr ⟨w, I.kept_subset S r hw, eq, el⟩

/-- Total witness budget, without truncated subtraction or any positivity conditions. -/
theorem card_budget (h : I.Bounds D V K S M) (r : ℕ) :
    I.hits.card ≤ (I.kept S r).card + I.queries.card * (V * D * (S * M)) +
      I.boxes.card * 2 ^ K * (r * K * M) := by
  classical
  have e₁ := card_sdiff_add_card_eq_card (I.rich_subset S)
  have e₂ := card_sdiff_add_card_eq_card (I.kept_subset_rich S r)
  have h₁ := light_le h
  have h₂ := unpopular_le h r
  omega

open scoped Classical in
/-- Quantitative finite extraction on arbitrary input sizes and integer cutoffs. -/
theorem extract (h : I.Bounds D V K S M) (r : ℕ) : ∃ t ⊆ I.hits,
    I.hits.card ≤ t.card + I.queries.card * (V * D * (S * M)) +
      I.boxes.card * 2 ^ K * (r * K * M) ∧
    (t.image I.label).card * (r + 1) ≤ I.queries.card * D ∧
    ∀ l ∈ t.image I.label, r < (I.querySupport t l).card :=
  ⟨I.kept S r, I.kept_subset S r, card_budget h r, palette_le h r, fun _ => I.popular⟩

open scoped Classical in
/-- Only boxes that contain genuine hit data are counted. -/
theorem boxes_le_points (I : Family W Q P B L) : I.boxes.card ≤ (I.hits.image I.point).card := by
  simpa [boxes, hitBox, image_image, Function.comp_def] using
    card_image_le (s := I.hits.image I.point) (f := I.box)

open scoped Classical in
/-- Cubic scale, using an inverse density `A` and an inverse query-frequency cutoff `e`.
The two error budgets have been cleared of denominators; the result retains at least half
of the original true witnesses and uses at most `D * e * n` components. -/
theorem cubic (h : I.Bounds D V K S M) {n A e : ℕ} (hn : 0 < n)
    (hq : I.queries.card ≤ n ^ 2) (hp : (I.hits.image I.point).card ≤ n ^ 2)
    (hdense : n ^ 3 ≤ A * I.hits.card) (hlight : 4 * A * (V * D * (S * M)) ≤ n)
    (hrare : 4 * A * (2 ^ K * (K * M)) ≤ e) (he : 0 < e) :
    I.hits.card ≤ 2 * (I.kept S (n / e)).card ∧ n ^ 3 ≤ 2 * A * (I.kept S (n / e)).card ∧
    (I.palette S (n / e)).card ≤ D * e * n := by
  let x := I.queries.card * (V * D * (S * M))
  let y := I.boxes.card * 2 ^ K * (n / e * K * M)
  have hb : I.boxes.card ≤ n ^ 2 := I.boxes_le_points.trans hp
  have hx : 4 * A * x ≤ n ^ 3 := calc
    _ = I.queries.card * (4 * A * (V * D * (S * M))) := by dsimp only [x]; ring
    _ ≤ n ^ 2 * n := Nat.mul_le_mul hq hlight
    _ = _ := by ring
  have hy : 4 * A * y ≤ n ^ 3 := calc
    _ = I.boxes.card * ((4 * A * (2 ^ K * (K * M))) * (n / e)) := by dsimp only [y]; ring
    _ ≤ n ^ 2 * (e * (n / e)) := Nat.mul_le_mul hb (Nat.mul_le_mul_right _ hrare)
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ (Nat.mul_div_le n e)
    _ = _ := by ring
  have hA : 0 < A := by
    by_contra! hA
    have hpos : 0 < n ^ 3 := Nat.pow_pos hn
    simp [Nat.eq_zero_of_le_zero hA] at hdense
    omega
  have hs : 4 * A * x + 4 * A * y ≤ n ^ 3 + n ^ 3 := Nat.add_le_add hx hy
  rw [show 4 * A * x + 4 * A * y = 2 * (A * (2 * (x + y))) by ring] at hs
  have hz : A * (2 * (x + y)) ≤ n ^ 3 := by omega
  have hz' := Nat.le_of_mul_le_mul_left (hz.trans hdense) hA
  have htot : I.hits.card ≤ (I.kept S (n / e)).card + x + y := card_budget h _
  have hhalf : I.hits.card ≤ 2 * (I.kept S (n / e)).card := by omega
  refine ⟨hhalf, ?_, ?_⟩
  · simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      hdense.trans (Nat.mul_le_mul_left A hhalf)
  · apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    calc
      _ ≤ (I.palette S (n / e)).card * (e * (n / e + 1)) :=
        Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ n he).le
      _ = ((I.palette S (n / e)).card * (n / e + 1)) * e := by ring
      _ ≤ (I.queries.card * D) * e := Nat.mul_le_mul_right _ (palette_le h _)
      _ ≤ (n ^ 2 * D) * e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq)
      _ = _ := by ring

/-- An explicit positive denominator for the frequency cut, chosen **after** the box size. -/
def popDen (A K M : ℕ) := 4 * A * (2 ^ K * (K * M)) + 1

open scoped Classical in
/-- Rank-three collision reduction. Choose fixed bin width `k > 4*A*C*D*(D²*M)` and
supply the visit estimate `k*V ≤ C*n`. Then `e = popDen A (k²) M` is independent of `n`.
The labels are the image of an actual retained subfamily, not a set of candidate curves. -/
theorem extract_rank3 {n A C k : ℕ} (h : I.Bounds D V (k ^ 2) (D ^ 2) M) (hn : 0 < n)
    (hq : I.queries.card ≤ n ^ 2) (hp : (I.hits.image I.point).card ≤ n ^ 2)
    (hdense : n ^ 3 ≤ A * I.hits.card) (hk : 4 * A * C * D * (D ^ 2 * M) < k)
    (hvis : k * V ≤ C * n) :
    let e := popDen A (k ^ 2) M
    ∃ t ⊆ I.hits, I.hits.card ≤ 2 * t.card ∧ n ^ 3 ≤ 2 * A * t.card ∧
      (t.image I.label).card ≤ D * e * n ∧
      ∀ l ∈ t.image I.label, n / e < (I.querySupport t l).card := by
  let e := popDen A (k ^ 2) M
  have he : 0 < e := Nat.zero_lt_succ _
  have hlight : 4 * A * (V * D * (D ^ 2 * M)) ≤ n := by
    apply Nat.le_of_mul_le_mul_left (c := k) _ (Nat.zero_lt_of_lt hk)
    calc
      _ = (4 * A * D * (D ^ 2 * M)) * (k * V) := by ring
      _ ≤ (4 * A * D * (D ^ 2 * M)) * (C * n) := Nat.mul_le_mul_left _ hvis
      _ = (4 * A * C * D * (D ^ 2 * M)) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk.le
  obtain ⟨hhalf, hd, hpal⟩ := cubic h hn hq hp hdense hlight (Nat.le_succ _) he
  exact ⟨I.kept (D ^ 2) (n / e), I.kept_subset _ _, hhalf, hd, hpal, fun _ => I.popular⟩

end Family
end
end Erdos104.Rank3Popular
