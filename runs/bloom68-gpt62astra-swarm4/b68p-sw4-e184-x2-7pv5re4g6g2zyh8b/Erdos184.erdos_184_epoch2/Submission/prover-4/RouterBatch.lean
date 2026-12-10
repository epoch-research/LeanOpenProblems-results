import Mathlib

/-!
# Pairing and batching a finite bipartite incidence relation

A row `r ∈ R` is incident to the columns in `f r`. Rows and columns are separate
vertex types; neither ambient type has to be finite. Linear orders provide executable
enumerations, not hypotheses on the incidence relation.
-/

namespace Erdos184.RouterBatch

variable {ρ C : Type*}

section Pairing

variable [LinearOrder C]

/-- The position of end `b` of pair `i` in a row of size `n`. -/
def position {n : ℕ} (i : Fin (n / 2)) (b : Fin 2) : Fin n :=
  ⟨2 * i.val + b.val, by have := i.isLt; have := b.isLt; omega⟩

/-- Enumerate a row in increasing order and take consecutive pairs. -/
def tip (s : Finset C) (i : Fin (s.card / 2)) (b : Fin 2) : C :=
  s.orderEmbOfFin rfl (position i b)

@[simp] theorem tip_mem (s : Finset C) (i : Fin (s.card / 2)) (b : Fin 2) :
    tip s i b ∈ s := Finset.orderEmbOfFin_mem ..

theorem tip_left_lt_right (s : Finset C) (i : Fin (s.card / 2)) :
    tip s i 0 < tip s i 1 := by
  apply (s.orderEmbOfFin rfl).strictMono
  show 2 * i.val + 0 < 2 * i.val + 1
  omega

theorem tip_eq_iff (s : Finset C) {i j : Fin (s.card / 2)} {a b : Fin 2} :
    tip s i a = tip s j b ↔ i = j ∧ a = b := by
  constructor
  · intro he
    have e := congrArg Fin.val ((s.orderEmbOfFin rfl).injective he)
    change 2 * i.val + a.val = 2 * j.val + b.val at e
    have := a.isLt
    have := b.isLt
    constructor <;> apply Fin.ext <;> omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The unordered two-element endpoint set of one pair. -/
def rowPair (s : Finset C) (i : Fin (s.card / 2)) : Finset C :=
  Finset.univ.image (tip s i)

theorem rowPair_eq (s : Finset C) (i : Fin (s.card / 2)) :
    rowPair s i = {tip s i 0, tip s i 1} := by
  simp [rowPair, Finset.univ_fin2]

@[simp] theorem card_rowPair (s : Finset C) (i : Fin (s.card / 2)) :
    (rowPair s i).card = 2 := by
  rw [rowPair_eq, Finset.card_pair (tip_left_lt_right s i).ne]

theorem rowPair_subset (s : Finset C) (i : Fin (s.card / 2)) : rowPair s i ⊆ s := by
  intro c hc
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hc
  exact tip_mem ..

theorem rowPair_disjoint (s : Finset C) {i j : Fin (s.card / 2)} (hij : i ≠ j) :
    Disjoint (rowPair s i) (rowPair s j) := by
  apply Finset.disjoint_left.mpr
  intro c hi hj
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj
  exact hij ((tip_eq_iff s).mp (ha.trans hb.symm)).1

/-- All paired columns in row `s`. -/
def paired (s : Finset C) : Finset C := Finset.univ.biUnion (rowPair s)

theorem paired_subset (s : Finset C) : paired s ⊆ s := by
  intro c hc
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
  exact rowPair_subset s i hi

@[simp] theorem card_paired (s : Finset C) : (paired s).card = (s.card / 2) * 2 := by
  rw [paired, Finset.card_biUnion (fun _ _ _ _ h => rowPair_disjoint s h)]
  simp

/-- Exactly one incidence remains in an odd row and zero in an even row. -/
theorem card_leftover (s : Finset C) : (s \ paired s).card = s.card % 2 := by
  rw [Finset.card_sdiff_of_subset (paired_subset s), card_paired]
  omega

theorem card_leftover_le_one (s : Finset C) : (s \ paired s).card ≤ 1 := by
  rw [card_leftover]; omega

end Pairing

/-- One slot is one 2-path: its row and a pair index in that row. The lexicographic
order is only used to enumerate slots in the algorithms below. -/
abbrev Slot (R : Finset ρ) (f : ρ → Finset C) := Σₗ r : R, Fin ((f r).card / 2)

section Slots

variable {R : Finset ρ} {f : ρ → Finset C}

/-- The middle vertex. -/
def center (p : Slot R f) : ρ := p.1.val

theorem center_mem (p : Slot R f) : center p ∈ R := p.1.property

/-- Left (`0`) or right (`1`) endpoint of a slot. -/
def endpoint [LinearOrder C] (p : Slot R f) (b : Fin 2) : C := tip (f (center p)) p.2 b

theorem endpoint_mem [LinearOrder C] (p : Slot R f) (b : Fin 2) : endpoint p b ∈ f (center p) :=
  tip_mem ..

theorem endpoint_lt [LinearOrder C] (p : Slot R f) : endpoint p 0 < endpoint p 1 :=
  tip_left_lt_right ..

/-- The two endpoint vertices. -/
def ends [LinearOrder C] (p : Slot R f) : Finset C := rowPair (f (center p)) p.2

theorem ends_eq [LinearOrder C] (p : Slot R f) : ends p = {endpoint p 0, endpoint p 1} :=
  rowPair_eq ..

@[simp] theorem card_ends [LinearOrder C] (p : Slot R f) : (ends p).card = 2 :=
  card_rowPair ..

theorem ends_subset [LinearOrder C] (p : Slot R f) : ends p ⊆ f (center p) :=
  rowPair_subset ..

/-- Distinct paths through the same row never use the same incidence. -/
theorem eq_of_common_end [LinearOrder C] {p q : Slot R f} (hr : center p = center q)
    {c : C} (hp : c ∈ ends p) (hq : c ∈ ends q) : p = q := by
  obtain ⟨r, i⟩ := p
  obtain ⟨t, j⟩ := q
  have e : r = t := Subtype.ext hr
  subst t
  have e' : i = j := by
    by_contra h
    exact Finset.disjoint_left.mp (rowPair_disjoint _ h) hp hq
  subst j
  rfl

/-- A column is paired in row `r` exactly when there is a slot using that incidence. -/
theorem mem_paired_iff_slot [LinearOrder C] {r : ρ} (hr : r ∈ R) {c : C} :
    c ∈ paired (f r) ↔ ∃ p : Slot R f, center p = r ∧ c ∈ ends p := by
  constructor
  · intro hc
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
    exact ⟨⟨⟨r, hr⟩, i⟩, rfl, hi⟩
  · rintro ⟨p, rfl, hc⟩
    exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hc⟩

theorem card_slots (R : Finset ρ) (f : ρ → Finset C) :
    Fintype.card (Slot R f) = ∑ r ∈ R, (f r).card / 2 := by
  change Fintype.card (Σ r : R, Fin ((f r).card / 2)) = _
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact Finset.sum_coe_sort R (fun r => (f r).card / 2)

end Slots

section Conflicts

variable [DecidableEq ρ] [LinearOrder C] (R : Finset ρ) (f : ρ → Finset C)

/-- Slots with the specified middle vertex. -/
def atRow (r : ρ) : Finset (Slot R f) := Finset.univ.filter fun p => center p = r

/-- Slots using the specified column. -/
def atEnd (c : C) : Finset (Slot R f) := Finset.univ.filter fun p => c ∈ ends p

omit [LinearOrder C] in
theorem card_atRow_le (r : ρ) : (atRow R f r).card ≤ (f r).card / 2 := by
  calc
    _ ≤ (Finset.range ((f r).card / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun p : Slot R f => p.2.val)
      · intro p hp
        have he := (Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (he ▸ p.2.isLt)
      · rintro ⟨s, i⟩ hi ⟨t, j⟩ hj e
        have hs : s.val = r := (Finset.mem_filter.mp hi).2
        have ht : t.val = r := (Finset.mem_filter.mp hj).2
        have est : s = t := Subtype.ext (hs.trans ht.symm)
        subst t
        have eij : i = j := Fin.ext e
        subst j
        rfl
    _ = _ := Finset.card_range _

omit [DecidableEq ρ] in
/-- The row projection is injective on the slots using `c`. -/
theorem card_atEnd_le (c : C) : (atEnd R f c).card ≤ (R.filter (fun r => c ∈ f r)).card := by
  apply Finset.card_le_card_of_injOn center
  · intro p hp
    exact Finset.mem_filter.mpr ⟨center_mem p, ends_subset p (Finset.mem_filter.mp hp).2⟩
  · intro p hp q hq he
    exact eq_of_common_end he (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2

variable {R f}

/-- The vertex-disjointness condition for two 2-paths in a typed bipartite graph. -/
def VertexDisjoint (p q : Slot R f) : Prop :=
  center p ≠ center q ∧ Disjoint (ends p) (ends q)

/-- Closed conflict neighborhood: slots meeting any of the three vertices. -/
def conflicts (p : Slot R f) : Finset (Slot R f) :=
  atRow R f (center p) ∪ atEnd R f (endpoint p 0) ∪ atEnd R f (endpoint p 1)

theorem mem_conflicts {p q : Slot R f} : q ∈ conflicts p ↔ ¬ VertexDisjoint p q := by
  simp only [conflicts, atRow, atEnd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, VertexDisjoint, ends_eq p, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
  rw [show center q = center p ↔ center p = center q from eq_comm]
  tauto

theorem conflicts_symm {p q : Slot R f} : q ∈ conflicts p → p ∈ conflicts q := by
  rw [mem_conflicts, mem_conflicts]
  exact fun h ⟨e, d⟩ => h ⟨e.symm, d.symm⟩

theorem card_conflicts_le {Δ : ℕ}
    (hrow : ∀ r ∈ R, (f r).card ≤ Δ) (hcol : ∀ c, (R.filter (fun r => c ∈ f r)).card ≤ Δ)
    (p : Slot R f) : (conflicts p).card ≤ 3 * Δ := by
  let a := atRow R f (center p)
  let b := atEnd R f (endpoint p 0)
  let c := atEnd R f (endpoint p 1)
  have ha : a.card ≤ Δ := (card_atRow_le R f _).trans
    ((Nat.div_le_self _ _).trans (hrow _ (center_mem p)))
  have hb : b.card ≤ Δ := (card_atEnd_le R f _).trans (hcol _)
  have hc : c.card ≤ Δ := (card_atEnd_le R f _).trans (hcol _)
  have h₁ := Finset.card_union_le a b
  have h₂ := Finset.card_union_le (a ∪ b) c
  change (a ∪ b ∪ c).card ≤ 3 * Δ
  omega

end Conflicts

section Greedy

variable {P : Type*} [DecidableEq P] {d : ℕ}

private theorem spare_nonempty (s : Finset (Fin (d + 1))) (hs : s.card ≤ d) :
    (Finset.univ \ s).Nonempty := by
  apply Finset.sdiff_nonempty.mpr
  intro sub
  have he := Finset.card_le_card sub
  simp at he
  omega

private def spare (s : Finset (Fin (d + 1))) (hs : s.card ≤ d) : Fin (d + 1) :=
  (Finset.univ \ s).min' (spare_nonempty s hs)

private theorem spare_notMem (s : Finset (Fin (d + 1))) (hs : s.card ≤ d) : spare s hs ∉ s :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2

/-- Greedy coloring on a specified list. At each step choose the least palette color
not assigned to any member of the new vertex's neighborhood. -/
def greedy (N : P → Finset P) (hd : ∀ x, (N x).card ≤ d) : List P → P → Fin (d + 1)
  | [] => fun _ => 0
  | a :: t =>
    let g := greedy N hd t
    let s := (N a).image g
    Function.update g a (spare s (Finset.card_image_le.trans (hd a)))

theorem greedy_proper (N : P → Finset P) (hd : ∀ x, (N x).card ≤ d)
    (hsym : ∀ {x y}, y ∈ N x → x ∈ N y) (t : List P) :
    ∀ {x y}, x ∈ t → y ∈ t → x ≠ y → y ∈ N x → greedy N hd t x ≠ greedy N hd t y := by
  induction t with
  | nil => simp
  | cons a t ih =>
    intro x y hx hy hxy hN
    let g := greedy N hd t
    let s := (N a).image g
    have hs : s.card ≤ d := Finset.card_image_le.trans (hd a)
    change Function.update g a (spare s hs) x ≠ Function.update g a (spare s hs) y
    by_cases hxa : x = a
    · subst x
      rw [Function.update_self, Function.update_of_ne hxy.symm]
      intro e
      exact spare_notMem s hs (e ▸ Finset.mem_image_of_mem g hN)
    · rw [Function.update_of_ne hxa]
      by_cases hya : y = a
      · subst y
        rw [Function.update_self]
        intro e
        exact spare_notMem s hs (e ▸ Finset.mem_image_of_mem g (hsym hN))
      · rw [Function.update_of_ne hya]
        exact ih (List.mem_cons.mp hx |>.resolve_left hxa) (List.mem_cons.mp hy |>.resolve_left hya)
          hxy hN

end Greedy

section Coloring

variable [LinearOrder ρ] [LinearOrder C] (R : Finset ρ) (f : ρ → Finset C) {Δ : ℕ}
variable (hrow : ∀ r ∈ R, (f r).card ≤ Δ) (hcol : ∀ c, (R.filter (fun r => c ∈ f r)).card ≤ Δ)

/-- Color of a path slot in the greedy vertex-disjoint path coloring. -/
def pathColor : Slot R f → Fin (3 * Δ + 1) :=
  greedy conflicts (card_conflicts_le hrow hcol) (Finset.univ.sort (· ≤ ·))

/-- Each color class consists of vertex-disjoint 2-paths. -/
theorem pathColor_disjoint {p q : Slot R f} (hpq : p ≠ q)
    (hc : pathColor R f hrow hcol p = pathColor R f hrow hcol q) : VertexDisjoint p q := by
  by_contra hn
  exact greedy_proper conflicts (card_conflicts_le hrow hcol) conflicts_symm (Finset.univ.sort (· ≤ ·))
    (by simp) (by simp) hpq (mem_conflicts.mpr hn) hc

end Coloring

section Refinement

variable {P K : Type*} [Fintype P] [DecidableEq K]

/-- Fiber of a label, as a finset. -/
def fiber (label : P → K) (k : K) : Finset P := Finset.univ.filter fun p => label p = k

@[simp] theorem mem_fiber {label : P → K} {p : P} {k : K} : p ∈ fiber label k ↔ label p = k := by
  simp [fiber]

/-- Only labels that are actually used, so an empty class produces no batch. -/
def used (label : P → K) : Finset K := Finset.univ.image label

@[simp] theorem mem_used {label : P → K} {k : K} : k ∈ used label ↔ ∃ p, label p = k := by
  simp [used]

/-- An arbitrary enumeration of each fiber. The user can choose the order of each class
independently, without changing any capacity or count bound. -/
abbrev Enumeration (color : P → K) := (k : K) → fiber color k ≃ Fin (fiber color k).card

/-- Default enumeration for executable batching. -/
def orderedEnum [LinearOrder P] (color : P → K) : Enumeration color :=
  fun k => ((fiber color k).orderIsoOfFin rfl).symm.toEquiv

variable {color : P → K} (e : Enumeration color)

/-- Position of a slot in its original color class. -/
def rank (p : P) : ℕ := (e (color p) ⟨p, mem_fiber.mpr rfl⟩).val

theorem rank_lt (p : P) : rank e p < (fiber color (color p)).card :=
  (e (color p) ⟨p, mem_fiber.mpr rfl⟩).isLt

private theorem rank_at {p : P} {k : K} (hp : color p = k) :
    rank e p = (e k ⟨p, mem_fiber.mpr hp⟩).val := by subst k; rfl

theorem eq_of_color_rank_eq {p q : P} (hc : color p = color q) (hr : rank e p = rank e q) :
    p = q := by
  have he : e (color q) ⟨p, mem_fiber.mpr hc⟩ = e (color q) ⟨q, mem_fiber.mpr rfl⟩ :=
    Fin.ext ((rank_at e hc).symm.trans hr)
  exact congrArg Subtype.val ((e _).injective he)

/-- A batch label records the original color and the quotient of the within-class rank
by the requested size `h`. -/
def batchBy (h : ℕ) (p : P) : K × ℕ := (color p, rank e p / h)

@[simp] theorem batchBy_fst (h : ℕ) (p : P) : (batchBy e h p).1 = color p := rfl

/-- Reduction of the rank modulo `h` injects each individual batch into `Fin h`. -/
theorem card_batchBy_le {h : ℕ} (hh : 0 < h) (z : K × ℕ) :
    (fiber (batchBy e h) z).card ≤ h := by
  calc
    _ ≤ (Finset.range h).card := by
      apply Finset.card_le_card_of_injOn (fun p => rank e p % h)
      · intro p _
        exact Finset.mem_range.mpr (Nat.mod_lt _ hh)
      · intro p hp q hq hmod
        have he := (mem_fiber.mp hp).trans (mem_fiber.mp hq).symm
        apply eq_of_color_rank_eq e (congrArg Prod.fst he)
        have hdiv : rank e p / h = rank e q / h := congrArg Prod.snd he
        change rank e p % h = rank e q % h at hmod
        calc
          rank e p = rank e p % h + h * (rank e p / h) := (Nat.mod_add_div ..).symm
          _ = rank e q % h + h * (rank e q / h) := by rw [hmod, hdiv]
          _ = rank e q := Nat.mod_add_div ..
    _ = h := Finset.card_range h

private theorem card_batches_of_color_le (h : ℕ) (k : K) :
    ((used (batchBy e h)).filter fun z => z.1 = k).card ≤ (fiber color k).card / h + 1 := by
  calc
    _ ≤ (Finset.range ((fiber color k).card / h + 1)).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro z hz
        obtain ⟨hu, hk⟩ := Finset.mem_filter.mp hz
        obtain ⟨p, rfl⟩ := mem_used.mp hu
        change color p = k at hk
        subst k
        apply Finset.mem_range.mpr
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (rank_lt e p).le)
      · intro a ha b hb he
        exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
    _ = _ := Finset.card_range _

private theorem sum_div_le {ι : Type*} (s : Finset ι) (m : ι → ℕ) (h : ℕ) :
    (∑ i ∈ s, m i / h) ≤ (∑ i ∈ s, m i) / h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans Nat.div_add_div_le_add_div

/-- Number of nonempty batches: one rounding allowance per original color, not one
allowance per slot. This holds for *any* independent enumerations of the fibers. -/
theorem card_used_batchBy_le [Fintype K] (h : ℕ) :
    (used (batchBy e h)).card ≤ Fintype.card K + Fintype.card P / h := by
  have hsum : (∑ k, (fiber color k).card) = Fintype.card P :=
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := color)
      (fun _ _ => Finset.mem_univ _)).symm
  calc
    _ = ∑ k : K, ((used (batchBy e h)).filter fun z => z.1 = k).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ k : K, ((fiber color k).card / h + 1) :=
      Finset.sum_le_sum fun k _ => card_batches_of_color_le e h k
    _ = (∑ k : K, (fiber color k).card / h) + Fintype.card K := by simp [Finset.sum_add_distrib]
    _ ≤ (∑ k : K, (fiber color k).card) / h + Fintype.card K :=
      Nat.add_le_add_right (sum_div_le Finset.univ _ h) _
    _ = _ := by rw [hsum, Nat.add_comm]

/-- Finset of all nonempty fibers. Distinct labels with nonempty fibers cannot
contribute the same part. -/
def parts [DecidableEq P] (label : P → K) : Finset (Finset P) :=
  (used label).image (fiber label)

theorem parts_cover [DecidableEq P] (label : P → K) : (parts label).biUnion id = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro p
  exact Finset.mem_biUnion.mpr ⟨fiber label (label p),
    Finset.mem_image.mpr ⟨label p, mem_used.mpr ⟨p, rfl⟩, rfl⟩, mem_fiber.mpr rfl⟩

theorem parts_disjoint [DecidableEq P] (label : P → K) :
    (parts label : Set (Finset P)).PairwiseDisjoint id := by
  intro a ha b hb hab
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact hab (congrArg (fiber label) ((mem_fiber.mp hp).symm.trans (mem_fiber.mp hq)))

end Refinement

section PathBatches

variable [LinearOrder ρ] [LinearOrder C] (R : Finset ρ) (f : ρ → Finset C) {Δ : ℕ}
variable (hrow : ∀ r ∈ R, (f r).card ≤ Δ) (hcol : ∀ c, (R.filter (fun r => c ∈ f r)).card ≤ Δ)

/-- Executable assignment of all slots to batches; its first coordinate is `pathColor`. -/
def pathBatch (h : ℕ) : Slot R f → Fin (3 * Δ + 1) × ℕ :=
  batchBy (orderedEnum (pathColor R f hrow hcol)) h

theorem pathBatch_disjoint {h : ℕ} {p q : Slot R f} (hpq : p ≠ q)
    (he : pathBatch R f hrow hcol h p = pathBatch R f hrow hcol h q) : VertexDisjoint p q :=
  pathColor_disjoint R f hrow hcol hpq (congrArg Prod.fst he)

theorem pathBatch_size {h : ℕ} (hh : 0 < h) (z : Fin (3 * Δ + 1) × ℕ) :
    (fiber (pathBatch R f hrow hcol h) z).card ≤ h := card_batchBy_le _ hh _

/-- If `q = ∑ r ∈ R, (f r).card` is the number of incidences, there are at most
`3*Δ+1 + q/(2*h)` nonempty batches. Division is natural-number floor division. -/
theorem pathBatch_count (h : ℕ) : (used (pathBatch R f hrow hcol h)).card ≤
    (3 * Δ + 1) + (∑ r ∈ R, (f r).card) / (2 * h) := by
  have hs : Fintype.card (Slot R f) ≤ (∑ r ∈ R, (f r).card) / 2 := by
    rw [card_slots]; exact sum_div_le R _ 2
  calc
    _ ≤ Fintype.card (Fin (3 * Δ + 1)) + Fintype.card (Slot R f) / h := card_used_batchBy_le _ h
    _ ≤ _ := by rw [Fintype.card_fin, ← Nat.div_div_eq_div_mul]; gcongr

/-- Partition form of the routing theorem. It covers *all* slots exactly once with
nonempty batches of pairwise vertex-disjoint paths, not just a selected packing. -/
theorem pathPartition_spec {h : ℕ} (hh : 0 < h) :
    let B := parts (pathBatch R f hrow hcol h)
    B.biUnion id = Finset.univ ∧ (B : Set (Finset (Slot R f))).PairwiseDisjoint id ∧
    (∀ b ∈ B, b.Nonempty ∧ b.card ≤ h ∧
      (b : Set (Slot R f)).Pairwise (VertexDisjoint (R := R) (f := f))) ∧
    B.card ≤ (3 * Δ + 1) + (∑ r ∈ R, (f r).card) / (2 * h) := by
  refine ⟨parts_cover _, parts_disjoint _, ?_, Finset.card_image_le.trans (pathBatch_count ..)⟩
  intro b hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨p, hp⟩ := mem_used.mp hz
  refine ⟨⟨p, mem_fiber.mpr hp⟩, pathBatch_size R f hrow hcol hh z, ?_⟩
  intro p hp q hq hne
  exact pathBatch_disjoint R f hrow hcol hne ((mem_fiber.mp hp).trans (mem_fiber.mp hq).symm)

end PathBatches

section AmbientGraph

variable {V : Type*} [LinearOrder V] {R A : Finset V} {f : V → Finset V}

/-- The three vertices when the two bipartition sets live in the same ambient type. -/
def vertices (p : Slot R f) : Finset V := insert (center p) (ends p)

theorem vertices_disjoint (hRA : Disjoint R A) (hf : ∀ r ∈ R, f r ⊆ A) {p q : Slot R f}
    (hd : VertexDisjoint p q) : Disjoint (vertices p) (vertices q) := by
  have apart (s t : Slot R f) : center s ∉ ends t := fun hc =>
    Finset.disjoint_left.mp hRA (center_mem s) (hf _ (center_mem t) (ends_subset t hc))
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rcases Finset.mem_insert.mp hy with e | hy
    · exact hd.1 e
    · exact apart p q hy
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact apart q p hx
    · exact Finset.disjoint_left.mp hd.2 hx hy

/-- Turn a slot into an actual mathlib path with two edges. It suffices that each
incidence is realized by an edge of `G`; non-incidence edges of `G` do not matter. -/
def slotPath (G : SimpleGraph V) (hadj : ∀ r ∈ R, ∀ c ∈ f r, G.Adj r c) (p : Slot R f) :
    G.Path (endpoint p 0) (endpoint p 1) :=
  let ha := hadj _ (center_mem p) _ (endpoint_mem p 0)
  let hb := hadj _ (center_mem p) _ (endpoint_mem p 1)
  ⟨.cons ha.symm (.cons hb .nil), SimpleGraph.Walk.IsPath.mk' (by
    show [endpoint p 0, center p, endpoint p 1].Nodup
    simp [ha.ne.symm, hb.ne, (endpoint_lt p).ne])⟩

@[simp] theorem slotPath_length (G : SimpleGraph V) (hadj : ∀ r ∈ R, ∀ c ∈ f r, G.Adj r c)
    (p : Slot R f) : (slotPath G hadj p).val.length = 2 := rfl

theorem slotPath_support (G : SimpleGraph V) (hadj : ∀ r ∈ R, ∀ c ∈ f r, G.Adj r c)
    (p : Slot R f) : (slotPath G hadj p).val.support.toFinset = vertices p := by
  show [endpoint p 0, center p, endpoint p 1].toFinset = insert (center p) (ends p)
  simp [ends_eq, Finset.insert_comm]

/-- Unordered ambient edges of a slot. -/
def slotEdges (p : Slot R f) : Finset (Sym2 V) := (ends p).image fun c => s(center p, c)

theorem slotPath_edges (G : SimpleGraph V) (hadj : ∀ r ∈ R, ∀ c ∈ f r, G.Adj r c)
    (p : Slot R f) : (slotPath G hadj p).val.edges.toFinset = slotEdges p := by
  show [s(endpoint p 0, center p), s(center p, endpoint p 1)].toFinset = _
  rw [show s(endpoint p 0, center p) = s(center p, endpoint p 0) from Sym2.eq_swap]
  simp [slotEdges, ends_eq]

/-- Even slots in *different* batches are edge-disjoint: no original edge is reused. -/
theorem slotEdges_disjoint (hRA : Disjoint R A) (hf : ∀ r ∈ R, f r ⊆ A) {p q : Slot R f}
    (hpq : p ≠ q) : Disjoint (slotEdges p) (slotEdges q) := by
  apply Finset.disjoint_left.mpr
  intro e hp hq
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hp
  obtain ⟨b, hb, he'⟩ := Finset.mem_image.mp hq
  rcases Sym2.eq_iff.mp (he.trans he'.symm) with ⟨hr, hab⟩ | ⟨hs, _⟩
  · exact hpq (eq_of_common_end hr ha (hab ▸ hb))
  · exact Finset.disjoint_left.mp hRA (center_mem p) (hs ▸ hf _ (center_mem q) (ends_subset q hb))

/-- Convert the edges from `r` into the finite column set `A` to incidence form. -/
def graphRow (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (r : V) : Finset V :=
  A.filter (G.Adj r)

/-- Direct graph adapter. Use `graphRow G A` as `f` in `pathPartition_spec`. -/
def graphPath (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (p : Slot R (graphRow G A)) : G.Path (endpoint p 0) (endpoint p 1) :=
  slotPath G (fun _ _ _ hc => (Finset.mem_filter.mp hc).2) p

theorem graphPath_disjoint (G : SimpleGraph V) [DecidableRel G.Adj] (hRA : Disjoint R A)
    {p q : Slot R (graphRow G A)} (hd : VertexDisjoint p q) :
    Disjoint (graphPath G A p).val.support.toFinset (graphPath G A q).val.support.toFinset := by
  let hadj : ∀ r ∈ R, ∀ c ∈ graphRow G A r, G.Adj r c :=
    fun _ _ _ hc => (Finset.mem_filter.mp hc).2
  change Disjoint (slotPath G hadj p).val.support.toFinset (slotPath G hadj q).val.support.toFinset
  rw [slotPath_support G hadj p, slotPath_support G hadj q]
  exact vertices_disjoint hRA (fun r _ => Finset.filter_subset (G.Adj r) A) hd

end AmbientGraph

end Erdos184.RouterBatch
