import Mathlib

/-!
# The angular obstruction to four- and five-cycle links

Finite and angular part of `baireHN/2-links.md`, items 6 through the
cone-separation argument. Angles are real lifts in **sixth-turns**: `x + 1`
is a 60° rotation, `x + 3` is the antipode. `C4.Axis = AddCircle (3 : ℝ)`
is the actual projective circle. Statements about letters are restricted to
the open dense set `Rim.G`; a closure point need not itself have a regular word.

* `C5.walk_has_disjoint_antipodes`, `C5.after_deletion`, `C5.impossible`:
  individual C5 wheels exist (100 of them), but none extends to a rim with
  antipodal digit elimination and rectangle clearance.
* `card_words`, `doubleX_isolated`, `shift_flips_parity`, `compatible_parity_change`:
  the finite C4 calculation, by kernel reduction, with both orders of clearance.
* `C4.Rules.parity_contact`, `C4.Rules.separated_triple`: one limiting wheel,
  three axes at mutual metric distance 1, each in **both** closures of the
  disjoint open A/X and B/X sets. The two reduced impossibility theorems accept
  either `C4.NoThree` or the original strict cyclic-order noninterlacing rule.
* `C4.impossible` also handles a missing diagonal (irrational rotation and
  the unit triangle of differences) and proves the antipodal ban from spare
  elimination. Its geometric hypotheses are about the parent rectangles and
  the cones, not hypotheses about limiting words or the topology of the regular set.

Rectangle **clearance** is an input from plane geometry (item 6);
`clearance_of_chord_gap` converts the chord gap to lifted angular units. No
identification of an actual plane link with these rim data is assumed as a theorem.
-/

set_option autoImplicit false

namespace HNCat.Wheel

open Set

abbrev Site := Fin 6
abbrev Six (α : Type*) := Site → α

def turn {α : Type*} (v : Six α) : Six α := fun i ↦ v (i + 1)

inductive Letter | A | B | X deriving DecidableEq, Repr
open Letter

instance : Fintype Letter := ⟨{A, B, X}, by rintro (_ | _ | _) <;> decide⟩

abbrev Word := Six Letter

/-- The type constraints: consecutive letters differ, and antipodes cannot
carry different diagonals. -/
def Valid (v : Word) : Prop :=
  (∀ i, v i ≠ v (i + 1)) ∧ (∀ i, v i = X ∨ v (i + 3) = X ∨ v i = v (i + 3))

instance (v : Word) : Decidable (Valid v) := inferInstanceAs (Decidable (_ ∧ _))

def words : Finset Word := Finset.univ.filter Valid

@[simp] theorem mem_words {v : Word} : v ∈ words ↔ Valid v := by simp [words]

/-- Both directions across a neighboring pair of sites. Only `X` is exempt
from clearance. Equivalently, each non-X letter in `v` is forbidden at the two
neighboring positions in `w`. -/
def Compatible (v w : Word) : Prop := ∀ i,
  (v i ≠ X → v i ≠ w (i + 1)) ∧ (w i ≠ X → w i ≠ v (i + 1))

instance (v w : Word) : Decidable (Compatible v w) :=
  inferInstanceAs (Decidable (∀ _i : Site, _ ∧ _))

theorem compatible_comm {v w : Word} : Compatible v w ↔ Compatible w v :=
  ⟨fun h i ↦ (h i).symm, fun h i ↦ (h i).symm⟩

theorem compatible_iff_neighbors {v w : Word} : Compatible v w ↔
    ∀ i, v i ≠ X → v i ≠ w (i - 1) ∧ v i ≠ w (i + 1) := by
  constructor
  · intro h i hv
    refine ⟨fun e ↦ ?_, (h i).1 hv⟩
    have hw : w (i - 1) ≠ X := e ▸ hv
    exact (by simpa using (h (i - 1)).2 hw : w (i - 1) ≠ v i) e.symm
  · intro h i
    refine ⟨fun hv ↦ (h i hv).2, fun hw e ↦ ?_⟩
    have hv : v (i + 1) ≠ X := e ▸ hw
    exact (by simpa using (h (i + 1) hv).1 : v (i + 1) ≠ w i) e.symm

def DoubleX (v : Word) : Prop := ∃ i, v i = X ∧ v (i + 3) = X

instance (v : Word) : Decidable (DoubleX v) := inferInstanceAs (Decidable (∃ _i : Site, _ ∧ _))

/-- All X's have the indicated parity, and at least one is present. -/
def XParity (v : Word) (p : Fin 2) : Prop :=
  (∃ i, v i = X) ∧ ∀ i, v i = X → i.val % 2 = p.val

instance (v : Word) (p : Fin 2) : Decidable (XParity v p) := inferInstanceAs (Decidable (_ ∧ _))

theorem xParity_unique {v : Word} {p q : Fin 2} (hp : XParity v p) (hq : XParity v q) : p = q := by
  obtain ⟨i, hi⟩ := hp.1
  exact Fin.ext ((hp.2 i hi).symm.trans (hq.2 i hi))

def alt (a b : Letter) : Word := ![a, b, a, b, a, b]

/-- The two oriented even-to-odd changes (the reverse changes are symmetric). -/
def Flip (v w : Word) : Prop :=
  (v = alt X A ∧ w = alt B X) ∨ (v = alt X B ∧ w = alt A X)

instance (v w : Word) : Decidable (Flip v w) := inferInstanceAs (Decidable (_ ∨ _))

section Enumeration
-- These small closed finite calculations are checked by kernel reduction.
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem card_words : words.card = 34 := by decide +kernel

theorem card_doubleX : (words.filter DoubleX).card = 6 := by decide +kernel

theorem card_not_doubleX : (words.filter fun v ↦ ¬ DoubleX v).card = 28 := by decide +kernel

theorem doubleX_isolated : ∀ v ∈ words, DoubleX v → ∀ w ∈ words, Compatible v w → w = v := by
  decide +kernel

theorem parity_of_not_doubleX : ∀ v ∈ words, ¬ DoubleX v → XParity v 0 ∨ XParity v 1 := by
  decide +kernel

theorem shift_flips_parity : ∀ v ∈ words, ∀ p : Fin 2, XParity v p → XParity (turn v) (p + 1) := by
  decide +kernel

theorem compatible_parity_change : ∀ v ∈ words, ∀ w ∈ words,
    (XParity v 0 ∧ XParity w 1 ∧ Compatible v w) ↔ Flip v w := by decide +kernel

end Enumeration

/-- Exactly the permutations of `ABX` repeated twice. -/
theorem doubleX_iff_repeat : ∀ v ∈ words, DoubleX v ↔
    ∃ a b c : Letter, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v = ![a,b,c,a,b,c] := by decide +kernel

/-- Connectivity via compatible words, restricting *every* vertex to the valid alphabet. -/
abbrev Joined (u v : Word) := Relation.ReflTransGen (fun a b ↦ Valid a ∧ Valid b ∧ Compatible a b) u v

/-- Apart from the six isolated words there is exactly one component, of size 28.
The four alternating words form a connected core dominating that component. -/
theorem joined_to_alternator : ∀ v ∈ words, ¬ DoubleX v → Joined v (alt X A) := by
  have dom : ∀ v ∈ words, ¬ DoubleX v → Compatible v (alt X A) ∨ Compatible v (alt X B) ∨
      Compatible v (alt A X) ∨ Compatible v (alt B X) := by decide +kernel
  intro v hv hd
  have step (w : Word) (hw : Valid w) (hc : Compatible v w) : Joined v w :=
    .single ⟨mem_words.mp hv, hw, hc⟩
  rcases dom v hv hd with h | h | h | h
  · exact step _ (by decide) h
  · exact (step _ (by decide) h).tail (show Valid _ ∧ Valid _ ∧ Compatible (alt X B) (alt X A) by decide)
  · exact ((step _ (by decide) h).tail (show Valid _ ∧ Valid _ ∧ Compatible (alt A X) (alt X B) by decide)).tail
      (show Valid _ ∧ Valid _ ∧ Compatible (alt X B) (alt X A) by decide)
  · exact (step _ (by decide) h).tail (show Valid _ ∧ Valid _ ∧ Compatible (alt B X) (alt X A) by decide)

/-! ## Regular angles, six-site sampling and uniform clearance -/

noncomputable section

/-- The regular lifted angles of a rim. The unconstrained values of `tag`
outside `G` are just a periodic totalization, never used as regular lists. -/
structure Rim (α : Type*) where
  G : Set ℝ
  isOpen_G : IsOpen G
  dense : Dense G
  step_mem : ∀ x, x + 1 ∈ G ↔ x ∈ G
  tag : ℝ → α
  periodic : Function.Periodic tag 6
  locallyConstant : IsLocallyConstant (fun x : G ↦ tag x)

namespace Rim
variable {α : Type*} (R : Rim α)

def region (a : α) : Set ℝ := {x | x ∈ R.G ∧ R.tag x = a}

def word (x : ℝ) : Six α := fun i ↦ R.tag (x + i.val)

def fiber (v : Six α) : Set ℝ := {x | x ∈ R.G ∧ R.word x = v}

theorem add_nat_mem {x : ℝ} (hx : x ∈ R.G) (n : ℕ) : x + n ∈ R.G := by
  induction n with
  | zero => simpa
  | succ n ih => simpa [Nat.cast_succ, ← add_assoc] using (R.step_mem _).2 ih

@[simp] theorem word_zero (x : ℝ) : R.word x 0 = R.tag x := by simp [word]

/-- Site addition wraps around by the actual period; in particular this also
holds when the base angle is singular. -/
theorem word_add (x : ℝ) (i j : Site) : R.word (x + i.val) j = R.word x (i + j) := by
  change R.tag ((x + i.val) + j.val) = R.tag (x + ((i.val + j.val) % 6 : ℕ))
  by_cases h : i.val + j.val < 6
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, add_assoc]
  · rw [← R.periodic (x + ((i.val + j.val) % 6 : ℕ))]
    congr 1
    have hn : i.val + j.val = (i.val + j.val) % 6 + 6 := by omega
    have hr : (i.val : ℝ) + j.val = (((i.val + j.val) % 6 : ℕ) : ℝ) + 6 := by exact_mod_cast hn
    linarith

theorem word_turn (x : ℝ) : R.word (x + 1) = turn (R.word x) := by
  funext i
  simpa [turn, add_comm (1 : Site) i] using R.word_add x 1 i

theorem isOpen_region (a : α) : IsOpen (R.region a) := by
  have h := R.isOpen_G.isOpenMap_subtype_val _ (R.locallyConstant.isOpen_fiber a)
  convert h using 1
  ext x
  exact ⟨fun ⟨hx, ha⟩ ↦ ⟨⟨x, hx⟩, ha, rfl⟩, fun ⟨y, hy, h⟩ ↦ h ▸ ⟨y.2, hy⟩⟩

theorem isOpen_fiber (v : Six α) : IsOpen (R.fiber v) := by
  have h : R.fiber v = ⋂ i : Site, (fun x : ℝ ↦ x + i.val) ⁻¹' R.region (v i) := by
    ext x
    rw [mem_iInter]
    constructor
    · rintro ⟨hx, rfl⟩ i
      exact ⟨R.add_nat_mem hx _, rfl⟩
    · intro ht
      exact ⟨by simpa using (ht 0).1, funext fun i ↦ (ht i).2⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ (R.isOpen_region _).preimage (continuous_id.add continuous_const)

theorem word_locallyConstant : IsLocallyConstant (fun x : R.G ↦ R.word x) := by
  refine IsLocallyConstant.iff_isOpen_fiber.mpr fun v ↦ ?_
  convert (R.isOpen_fiber v).preimage continuous_subtype_val using 1
  ext x
  exact ⟨fun h ↦ ⟨x.2, h⟩, fun h ↦ h.2⟩

end Rim

/-- The angular clearance supplied by a monochromatic rectangle: two angles
of the indicated set uniformly avoid a difference of one sixth-turn. -/
def Clearance (s : Set ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ∀ y ∈ s, ε ≤ dist (x + 1) y

/-- A dense union of two nonempty sets in a preconnected space has touching
closures. The regular angles themselves need not be connected. -/
theorem closures_meet {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {s t : Set T}
    (hd : Dense (s ∪ t)) (hs : s.Nonempty) (ht : t.Nonempty) :
    (closure s ∩ closure t).Nonempty := by
  have h := isPreconnected_closed_iff.1 (isPreconnected_univ (α := T))
    (closure s) (closure t) isClosed_closure isClosed_closure
    (by rw [← closure_union, hd.closure_eq])
    (by simpa using hs.mono subset_closure) (by simpa using ht.mono subset_closure)
  simpa using h

theorem close_pair {T : Type*} [PseudoMetricSpace T] {s t : Set T} {z : T}
    (hs : z ∈ closure s) (ht : z ∈ closure t) {ε : ℝ} (he : 0 < ε) :
    ∃ x ∈ s, ∃ y ∈ t, dist x y < ε := by
  obtain ⟨x, hx, hzx⟩ := Metric.mem_closure_iff.mp hs (ε / 2) (half_pos he)
  obtain ⟨y, hy, hzy⟩ := Metric.mem_closure_iff.mp ht (ε / 2) (half_pos he)
  exact ⟨x, hx, y, hy, (dist_triangle_left x y z).trans_lt (by linarith)⟩

/-- The binary contradiction used after a digit is removed. -/
theorem no_alternation_with_clearance {s t : Set ℝ} (hd : Dense (s ∪ t))
    (hs : s.Nonempty) (ht : t.Nonempty) (hstep : ∀ y ∈ t, y + 1 ∈ s)
    (hgap : Clearance s) : False := by
  obtain ⟨ε, he, gap⟩ := hgap
  obtain ⟨z, hz, hz'⟩ := closures_meet hd hs ht
  obtain ⟨x, hx, y, hy, hxy⟩ := close_pair hz hz' he
  exact hxy.not_ge (by simpa using gap x hx (y + 1) (hstep y hy))

end

/-! ## Finite digit lists and the five-cycle -/

namespace C5

/-- The possible lists after numbering a spanning five-cycle cyclically. -/
def diag (i : Fin 5) : Finset (Fin 5) := {i, i + 2}

def Walk (v : Six (Fin 5)) : Prop := ∀ i, Disjoint (diag (v i)) (diag (v (i + 1)))

/-- A three-step walk whose endpoints are not disjoint has not reversed direction. -/
private theorem straight : ∀ a b c d : Fin 5, Disjoint (diag a) (diag b) →
    Disjoint (diag b) (diag c) → Disjoint (diag c) (diag d) → ¬Disjoint (diag a) (diag d) →
    c - b = b - a := by decide +kernel

theorem walk_has_disjoint_antipodes {v : Six (Fin 5)} (hw : Walk v) :
    ∃ i, Disjoint (diag (v i)) (diag (v (i + 3))) := by
  by_contra! hn
  let d (i : Site) := v (i + 1) - v i
  have hstep (i : Site) : d (i + 1) = d i := by
    apply straight _ _ _ (v (((i + 1) + 1) + 1)) (hw i) (hw (i + 1)) (hw ((i + 1) + 1))
    simpa [add_assoc] using hn i
  have hd (n : ℕ) : d (n • (1 : Site)) = d 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [succ_nsmul] using (hstep (n • (1 : Site))).trans ih
  have hv (n : ℕ) : v (n • (1 : Site)) = v 0 + n • d 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := sub_eq_iff_eq_add.mp (hd n)
      rw [succ_nsmul, h, ih, succ_nsmul]; abel
  have h6 : v 0 = v 0 + 6 • d 0 := hv 6
  have z : ∀ a k : Fin 5, a = a + 6 • k → k = 0 := by decide
  have h10 := sub_eq_zero.mp (z _ _ h6)
  have he : v 1 = v 0 := h10
  have h := hw 0
  change Disjoint (diag (v 0)) (diag (v 1)) at h
  rw [he, disjoint_self] at h
  exact (by simp [diag] : diag (v 0) ≠ ⊥) h

/-- After deletion of digit `c`, the only usable ordered pairs of adjacent
lists are the two orders of the two end-edges of the remaining path. -/
theorem after_deletion : ∀ c i j : Fin 5, c ∉ diag i → c ∉ diag j → Disjoint (diag i) (diag j) →
    (i = c + 1 ∧ j = c + 2) ∨ (i = c + 2 ∧ j = c + 1) := by decide +kernel

theorem end_disjoint : ∀ c : Fin 5, Disjoint (diag (c + 1)) (diag (c + 2)) := by decide

/-- A regular list of size at most two, not contained in any of the cycle edges. -/
def Admissible (l : Finset (Fin 5)) : Prop :=
  l.Nonempty ∧ l.card ≤ 2 ∧ ∀ i : Fin 5, ¬ l ⊆ {i, i + 1}

instance (l : Finset (Fin 5)) : Decidable (Admissible l) := inferInstanceAs (Decidable (_ ∧ _))

theorem admissible_iff : ∀ l, Admissible l ↔ ∃ i, l = diag i := by decide +kernel

theorem diag_injective : Function.Injective diag := by decide

theorem disjoint_iff : ∀ i j, Disjoint (diag i) (diag j) ↔ j = i + 1 ∨ i = j + 1 := by decide

private def next (a : Fin 5) (s : Bool) : Fin 5 := if s then a + 1 else a - 1

/-- Generate just the `5 * 2^5` five-step paths before testing the last edge. -/
private def path (u : Fin 5 × (Fin 5 → Bool)) : Six (Fin 5) :=
  let a := u.1
  let b := next a (u.2 0)
  let c := next b (u.2 1)
  let d := next c (u.2 2)
  let e := next d (u.2 3)
  ![a, b, c, d, e, next e (u.2 4)]

instance (v : Six (Fin 5)) : Decidable (Walk v) :=
  inferInstanceAs (Decidable (∀ i : Site, Disjoint (diag (v i)) (diag (v (i+1)))))

def walks : Finset (Six (Fin 5)) := (Finset.univ.image path).filter Walk

theorem mem_walks {v : Six (Fin 5)} : v ∈ walks ↔ Walk v := by
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨?_, h⟩⟩
  have move : ∀ a b, Disjoint (diag a) (diag b) → ∃ s, next a s = b := by decide
  choose s hs using fun i ↦ move _ _ (h i)
  refine Finset.mem_image.mpr ⟨⟨v 0, fun i ↦ s i.castSucc⟩, Finset.mem_univ _, ?_⟩
  have h₀ : next (v 0) (s 0) = v 1 := hs 0
  have h₁ : next (v 1) (s 1) = v 2 := hs 1
  have h₂ : next (v 2) (s 2) = v 3 := hs 2
  have h₃ : next (v 3) (s 3) = v 4 := hs 3
  have h₄ : next (v 4) (s 4) = v 5 := hs 4
  funext i
  fin_cases i <;> simp [path, h₀, h₁, h₂, h₃, h₄]

set_option maxRecDepth 10000 in
theorem card_walks : walks.card = 100 := by decide +kernel

/-- There is no C5 rim with the antipodal omitted-digit rule and rectangle
clearance. The hypotheses concern individual lists/rectangles, not limiting
words or a putative partition of the angle space. -/
theorem impossible (R : Rim (Fin 5))
    (adj : ∀ x ∈ R.G, Disjoint (diag (R.tag x)) (diag (R.tag (x + 1))))
    (eliminate : ∀ x ∈ R.G, Disjoint (diag (R.tag x)) (diag (R.tag (x + 3))) →
      ∃ c, ∀ y ∈ R.G, c ∉ diag (R.tag y))
    (clear : ∀ i j, Disjoint (diag i) (diag j) → (R.region i).Nonempty →
      (R.region j).Nonempty → Clearance (R.region i)) : False := by
  obtain ⟨u, hu⟩ := R.dense.nonempty
  have walk : Walk (R.word u) := fun i ↦ by
    rw [← R.word_add u i 1]
    simpa [Rim.word] using adj _ (R.add_nat_mem hu i.val)
  obtain ⟨i, hi⟩ := walk_has_disjoint_antipodes walk
  rw [← R.word_add u i 3] at hi
  obtain ⟨c, hc⟩ := eliminate _ (R.add_nat_mem hu i.val) (by simpa [Rim.word] using hi)
  let p := c + 1
  let q := c + 2
  have hpq : p ≠ q := by dsimp [p, q]; simp
  have ends (x : ℝ) (hx : x ∈ R.G) :
      (R.tag x = p ∧ R.tag (x + 1) = q) ∨ (R.tag x = q ∧ R.tag (x + 1) = p) :=
    after_deletion c _ _ (hc x hx) (hc _ ((R.step_mem _).2 hx)) (adj _ hx)
  have hcover : Dense (R.region p ∪ R.region q) := R.dense.mono fun x hx ↦
    (ends x hx).elim (fun h ↦ Or.inl ⟨hx, h.1⟩) (fun h ↦ Or.inr ⟨hx, h.1⟩)
  have both : (R.region p).Nonempty ∧ (R.region q).Nonempty := by
    rcases ends u hu with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨⟨u, hu, a⟩, ⟨_, (R.step_mem _).2 hu, b⟩⟩
    · exact ⟨⟨_, (R.step_mem _).2 hu, b⟩, ⟨u, hu, a⟩⟩
  apply no_alternation_with_clearance hcover both.1 both.2 _
    (clear p q (end_disjoint c) both.1 both.2)
  rintro y ⟨hy, he⟩
  exact ⟨(R.step_mem _).2 hy, ((ends y hy).resolve_left fun h ↦ hpq (h.1.symm.trans he)).2⟩

end C5

/-! ## The reduced four-cycle wheel -/

namespace C4

/-- A regular list of size at most two, not contained in any of the cycle edges. -/
def Admissible (l : Finset (Fin 5)) : Prop := l.Nonempty ∧ l.card ≤ 2 ∧
  ¬ l ⊆ {0, 1} ∧ ¬ l ⊆ {1, 2} ∧ ¬ l ⊆ {2, 3} ∧ ¬ l ⊆ {3, 0}

instance (l : Finset (Fin 5)) : Decidable (Admissible l) := inferInstanceAs (Decidable (_ ∧ _))

/-- `X` includes the singleton spare as well as two-lists containing it. -/
def classify (l : Finset (Fin 5)) : Letter :=
  if l = {0, 2} then A else if l = {1, 3} then B else X

theorem classify_spec : ∀ l, Admissible l → (classify l = A ↔ l = {0, 2}) ∧
    (classify l = B ↔ l = {1, 3}) ∧ (classify l = X ↔ 4 ∈ l) := by decide +kernel

theorem classify_ne : ∀ l r, Admissible l → Admissible r → Disjoint l r → classify l ≠ classify r := by
  decide +kernel

/-- Reduced C4 hypotheses. The two uniform gaps are supplied by the A/B
rectangle in the two-diagonal case. `antipodal` can itself be deduced from
spare-digit elimination (see `antipodal_of_elimination`). -/
structure Rules (R : Rim Letter) : Prop where
  adjacent : ∀ x ∈ R.G, R.tag x ≠ R.tag (x + 1)
  antipodal : ∀ x ∈ R.G, R.tag x = X ∨ R.tag (x + 3) = X ∨ R.tag x = R.tag (x + 3)
  clearA : Clearance (R.region A)
  clearB : Clearance (R.region B)

/-- An A/B antipodal pair cannot globally eliminate X: the remaining two
letters would alternate despite clearance. -/
theorem antipodal_of_elimination (R : Rim Letter) (adj : ∀ x ∈ R.G, R.tag x ≠ R.tag (x + 1))
    (gap : Clearance (R.region A))
    (elimX : ∀ x ∈ R.G, R.tag x ≠ X → R.tag (x + 3) ≠ X → R.tag x ≠ R.tag (x + 3) →
      ∀ y ∈ R.G, R.tag y ≠ X) (x : ℝ) (hx : x ∈ R.G) :
    R.tag x = X ∨ R.tag (x + 3) = X ∨ R.tag x = R.tag (x + 3) := by
  by_contra! h
  have noX := elimX x hx h.1 h.2.1 h.2.2
  have letters (y : ℝ) (hy : y ∈ R.G) : R.tag y = A ∨ R.tag y = B := by
    cases he : R.tag y <;> simp_all
  have other (y : ℝ) (hy : y ∈ R.G) (a : Letter) (hya : R.tag y = a) : R.tag (y + 1) ≠ a :=
    fun he ↦ (adj y hy) (hya.trans he.symm)
  have stepA {y : ℝ} (hy : y ∈ R.region B) : y + 1 ∈ R.region A :=
    ⟨(R.step_mem _).2 hy.1, (letters _ ((R.step_mem _).2 hy.1)).resolve_right (other _ hy.1 _ hy.2)⟩
  have stepB {y : ℝ} (hy : y ∈ R.region A) : y + 1 ∈ R.region B :=
    ⟨(R.step_mem _).2 hy.1, (letters _ ((R.step_mem _).2 hy.1)).resolve_left (other _ hy.1 _ hy.2)⟩
  have hcover : R.G ⊆ R.region A ∪ R.region B := fun y hy ↦
    (letters y hy).elim (fun e ↦ Or.inl ⟨hy, e⟩) (fun e ↦ Or.inr ⟨hy, e⟩)
  have ha : (R.region A).Nonempty := (hcover hx).elim (fun e ↦ ⟨_, e⟩) (fun e ↦ ⟨_, stepA e⟩)
  obtain ⟨a, ha⟩ := ha
  exact no_alternation_with_clearance (R.dense.mono hcover) ⟨a, ha⟩ ⟨_, stepB ha⟩ (fun _ ↦ stepA) gap

variable {R : Rim Letter}

theorem Rules.valid (H : Rules R) {x : ℝ} (hx : x ∈ R.G) : Valid (R.word x) := by
  constructor
  · intro i
    rw [← R.word_add x i 1]
    simpa [Rim.word] using H.adjacent _ (R.add_nat_mem hx i.val)
  · intro i
    rw [← R.word_add x i 3]
    simpa [Rim.word] using H.antipodal _ (R.add_nat_mem hx i.val)

/-- Clearance on individual letters implies a single neighborhood size for
compatibility of *whole wheels*, also across the wrap from site 5 to site 0. -/
theorem Rules.close_compatible (H : Rules R) : ∃ ε : ℝ, 0 < ε ∧
    ∀ x ∈ R.G, ∀ y ∈ R.G, dist x y < ε → Compatible (R.word x) (R.word y) := by
  obtain ⟨a, ha, hA⟩ := H.clearA
  obtain ⟨b, hb, hB⟩ := H.clearB
  have gap (c : Letter) (hc : c ≠ X) (x : ℝ) (hx : x ∈ R.region c) (y : ℝ) (hy : y ∈ R.region c) :
      min a b ≤ dist (x + 1) y := by
    cases c with
    | A => exact (min_le_left ..).trans (hA _ hx _ hy)
    | B => exact (min_le_right ..).trans (hB _ hx _ hy)
    | X => exact (hc rfl).elim
  have ban (x : ℝ) (hx : x ∈ R.G) (y : ℝ) (hy : y ∈ R.G) (hxy : dist x y < min a b)
      (i : Site) (hi : R.word x i ≠ X) : R.word x i ≠ R.word y (i + 1) := by
    intro he
    have e : R.tag ((y + i.val) + 1) = R.word x i := by
      simpa [Rim.word] using (R.word_add y i 1).trans he.symm
    have h := gap _ hi (x + i.val) ⟨R.add_nat_mem hx i.val, rfl⟩ ((y + i.val) + 1)
      ⟨(R.step_mem _).2 (R.add_nat_mem hy i.val), e⟩
    exact hxy.not_ge (by simpa using h)
  exact ⟨_, lt_min ha hb, fun x hx y hy hxy i ↦
    ⟨ban _ hx _ hy hxy i, ban _ hy _ hx (dist_comm x y ▸ hxy) i⟩⟩

end C4

namespace Rim
variable {α : Type*} (R : Rim α)

/-- A union of fibers, only over regular angles. -/
def whereWord (P : Six α → Prop) : Set ℝ := {x | x ∈ R.G ∧ P (R.word x)}

theorem whereWord_eq (P : Six α → Prop) :
    R.whereWord P = ⋃ v : {v // P v}, R.fiber v := by
  ext x
  exact ⟨fun ⟨hx, hp⟩ ↦ mem_iUnion.mpr ⟨⟨R.word x, hp⟩, hx, rfl⟩,
    fun h ↦ by obtain ⟨⟨_, hp⟩, hx, he⟩ := mem_iUnion.mp h; exact ⟨hx, he ▸ hp⟩⟩

theorem isOpen_whereWord (P : Six α → Prop) : IsOpen (R.whereWord P) := by
  rw [R.whereWord_eq]; exact isOpen_iUnion fun v ↦ R.isOpen_fiber _

/-- Closure of a finite union is the union of the fiber closures. No regularity at the
limiting point and no evaluation of its purported limiting word are required. -/
theorem limiting_word [Finite α] (P : Six α → Prop) {z : ℝ} (hz : z ∈ closure (R.whereWord P)) :
    ∃ v, P v ∧ z ∈ closure (R.fiber v) := by
  rw [R.whereWord_eq, closure_iUnion_of_finite, mem_iUnion] at hz
  obtain ⟨⟨v, hv⟩, hz⟩ := hz
  exact ⟨v, hv, hz⟩

end Rim

namespace C4
variable {R : Rim Letter}

/-- An isolated word cannot occur on the dense regular set: the next wheel is
a different word, and the two nonempty sides cannot have a uniform gap. -/
theorem Rules.no_doubleX (H : Rules R) {x : ℝ} (hx : x ∈ R.G) : ¬ DoubleX (R.word x) := by
  intro hd
  let v := R.word x
  let t := R.whereWord (· ≠ v)
  have hne : R.word (x + 1) ≠ v := by
    rw [R.word_turn]
    intro h
    exact (H.valid hx).1 0 (congrFun h 0).symm
  have hcover : R.G ⊆ R.fiber v ∪ t := by
    intro y hy
    by_cases he : R.word y = v
    · exact Or.inl ⟨hy, he⟩
    · exact Or.inr ⟨hy, he⟩
  obtain ⟨z, hz, hz'⟩ := closures_meet (R.dense.mono hcover) ⟨x, hx, rfl⟩
    ⟨x + 1, (R.step_mem x).2 hx, hne⟩
  obtain ⟨ε, he, hcomp⟩ := H.close_compatible
  obtain ⟨a, ⟨ha, e⟩, b, ⟨hb, ne⟩, hab⟩ := close_pair hz hz' he
  have comp := hcomp a ha b hb hab
  rw [e] at comp
  exact ne (doubleX_isolated v (mem_words.mpr (H.valid hx)) hd _ (mem_words.mpr (H.valid hb)) comp)

/-- Both parity regions occur, interchanged by the 60° shift, so their closures
meet. Choose one *fixed* word on each side and use the uniform gap there. -/
theorem Rules.parity_contact (H : Rules R) : ∃ z v w,
    z ∈ closure (R.fiber v) ∧ z ∈ closure (R.fiber w) ∧ Flip v w := by
  let E (p : Fin 2) := R.whereWord (XParity · p)
  have cover : R.G ⊆ E 0 ∪ E 1 := by
    intro x hx
    exact (parity_of_not_doubleX _ (mem_words.mpr (H.valid hx)) (H.no_doubleX hx)).elim
      (fun e ↦ Or.inl ⟨hx, e⟩) (fun e ↦ Or.inr ⟨hx, e⟩)
  have step {x : ℝ} {p : Fin 2} (hx : x ∈ E p) : x + 1 ∈ E (p + 1) :=
    ⟨(R.step_mem x).2 hx.1, R.word_turn x ▸
      shift_flips_parity _ (mem_words.mpr (H.valid hx.1)) p hx.2⟩
  obtain ⟨x, hx⟩ := R.dense.nonempty
  have both : (E 0).Nonempty ∧ (E 1).Nonempty := by
    rcases cover hx with h | h
    · exact ⟨⟨x, h⟩, ⟨_, step h⟩⟩
    · exact ⟨⟨_, step h⟩, ⟨x, h⟩⟩
  obtain ⟨z, hz, hz'⟩ := closures_meet (R.dense.mono cover) both.1 both.2
  obtain ⟨v, hp, hv⟩ := R.limiting_word _ hz
  obtain ⟨w, hq, hw⟩ := R.limiting_word _ hz'
  obtain ⟨ε, he, comp⟩ := H.close_compatible
  obtain ⟨a, ⟨ha, rfl⟩, b, ⟨hb, rfl⟩, hab⟩ := close_pair hv hw he
  exact ⟨z, _, _, hv, hw, (compatible_parity_change _ (mem_words.mpr (H.valid ha)) _
    (mem_words.mpr (H.valid hb))).mp ⟨hp, hq, comp _ ha _ hb hab⟩⟩

end C4

/-! ## Projective closure points and the cone interface -/

namespace C4

noncomputable section

/-- Unoriented lines: directions modulo a half-turn. -/
abbrev Axis := AddCircle (3 : ℝ)

def project (x : ℝ) : Axis := x

/-- The two orders of a diagonal/spare antipodal pair. -/
def Cross (a u v : Letter) : Prop := (u = a ∧ v = X) ∨ (u = X ∧ v = a)

instance (a u v : Letter) : Decidable (Cross a u v) := inferInstanceAs (Decidable (_ ∨ _))

theorem cross_swap (a u v : Letter) : Cross a u v ↔ Cross a v u := by unfold Cross; tauto

/-- The oriented lift of the set of lines with an `a/X` pair at their ends. -/
def angular (R : Rim Letter) (a : Letter) : Set ℝ :=
  {x | x ∈ R.G ∧ Cross a (R.tag x) (R.tag (x + 3))}

theorem isOpen_angular (R : Rim Letter) (a : Letter) : IsOpen (angular R a) := by
  simpa [angular, Rim.whereWord, Rim.word] using R.isOpen_whereWord (fun v ↦ Cross a (v 0) (v 3))

private theorem angular_periodic (R : Rim Letter) (a : Letter) :
    Function.Periodic (fun x ↦ x ∈ angular R a) 3 := by
  intro x
  apply propext
  change (x + 3 ∈ R.G ∧ Cross a (R.tag (x + 3)) (R.tag ((x + 3) + 3))) ↔ _
  have h3 : x + 3 ∈ R.G ↔ x ∈ R.G := by
    rw [show x + 3 = x + 1 + 1 + 1 by ring, R.step_mem, R.step_mem, R.step_mem]
  rw [h3, show (x + 3) + 3 = x + 6 by ring, R.periodic, cross_swap]
  rfl

/-- The actual projective sets `V_A`, `V_B`, not six unrelated formal points. -/
def axes (R : Rim Letter) (a : Letter) : Set Axis := {l | (angular_periodic R a).lift l}

@[simp] theorem project_mem_axes (R : Rim Letter) (a : Letter) (x : ℝ) :
    project x ∈ axes R a ↔ x ∈ angular R a := Iff.rfl

theorem isOpen_axes (R : Rim Letter) (a : Letter) : IsOpen (axes R a) :=
  (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (3 : ℝ))).isOpen_preimage.mp
    (isOpen_angular R a)

theorem disjoint_axes (R : Rim Letter) : Disjoint (axes R A) (axes R B) := by
  apply Set.disjoint_left.mpr
  intro l ha hb
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective l
  have h : ∀ u v, Cross A u v → ¬ Cross B u v := by decide
  exact h _ _ (show x ∈ angular R A from ha).2 (show x ∈ angular R B from hb).2

/-- Taking a site and projecting to its axis is continuous, even at angles
outside `G`. Push the *closed fiber limit*, not the letter at the limit. -/
theorem limiting_axis (R : Rim Letter) {a : Letter} {z : ℝ} {v : Word} (i : Site)
    (hz : z ∈ closure (R.fiber v)) (hp : Cross a (v i) (v (i + 3))) :
    project (z + i.val) ∈ closure (axes R a) := by
  have h : MapsTo (fun x : ℝ ↦ project (x + i.val)) (R.fiber v) (axes R a) := by
    rintro x ⟨hx, rfl⟩
    rw [← R.word_add x i 3] at hp
    exact ⟨R.add_nat_mem hx i.val, by simpa [Rim.word] using hp⟩
  exact h.closure (QuotientAddGroup.continuous_mk.comp (continuous_id.add continuous_const)) hz

private theorem alt_cross : ∀ a i, Cross a (alt X a i) (alt X a (i + 3)) ∧
    Cross a (alt a X i) (alt a X (i + 3)) := by decide

/-- Every axis of one and the same limiting wheel belongs simultaneously to both
closures. In the two flip cases the A-word may be on *either* side. -/
theorem Rules.common_axes {R : Rim Letter} (H : Rules R) : ∃ z : ℝ, ∀ i : Site,
    project (z + i.val) ∈ closure (axes R A) ∩ closure (axes R B) := by
  obtain ⟨z, v, w, hv, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := H.parity_contact
  · exact ⟨z, fun i ↦ ⟨limiting_axis R i hv (alt_cross A i).1,
      limiting_axis R i hw (alt_cross B i).2⟩⟩
  · exact ⟨z, fun i ↦ ⟨limiting_axis R i hw (alt_cross A i).2,
      limiting_axis R i hv (alt_cross B i).1⟩⟩

private theorem dist_project_step (x : ℝ) : dist (project x) (project (x + 1)) = 1 := by
  rw [dist_comm, dist_eq_norm, project, project, ← AddCircle.coe_sub]
  simp only [add_sub_cancel_left]
  have h := (AddCircle.norm_coe_eq_abs_iff 3 (x := 1) (by norm_num)).mpr (by norm_num)
  simpa using h

/-- Representatives `z,z+1,z+2` in the projective circle of circumference `3`.
Each pair has distance exactly one (i.e. projective angular separation π/3). -/
def axisAt (z : ℝ) (i : Fin 3) : Axis := project (z + i.val)

theorem axisAt_dist (z : ℝ) {i j : Fin 3} (hij : i ≠ j) : dist (axisAt z i) (axisAt z j) = 1 := by
  have h01 := dist_project_step z
  have h12 : dist (project (z + 1)) (project (z + 2)) = 1 := by
    simpa only [show z + 1 + 1 = z + 2 by ring] using dist_project_step (z + 1)
  have h20 : dist (project (z + 2)) (project z) = 1 := by
    have h := dist_project_step (z + 2)
    rw [show z + 2 + 1 = z + 3 by ring, show project (z + 3) = project z from AddCircle.coe_add_period _ _] at h
    exact h
  fin_cases i <;> fin_cases j <;> simp_all [axisAt, dist_comm (project (z + 2)) (project (z + 1)),
    dist_comm (project (z + 1)) (project z), dist_comm (project z) (project (z + 2))]

theorem axisAt_injective (z : ℝ) : Function.Injective (axisAt z) := by
  intro i j e
  by_contra h
  simpa [e] using axisAt_dist z h

/-- A separated triple of *common* closure points of disjoint open projective
sets, with no assumption about the shape or number of their components. -/
theorem Rules.separated_triple {R : Rim Letter} (H : Rules R) : ∃ z : ℝ,
    (∀ i, axisAt z i ∈ closure (axes R A) ∩ closure (axes R B)) ∧
    ∀ i j, i ≠ j → dist (axisAt z i) (axisAt z j) = 1 := by
  obtain ⟨z, hz⟩ := H.common_axes
  exact ⟨z, fun i ↦ hz (i.castLE (by decide)), fun _ _ ↦ axisAt_dist z⟩

end

noncomputable section

/-- At most two common closure points (works also for possibly infinite sets,
without the convention that the `ncard` of an infinite set is zero). -/
def NoThree (U V : Set Axis) : Prop :=
  ¬ ∃ f : Fin 3 → Axis, Function.Injective f ∧ ∀ i, f i ∈ closure U ∩ closure V

theorem impossible_of_noThree {R : Rim Letter} (H : Rules R) (cones : NoThree (axes R A) (axes R B)) :
    False := by
  obtain ⟨z, hz, _⟩ := H.separated_triple
  exact cones ⟨axisAt z, axisAt_injective z, hz⟩

/-- Four points alternating in strict cyclic order within one projective turn. -/
def Interlaces (U V : Set Axis) : Prop := ∃ a b c d : ℝ,
  a < b ∧ b < c ∧ c < d ∧ d < a + 3 ∧ project a ∈ U ∧ project b ∈ V ∧ project c ∈ U ∧ project d ∈ V

theorem Interlaces.symm {U V : Set Axis} (h : Interlaces U V) : Interlaces V U := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,hda,ha,hb,hc,hd⟩ := h
  exact ⟨b, c, d, a + 3, hbc, hcd, hda, by linarith, hb, hc, hd,
    (show project (a + 3) = project a from AddCircle.coe_add_period _ _) ▸ ha⟩

private theorem lift_near {U : Set Axis} {x : ℝ} (hx : project x ∈ closure U) :
    ∃ y ∈ Ioo (x - 1/4) (x + 1/4), project y ∈ U := by
  let I := Ioo (x - 1/4) (x + 1/4)
  have ho : IsOpen (project '' I) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hmem : project x ∈ project '' I := ⟨x, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hu⟩ := mem_closure_iff_nhds.mp hx _ (ho.mem_nhds hmem)
  exact ⟨y, hy, hu⟩

/-- On each of three ordered short intervals there are points of both colors.
Two of the three pairs have the same order, giving interlacing. -/
theorem interlaces_of_separated_triple {U V : Set Axis} (hdis : Disjoint U V) (z : ℝ)
    (hz : ∀ i, axisAt z i ∈ closure U ∩ closure V) : Interlaces U V := by
  let I (i : Fin 3) := Ioo (z + i.val - 1/4) (z + i.val + 1/4)
  choose a ha using fun i ↦ (lift_near (hz i).1 : ∃ y, y ∈ I i ∧ project y ∈ U)
  choose b hb using fun i ↦ (lift_near (hz i).2 : ∃ y, y ∈ I i ∧ project y ∈ V)
  have distinct (i : Fin 3) : a i ≠ b i := fun he ↦
    Set.disjoint_left.mp hdis ((ha i).2) (he ▸ (hb i).2)
  have build {S T : Set Axis} {u v : Fin 3 → ℝ}
      (hu : ∀ i, u i ∈ I i ∧ project (u i) ∈ S) (hv : ∀ i, v i ∈ I i ∧ project (v i) ∈ T)
      {i j : Fin 3} (hij : i < j) (hi : u i < v i) (hj : u j < v j) : Interlaces S T := by
    have hgap : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hj2 : (j.val : ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have vi := (hv i).1.2; have uj := (hu j).1.1
    have vj := (hv j).1.2; have ui := (hu i).1.1
    exact ⟨u i, v i, u j, v j, hi, by linarith, hj, by linarith,
      (hu i).2, (hv i).2, (hu j).2, (hv j).2⟩
  have pigeon : ∀ f : Fin 3 → Bool, ∃ i j, i < j ∧ f i = f j := by decide
  obtain ⟨i, j, hij, e⟩ := pigeon (fun i ↦ decide (a i < b i))
  have e' : a i < b i ↔ a j < b j := by simpa using e
  by_cases hi : a i < b i
  · exact build ha hb hij hi (e'.mp hi)
  · exact (build hb ha hij (lt_of_le_of_ne (not_lt.mp hi) (distinct i).symm)
      (lt_of_le_of_ne (not_lt.mp (hi ∘ e'.mpr)) (distinct j).symm)).symm

/-- Cone separation may instead be provided in its original cyclic-order form. -/
theorem impossible_of_noInterlacing {R : Rim Letter} (H : Rules R)
    (cones : ¬ Interlaces (axes R A) (axes R B)) : False := by
  obtain ⟨z, hz, _⟩ := H.separated_triple
  exact cones (interlaces_of_separated_triple (disjoint_axes R) z hz)

end

end C4

/-! ## Conversion of a geometric chord gap -/

noncomputable section

/-- Unit vector at a lifted angle, in the same sixth-turn units as `Rim`. -/
def ray (x : ℝ) : ℂ := Complex.exp ((x * (Real.pi / 3) : ℝ) * Complex.I)

theorem ray_add (x y : ℝ) : ray (x + y) = ray x * ray y := by
  simp [ray, add_mul, Complex.exp_add]

@[simp] theorem norm_ray (x : ℝ) : ‖ray x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] theorem ray_three : ray 3 = -1 := by
  unfold ray
  rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring, Complex.exp_pi_mul_I]

private theorem sq_chord (t : ℝ) : ‖1 - ray t‖ ^ 2 = 2 - 2 * (ray t).re := by
  have h := Complex.sq_norm (ray t)
  rw [norm_ray, one_pow, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]; nlinarith

/-- A chord-length clearance as in the rectangle lemma gives precisely the
uniform real-angle clearance used above. This implication is local at `1` in
the difference coordinate, hence uniform in both parent angles. -/
theorem clearance_of_chord_gap (s : Set ℝ) (gap : ∃ η : ℝ, 0 < η ∧
    ∀ x ∈ s, ∀ y ∈ s, η ≤ |dist (ray x) (ray y) - 1|) : Clearance s := by
  have hc : Continuous ray := by unfold ray; fun_prop
  have h₁ : dist (1 : ℂ) (ray 1) = 1 := by
    have h : ‖1 - ray 1‖ ^ 2 = 1 := by
      rw [sq_chord, ray, Complex.exp_ofReal_mul_I_re, one_mul, Real.cos_pi_div_three]; norm_num
    rw [dist_eq_norm]; nlinarith [norm_nonneg (1 - ray 1)]
  obtain ⟨η, hη, hgap⟩ := gap
  have cont : Continuous (fun t : ℝ ↦ dist (1 : ℂ) (ray t)) := continuous_const.dist hc
  obtain ⟨ε, he, hε⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 1)) η hη
  refine ⟨ε, he, fun x hx y hy ↦ le_of_not_gt fun h ↦ ?_⟩
  have heq : dist (ray x) (ray y) = dist 1 (ray (y-x)) := by
    rw [show ray y = ray x * ray (y-x) by rw [← ray_add]; congr 1; ring]
    rw [dist_eq_norm, dist_eq_norm, ← mul_one_sub, norm_mul, norm_ray, one_mul]
  have hclose : dist (y-x) 1 < ε := by
    rw [dist_comm] at h; simpa [Real.dist_eq, sub_sub, add_comm x] using h
  have h' := hε hclose
  rw [h₁, Real.dist_eq, ← heq] at h'
  exact h'.not_ge (hgap _ hx _ hy)

end

/-! ## The one-diagonal reduction and the full angular implication -/

namespace C4

noncomputable section

/-- In the one-diagonal case the only letters are `a` and the spare. -/
def Binary (R : Rim Letter) (a : Letter) : Prop := ∀ x ∈ R.G, R.tag x = a ∨ R.tag x = X

variable {R : Rim Letter} {a : Letter}

private theorem binary_step (binary : Binary R a) (adj : ∀ x ∈ R.G, R.tag x ≠ R.tag (x + 1))
    {x : ℝ} (hx : x ∈ R.G) : R.tag (x + 1) = a ↔ R.tag x ≠ a := by
  have h₁ := binary x hx
  have h₂ := binary _ ((R.step_mem x).2 hx)
  have h₃ := adj x hx
  grind

private theorem binary_nonempty (binary : Binary R a) (adj : ∀ x ∈ R.G, R.tag x ≠ R.tag (x + 1)) :
    (R.region a).Nonempty ∧ (R.region X).Nonempty := by
  obtain ⟨x, hx⟩ := R.dense.nonempty
  have hy := (R.step_mem x).2 hx
  have h₁ := binary x hx; have h₂ := binary _ hy; have h₃ := adj x hx
  rcases h₁ with h | h
  · exact ⟨⟨_, hx, h⟩, ⟨_, hy, h₂.resolve_left (fun e ↦ h₃ (h.trans e.symm))⟩⟩
  · exact ⟨⟨_, hy, h₂.resolve_right (fun e ↦ h₃ (h.trans e.symm))⟩, ⟨_, hx, h⟩⟩

theorem binary_shifts (binary : Binary R a) (adj : ∀ x ∈ R.G, R.tag x ≠ R.tag (x + 1))
    {x : ℝ} (hx : x ∈ R.region a) : x + 2 ∈ R.region a ∧ x + 3 ∈ R.region X := by
  have h1 := (R.step_mem x).2 hx.1
  have e1 : R.tag (x+1) ≠ a := fun e ↦ (binary_step binary adj hx.1).mp e hx.2
  have e2 := (binary_step binary adj h1).mpr e1
  have h2 := (R.step_mem _).2 h1
  have h3 := (R.step_mem _).2 h2
  have e3 := (binary _ h3).resolve_left (fun e ↦ (binary_step binary adj h2).mp e e2)
  exact ⟨by rw [show x+2 = x+1+1 by ring]; exact ⟨h2, e2⟩,
    by rw [show x+3 = x+1+1+1 by ring]; exact ⟨h3, e3⟩⟩

/-- Any irrational turn has an `a`--`a` pair on a binary rim. Otherwise it
would flip the bit, also forbidding X--X via the 60° shift. Work on the dense
intersection of the regular translates, not on an orbit through a singular angle. -/
theorem binary_recurrence (ha : a ≠ X) (binary : Binary R a)
    (adj : ∀ x ∈ R.G, R.tag x ≠ R.tag (x + 1)) (t : ℝ) (irr : Irrational (2*t/6)) :
    ∃ x ∈ R.region a, x + t ∈ R.region a := by
  by_contra! ban
  have flip (x : ℝ) (hx : x ∈ R.G) (ht : x + t ∈ R.G) : R.tag (x + t) = a ↔ R.tag x ≠ a := by
    refine ⟨fun e h ↦ ban x ⟨hx, h⟩ ⟨ht, e⟩, fun h ↦ ?_⟩
    by_contra e
    apply ban (x + 1) ⟨(R.step_mem _).2 hx, (binary_step binary adj hx).mpr h⟩
    rw [show x + 1 + t = x + t + 1 by ring]
    exact ⟨(R.step_mem _).2 ht, (binary_step binary adj ht).mpr e⟩
  let U (n : ℤ) : Set ℝ := (fun x : ℝ ↦ x + n*t) ⁻¹' R.G
  have D : Dense (⋂ n, U n) := dense_iInter_of_isOpen
    (fun n ↦ R.isOpen_G.preimage (continuous_id.add continuous_const))
    (fun n ↦ R.dense.preimage (isOpenMap_add_right _))
  obtain ⟨x, hxa, hall⟩ := D.inter_open_nonempty _ (R.isOpen_region a) (binary_nonempty binary adj).1
  have reg (n : ℤ) : x + n*t ∈ R.G := mem_iInter.mp hall n
  let f (n : ℤ) := R.tag (x + n*t) = a
  have next (n : ℤ) : f (n + 1) ↔ ¬ f n := by
    have e : x + ((n+1 : ℤ) : ℝ)*t = x + n*t + t := by push_cast; ring
    simpa only [f, e] using flip _ (reg n) (e ▸ reg (n+1))
  have per : Function.Periodic f 2 := by
    intro n; apply propext
    rw [show n + 2 = n + 1 + 1 by ring, next, next, not_not]
  have even (n : ℤ) : f (n * 2) := by
    have e := per.zsmul n 0
    simpa [zsmul_eq_mul] using (e ▸ (show f 0 by simpa [f] using hxa.2) : f (0 + n • 2))
  let q (s : ℝ) := (s : AddCircle (6 : ℝ))
  have O : IsOpen ((fun y ↦ q (y - x)) '' R.region X) :=
    (QuotientAddGroup.isOpenMap_coe.comp (isOpenMap_sub_right x)) _ (R.isOpen_region X)
  obtain ⟨n, y, hy, eq⟩ := (AddCircle.denseRange_zsmul_coe_iff.mpr irr).exists_mem_open O
    ((binary_nonempty binary adj).2.image _)
  have eq' : q y = q (x + ((n*2 : ℤ) : ℝ)*t) := by
    change q (y - x) = n • q (2*t) at eq
    rw [← AddCircle.coe_zsmul] at eq
    have en : n • (2*t) = ((n*2 : ℤ) : ℝ)*t := by simp [zsmul_eq_mul, mul_assoc]
    dsimp only [q] at eq ⊢
    rw [en, AddCircle.coe_sub] at eq
    exact (sub_eq_iff_eq_add.mp eq).trans (add_comm ..)
  have same : R.tag y = R.tag (x + ((n*2 : ℤ) : ℝ)*t) := congrArg R.periodic.lift eq'
  exact ha ((even n).symm.trans (same.symm.trans hy.2))

/-- The special turn from a chord of length `1 / √3`, measured in sixth-turns. -/
def tilt : ℝ := 3 * Real.arccos (5/6) / Real.pi

theorem tilt_irrational : Irrational (2*tilt/6) := by
  rw [show 2*tilt/6 = Real.arccos (5/6) / Real.pi by unfold tilt; ring]
  rintro ⟨r, hr⟩
  have ht : Real.arccos (5/6) = r * Real.pi := (div_eq_iff Real.pi_ne_zero).mp hr.symm
  have hc := Real.cos_arccos (x := 5/6) (by norm_num) (by norm_num)
  have h := niven ⟨r, ht⟩ ⟨5/6, by norm_num [hc]⟩
  norm_num [hc] at h

end

noncomputable section

private theorem ray_tilt_re : (ray tilt).re = 5/6 := by
  rw [ray, Complex.exp_ofReal_mul_I_re,
    show tilt * (Real.pi / 3) = Real.arccos (5/6) by unfold tilt; field_simp]
  exact Real.cos_arccos (by norm_num) (by norm_num)

private def vertex (u : ℝ) : ℂ := ray u * (1 - ray tilt)

private theorem vertex_edge (u : ℝ) : dist (vertex u) (vertex (u + 2)) = 1 := by
  have h₂ : (ray 2).re = -(1/2) := by
    rw [ray, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, Real.cos_pi_div_three]; norm_num
  rw [dist_eq_norm, vertex, vertex, ← sub_mul, ray_add, ← mul_one_sub, norm_mul, norm_mul,
    norm_ray, one_mul]
  have e : (‖1 - ray 2‖ * ‖1 - ray tilt‖)^2 = 1 := by
    rw [mul_pow, sq_chord, sq_chord, h₂, ray_tilt_re]; norm_num
  nlinarith [mul_nonneg (norm_nonneg (1 - ray 2)) (norm_nonneg (1 - ray tilt))]

/-- Only sums with nonparallel parents are constrained by the plane argument. -/
def sums (R : Rim Letter) (a : Letter) : Set ℂ := {z | ∃ p ∈ R.region a, ∃ q ∈ R.region X,
  ray p ≠ ray q ∧ ray p ≠ -ray q ∧ z = ray p + ray q}

def TwoColorable (S : Set ℂ) : Prop :=
  ∃ c : ℂ → Bool, ∀ u ∈ S, ∀ v ∈ S, dist u v = 1 → c u ≠ c v

/-- The three rotated differences `p - hp` have pairwise unit distance and
belong to the *nondegenerate* two-parent rectangle. Hence one diagonal is not enough. -/
theorem binary_impossible {R : Rim Letter} {a : Letter} (ha : a ≠ X) (binary : Binary R a)
    (adj : ∀ x ∈ R.G, R.tag x ≠ R.tag (x + 1)) (two : TwoColorable (sums R a)) : False := by
  obtain ⟨x, hx, ht⟩ := binary_recurrence ha binary adj tilt tilt_irrational
  let P (u : ℝ) := u ∈ R.region a ∧ u + tilt ∈ R.region a
  have shift (u : ℝ) (h : P u) : P (u + 2) :=
    ⟨(binary_shifts binary adj h.1).1, by
      rw [add_right_comm u]; exact (binary_shifts binary adj h.2).1⟩
  have mem (u : ℝ) (h : P u) : vertex u ∈ sums R a := by
    have hn : ray u ≠ 0 := by intro e; simpa [e] using norm_ray u
    have htne : ray tilt ≠ (1 : ℂ) ∧ ray tilt ≠ -1 := by
      constructor <;> intro e <;> have h := ray_tilt_re <;> norm_num [e] at h
    have eq : ray (u + tilt + 3) = -(ray u * ray tilt) := by simp [ray_add]
    refine ⟨u, h.1, _, (binary_shifts binary adj h.2).2, ?_, ?_, ?_⟩
    · rw [eq]; intro e
      exact htne.2 (mul_left_cancel₀ hn (by simpa using congrArg Neg.neg e.symm))
    · rw [eq, neg_neg]; intro e
      exact htne.1 (mul_left_cancel₀ hn (by simpa using e.symm))
    · rw [eq, vertex]; ring
  have p : P x := ⟨hx, ht⟩
  obtain ⟨c, hc⟩ := two
  have triangle (u : ℝ) (h : P u) := hc _ (mem _ h) _ (mem _ (shift _ h)) (vertex_edge u)
  have e₁ := triangle _ p
  have e₂ := triangle _ (shift _ p)
  have e₃ := triangle _ (shift _ (shift _ p))
  have period : vertex (x + 2 + 2 + 2) = vertex x := by
    rw [show x + 2 + 2 + 2 = x + 3 + 3 by ring]; simp [vertex, ray_add]
  rw [period] at e₃
  have no₂ : ∀ a b d : Bool, a ≠ b → b ≠ d → d ≠ a → False := by decide
  exact no₂ _ _ _ e₁ e₂ e₃

/-- Consequently the A/B rectangle really has two nonempty open factors. -/
theorem both_diagonals (R : Rim Letter) (adj : ∀ x ∈ R.G, R.tag x ≠ R.tag (x+1))
    (two : ∀ a, a ≠ X → TwoColorable (sums R a)) :
    (R.region A).Nonempty ∧ (R.region B).Nonempty := by
  constructor <;> by_contra h
  · apply binary_impossible (R := R) (a := B) (by decide) _ adj (two B (by decide))
    intro x hx; cases e : R.tag x with
    | A => exact (h ⟨x, hx, e⟩).elim
    | B => exact Or.inl rfl
    | X => exact Or.inr rfl
  · apply binary_impossible (R := R) (a := A) (by decide) _ adj (two A (by decide))
    intro x hx; cases e : R.tag x with
    | B => exact (h ⟨x, hx, e⟩).elim
    | A => exact Or.inl rfl
    | X => exact Or.inr rfl

/-- Full angular C4 implication. The inputs from the plane are disjointness of
neighbors, two-colorability on each diagonal/spare rectangle, the gap on a
nonempty A/B rectangle, the antipodal cone omission, and cone noninterlacing.
There is no assumption that both diagonals occur or that antipodal words fit. -/
theorem impossible (R : Rim Letter) (adj : ∀ x ∈ R.G, R.tag x ≠ R.tag (x+1))
    (two : ∀ a, a ≠ X → TwoColorable (sums R a))
    (rectangle : (R.region A).Nonempty → (R.region B).Nonempty →
      Clearance (R.region A) ∧ Clearance (R.region B))
    (elimX : ∀ x ∈ R.G, R.tag x ≠ X → R.tag (x+3) ≠ X → R.tag x ≠ R.tag (x+3) →
      ∀ y ∈ R.G, R.tag y ≠ X)
    (cones : ¬ Interlaces (axes R A) (axes R B)) : False := by
  have both := both_diagonals R adj two
  have gap := rectangle both.1 both.2
  exact impossible_of_noInterlacing ⟨adj, antipodal_of_elimination R adj gap.1 elimX, gap.1, gap.2⟩ cones

end

end C4
end HNCat.Wheel
