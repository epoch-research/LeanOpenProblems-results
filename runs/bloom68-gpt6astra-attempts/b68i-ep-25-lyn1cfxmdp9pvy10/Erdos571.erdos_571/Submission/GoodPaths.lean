import Submission.PathCounting
import Submission.FinitePacking
import Submission.WeightedSelection
import Submission.LevelledTree

/-!
# Good paths and the heavy-path alternative

Thresholds are supplied as a function `f : ℕ → ℕ`. Length zero and length one
paths are good. At larger lengths goodness is defined by well-founded recursion:
all proper positive contiguous subpaths are good, and at most `f l` admissible
paths have the same ordered endpoints. No monotonicity of the thresholds is
built into the definition.

## Public interfaces

* `Good.subpath`, `Admissible.subpath`, `good_congr_endpoints`, and the reversal
  equivalences give the structural API.
* `GoodPaths.card_admissible_internal_le` bounds fixed-endpoint congestion by
  `(l - 1) * F^2`; the `priorMax` variant chooses `F` automatically.
* `GoodPaths.heavyPair_disjoint_paths` gives more than `R` internally disjoint
  alternatives when `R * (l - 1)^2 * F^2 ≤ f l`. `heavyPair_avoids` proves the
  sharper direct avoidance bound with just one factor `l - 1`.
* `GoodPaths.heavy_concentration` proves the whole counting/selection argument
  of §4, producing `HeavyConfiguration` from `η * n * δ^l` heavy paths.
* `GoodPaths.TargetForcing` is an explicit scaffold parameter, independent of
  `f`. `configuration_forces_target` and `heavy_scarcity_of_forcing` use it;
  this module neither imports nor postulates an anchored-scaffold theorem.

Writing `W = Fintype.card T`, the concentration hypotheses are
`D ≤ Kδ`, `2M ≤ τδ`, `0 < τ ≤ 1`, and

* `τ K^l ≤ η/(2F)`;
* `[(M+1)(l+1) + l(W-1)] K^l < (τ/2)^M f_l η/(2F)`.

`standard_pruning_parameter` verifies the choice `τ = η/(2 K^l F)` for
`0 < η ≤ 1`, `K ≥ 1`, and `F ≥ 1`. Thus the new threshold depends only on
fixed parameters and earlier thresholds, not on the graph order or degrees.
The tree may be any prescribed `LevelledTree`; if all its rooted leaves are at
depth `l`, the final-level conclusions apply to all its leaves. No codegree or
bipartiteness assumption is used.
-/

namespace Erdos571Proof

open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V}

/-- Recursive goodness. The count is of oriented paths, not vertex sets. -/
def Good (f : ℕ → ℕ) {l : ℕ} (p : Path G l) : Prop :=
  if _hl : l ≤ 1 then True else
    let A : Path G l → Prop := fun q =>
      ∀ (a m : ℕ), 0 < m → m < l → ∀ h : a + m ≤ l,
        Good f (q.subpath a m h)
    A p ∧ Nat.card {q : Path G l // A q ∧ q.initial = p.initial ∧
      q.terminal = p.terminal} ≤ f l
termination_by l

/-- All proper, positive-length contiguous subpaths are good. -/
def Admissible (f : ℕ → ℕ) {l : ℕ} (p : Path G l) : Prop :=
  ∀ (a m : ℕ), 0 < m → m < l → ∀ h : a + m ≤ l,
    Good f (p.subpath a m h)

/-- An admissible path which exceeds the endpoint multiplicity threshold. -/
def Heavy (f : ℕ → ℕ) {l : ℕ} (p : Path G l) : Prop :=
  Admissible f p ∧ ¬ Good f p

/-- The number of admissible paths with specified ordered endpoints. -/
noncomputable def admissibleCount (f : ℕ → ℕ) (l : ℕ) (x y : V) : ℕ :=
  Nat.card {p : Path G l // Admissible f p ∧ p.initial = x ∧ p.terminal = y}

/-- An ordered endpoint pair supporting a heavy path. -/
def HeavyPair (f : ℕ → ℕ) (l : ℕ) (x y : V) : Prop :=
  ∃ p : Path G l, Heavy f p ∧ p.initial = x ∧ p.terminal = y

@[simp] theorem good_of_length_le_one (f : ℕ → ℕ) {l : ℕ} (p : Path G l)
    (hl : l ≤ 1) : Good f p := by
  rw [Good]
  simp [hl]

@[simp] theorem good_zero (f : ℕ → ℕ) (p : Path G 0) : Good f p :=
  good_of_length_le_one f p (by omega)

@[simp] theorem good_one (f : ℕ → ℕ) (p : Path G 1) : Good f p :=
  good_of_length_le_one f p le_rfl

/-- The recursion equation in the range where a path can be heavy. -/
theorem good_iff_of_two_le (f : ℕ → ℕ) {l : ℕ} (hl : 2 ≤ l) (p : Path G l) :
    Good f p ↔ Admissible f p ∧ admissibleCount (G := G) f l p.initial p.terminal ≤ f l := by
  rw [Good]
  simp only [show ¬ l ≤ 1 by omega, dite_false]
  rfl

theorem Good.admissible {f : ℕ → ℕ} {l : ℕ} {p : Path G l} (hp : Good f p) :
    Admissible f p := by
  by_cases hl : 2 ≤ l
  · exact ((good_iff_of_two_le f hl p).mp hp).1
  · intro a m hm hml h
    exact good_of_length_le_one f _ (by omega)

theorem Admissible.good_subpath {f : ℕ → ℕ} {l : ℕ} {p : Path G l}
    (hp : Admissible f p) (a m : ℕ) (hm : m < l) (h : a + m ≤ l) :
    Good f (p.subpath a m h) := by
  by_cases hm0 : m = 0
  · subst m
    exact good_zero f _
  · exact hp a m (by omega) hm h

/-- Goodness is inherited by every contiguous subpath, including the full path
and the zero-length pieces. -/
theorem Good.subpath {f : ℕ → ℕ} {l : ℕ} {p : Path G l} (hp : Good f p)
    (a m : ℕ) (h : a + m ≤ l) : Good f (p.subpath a m h) := by
  by_cases hm : m < l
  · exact hp.admissible.good_subpath a m hm h
  · have hm' : m = l := by omega
    have ha : a = 0 := by omega
    subst m
    subst a
    simpa using hp

/-- Admissibility also passes to a contiguous subpath. -/
theorem Admissible.subpath {f : ℕ → ℕ} {l : ℕ} {p : Path G l}
    (hp : Admissible f p) (a m : ℕ) (h : a + m ≤ l) :
    Admissible f (p.subpath a m h) := by
  intro b n hn hnm hbn
  simpa only [Path.subpath_subpath] using hp (a + b) n hn (by omega) (by omega)

theorem heavy_iff (f : ℕ → ℕ) {l : ℕ} (hl : 2 ≤ l) (p : Path G l) :
    Heavy f p ↔ Admissible f p ∧ f l < admissibleCount (G := G) f l p.initial p.terminal := by
  rw [Heavy, good_iff_of_two_le f hl p]
  constructor
  · rintro ⟨hp, hn⟩
    exact ⟨hp, lt_of_not_ge (fun hc => hn ⟨hp, hc⟩)⟩
  · rintro ⟨hp, hc⟩
    exact ⟨hp, fun hg => (not_le_of_gt hc) hg.2⟩

theorem Heavy.length_ge_two {f : ℕ → ℕ} {l : ℕ} {p : Path G l} (hp : Heavy f p) :
    2 ≤ l := by
  by_contra h
  exact hp.2 (good_of_length_le_one f p (by omega))

/-- For admissible paths, goodness depends only on the ordered endpoints. -/
theorem good_congr_endpoints {f : ℕ → ℕ} {l : ℕ} {p q : Path G l}
    (hp : Admissible f p) (hq : Admissible f q)
    (hstart : p.initial = q.initial) (hend : p.terminal = q.terminal) :
    Good f p ↔ Good f q := by
  by_cases hl : 2 ≤ l
  · simp only [good_iff_of_two_le f hl, hp, hq, true_and, hstart, hend]
  · exact iff_of_true (good_of_length_le_one f p (by omega))
      (good_of_length_le_one f q (by omega))

theorem HeavyPair.count_lt {f : ℕ → ℕ} {l : ℕ} {x y : V}
    (h : HeavyPair (G := G) f l x y) : f l < admissibleCount (G := G) f l x y := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  exact ((heavy_iff f hp.length_ge_two p).mp hp).2

theorem HeavyPair.heavy {f : ℕ → ℕ} {l : ℕ} {x y : V}
    (h : HeavyPair (G := G) f l x y) {p : Path G l}
    (hp : Admissible f p) (hx : p.initial = x) (hy : p.terminal = y) : Heavy f p := by
  obtain ⟨q, hq, hqx, hqy⟩ := h
  exact ⟨hp, fun hg => hq.2 ((good_congr_endpoints hp hq.1
    (hx.trans hqx.symm) (hy.trans hqy.symm)).mp hg)⟩

/-- Reversing orientation preserves goodness. The induction is on the path
length, not on the ambient graph or on the thresholds. -/
theorem good_reverse_iff (f : ℕ → ℕ) {l : ℕ} (p : Path G l) :
    Good f p.reverse ↔ Good f p := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases hl : l ≤ 1
    · exact iff_of_true (good_of_length_le_one f _ hl) (good_of_length_le_one f _ hl)
    have hA : ∀ q : Path G l, Admissible f q → Admissible f q.reverse := by
      intro q hq a m hm hml ham
      apply (ih m hml (q.reverse.subpath a m ham)).mp
      simpa only [Path.reverse_subpath, Path.reverse_reverse] using
        hq (l - (a + m)) m hm hml (by omega)
    have hAiff : ∀ q : Path G l, Admissible f q.reverse ↔ Admissible f q := by
      intro q
      exact ⟨fun hq => by simpa using hA q.reverse hq, hA q⟩
    have hc : ∀ x y : V, admissibleCount (G := G) f l x y =
        admissibleCount (G := G) f l y x := by
      intro x y
      apply Nat.card_congr
      exact
        { toFun := fun q => ⟨q.1.reverse, hA q.1 q.2.1,
            by simpa only [Path.initial_reverse] using q.2.2.2,
            by simpa only [Path.terminal_reverse] using q.2.2.1⟩
          invFun := fun q => ⟨q.1.reverse, hA q.1 q.2.1,
            by simpa only [Path.initial_reverse] using q.2.2.2,
            by simpa only [Path.terminal_reverse] using q.2.2.1⟩
          left_inv := fun q => Subtype.ext q.1.reverse_reverse
          right_inv := fun q => Subtype.ext q.1.reverse_reverse }
    simp only [good_iff_of_two_le f (by omega : 2 ≤ l), hAiff,
      Path.initial_reverse, Path.terminal_reverse, hc p.terminal p.initial]

theorem admissible_reverse_iff (f : ℕ → ℕ) {l : ℕ} (p : Path G l) :
    Admissible f p.reverse ↔ Admissible f p := by
  have h : ∀ q : Path G l, Admissible f q → Admissible f q.reverse := by
    intro q hq a m hm hml ham
    apply (good_reverse_iff f (q.reverse.subpath a m ham)).mp
    simpa only [Path.reverse_subpath, Path.reverse_reverse] using
      hq (l - (a + m)) m hm hml (by omega)
  exact ⟨fun hp => by simpa using h p.reverse hp, h p⟩

theorem heavy_reverse_iff (f : ℕ → ℕ) {l : ℕ} (p : Path G l) :
    Heavy f p.reverse ↔ Heavy f p := by
  simp only [Heavy, admissible_reverse_iff, good_reverse_iff]

@[simp] theorem admissible_zero (f : ℕ → ℕ) (p : Path G 0) : Admissible f p :=
  (good_zero f p).admissible

@[simp] theorem admissible_one (f : ℕ → ℕ) (p : Path G 1) : Admissible f p :=
  (good_one f p).admissible

theorem HeavyPair.symm {f : ℕ → ℕ} {l : ℕ} {x y : V}
    (h : HeavyPair (G := G) f l x y) : HeavyPair (G := G) f l y x := by
  obtain ⟨p, hp, hx, hy⟩ := h
  exact ⟨p.reverse, (heavy_reverse_iff f p).mpr hp,
    by simpa only [Path.initial_reverse] using hy,
    by simpa only [Path.terminal_reverse] using hx⟩

namespace Path

/-- Equality of the prefix and suffix at one cut determines a path. -/
theorem ext_of_split {l : ℕ} {p q : Path G l} (m : ℕ) (hm : m ≤ l)
    (hleft : p.subpath 0 m (by omega) = q.subpath 0 m (by omega))
    (hright : p.subpath m (l - m) (by omega) = q.subpath m (l - m) (by omega)) :
    p = q := by
  ext i
  by_cases hi : i.val ≤ m
  · have he := congrArg (fun r : Path G m => r ⟨i.val, by omega⟩) hleft
    simpa using he
  · have he := congrArg (fun r : Path G (l - m) => r ⟨i.val - m, by omega⟩) hright
    simpa only [subpath_apply, Nat.add_sub_of_le (by omega : m ≤ i.val)] using he

/-- The finite set of internal vertices. For lengths zero and one this is empty. -/
noncomputable def internalVertices {l : ℕ} (p : Path G l) : Finset V := by
  classical
  exact Finset.univ.image (fun i : Fin (l - 1) => p ⟨i.val + 1, by omega⟩)

@[simp] theorem mem_internalVertices {l : ℕ} (p : Path G l) (z : V) :
    z ∈ p.internalVertices ↔ ∃ i : Fin (l - 1), p ⟨i.val + 1, by omega⟩ = z := by
  classical
  simp [internalVertices]

theorem mem_internalVertices_iff {l : ℕ} (p : Path G l) (z : V) :
    z ∈ p.internalVertices ↔ ∃ i : Fin (l + 1), 0 < i.val ∧ i.val < l ∧ p i = z := by
  rw [mem_internalVertices]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨⟨i.val + 1, by omega⟩, by simp, by change i.val + 1 < l; omega, hi⟩
  · rintro ⟨i, hi0, hil, hi⟩
    refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    convert hi using 2
    apply Fin.ext
    dsimp
    omega

@[simp] theorem card_internalVertices {l : ℕ} (p : Path G l) :
    p.internalVertices.card = l - 1 := by
  classical
  rw [internalVertices, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    apply Fin.ext
    have he := congrArg Fin.val (p.injective hij)
    dsimp at he
    omega

theorem internalVertices_nonempty {l : ℕ} (p : Path G l) (hl : 2 ≤ l) :
    p.internalVertices.Nonempty := by
  rw [← Finset.card_pos, card_internalVertices]
  omega

end Path

/-- The local configuration supplied by heavy-path concentration. The final
level of the prescribed tree is completely heavy to the reserved neighbor set.
When all rooted leaves of `t` have depth `l`, this says exactly that all leaves
are heavy to that set. -/
def HeavyConfiguration (G : SimpleGraph V) (f : ℕ → ℕ) {T : Type*} {l : ℕ}
    (t : LevelledTree T l) (M : ℕ) : Prop :=
  ∃ (v : V) (S : Finset V) (e : T → V), S.card = M ∧
    (∀ x ∈ S, G.Adj v x) ∧ Function.Injective e ∧
    (∀ a, a ≠ t.root → G.Adj (e (t.parent a)) (e a)) ∧
    (∀ a, e a ∉ S ∧ e a ≠ v) ∧
    (∀ x ∈ S, ∀ a, t.depth a = l → HeavyPair (G := G) f l x (e a))

namespace GoodPaths

/-- The only scaffold input needed by the scarcity corollary. This property is
independent of the thresholds and is stated for an arbitrary target proposition.
It is deliberately parameterized rather than assumed as a theorem. The path
condition matches the scaffold's interior-avoidance interface; forbidden sets
may contain either endpoint. -/
def TargetForcing {T : Type*} {l : ℕ} (G : SimpleGraph V) (t : LevelledTree T l)
    (M R : ℕ) (Target : Prop) : Prop :=
  ∀ (v : V) (S : Finset V), S.card = M → (∀ x ∈ S, G.Adj v x) →
    ∀ e : T → V, Function.Injective e →
      (∀ a, a ≠ t.root → G.Adj (e (t.parent a)) (e a)) →
      (∀ a, e a ∉ S ∧ e a ≠ v) →
      (∀ x ∈ S, ∀ a, t.depth a = l → ∀ U : Finset V, U.card < R →
        ∃ p : Path G l, p.initial = x ∧ p.terminal = e a ∧
          ∀ i : Fin (l - 1), p ⟨i.val + 1, by omega⟩ ∉ U) → Target

private theorem card_mono {α : Type*} [Finite α] {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : Nat.card {x // P x} ≤ Nat.card {x // Q x} :=
  Nat.card_le_card_of_injective (fun x : {x // P x} => (⟨x.1, h x.1 x.2⟩ : {x // Q x}))
    (fun _ _ he => Subtype.ext (congrArg (fun x : {x // Q x} => x.val) he))

/-- With at most one edge, the two endpoints determine the entire path. -/
theorem path_eq_of_endpoints_of_length_le_one {l : ℕ} (hl : l ≤ 1)
    {p q : Path G l} (hx : p.initial = q.initial) (hy : p.terminal = q.terminal) : p = q := by
  ext i
  by_cases hi : i.val = 0
  · have hi' : i = 0 := Fin.ext hi
    simpa only [hi', Path.initial] using hx
  · have hi' : i = Fin.last l := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    simpa only [hi', Path.terminal] using hy

variable [Fintype V]

/-- One good positive-length path bounds all admissible paths between its
endpoints. The normalization `1 ≤ f 1` is needed because edges are good by definition. -/
theorem admissibleCount_le_of_good {f : ℕ → ℕ} (hf : 1 ≤ f 1) {l : ℕ}
    (hl : 0 < l) {p : Path G l} (hp : Good f p) :
    admissibleCount (G := G) f l p.initial p.terminal ≤ f l := by
  by_cases htwo : 2 ≤ l
  · exact ((good_iff_of_two_le f htwo p).mp hp).2
  · have heq : l = 1 := by omega
    subst l
    have : Subsingleton {q : Path G 1 // Admissible f q ∧ q.initial = p.initial ∧
        q.terminal = p.terminal} := ⟨fun q r => Subtype.ext
      (path_eq_of_endpoints_of_length_le_one le_rfl
        (q.2.2.1.trans r.2.2.1.symm) (q.2.2.2.trans r.2.2.2.symm))⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr inferInstance).trans hf

/-- Uniform endpoint bound for the family of good paths, including endpoint
pairs which support no good path at all. -/
theorem card_good_endpoints_le (f : ℕ → ℕ) (hf : 1 ≤ f 1) {l : ℕ}
    (hl : 0 < l) (x y : V) :
    Nat.card {p : Path G l // Good f p ∧ p.initial = x ∧ p.terminal = y} ≤ f l := by
  classical
  by_cases h : ∃ p : Path G l, Good f p ∧ p.initial = x ∧ p.terminal = y
  · obtain ⟨p, hp, rfl, rfl⟩ := h
    exact (card_mono (fun q hq => ⟨hq.1.admissible, hq.2⟩)).trans
      (admissibleCount_le_of_good hf hl hp)
  · have : IsEmpty {p : Path G l // Good f p ∧ p.initial = x ∧ p.terminal = y} :=
      ⟨fun p => h ⟨p.1, p.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- Fixing an internal position gives a product of the two earlier thresholds. -/
theorem card_admissible_at_le (f : ℕ → ℕ) (hf : 1 ≤ f 1) {l : ℕ}
    (m : ℕ) (hm0 : 0 < m) (hml : m < l) (x y z : V) :
    Nat.card {p : Path G l // Admissible f p ∧ p.initial = x ∧ p.terminal = y ∧
      p ⟨m, by omega⟩ = z} ≤ f m * f (l - m) := by
  let L := {q : Path G m // Good f q ∧ q.initial = x ∧ q.terminal = z}
  let R := {q : Path G (l - m) // Good f q ∧ q.initial = z ∧ q.terminal = y}
  let split : {p : Path G l // Admissible f p ∧ p.initial = x ∧ p.terminal = y ∧
      p ⟨m, by omega⟩ = z} → L × R := fun p =>
    (⟨p.1.subpath 0 m (by omega), p.2.1.good_subpath 0 m hml (by omega),
        by exact p.2.2.1,
        by simpa only [Path.terminal_subpath, Nat.zero_add] using p.2.2.2.2⟩,
      ⟨p.1.subpath m (l - m) (by omega), p.2.1.good_subpath m (l - m) (by omega) (by omega),
        by simpa only [Path.initial_subpath] using p.2.2.2.2,
        by simpa only [Path.terminal, Path.subpath_apply, Fin.last, Nat.add_sub_of_le hml.le] using p.2.2.2.1⟩)
  have hinj : Function.Injective split := by
    intro p q he
    apply Subtype.ext
    exact Path.ext_of_split m hml.le
      (congrArg (fun r : L × R => r.1.1) he)
      (congrArg (fun r : L × R => r.2.1) he)
  exact (Nat.card_le_card_of_injective split hinj).trans (by
    rw [Nat.card_prod]
    exact Nat.mul_le_mul (card_good_endpoints_le f hf hm0 x z)
      (card_good_endpoints_le f hf (by omega) z y))

/-- If the first two vertices and the last vertex are prescribed, only the
suffix varies. This is the multiplicity bound used before amplification. -/
theorem card_admissible_at_one_le (f : ℕ → ℕ) (hf : 1 ≤ f 1) {l : ℕ}
    (hl : 2 ≤ l) (x y v : V) :
    Nat.card {p : Path G l // Admissible f p ∧ p.initial = x ∧ p.terminal = y ∧
      p ⟨1, by omega⟩ = v} ≤ f (l - 1) := by
  let R := {q : Path G (l - 1) // Good f q ∧ q.initial = v ∧ q.terminal = y}
  let tail : {p : Path G l // Admissible f p ∧ p.initial = x ∧ p.terminal = y ∧
      p ⟨1, by omega⟩ = v} → R := fun p =>
    ⟨p.1.subpath 1 (l - 1) (by omega), p.2.1.good_subpath 1 (l - 1) (by omega) (by omega),
      by simpa only [Path.initial_subpath] using p.2.2.2.2,
      by simpa only [Path.terminal, Path.subpath_apply, Fin.last, Nat.add_sub_of_le (by omega : 1 ≤ l)]
        using p.2.2.2.1⟩
  have hinj : Function.Injective tail := by
    intro p q he
    apply Subtype.ext
    ext i
    by_cases hi : i.val = 0
    · have hi' : i = 0 := Fin.ext hi
      simpa only [hi', Path.initial] using p.2.2.1.trans q.2.2.1.symm
    · have ht := congrArg (fun r : R => r.1 ⟨i.val - 1, by omega⟩) he
      simpa only [tail, Path.subpath_apply, Nat.add_sub_of_le (by omega : 1 ≤ i.val)] using ht
  exact (Nat.card_le_card_of_injective tail hinj).trans (card_good_endpoints_le f hf (by omega) v y)

/-- The fixed-endpoint congestion bound. `F` can be the maximum of all prior
thresholds; no monotonicity assumption on `f` is required. -/
theorem card_admissible_internal_le (f : ℕ → ℕ) (hf : 1 ≤ f 1) {l F : ℕ}
    (hF : ∀ m, 0 < m → m < l → f m ≤ F) (x y z : V) :
    Nat.card {p : Path G l // Admissible f p ∧ p.initial = x ∧ p.terminal = y ∧
      z ∈ p.internalVertices} ≤ (l - 1) * F ^ 2 := by
  let P : Path G l → Fin (l - 1) → Prop := fun p i =>
    Admissible f p ∧ p.initial = x ∧ p.terminal = y ∧ p ⟨i.val + 1, by omega⟩ = z
  have heq : Nat.card {p : Path G l // Admissible f p ∧ p.initial = x ∧ p.terminal = y ∧
      z ∈ p.internalVertices} = Nat.card {p : Path G l // ∃ i, P p i} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro p
    simp only [Path.mem_internalVertices, P]
    aesop
  rw [heq]
  calc
    Nat.card {p : Path G l // ∃ i, P p i} ≤ ∑ i, Nat.card {p : Path G l // P p i} :=
      sequence_card_exists_le_sum P
    _ ≤ ∑ _i : Fin (l - 1), F ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (card_admissible_at_le f hf (i.val + 1) (by omega) (by omega) x y z).trans
        (by
          simpa only [pow_two] using (Nat.mul_le_mul
            (hF (i.val + 1) (by omega) (by omega)) (hF (l - (i.val + 1)) (by omega) (by omega))))
    _ = (l - 1) * F ^ 2 := by simp

/-- The maximum threshold at a proper positive length. -/
def priorMax (f : ℕ → ℕ) (l : ℕ) : ℕ := (Finset.Ico 1 l).sup f

theorem le_priorMax (f : ℕ → ℕ) {l m : ℕ} (hm : 0 < m) (hml : m < l) :
    f m ≤ priorMax f l :=
  Finset.le_sup (f := f) (Finset.mem_Ico.mpr ⟨hm, hml⟩)

theorem card_admissible_internal_le_priorMax (f : ℕ → ℕ) (hf : 1 ≤ f 1)
    (l : ℕ) (x y z : V) :
    Nat.card {p : Path G l // Admissible f p ∧ p.initial = x ∧ p.terminal = y ∧
      z ∈ p.internalVertices} ≤ (l - 1) * (priorMax f l) ^ 2 :=
  card_admissible_internal_le f hf (fun _ hm hml => le_priorMax f hm hml) x y z

/-- All admissible paths with two prescribed endpoints, as an indexed finite family. -/
noncomputable def admissibleFamily (f : ℕ → ℕ) (l : ℕ) (x y : V) : Finset (Path G l) := by
  classical
  exact Finset.univ.filter (fun p => Admissible f p ∧ p.initial = x ∧ p.terminal = y)

@[simp] theorem mem_admissibleFamily (f : ℕ → ℕ) {l : ℕ} (x y : V) (p : Path G l) :
    p ∈ admissibleFamily (G := G) f l x y ↔
      Admissible f p ∧ p.initial = x ∧ p.terminal = y := by
  classical
  simp only [admissibleFamily, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem card_admissibleFamily (f : ℕ → ℕ) (l : ℕ) (x y : V) :
    (admissibleFamily (G := G) f l x y).card = admissibleCount (G := G) f l x y := by
  classical
  simp only [admissibleFamily, admissibleCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
private theorem family_internal_degree_le (f : ℕ → ℕ) (hf : 1 ≤ f 1) {l F : ℕ}
    (hF : ∀ m, 0 < m → m < l → f m ≤ F) (x y z : V) :
    ((admissibleFamily (G := G) f l x y).filter (fun p => z ∈ p.internalVertices)).card ≤
      (l - 1) * F ^ 2 := by
  classical
  simpa only [admissibleFamily, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.filter_filter, and_assoc] using card_admissible_internal_le f hf hF x y z

/-- The maximal-packing argument of §3. The slightly stronger non-strict
threshold suffices, because heaviness itself supplies a strict inequality. -/
theorem heavyPair_disjoint_paths (f : ℕ → ℕ) (hf : 1 ≤ f 1) {l F R : ℕ}
    (hF : ∀ m, 0 < m → m < l → f m ≤ F)
    (hthreshold : R * (l - 1) ^ 2 * F ^ 2 ≤ f l) {x y : V}
    (hheavy : HeavyPair (G := G) f l x y) :
    ∃ A : Finset (Path G l),
      (∀ p ∈ A, Admissible f p ∧ p.initial = x ∧ p.terminal = y) ∧
      (A : Set (Path G l)).PairwiseDisjoint Path.internalVertices ∧ R < A.card := by
  classical
  have hl : 2 ≤ l := by obtain ⟨p, hp, _⟩ := hheavy; exact hp.length_ge_two
  obtain ⟨A, hA, hdisj, hcard⟩ := exists_disjoint_subfamily_of_card_gt_of_nonempty
    (admissibleFamily (G := G) f l x y) Path.internalVertices (l - 1) ((l - 1) * F ^ 2)
    (R + 1) (fun p _ => p.internalVertices_nonempty hl)
    (fun p _ => (p.card_internalVertices).le) (family_internal_degree_le f hf hF x y)
    (by
      rw [card_admissibleFamily, Nat.add_sub_cancel]
      calc
        R * (l - 1) * ((l - 1) * F ^ 2) = R * (l - 1) ^ 2 * F ^ 2 := by ring
        _ ≤ f l := hthreshold
        _ < admissibleCount (G := G) f l x y := hheavy.count_lt)
  exact ⟨A, fun p hp => (mem_admissibleFamily f x y p).mp (hA hp), hdisj, by omega⟩

/-- Direct avoidance needs only one factor `l-1`, rather than the two factors
in the packing threshold. The forbidden set may contain the endpoints. -/
theorem heavyPair_avoids (f : ℕ → ℕ) (hf : 1 ≤ f 1) {l F R : ℕ}
    (hF : ∀ m, 0 < m → m < l → f m ≤ F)
    (hthreshold : R * (l - 1) * F ^ 2 ≤ f l) {x y : V}
    (hheavy : HeavyPair (G := G) f l x y) (U : Finset V) (hU : U.card ≤ R) :
    ∃ p : Path G l, Admissible f p ∧ p.initial = x ∧ p.terminal = y ∧
      ∀ i : Fin (l + 1), 0 < i.val → i.val < l → p i ∉ U := by
  classical
  let A := admissibleFamily (G := G) f l x y
  have hex : ∃ p ∈ A, Disjoint U p.internalVertices := by
    by_contra hn
    have heq : A.filter (fun p => ¬ Disjoint U p.internalVertices) = A := by
      apply Finset.filter_true_of_mem
      intro p hp hd
      exact hn ⟨p, hp, hd⟩
    have hc := card_filter_not_disjoint_le A Path.internalVertices U ((l - 1) * F ^ 2)
      (fun z _ => family_internal_degree_le f hf hF x y z)
    rw [heq] at hc
    have hle : admissibleCount (G := G) f l x y ≤ f l := calc
      admissibleCount (G := G) f l x y = A.card := (card_admissibleFamily f l x y).symm
      _ ≤ U.card * ((l - 1) * F ^ 2) := hc
      _ ≤ R * ((l - 1) * F ^ 2) := Nat.mul_le_mul_right _ hU
      _ = R * (l - 1) * F ^ 2 := by ring
      _ ≤ f l := hthreshold
    exact (not_le_of_gt hheavy.count_lt) hle
  obtain ⟨p, hp, hd⟩ := hex
  obtain ⟨ha, hx, hy⟩ := (mem_admissibleFamily f x y p).mp hp
  refine ⟨p, ha, hx, hy, ?_⟩
  intro i hi0 hil hiU
  exact Finset.disjoint_left.mp hd hiU ((p.mem_internalVertices_iff (p i)).mpr ⟨i, hi0, hil, rfl⟩)

private theorem card_le_subtype {α : Type*} [Finite α] (A : Finset α) (P : α → Prop)
    (h : ∀ a ∈ A, P a) : A.card ≤ Nat.card {a // P a} := by
  simpa only [Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective
    (fun a : A => (⟨a.1, h a.1 a.2⟩ : {a // P a}))
    (fun _ _ he => Subtype.ext (congrArg (fun a : {a // P a} => a.1) he))

open Classical in
private theorem sum_fiber_card_real {α β : Type*} (A : Finset α) (Y : Finset β)
    (g : α → β) (h : ∀ a ∈ A, g a ∈ Y) :
    (∑ y ∈ Y, ((A.filter (fun a => g a = y)).card : ℝ)) = A.card := by
  classical
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := g) h).symm

/-- The precise loss before the fixed-start tree extraction: deleting the
reserved vertices, then averaging the remaining paths over at most `D` starts. -/
def concentrationLoss (l M W D : ℕ) : ℕ :=
  (M + 1) * (l + 1) * D ^ l + D * (l * (W - 1) * D ^ (l - 1))

theorem concentrationLoss_eq {l : ℕ} (hl : 0 < l) (M W D : ℕ) :
    concentrationLoss l M W D = ((M + 1) * (l + 1) + l * (W - 1)) * D ^ l := by
  have hpow : D * D ^ (l - 1) = D ^ l := by
    rw [← pow_succ', Nat.sub_add_cancel hl]
  dsimp [concentrationLoss]
  calc
    (M + 1) * (l + 1) * D ^ l + D * (l * (W - 1) * D ^ (l - 1)) =
        (M + 1) * (l + 1) * D ^ l + l * (W - 1) * (D * D ^ (l - 1)) := by ring
    _ = ((M + 1) * (l + 1) + l * (W - 1)) * D ^ l := by rw [hpow]; ring

variable [DecidableRel G.Adj]

open Classical in
/-- Weighted selection followed by vertex deletion and levelled-tree extraction.
No hypothesis about the number of heavy paths is hidden here: `A` is an explicit
finite path family, and its required size is stated as a numerical inequality. -/
theorem configuration_of_weighted_paths {T : Type*} [Fintype T] {l : ℕ}
    (t : LevelledTree T l) (f : ℕ → ℕ) (M D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (v : V) (X Y : Finset V) (B : V → V → Prop)
    (hX : ∀ x ∈ X, G.Adj v x) (hXD : X.card ≤ D)
    (hB : ∀ x ∈ X, ∀ y ∈ Y, B x y → HeavyPair (G := G) f l x y)
    (τ : ℝ) (hτ : 0 ≤ τ) (hM : M ≤ X.card)
    (hsize : 2 * (M : ℝ) ≤ τ * (X.card : ℝ))
    (hdegree : ∀ y ∈ Y, τ * (X.card : ℝ) ≤ (X.filter (fun x => B x y)).card)
    (A : Finset (Path G l)) (hstart : ∀ p ∈ A, p.initial ∈ X)
    (hend : ∀ p ∈ A, p.terminal ∈ Y)
    (hlarge : (concentrationLoss l M (Fintype.card T) D : ℝ) <
      (τ / 2) ^ M * (A.card : ℝ)) : HeavyConfiguration G f t M := by
  classical
  let w : V → ℝ := fun y => (A.filter (fun p => p.terminal = y)).card
  obtain ⟨S, hSX, hScard, hweight⟩ := weighted_selection_of_nonneg X Y B w
    (fun _ _ => Nat.cast_nonneg _) τ hτ M hM hsize hdegree
  let YS := Y.filter (fun y => ∀ x ∈ S, B x y)
  let Q := A.filter (fun p => p.terminal ∈ YS)
  have hsum : ∑ y ∈ Y, w y = (A.card : ℝ) := sum_fiber_card_real A Y Path.terminal hend
  have hsumS : ∑ y ∈ YS, w y = (Q.card : ℝ) := by
    dsimp [w, Q]
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter A YS Path.terminal
  have hQ : (concentrationLoss l M (Fintype.card T) D : ℝ) < Q.card := by
    apply hlarge.trans_le
    calc
      (τ / 2) ^ M * (A.card : ℝ) = (τ / 2) ^ M * ∑ y ∈ Y, w y := by rw [hsum]
      _ ≤ ∑ y ∈ YS, w y := by
        dsimp only [YS]
        convert hweight using 1
        congr 1
        ext y
        simp only [Finset.mem_filter]
      _ = Q.card := hsumS
  let U := insert v S
  have hU : U.card ≤ M + 1 := by
    exact (Finset.card_insert_le v S).trans (by omega)
  let A' := Q.filter (fun p => ∀ i, p i ∉ U)
  have hbad : (Q.filter (fun p => ¬ ∀ i, p i ∉ U)).card ≤ (M + 1) * (l + 1) * D ^ l := by
    calc
      (Q.filter (fun p => ¬ ∀ i, p i ∉ U)).card ≤
          Nat.card {p : Path G l // ∃ z ∈ U, ∃ i, p i = z} := by
        apply card_le_subtype
        intro p hp
        obtain ⟨i, hi⟩ := not_forall.mp (Finset.mem_filter.mp hp).2
        exact ⟨p i, not_not.mp hi, i, rfl⟩
      _ ≤ U.card * (l + 1) * D ^ l := Path.card_meeting_le D hD l U
      _ ≤ (M + 1) * (l + 1) * D ^ l :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hU)
  have hcount := Finset.card_filter_add_card_filter_not (s := Q) (fun p => ∀ i, p i ∉ U)
  have hQnat : concentrationLoss l M (Fintype.card T) D < Q.card := by exact_mod_cast hQ
  have hremain : D * (l * (Fintype.card T - 1) * D ^ (l - 1)) < A'.card := by
    dsimp [concentrationLoss] at hQnat
    dsimp [A']
    omega
  have hstart' : ∀ p ∈ A', p.initial ∈ X :=
    fun p hp => hstart p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  obtain ⟨u, _hu, hucard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hstart'
    ((Nat.mul_le_mul_right _ hXD).trans_lt hremain)
  obtain ⟨e, he, _hroot, hadj, hleaf, havoid⟩ := LevelledTree.embedding_of_many_paths
    t D hD (YS : Set V) U u (A'.filter (fun p => p.initial = u))
    (fun _ hp => (Finset.mem_filter.mp hp).2)
    (fun _ hp => (Finset.mem_filter.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2)
    (fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) hucard
  refine ⟨v, S, e, hScard, fun x hx => hX x (hSX hx), he, hadj, ?_, ?_⟩
  · intro a
    exact ⟨fun ha => havoid a (Finset.mem_insert_of_mem ha),
      fun ha => havoid a (ha ▸ Finset.mem_insert_self v S)⟩
  · intro x hx a ha
    have hy := Finset.mem_filter.mp (hleaf a ha)
    exact hB x (hSX hx) (e a) hy.1 (hy.2 x hx)

omit [Fintype V] in
open Classical in
private theorem pair_fiber_card (X : Finset V) (B : Finset (V × V))
    (hX : ∀ b ∈ B, b.1 ∈ X) (y : V) :
    (B.filter (fun b => b.2 = y)).card = (X.filter (fun x => (x, y) ∈ B)).card := by
  classical
  apply Finset.card_bij (fun b _ => b.1)
  · intro b hb
    obtain ⟨hb, hby⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hX b hb, by simpa only [← hby] using hb⟩
  · intro a ha b hb hab
    exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  · intro x hx
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩

omit [Fintype V] in
open Classical in
/-- Delete right endpoints of low relation degree. This loses at most
`τ * |X| * |Y|` pairs, with no disjointness requirement on `X` and `Y`. -/
theorem prune_relation (X Y : Finset V) (B : Finset (V × V))
    (hBX : ∀ b ∈ B, b.1 ∈ X) (hBY : ∀ b ∈ B, b.2 ∈ Y)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ Y' : Finset V, Y' ⊆ Y ∧
      (∀ y ∈ Y', τ * (X.card : ℝ) ≤ (X.filter (fun x => (x, y) ∈ B)).card) ∧
      (B.card : ℝ) - τ * (X.card : ℝ) * (Y.card : ℝ) ≤
        (B.filter (fun b => b.2 ∈ Y')).card := by
  classical
  let d : V → ℝ := fun y => (X.filter (fun x => (x, y) ∈ B)).card
  let Y' := Y.filter (fun y => τ * (X.card : ℝ) ≤ d y)
  refine ⟨Y', Finset.filter_subset _ _, fun y hy => (Finset.mem_filter.mp hy).2, ?_⟩
  have hsum (Z : Finset V) : ∑ y ∈ Z, d y = (B.filter (fun b => b.2 ∈ Z)).card := by
    calc
      ∑ y ∈ Z, d y = ∑ y ∈ Z, ((B.filter (fun b => b.2 = y)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [pair_fiber_card X B hBX y]
      _ = (B.filter (fun b => b.2 ∈ Z)).card := by
        exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter B Z Prod.snd
  have htotal : ∑ y ∈ Y, d y = (B.card : ℝ) := by
    rw [hsum, Finset.filter_true_of_mem hBY]
  have hbad : ∑ y ∈ Y.filter (fun y => ¬ τ * (X.card : ℝ) ≤ d y), d y ≤
      τ * (X.card : ℝ) * (Y.card : ℝ) := by
    calc
      _ ≤ ∑ _y ∈ Y.filter (fun y => ¬ τ * (X.card : ℝ) ≤ d y), τ * (X.card : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        exact (lt_of_not_ge (Finset.mem_filter.mp hy).2).le
      _ = (Y.filter (fun y => ¬ τ * (X.card : ℝ) ≤ d y)).card * (τ * (X.card : ℝ)) := by simp
      _ ≤ (Y.card : ℝ) * (τ * (X.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le Y _)
          (mul_nonneg hτ (Nat.cast_nonneg _))
      _ = τ * (X.card : ℝ) * (Y.card : ℝ) := by ring
  have hpartition := Finset.sum_filter_add_sum_filter_not Y
    (fun y => τ * (X.card : ℝ) ≤ d y) d
  have hselected := hsum Y'
  change (∑ y ∈ Y', d y) + _ = _ at hpartition
  linarith

open Classical in
/-- The amplified family uses *all* admissible paths over a relation, not just
those whose second vertex was used to discover that relation. -/
noncomputable def pathsOverRelation (f : ℕ → ℕ) (l : ℕ) (B : Finset (V × V)) :
    Finset (Path G l) :=
  Finset.univ.filter (fun p => Admissible f p ∧ (p.initial, p.terminal) ∈ B)

omit [DecidableRel G.Adj] in
@[simp] theorem mem_pathsOverRelation (f : ℕ → ℕ) {l : ℕ} (B : Finset (V × V))
    (p : Path G l) : p ∈ pathsOverRelation (G := G) f l B ↔
      Admissible f p ∧ (p.initial, p.terminal) ∈ B := by
  classical
  simp only [pathsOverRelation, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableRel G.Adj] in
/-- Amplification contributes a factor `f l` for every retained heavy pair. -/
theorem amplification (f : ℕ → ℕ) (l : ℕ) (B : Finset (V × V))
    (hB : ∀ b ∈ B, HeavyPair (G := G) f l b.1 b.2) :
    f l * B.card ≤ (pathsOverRelation (G := G) f l B).card := by
  classical
  let A := pathsOverRelation (G := G) f l B
  have hmap : ∀ p ∈ A, (p.initial, p.terminal) ∈ B :=
    fun p hp => ((mem_pathsOverRelation f B p).mp hp).2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    f l * B.card = ∑ _b ∈ B, f l := by simp [Nat.mul_comm]
    _ ≤ ∑ b ∈ B, (A.filter (fun p => (p.initial, p.terminal) = b)).card := by
      apply Finset.sum_le_sum
      intro b hb
      have heq : A.filter (fun p => (p.initial, p.terminal) = b) =
          admissibleFamily (G := G) f l b.1 b.2 := by
        ext p
        simp only [Finset.mem_filter, A, mem_pathsOverRelation, mem_admissibleFamily]
        constructor
        · rintro ⟨⟨ha, _⟩, he⟩
          exact ⟨ha, congrArg Prod.fst he, congrArg Prod.snd he⟩
        · rintro ⟨ha, hx, hy⟩
          have he : (p.initial, p.terminal) = b := Prod.ext hx hy
          exact ⟨⟨ha, he ▸ hb⟩, he⟩
      rw [heq, card_admissibleFamily]
      exact (hB b hb).count_lt.le

omit [DecidableRel G.Adj] in
open Classical in
/-- For a family passing through one fixed second vertex, the relation of
endpoint pairs has multiplicity at most the preceding threshold. -/
theorem endpoint_image_bound (f : ℕ → ℕ) (hf : 1 ≤ f 1) {l F : ℕ} (hl : 2 ≤ l)
    (hF : f (l - 1) ≤ F) (v : V) (H : Finset (Path G l))
    (hH : ∀ p ∈ H, Admissible f p) (hv : ∀ p ∈ H, p ⟨1, by omega⟩ = v) :
    H.card ≤ (H.image (fun p => (p.initial, p.terminal))).card * F := by
  classical
  let B := H.image (fun p => (p.initial, p.terminal))
  have hmap : ∀ p ∈ H, (p.initial, p.terminal) ∈ B := fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    (∑ b ∈ B, (H.filter (fun p => (p.initial, p.terminal) = b)).card) ≤ ∑ _b ∈ B, F := by
      apply Finset.sum_le_sum
      intro b _
      apply le_trans (card_le_subtype _ (fun p : Path G l => Admissible f p ∧
        p.initial = b.1 ∧ p.terminal = b.2 ∧ p ⟨1, by omega⟩ = v) ?_)
      · exact (card_admissible_at_one_le f hf hl b.1 b.2 v).trans hF
      · intro p hp
        obtain ⟨hpH, he⟩ := Finset.mem_filter.mp hp
        exact ⟨hH p hpH, congrArg Prod.fst he, congrArg Prod.snd he, hv p hpH⟩
    _ = B.card * F := by simp

/-- The complete local concentration argument. `H` consists of heavy paths with
one prescribed second vertex. Its endpoint relation is formed, low-degree
terminal vertices are pruned, and all admissible paths over the surviving
relation are amplified before weighted selection. -/
theorem heavy_concentration_at_vertex {T : Type*} [Fintype T] {l F : ℕ}
    (t : LevelledTree T l) (hl : 2 ≤ l) (f : ℕ → ℕ) (hf : 1 ≤ f 1)
    (hF : f (l - 1) ≤ F) (hFpos : 0 < F)
    (M D : ℕ) (hD : ∀ v, G.degree v ≤ D) (v : V)
    (τ : ℝ) (hτ : 0 ≤ τ) (hM : M ≤ G.degree v)
    (hsize : 2 * (M : ℝ) ≤ τ * (G.degree v : ℝ))
    (H : Finset (Path G l)) (hH : ∀ p ∈ H, Heavy f p)
    (hv : ∀ p ∈ H, p ⟨1, by omega⟩ = v)
    (L : ℝ) (hHL : L ≤ H.card)
    (hlarge : (concentrationLoss l M (Fintype.card T) D : ℝ) <
      (τ / 2) ^ M * (f l : ℝ) * (L / (F : ℝ) - τ * (D : ℝ) ^ l)) :
    HeavyConfiguration G f t M := by
  classical
  let X := G.neighborFinset v
  let Z := Finset.univ.filter (fun q : Path G (l - 1) => q.initial = v)
  let Y := Z.image Path.terminal
  let B := H.image (fun p => (p.initial, p.terminal))
  have hXcard : X.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hXD : X.card ≤ D := hXcard.trans_le (hD v)
  have hYD : Y.card ≤ D ^ (l - 1) := by
    apply (Finset.card_image_le).trans
    simpa only [Z, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Path.card_from_le D hD (l - 1) v
  have hBX : ∀ b ∈ B, b.1 ∈ X := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    apply (G.mem_neighborFinset v _).mpr
    have ha : G.Adj p.initial (p ⟨1, by omega⟩) := p.adj ⟨0, by omega⟩
    rw [hv p hp] at ha
    exact ha.symm
  have hBY : ∀ b ∈ B, b.2 ∈ Y := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨p.subpath 1 (l - 1) (by omega), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [Path.initial_subpath] using hv p hp⟩
    · simp only [Path.terminal, Path.subpath_apply, Fin.last,
        Nat.add_sub_of_le (by omega : 1 ≤ l)]
  have hheavyB : ∀ b ∈ B, HeavyPair (G := G) f l b.1 b.2 := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨p, hH p hp, rfl, rfl⟩
  have hBF : H.card ≤ B.card * F :=
    endpoint_image_bound f hf hl hF v H (fun p hp => (hH p hp).1) hv
  have hFposR : (0 : ℝ) < F := by exact_mod_cast hFpos
  have hBL : L / (F : ℝ) ≤ B.card :=
    (div_le_iff₀ hFposR).mpr (hHL.trans (by exact_mod_cast hBF))
  obtain ⟨Y', _hY'Y, hdegree, hprune⟩ := prune_relation X Y B hBX hBY τ hτ
  let B' := B.filter (fun b => b.2 ∈ Y')
  have hXY : (X.card : ℝ) * (Y.card : ℝ) ≤ (D : ℝ) ^ l := by
    have hpow : D * D ^ (l - 1) = D ^ l := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ l)]
    exact_mod_cast (Nat.mul_le_mul hXD hYD).trans_eq hpow
  have hretained : L / (F : ℝ) - τ * (D : ℝ) ^ l ≤ (B'.card : ℝ) := by
    have hlost : τ * (X.card : ℝ) * (Y.card : ℝ) ≤ τ * (D : ℝ) ^ l := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hXY hτ
    exact (sub_le_sub hBL hlost).trans hprune
  let A := pathsOverRelation (G := G) f l B'
  have hA : (f l : ℝ) * (B'.card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast amplification f l B' (fun b hb => hheavyB b (Finset.mem_filter.mp hb).1)
  have hlargeA : (concentrationLoss l M (Fintype.card T) D : ℝ) <
      (τ / 2) ^ M * (A.card : ℝ) := by
    apply hlarge.trans_le
    calc
      (τ / 2) ^ M * (f l : ℝ) * (L / (F : ℝ) - τ * (D : ℝ) ^ l) ≤
          (τ / 2) ^ M * (f l : ℝ) * (B'.card : ℝ) :=
        mul_le_mul_of_nonneg_left hretained (by positivity)
      _ = (τ / 2) ^ M * ((f l : ℝ) * (B'.card : ℝ)) := by ring
      _ ≤ (τ / 2) ^ M * (A.card : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
  apply configuration_of_weighted_paths t f M D hD v X Y' (fun x y => (x, y) ∈ B)
    (fun x hx => (G.mem_neighborFinset v x).mp hx) hXD
    (fun x _ y _ hb => hheavyB (x, y) hb) τ hτ
    (by simpa only [hXcard] using hM) (by simpa only [hXcard] using hsize)
    ?_ A ?_ ?_ hlargeA
  · intro y hy
    convert hdegree y hy using 1
    congr 2
    ext x
    simp only [Finset.mem_filter]
  · intro p hp
    exact hBX _ (Finset.mem_filter.mp ((mem_pathsOverRelation f B' p).mp hp).2).1
  · intro p hp
    exact (Finset.mem_filter.mp ((mem_pathsOverRelation f B' p).mp hp).2).2

/-- Heavy-path concentration, with all constants and their dependencies explicit.

The pruning inequality is satisfied by `τ = η / (2 * K^l * F)`. The amplification
inequality then only asks that `f l` be sufficiently large in terms of the fixed
parameters and earlier thresholds. The degree condition is the division-free
form of `δ ≥ 2M/τ`. Neither numerical inequality depends on the host order.
The host is assumed nonempty, as a zero-order host has zero heavy paths but
cannot contain a configuration. -/
theorem heavy_concentration [Nonempty V] {T : Type*} [Fintype T] {l F : ℕ}
    (t : LevelledTree T l) (hl : 2 ≤ l) (f : ℕ → ℕ) (hf : 1 ≤ f 1)
    (hF : ∀ m, 0 < m → m < l → f m ≤ F)
    (M D δ : ℕ) (hδpos : 0 < δ) (hδ : ∀ v, δ ≤ G.degree v)
    (hD : ∀ v, G.degree v ≤ D) (η K τ : ℝ) (_hη : 0 < η)
    (hτ : 0 < τ) (hτ_one : τ ≤ 1) (hregular : (D : ℝ) ≤ K * (δ : ℝ))
    (hsize : 2 * (M : ℝ) ≤ τ * (δ : ℝ))
    (hprune : τ * K ^ l ≤ η / (2 * (F : ℝ)))
    (hamplify : (((M + 1) * (l + 1) + l * (Fintype.card T - 1) : ℕ) : ℝ) * K ^ l <
      (τ / 2) ^ M * (f l : ℝ) * η / (2 * (F : ℝ)))
    (hheavy : η * (Fintype.card V : ℝ) * (δ : ℝ) ^ l ≤
      (Nat.card {p : Path G l // Heavy f p} : ℝ)) : HeavyConfiguration G f t M := by
  classical
  have hFpos : 0 < F := by have := hf.trans (hF 1 (by omega) (by omega)); omega
  have hFposR : (0 : ℝ) < F := by exact_mod_cast hFpos
  have hMδ : M ≤ δ := by
    have ht : τ * (δ : ℝ) ≤ (δ : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ_one (Nat.cast_nonneg δ)
    have hm : (M : ℝ) ≤ (δ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    exact_mod_cast hm
  let L : ℝ := η * (δ : ℝ) ^ l
  let H := Finset.univ.filter (fun p : Path G l => Heavy f p)
  have hHcard : (Fintype.card V : ℝ) * L ≤ (H.card : ℝ) := by
    dsimp [L, H]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_left_comm, mul_assoc]
      using hheavy
  obtain ⟨v, _hv, hlocal⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := H) (t := Finset.univ) (f := fun p : Path G l => p ⟨1, by omega⟩) (b := L)
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by simpa only [nsmul_eq_mul, Finset.card_univ] using hHcard)
  have hpow : (D : ℝ) ^ l ≤ K ^ l * (δ : ℝ) ^ l := by
    simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg D) hregular l
  have hδpow : (0 : ℝ) < (δ : ℝ) ^ l := pow_pos (by exact_mod_cast hδpos) l
  have hcut : τ * (D : ℝ) ^ l ≤ L / (2 * (F : ℝ)) := by
    calc
      τ * (D : ℝ) ^ l ≤ τ * (K ^ l * (δ : ℝ) ^ l) := mul_le_mul_of_nonneg_left hpow hτ.le
      _ = (τ * K ^ l) * (δ : ℝ) ^ l := by ring
      _ ≤ (η / (2 * (F : ℝ))) * (δ : ℝ) ^ l := mul_le_mul_of_nonneg_right hprune hδpow.le
      _ = L / (2 * (F : ℝ)) := by dsimp [L]; ring
  have hhalf : L / (2 * (F : ℝ)) ≤ L / (F : ℝ) - τ * (D : ℝ) ^ l := by
    have heq : L / (F : ℝ) = 2 * (L / (2 * (F : ℝ))) := by field_simp
    linarith
  have hlarge : (concentrationLoss l M (Fintype.card T) D : ℝ) <
      (τ / 2) ^ M * (f l : ℝ) * (L / (F : ℝ) - τ * (D : ℝ) ^ l) := by
    calc
      (concentrationLoss l M (Fintype.card T) D : ℝ) =
          (((M + 1) * (l + 1) + l * (Fintype.card T - 1) : ℕ) : ℝ) * (D : ℝ) ^ l := by
        rw [concentrationLoss_eq (by omega : 0 < l)]
        push_cast
        rfl
      _ ≤ (((M + 1) * (l + 1) + l * (Fintype.card T - 1) : ℕ) : ℝ) *
          (K ^ l * (δ : ℝ) ^ l) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = (((M + 1) * (l + 1) + l * (Fintype.card T - 1) : ℕ) : ℝ) * K ^ l *
          (δ : ℝ) ^ l := by ring
      _ < ((τ / 2) ^ M * (f l : ℝ) * η / (2 * (F : ℝ))) * (δ : ℝ) ^ l :=
        mul_lt_mul_of_pos_right hamplify hδpow
      _ = (τ / 2) ^ M * (f l : ℝ) * (L / (2 * (F : ℝ))) := by dsimp [L]; ring
      _ ≤ (τ / 2) ^ M * (f l : ℝ) * (L / (F : ℝ) - τ * (D : ℝ) ^ l) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
  apply heavy_concentration_at_vertex t hl f hf (hF (l - 1) (by omega) (by omega)) hFpos
    M D hD v τ hτ.le (hMδ.trans (hδ v))
    (hsize.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hδ v) hτ.le))
    (H.filter (fun p => p ⟨1, by omega⟩ = v)) ?_ ?_ L hlocal hlarge
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  · intro p hp
    exact (Finset.mem_filter.mp hp).2

omit [DecidableRel G.Adj] in
/-- Discharge the path-richness hypotheses of a supplied scaffold. The direct
avoidance bound allows a smaller threshold than the internally-disjoint packing
bound; using the latter is also sufficient. -/
theorem configuration_forces_target {T : Type*} {l F M R : ℕ}
    (t : LevelledTree T l) (f : ℕ → ℕ) (hf : 1 ≤ f 1)
    (hF : ∀ m, 0 < m → m < l → f m ≤ F)
    (hthreshold : R * (l - 1) * F ^ 2 ≤ f l) {Target : Prop}
    (hforce : TargetForcing G t M R Target) (hc : HeavyConfiguration G f t M) : Target := by
  obtain ⟨v, S, e, hScard, hS, he, hparent, havoid, hrich⟩ := hc
  apply hforce v S hScard hS e he hparent havoid
  intro x hx a ha U hU
  obtain ⟨p, _hp, hpx, hpy, hav⟩ := heavyPair_avoids f hf hF hthreshold (hrich x hx a ha) U hU.le
  refine ⟨p, hpx, hpy, ?_⟩
  intro i
  exact hav ⟨i.val + 1, by omega⟩ (by change 0 < i.val + 1; omega)
    (by change i.val + 1 < l; omega)

/-- The scarcity conclusion with the scaffold's target-forcing property supplied
explicitly. This is a strict bound on *all* oriented admissible-but-not-good
paths, and does not assume a codegree restriction. -/
theorem heavy_scarcity_of_forcing [Nonempty V] {T : Type*} [Fintype T] {l F : ℕ}
    (t : LevelledTree T l) (hl : 2 ≤ l) (f : ℕ → ℕ) (hf : 1 ≤ f 1)
    (hF : ∀ m, 0 < m → m < l → f m ≤ F)
    (M R D δ : ℕ) (hδpos : 0 < δ) (hδ : ∀ v, δ ≤ G.degree v)
    (hD : ∀ v, G.degree v ≤ D) (η K τ : ℝ) (hη : 0 < η)
    (hτ : 0 < τ) (hτ_one : τ ≤ 1) (hregular : (D : ℝ) ≤ K * (δ : ℝ))
    (hsize : 2 * (M : ℝ) ≤ τ * (δ : ℝ))
    (hprune : τ * K ^ l ≤ η / (2 * (F : ℝ)))
    (hamplify : (((M + 1) * (l + 1) + l * (Fintype.card T - 1) : ℕ) : ℝ) * K ^ l <
      (τ / 2) ^ M * (f l : ℝ) * η / (2 * (F : ℝ)))
    (hthreshold : R * (l - 1) * F ^ 2 ≤ f l) {Target : Prop}
    (hforce : TargetForcing G t M R Target) (hfree : ¬ Target) :
    (Nat.card {p : Path G l // Heavy f p} : ℝ) <
      η * (Fintype.card V : ℝ) * (δ : ℝ) ^ l := by
  by_contra hn
  have hc := heavy_concentration t hl f hf hF M D δ hδpos hδ hD η K τ hη hτ hτ_one
    hregular hsize hprune hamplify (le_of_not_gt hn)
  exact hfree (configuration_forces_target t f hf hF hthreshold hforce hc)

/-- The parameter from the research argument satisfies the pruning inequality
with equality. In particular it depends only on earlier thresholds, not on `f l`.
The amplification inequality can therefore be met by choosing the new threshold
large enough. -/
theorem standard_pruning_parameter (η K : ℝ) (l F : ℕ) (hη : 0 < η) (hη_one : η ≤ 1)
    (hK : 1 ≤ K) (hF : 1 ≤ F) :
    let τ := η / (2 * K ^ l * (F : ℝ))
    0 < τ ∧ τ ≤ 1 ∧ τ * K ^ l = η / (2 * (F : ℝ)) := by
  have hKpow : 1 ≤ K ^ l := one_le_pow₀ hK
  have hFone : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have hKpos : 0 < K ^ l := lt_of_lt_of_le zero_lt_one hKpow
  have hFpos : (0 : ℝ) < F := lt_of_lt_of_le zero_lt_one hFone
  have hden : 0 < 2 * K ^ l * (F : ℝ) := by positivity
  dsimp
  refine ⟨div_pos hη hden, (div_le_one₀ hden).mpr ?_, ?_⟩
  · have hp : (1 : ℝ) ≤ K ^ l * (F : ℝ) := one_le_mul_of_one_le_of_one_le hKpow hFone
    nlinarith
  · field_simp

end GoodPaths

end Erdos571Proof
