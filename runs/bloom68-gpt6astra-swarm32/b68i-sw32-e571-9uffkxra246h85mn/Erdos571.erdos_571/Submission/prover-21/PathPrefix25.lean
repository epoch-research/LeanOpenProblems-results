import Submission.PathFan25

/-!
# Prefix averaging for raw path vectors

A vector with `a + k` edges is split into its first `a` edges and its last
`k` edges, with the cut vertex belonging to both pieces.  Bounded degree
bounds the number of prefixes by `D ^ a`.  A largest prefix fiber therefore
gives a large family of tails.  Explicit original-vector witnesses preserve
any additional endpoint or vertex restrictions imposed on the input family.
No simplicity assumption is needed for averaging.
-/

namespace Erdos571.PathPrefix25

open Finset

variable {V : Type*}

/-- The first `a` edges, including the cut vertex. -/
def «prefix» (a k : ℕ) (p : Fin (a + k + 1) → V) : Fin (a + 1) → V :=
  fun i => p ⟨i.val, by omega⟩

/-- The last `k` edges, starting at the cut vertex. -/
def tail (a k : ℕ) (p : Fin (a + k + 1) → V) : Fin (k + 1) → V :=
  fun i => p ⟨a + i.val, by omega⟩

@[simp] theorem prefix_first {a k : ℕ} (p : Fin (a + k + 1) → V) :
    «prefix» a k p 0 = p 0 := rfl

@[simp] theorem prefix_last {a k : ℕ} (p : Fin (a + k + 1) → V) :
    «prefix» a k p (Fin.last a) = p ⟨a, by omega⟩ := rfl

@[simp] theorem tail_first {a k : ℕ} (p : Fin (a + k + 1) → V) :
    tail a k p 0 = p ⟨a, by omega⟩ := rfl

@[simp] theorem tail_last {a k : ℕ} (p : Fin (a + k + 1) → V) :
    tail a k p (Fin.last k) = p (Fin.last (a + k)) := rfl

/-- The two pieces have exactly the intended common cut vertex. -/
theorem tail_first_eq_prefix_last {a k : ℕ} (p : Fin (a + k + 1) → V) :
    tail a k p 0 = «prefix» a k p (Fin.last a) := rfl

/-- The two overlapping pieces determine the original vector. -/
theorem eq_of_prefix_eq_tail_eq {a k : ℕ} {p q : Fin (a + k + 1) → V}
    (hp : «prefix» a k p = «prefix» a k q) (ht : tail a k p = tail a k q) :
    p = q := by
  funext i
  by_cases hi : i.val ≤ a
  · exact congrFun hp ⟨i.val, by omega⟩
  · have h := congrFun ht ⟨i.val - a, by omega⟩
    have he : a + (i.val - a) = i.val := by omega
    simpa only [tail, he] using h

/-- Simplicity of a vector passes to its prefix. -/
theorem injective_prefix {a k : ℕ} {p : Fin (a + k + 1) → V}
    (hp : Function.Injective p) : Function.Injective («prefix» a k p) := by
  intro i j hij
  have h := congrArg Fin.val (hp hij)
  exact Fin.ext h

/-- Simplicity of a vector passes to its tail. -/
theorem injective_tail {a k : ℕ} {p : Fin (a + k + 1) → V}
    (hp : Function.Injective p) : Function.Injective (tail a k p) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val (hp hij)
  change a + i.val = a + j.val at h
  omega

/-- Adjacency is inherited by the prefix, without simplicity. -/
theorem adjacent_prefix {G : SimpleGraph V} {a k : ℕ}
    {p : Fin (a + k + 1) → V} (hp : PathFan25.Adjacent G p) :
    PathFan25.Adjacent G («prefix» a k p) := by
  intro i
  exact hp ⟨i.val, by omega⟩

/-- Adjacency is inherited by the tail, without simplicity. -/
theorem adjacent_tail {G : SimpleGraph V} {a k : ℕ}
    {p : Fin (a + k + 1) → V} (hp : PathFan25.Adjacent G p) :
    PathFan25.Adjacent G (tail a k p) := by
  intro i
  exact hp ⟨a + i.val, by omega⟩

/-- Any pointwise vertex restriction, including forbidden-vertex avoidance,
is inherited by a tail. -/
theorem forall_tail {a k : ℕ} {p : Fin (a + k + 1) → V}
    {R : V → Prop} (hp : ∀ i, R (p i)) : ∀ i, R (tail a k p i) :=
  fun i => hp ⟨a + i.val, by omega⟩

/-- On any fixed-prefix subfamily, passage to the tail is injective. -/
theorem tail_injOn_of_fixed_prefix {a k : ℕ}
    (F : Finset (Fin (a + k + 1) → V)) (u : Fin (a + 1) → V)
    (hprefix : ∀ p ∈ F, «prefix» a k p = u) :
    Set.InjOn (tail a k) (F : Set (Fin (a + k + 1) → V)) := by
  intro p hp q hq ht
  exact eq_of_prefix_eq_tail_eq ((hprefix p hp).trans (hprefix q hq).symm) ht

/-- The image of a fixed-prefix family under `tail` has the same cardinality. -/
theorem card_image_tail_of_fixed_prefix [DecidableEq V] {a k : ℕ}
    (F : Finset (Fin (a + k + 1) → V)) (u : Fin (a + 1) → V)
    (hprefix : ∀ p ∈ F, «prefix» a k p = u) :
    (F.image (tail a k)).card = F.card :=
  Finset.card_image_of_injOn (tail_injOn_of_fixed_prefix F u hprefix)

section Averaging

variable [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- There are at most `D ^ a` distinct prefixes in a fixed-start adjacent family. -/
theorem card_image_prefix_le {D a k : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (a + k + 1) → V)) (x₀ : V)
    (hstart : ∀ p ∈ P, p 0 = x₀)
    (hadj : ∀ p ∈ P, PathFan25.Adjacent G p) :
    (P.image («prefix» a k)).card ≤ D ^ a := by
  apply PathFan25.card_le_pow G hdeg _ x₀
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
    simpa only [prefix_first] using hstart p hp
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
    exact adjacent_prefix (hadj p hp)

/-- Prefix averaging with explicit witnesses in the original family.

The output tail family starts at `u (Fin.last a)` and consists of adjacent
vectors.  It is simple whenever the original family is simple.  Neither
injectivity nor `1 ≤ D` is needed for the cardinality estimate.
The existential witness for each tail also preserves arbitrary additional
restrictions on the original vectors. -/
theorem exists_prefix_tail_family {D a k : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (P : Finset (Fin (a + k + 1) → V)) (x₀ : V) (hP : P.Nonempty)
    (hstart : ∀ p ∈ P, p 0 = x₀)
    (hadj : ∀ p ∈ P, PathFan25.Adjacent G p) :
    ∃ (u : Fin (a + 1) → V) (Q : Finset (Fin (k + 1) → V)),
      u ∈ P.image («prefix» a k) ∧ u 0 = x₀ ∧ PathFan25.Adjacent G u ∧
      Q.Nonempty ∧ P.card ≤ D ^ a * Q.card ∧
      (∀ q ∈ Q, ∃ p ∈ P, «prefix» a k p = u ∧ tail a k p = q) ∧
      (∀ q ∈ Q, q 0 = u (Fin.last a)) ∧
      (∀ q ∈ Q, PathFan25.Adjacent G q) ∧
      ((∀ p ∈ P, Function.Injective p) → ∀ q ∈ Q, Function.Injective q) := by
  classical
  obtain ⟨p₀, hp₀, hmax⟩ := P.exists_max_image
    (fun p => (P.filter (fun r => «prefix» a k r = «prefix» a k p)).card) hP
  let u := «prefix» a k p₀
  let F := P.filter (fun p => «prefix» a k p = u)
  let Q := F.image (tail a k)
  have hFprefix : ∀ p ∈ F, «prefix» a k p = u :=
    fun p hp => (Finset.mem_filter.1 hp).2
  have hQcard : Q.card = F.card := card_image_tail_of_fixed_prefix F u hFprefix
  have hwitness : ∀ q ∈ Q, ∃ p ∈ P, «prefix» a k p = u ∧ tail a k p = q := by
    intro q hq
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.1 hq
    exact ⟨p, (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2, heq⟩
  have hcount : P.card ≤ D ^ a * Q.card := by
    rw [hQcard]
    calc
      P.card = ∑ z ∈ P.image («prefix» a k),
          (P.filter (fun p => «prefix» a k p = z)).card :=
        Finset.card_eq_sum_card_image («prefix» a k) P
      _ ≤ ∑ _z ∈ P.image («prefix» a k), F.card := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
        exact hmax p hp
      _ = (P.image («prefix» a k)).card * F.card := by simp
      _ ≤ D ^ a * F.card :=
        Nat.mul_le_mul_right _ (card_image_prefix_le G hdeg P x₀ hstart hadj)
  refine ⟨u, Q, Finset.mem_image.2 ⟨p₀, hp₀, rfl⟩, hstart p₀ hp₀,
    adjacent_prefix (hadj p₀ hp₀), ?_, hcount, hwitness, ?_, ?_, ?_⟩
  · exact ⟨tail a k p₀, Finset.mem_image.2
      ⟨p₀, Finset.mem_filter.2 ⟨hp₀, rfl⟩, rfl⟩⟩
  · intro q hq
    obtain ⟨p, _, hpref, rfl⟩ := hwitness q hq
    rw [tail_first_eq_prefix_last, hpref]
  · intro q hq
    obtain ⟨p, hp, _, rfl⟩ := hwitness q hq
    exact adjacent_tail (hadj p hp)
  · intro hinj q hq
    obtain ⟨p, hp, _, rfl⟩ := hwitness q hq
    exact injective_tail (hinj p hp)

end Averaging

/-- Cancelling the prefix loss from a strict power bound.
The strict inequality itself supplies any positivity needed for cancellation. -/
theorem tail_card_gt_of_card_le {D a k C N M : ℕ} (hk : 1 ≤ k)
    (hcard : N ≤ D ^ a * M) (hlarge : C * D ^ (a + k - 1) < N) :
    C * D ^ (k - 1) < M := by
  have he : a + k - 1 = a + (k - 1) := by omega
  have hmul : D ^ a * (C * D ^ (k - 1)) < D ^ a * M := by
    calc
      D ^ a * (C * D ^ (k - 1)) = C * D ^ (a + k - 1) := by
        rw [he, pow_add]
        ac_rfl
      _ < N := hlarge
      _ ≤ D ^ a * M := hcard
  exact Nat.lt_of_mul_lt_mul_left hmul

section Quantitative

variable [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Quantitative prefix averaging.  In particular, for `k ≥ 2` the output
family can be supplied directly to the path-fan extraction theorems. -/
theorem exists_prefix_tail_family_of_large {D a k C : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hk : 1 ≤ k)
    (P : Finset (Fin (a + k + 1) → V)) (x₀ : V)
    (hstart : ∀ p ∈ P, p 0 = x₀)
    (hadj : ∀ p ∈ P, PathFan25.Adjacent G p)
    (hlarge : C * D ^ (a + k - 1) < P.card) :
    ∃ (u : Fin (a + 1) → V) (Q : Finset (Fin (k + 1) → V)),
      u ∈ P.image («prefix» a k) ∧ u 0 = x₀ ∧ PathFan25.Adjacent G u ∧
      Q.Nonempty ∧ P.card ≤ D ^ a * Q.card ∧ C * D ^ (k - 1) < Q.card ∧
      (∀ q ∈ Q, ∃ p ∈ P, «prefix» a k p = u ∧ tail a k p = q) ∧
      (∀ q ∈ Q, q 0 = u (Fin.last a)) ∧
      (∀ q ∈ Q, PathFan25.Adjacent G q) ∧
      ((∀ p ∈ P, Function.Injective p) → ∀ q ∈ Q, Function.Injective q) := by
  have hP : P.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hlarge)
  obtain ⟨u, Q, hu, hufirst, huadj, hQ, hcard, hwitness, hQstart, hQadj, hQinj⟩ :=
    exists_prefix_tail_family G hdeg P x₀ hP hstart hadj
  exact ⟨u, Q, hu, hufirst, huadj, hQ, hcard,
    tail_card_gt_of_card_le hk hcard hlarge, hwitness, hQstart, hQadj, hQinj⟩

end Quantitative

/-- Explicit tail witnesses inherit any predicate on the original endpoint. -/
theorem endpoint_restriction_of_witness {a k : ℕ}
    {P : Finset (Fin (a + k + 1) → V)} {u : Fin (a + 1) → V}
    {Q : Finset (Fin (k + 1) → V)} {R : V → Prop}
    (hwitness : ∀ q ∈ Q, ∃ p ∈ P, «prefix» a k p = u ∧ tail a k p = q)
    (hend : ∀ p ∈ P, R (p (Fin.last (a + k)))) :
    ∀ q ∈ Q, R (q (Fin.last k)) := by
  intro q hq
  obtain ⟨p, hp, _, rfl⟩ := hwitness q hq
  simpa only [tail_last] using hend p hp

/-- Explicit tail witnesses inherit any pointwise vertex restriction.
For avoidance of `B`, take `R v := v ∉ B`. -/
theorem vertex_restriction_of_witness {a k : ℕ}
    {P : Finset (Fin (a + k + 1) → V)} {u : Fin (a + 1) → V}
    {Q : Finset (Fin (k + 1) → V)} {R : V → Prop}
    (hwitness : ∀ q ∈ Q, ∃ p ∈ P, «prefix» a k p = u ∧ tail a k p = q)
    (hvertices : ∀ p ∈ P, ∀ i, R (p i)) :
    ∀ q ∈ Q, ∀ i, R (q i) := by
  intro q hq
  obtain ⟨p, hp, _, rfl⟩ := hwitness q hq
  exact forall_tail (hvertices p hp)

end Erdos571.PathPrefix25
