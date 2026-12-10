import Submission.Base

/-! # Ordered path systems with designated movable heads -/
namespace E184

/-- A partition by simple vertex words; singleton words are allowed as temporary paths. -/
def PathFam (v : Nodes) (e : Edges) (ps : List (List ℕ)) : Prop :=
  Tiles (ps.map pedges) e ∧ ∀ p ∈ ps, p.Nodup ∧ p ≠ [] ∧ ∀ a ∈ p, a ∈ v

/-- Loads count paths, including the temporary singleton paths. -/
def hload (ps : List (List ℕ)) (a : ℕ) : ℕ := (ps.map List.head?).count (some a)
def tload (ps : List (List ℕ)) (a : ℕ) : ℕ := (ps.map List.getLast?).count (some a)

@[simp] theorem hload_nil (a : ℕ) : hload [] a = 0 := rfl
@[simp] theorem tload_nil (a : ℕ) : tload [] a = 0 := rfl
@[simp] theorem hload_cons (p : List ℕ) (ps : List (List ℕ)) (a : ℕ) :
    hload (p::ps) a = hload ps a + (if p.head? = some a then 1 else 0) := by
  simp [hload, List.count_cons, beq_iff_eq]
@[simp] theorem tload_cons (p : List ℕ) (ps : List (List ℕ)) (a : ℕ) :
    tload (p::ps) a = tload ps a + (if p.getLast? = some a then 1 else 0) := by
  simp [tload, List.count_cons, beq_iff_eq]

/-- The insertion interface transfers one designated head from `z` to `x` and leaves all
fixed tails unchanged. Having a head available on all of the neighbors of `x` suffices. -/
def PathMove : Prop := ∀ {v : Nodes} {e : Edges} {ps : List (List ℕ)} {x z : ℕ},
  PathFam v e ps → x ∈ v → x ≠ z → s(x,z) ∉ e →
  (∀ u, u = z ∨ s(x,u) ∈ e → 0 < hload ps u) →
  ∃ qs, PathFam v (insert s(x,z) e) qs ∧ qs.length = ps.length ∧
    (∀ a, hload qs a + (if z = a then 1 else 0) = hload ps a + (if x = a then 1 else 0)) ∧
    (∀ a, tload qs a = tload ps a)

/-- An unfiltered solution at bounded head and tail loads, retaining the trivial words. -/
def PathBundle (v : Nodes) (e : Edges) : Prop :=
  ∃ ps, PathFam v e ps ∧ ps.length = 2 * v.card ∧
    (∀ a ∈ v, 1 ≤ hload ps a ∧ hload ps a ≤ 3) ∧
    (∀ a ∈ v, tload ps a = 2) ∧
    (∀ a ∈ v, (∀ z, s(a,z) ∉ e) → hload ps a = 2)

/-- The blocker rotation reverses the nonempty portion before `x` in a word starting at `z`. -/
def PathRotate : Prop := ∀ {p : List ℕ} {x z : ℕ}, p.Nodup → p.head? = some z → x ∈ p →
  x ≠ z → s(x,z) ∉ pedges p → ∃ (q : List ℕ) (w : ℕ), q.Perm p ∧ q.head? = some w ∧
    q.getLast? = p.getLast? ∧ w ≠ x ∧ w ≠ z ∧ s(x,w) ∈ pedges p ∧
    pedges q = insert s(x,z) ((pedges p).erase s(x,w))

end E184
