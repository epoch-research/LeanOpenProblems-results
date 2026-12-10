import Submission.ProtectedRotationPaths

/-!
# Actual fixed-end rotations and their full finite class

`rotate` replaces `(q₀,…,qᵢ,qᵢ₊₁,…,qₙ)` by
`(q₀,…,qᵢ,qₙ,qₙ₋₁,…,qᵢ₊₁)` along an original closing edge.
Only proper pivots (`i+2 ≤ n`) are allowed. Legality, reversibility and
preservation of the vertex set are proved, rather than supplied as inputs.
`Reachable` is the full reflexive-transitive closure of these rotations;
`endpoints` contains exactly the nonfixed endpoints of that finite class.
-/

set_option autoImplicit false

namespace ProtectedRotation

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a : V} {n : ℕ}

/-- Reverse precisely the indices strictly after the pivot. -/
def rotationIndex (i k : Fin (n + 1)) : Fin (n + 1) :=
  if h : k.val ≤ i.val then k else ⟨n + i.val + 1 - k.val, by omega⟩

theorem rotationIndex_of_le (i k : Fin (n + 1)) (h : k.val ≤ i.val) :
    rotationIndex i k = k := by simp [rotationIndex, h]

theorem rotationIndex_of_gt (i k : Fin (n + 1)) (h : i.val < k.val) :
    (rotationIndex i k).val = n + i.val + 1 - k.val := by
  simp [rotationIndex, Nat.not_le.mpr h]

theorem rotationIndex_involutive (i : Fin (n + 1)) :
    Function.Involutive (rotationIndex i) := by
  intro k
  by_cases h : k.val ≤ i.val
  · rw [rotationIndex_of_le i k h, rotationIndex_of_le i k h]
  · have hk : i.val < k.val := by omega
    have hval := rotationIndex_of_gt i k hk
    have hgt : i.val < (rotationIndex i k).val := by omega
    apply Fin.ext
    rw [rotationIndex_of_gt i _ hgt, hval]
    omega

@[simp] theorem rotationIndex_zero (i : Fin (n + 1)) : rotationIndex i 0 = 0 :=
  rotationIndex_of_le i 0 (by simp)

@[simp] theorem rotationIndex_self (i : Fin (n + 1)) : rotationIndex i i = i :=
  rotationIndex_of_le i i le_rfl

theorem rotationIndex_last (i : Fin (n + 1)) (hi : i.val < n) :
    rotationIndex i (Fin.last n) = ⟨i.val + 1, by omega⟩ := by
  apply Fin.ext
  rw [rotationIndex_of_gt i _ (by simpa using hi)]
  simp only [Fin.val_last]
  omega

theorem rotationIndex_next (i : Fin (n + 1)) (hi : i.val < n) :
    rotationIndex i ⟨i.val + 1, by omega⟩ = Fin.last n := by
  rw [← rotationIndex_last i hi]
  exact rotationIndex_involutive i (Fin.last n)

/-- Every consecutive pair after reversal is an old consecutive pair in
one orientation, except for the one inserted pivot-to-endpoint edge. -/
theorem rotationIndex_consecutive (i : Fin (n + 1)) (hi : i.val < n)
    (k : ℕ) (hk : k < n) :
    (∃ (j : ℕ) (hj : j < n),
      rotationIndex i ⟨k, by omega⟩ = ⟨j, by omega⟩ ∧
      rotationIndex i ⟨k + 1, by omega⟩ = ⟨j + 1, by omega⟩) ∨
    (rotationIndex i ⟨k, by omega⟩ = i ∧
      rotationIndex i ⟨k + 1, by omega⟩ = Fin.last n) ∨
    (∃ (j : ℕ) (hj : j < n),
      rotationIndex i ⟨k, by omega⟩ = ⟨j + 1, by omega⟩ ∧
      rotationIndex i ⟨k + 1, by omega⟩ = ⟨j, by omega⟩) := by
  rcases lt_trichotomy k i.val with h | h | h
  · left
    exact ⟨k, hk, rotationIndex_of_le _ _ (by simp; omega),
      rotationIndex_of_le _ _ (by simp; omega)⟩
  · right; left
    subst k
    exact ⟨rotationIndex_self i, rotationIndex_next i hi⟩
  · right; right
    refine ⟨n + i.val - k, by omega, ?_, ?_⟩
    · apply Fin.ext
      rw [rotationIndex_of_gt i _ (by simpa using h)]
      dsimp only
      omega
    · apply Fin.ext
      rw [rotationIndex_of_gt i _ (by simp; omega)]
      dsimp only
      omega

namespace IndexedPath

/-- Proper fixed-end Pósa rotation. All path and graph conditions are proved. -/
def rotate (p : IndexedPath G a n) (i : Fin (n + 1)) (hi : i.val + 2 ≤ n)
    (hc : G.Adj (p i) p.last) : IndexedPath G a n where
  vertex := fun k => p (rotationIndex i k)
  injective := p.injective.comp (rotationIndex_involutive i).injective
  root := by simpa using p.root
  adjacent := by
    intro k hk
    obtain h | h | h := rotationIndex_consecutive i (by omega) k hk
    · obtain ⟨j, hj, h₀, h₁⟩ := h
      rw [h₀, h₁]
      exact p.adjacent j hj
    · rw [h.1, h.2]
      exact hc
    · obtain ⟨j, hj, h₀, h₁⟩ := h
      rw [h₀, h₁]
      exact (p.adjacent j hj).symm

@[simp] theorem rotate_apply (p : IndexedPath G a n) (i : Fin (n + 1))
    (hi : i.val + 2 ≤ n) (hc : G.Adj (p i) p.last) (k : Fin (n + 1)) :
    p.rotate i hi hc k = p (rotationIndex i k) := rfl

@[simp] theorem rotate_pivot (p : IndexedPath G a n) (i : Fin (n + 1))
    (hi : i.val + 2 ≤ n) (hc : G.Adj (p i) p.last) :
    p.rotate i hi hc i = p i := by simp

@[simp] theorem last_rotate (p : IndexedPath G a n) (i : Fin (n + 1))
    (hi : i.val + 2 ≤ n) (hc : G.Adj (p i) p.last) :
    (p.rotate i hi hc).last = p ⟨i.val + 1, by omega⟩ := by
  simp only [last, rotate_apply, rotationIndex_last i (by omega)]

/-- The deleted original path edge is the reverse rotation's closing edge. -/
theorem rotate_closing (p : IndexedPath G a n) (i : Fin (n + 1))
    (hi : i.val + 2 ≤ n) (hc : G.Adj (p i) p.last) :
    G.Adj (p.rotate i hi hc i) (p.rotate i hi hc).last := by
  simpa only [rotate_pivot, last_rotate] using p.adjacent i.val (by omega)

@[simp] theorem rotate_rotate (p : IndexedPath G a n) (i : Fin (n + 1))
    (hi : i.val + 2 ≤ n) (hc : G.Adj (p i) p.last) :
    (p.rotate i hi hc).rotate i hi (p.rotate_closing i hi hc) = p := by
  ext k
  simp only [rotate_apply]
  rw [rotationIndex_involutive i k]

/-- Every original vertex is retained, and no new label is introduced. -/
theorem range_rotate (p : IndexedPath G a n) (i : Fin (n + 1))
    (hi : i.val + 2 ≤ n) (hc : G.Adj (p i) p.last) :
    Set.range (p.rotate i hi hc).vertex = Set.range p.vertex := by
  ext v
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨rotationIndex i k, hk⟩
  · rintro ⟨k, rfl⟩
    refine ⟨rotationIndex i k, ?_⟩
    simp only [rotate_apply]
    rw [rotationIndex_involutive i k]

/-- The only possibly new path edge is the actual closing edge. -/
theorem neighbor_rotate {p : IndexedPath G a n} {i : Fin (n + 1)}
    {hi : i.val + 2 ≤ n} {hc : G.Adj (p i) p.last} {x y : V}
    (h : (p.rotate i hi hc).Neighbor x y) :
    p.Neighbor x y ∨ (x = p i ∧ y = p.last) ∨ (y = p i ∧ x = p.last) := by
  obtain ⟨k, hk, hxy⟩ := h
  simp only [rotate_apply] at hxy
  obtain h | h | h := rotationIndex_consecutive i (by omega) k hk
  · obtain ⟨j, hj, h₀, h₁⟩ := h
    rw [h₀, h₁] at hxy
    exact Or.inl ⟨j, hj, hxy⟩
  · rw [h.1, h.2] at hxy
    rcases hxy with hxy | hxy
    · exact Or.inr (Or.inl ⟨hxy.1.symm, hxy.2.symm⟩)
    · exact Or.inr (Or.inr ⟨hxy.1.symm, hxy.2.symm⟩)
  · obtain ⟨j, hj, h₀, h₁⟩ := h
    rw [h₀, h₁] at hxy
    exact Or.inl ⟨j, hj, by tauto⟩

/-- A single *proper* rotation, with no additional restriction on its pivot. -/
def Rotation (p q : IndexedPath G a n) : Prop :=
  ∃ (i : Fin (n + 1)) (hi : i.val + 2 ≤ n) (hc : G.Adj (p i) p.last),
    q = p.rotate i hi hc

/-- Full finite reachability, allowing any finite sequence of proper rotations. -/
def Reachable (p q : IndexedPath G a n) : Prop := Relation.ReflTransGen Rotation p q

theorem Rotation.symm {p q : IndexedPath G a n} (h : p.Rotation q) : q.Rotation p := by
  obtain ⟨i, hi, hc, rfl⟩ := h
  exact ⟨i, hi, p.rotate_closing i hi hc, (p.rotate_rotate i hi hc).symm⟩

theorem Reachable.refl (p : IndexedPath G a n) : p.Reachable p := Relation.ReflTransGen.refl

theorem Reachable.single {p q : IndexedPath G a n} (h : p.Rotation q) : p.Reachable q :=
  Relation.ReflTransGen.single h

theorem Reachable.trans {p q r : IndexedPath G a n} (h : p.Reachable q)
    (h' : q.Reachable r) : p.Reachable r := Relation.ReflTransGen.trans h h'

theorem Reachable.symm {p q : IndexedPath G a n} (h : p.Reachable q) : q.Reachable p := by
  induction h with
  | refl => exact Reachable.refl _
  | @tail q r hpq hqr ih => exact (Reachable.single hqr.symm).trans ih

theorem Reachable.range_eq {p q : IndexedPath G a n} (h : p.Reachable q) :
    Set.range q.vertex = Set.range p.vertex := by
  induction h with
  | refl => rfl
  | @tail q r hpq hqr ih =>
    obtain ⟨i, hi, hc, rfl⟩ := hqr
    exact (q.range_rotate i hi hc).trans ih

section Finite

variable [Fintype V] [DecidableEq V]

/-- The entire finite rotation class, not a proposed closed subcollection. -/
noncomputable def rotationClass (p : IndexedPath G a n) : Finset (IndexedPath G a n) := by
  classical
  exact Finset.univ.filter (p.Reachable ·)

omit [DecidableEq V] in
@[simp] theorem mem_rotationClass (p q : IndexedPath G a n) :
    q ∈ p.rotationClass ↔ p.Reachable q := by
  classical
  simp [rotationClass]

/-- Exactly all moving endpoints of the full rotation class. -/
noncomputable def endpoints (p : IndexedPath G a n) : Finset V :=
  p.rotationClass.image last

@[simp] theorem mem_endpoints (p : IndexedPath G a n) (v : V) :
    v ∈ p.endpoints ↔ ∃ q : IndexedPath G a n, p.Reachable q ∧ q.last = v := by
  simp [endpoints]

theorem last_mem_endpoints (p : IndexedPath G a n) : p.last ∈ p.endpoints :=
  (p.mem_endpoints p.last).mpr ⟨p, Reachable.refl p, rfl⟩

theorem endpoints_nonempty (p : IndexedPath G a n) : p.endpoints.Nonempty :=
  ⟨p.last, p.last_mem_endpoints⟩

theorem Reachable.last_mem {p q : IndexedPath G a n} (h : p.Reachable q) :
    q.last ∈ p.endpoints := (p.mem_endpoints q.last).mpr ⟨q, h, rfl⟩

/-- On a positive-length rooted path, the fixed root is never a moving endpoint. -/
theorem root_not_mem_endpoints (p : IndexedPath G a n) (hn : 0 < n) : a ∉ p.endpoints := by
  intro ha
  obtain ⟨q, _, hq⟩ := (p.mem_endpoints a).mp ha
  have heq : q (Fin.last n) = q 0 := hq.trans q.root.symm
  have hi := congrArg Fin.val (q.injective heq)
  simp only [Fin.val_last, Fin.val_zero] at hi
  omega

theorem Reachable.endpoints_eq {p q : IndexedPath G a n} (h : p.Reachable q) :
    q.endpoints = p.endpoints := by
  ext v
  simp only [mem_endpoints]
  constructor
  · rintro ⟨r, hqr, hr⟩
    exact ⟨r, h.trans hqr, hr⟩
  · rintro ⟨r, hpr, hr⟩
    exact ⟨r, h.symm.trans hpr, hr⟩

end Finite
end IndexedPath
end ProtectedRotation
