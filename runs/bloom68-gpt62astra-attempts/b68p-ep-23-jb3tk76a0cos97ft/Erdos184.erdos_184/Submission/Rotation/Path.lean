import FormalConjecturesUtil

/-!
# Indexed paths for Pósa rotations

Only the indices `0, …, n` of a length-`n` path are used. Leaving the vertex function
unrestricted outside this interval avoids casts when reversing a suffix.
-/

namespace ErdosGallaiRotation

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- A simple path with `n` edges, indexed from zero. -/
structure Path (G : SimpleGraph V) (n : ℕ) where
  v : ℕ → V
  inj : ∀ {i j}, i ≤ n → j ≤ n → v i = v j → i = j
  adj : ∀ i, i < n → G.Adj (v i) (v (i + 1))

namespace Path

/-- Membership in the vertex set of an indexed path. -/
def HasVertex (P : Path G n) (x : V) : Prop := ∃ i, i ≤ n ∧ P.v i = x

lemma hasVertex_at (P : Path G n) {i : ℕ} (hi : i ≤ n) : P.HasVertex (P.v i) :=
  ⟨i, hi, rfl⟩

/-- Reindex by reversing the positions strictly after `j`. -/
def flip (n j i : ℕ) : ℕ := if i ≤ j then i else n - i + j + 1

lemma flip_of_le {i j : ℕ} (h : i ≤ j) : flip n j i = i := by simp [flip, h]

lemma flip_le {i j : ℕ} (hi : i ≤ n) : flip n j i ≤ n := by
  unfold flip
  split <;> omega

lemma flip_invol {i j : ℕ} (hi : i ≤ n) : flip n j (flip n j i) = i := by
  by_cases h : i ≤ j
  · simp [flip_of_le h]
  · have h' : ¬ n - i + j + 1 ≤ j := by omega
    simp only [flip, if_neg h, if_neg h']
    omega

lemma flip_end {j : ℕ} (hj : j < n) : flip n j n = j + 1 := by
  simp [flip, Nat.not_le_of_gt hj]

lemma flip_after_pivot {j : ℕ} (hj : j < n) : flip n j (j + 1) = n := by
  simp only [flip, show ¬ j + 1 ≤ j by omega, if_false]
  omega

/-- Any symmetric consecutive-pair property survives suffix reversal, provided the
new edge between the pivot and old end also has the property. -/
lemma along_flip {R : V → V → Prop} (hs : ∀ {x y}, R x y → R y x)
    {v : ℕ → V} {j : ℕ} (hj : j < n) (h : ∀ i, i < n → R (v i) (v (i + 1)))
    (hc : R (v j) (v n)) (i : ℕ) (hi : i < n) :
    R (v (flip n j i)) (v (flip n j (i + 1))) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [flip_of_le hlt.le, flip_of_le (show i+1 ≤ j by omega)]
    exact h i hi
  · simpa only [flip_of_le le_rfl, flip_after_pivot hj] using hc
  · have he : flip n j i = flip n j (i + 1) + 1 := by
      simp only [flip, if_neg (show ¬ i ≤ j by omega), if_neg (show ¬ i + 1 ≤ j by omega)]
      omega
    have hle := flip_le (j := j) hi.le
    rw [he]
    exact hs (h _ (by omega))

/-- Pósa rotation fixing the prefix through `j`. At `j = n-1` this is the identity
on the path's vertices; allowing that case treats a neighbor at the penultimate
position uniformly. -/
def rotate (P : Path G n) (j : ℕ) (hj : j < n) (hc : G.Adj (P.v j) (P.v n)) : Path G n where
  v i := P.v (flip n j i)
  inj := by
    intro i k hi hk he
    have he' := P.inj (flip_le (j := j) hi) (flip_le (j := j) hk) he
    simpa only [flip_invol (j := j) hi, flip_invol (j := j) hk] using congrArg (flip n j) he'
  adj := along_flip (fun h ↦ h.symm) hj P.adj hc

lemma rotate_end (P : Path G n) (j hj hc) : (P.rotate j hj hc).v n = P.v (j + 1) := by
  simp only [rotate, flip_end hj]

lemma hasVertex_rotate (P : Path G n) (j hj hc) (x : V) :
    (P.rotate j hj hc).HasVertex x ↔ P.HasVertex x := by
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨flip n j i, flip_le (j := j) hi, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨flip n j i, flip_le (j := j) hi, by simpa only [rotate, flip_invol (j := j) hi] using he⟩

/-- Adjoin a fresh neighbor of the last vertex to obtain a longer simple path. -/
def snoc (P : Path G n) (x : V) (ha : G.Adj (P.v n) x) (hx : ¬ P.HasVertex x) :
    Path G (n + 1) where
  v i := if i ≤ n then P.v i else x
  inj := by
    intro i j hi hj he
    split_ifs at he with h₁ h₂ h₂
    · exact P.inj h₁ h₂ he
    · exact (hx ⟨i, h₁, he⟩).elim
    · exact (hx ⟨j, h₂, he.symm⟩).elim
    · omega
  adj := by
    intro i hi
    by_cases h : i < n
    · simpa only [if_pos h.le, if_pos (show i + 1 ≤ n by omega)] using P.adj i h
    · obtain rfl : i = n := by omega
      simpa using ha

/-- Being of maximum length depends only on `n`, not on the particular path. -/
def MaxLength (G : SimpleGraph V) (n : ℕ) : Prop := ∀ {m}, Path G m → m ≤ n

lemma length_bound [Fintype V] (P : Path G n) : n ≤ Fintype.card V := by
  have hinj : Function.Injective (fun i : Fin (n + 1) ↦ P.v i.val) := by
    intro i j he
    exact Fin.ext (P.inj (by omega) (by omega) he)
  have h := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at h
  omega

lemma exists_longest (G : SimpleGraph V) [Fintype V] [Nonempty V] :
    ∃ n, Nonempty (Path G n) ∧ MaxLength G n := by
  classical
  let has : ℕ → Prop := fun m ↦ Nonempty (Path G m)
  have hz : has 0 := ⟨{
    v := fun _ ↦ Classical.arbitrary V
    inj := by intros; omega
    adj := by intros; omega }⟩
  exact ⟨Nat.findGreatest has (Fintype.card V), Nat.findGreatest_spec (Nat.zero_le _) hz,
    fun P ↦ Nat.le_findGreatest P.length_bound ⟨P⟩⟩

/-- Every neighbor of the end of a longest path occurs *before* the end. -/
lemma neighbor_position (P : Path G n) (hm : MaxLength G n) {x : V} (ha : G.Adj (P.v n) x) :
    ∃ i, i < n ∧ P.v i = x := by
  have hx : P.HasVertex x := by
    by_contra h
    have := hm (P.snoc x ha h)
    omega
  obtain ⟨i, hi, he⟩ := hx
  refine ⟨i, lt_of_le_of_ne hi ?_, he⟩
  intro h
  exact ha.ne (h ▸ he)

end Path

end ErdosGallaiRotation
