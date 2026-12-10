import Submission.Interfaces

/-! Indexed simple paths and Pósa rotations. Only the values at indices `0, …, n`
are used for a path of length `n`. -/
namespace EG184.PR

abbrev Word := ℕ → ℕ

structure Path (V : Finset ℕ) (E : Edges) (n : ℕ) (p : Word) : Prop where
  inside : ∀ i, i ≤ n → p i ∈ V
  simple : ∀ {i j}, i ≤ n → j ≤ n → p i = p j → i = j
  link : ∀ i, i < n → s(p i, p (i+1)) ∈ E

variable {V : Finset ℕ} {E : Edges} {n k i x : ℕ} {p q : Word}

def verts (n : ℕ) (p : Word) : Finset ℕ := (Finset.range (n+1)).image p

@[simp] theorem mem_verts : x ∈ verts n p ↔ ∃ i ≤ n, p i = x := by
  simp [verts]

theorem Path.verts_sub (h : Path V E n p) : verts n p ⊆ V := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_verts.mp hx
  exact h.inside _ hi

theorem Path.injOn (h : Path V E n p) : Set.InjOn p (Finset.range (n+1) : Finset ℕ) :=
  fun _ hi _ hj => h.simple (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem Path.length_bound (h : Path V E n p) : n+1 ≤ V.card := by
  have hc := Finset.card_le_card h.verts_sub
  simpa [verts, Finset.card_image_of_injOn h.injOn] using hc

theorem edge_symm {a b : ℕ} (h : s(a,b) ∈ E) : s(b,a) ∈ E := Sym2.eq_swap ▸ h

/-- Append a neighbor not yet on the path. -/
theorem Path.extend (h : Path V E n p) (hx : x ∈ nbr V E (p n)) (hn : x ∉ verts n p) :
    ∃ r, Path V E (n+1) r := by
  let r : Word := fun i => if i ≤ n then p i else x
  have miss : ∀ i ≤ n, p i ≠ x := fun i hi he => hn (mem_verts.mpr ⟨i, hi, he⟩)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro i hi
    by_cases ha : i ≤ n
    · simpa [r, ha] using h.inside i ha
    · simpa [r, ha] using (mem_nbr.mp hx).1
  · intro i j hi hj he
    by_cases ha : i ≤ n <;> by_cases hb : j ≤ n
    · exact h.simple ha hb (by simpa [r, ha, hb] using he)
    · exact (miss i ha (by simpa [r, ha, hb] using he)).elim
    · exact (miss j hb (by simpa [r, ha, hb] using he.symm)).elim
    · omega
  · intro i hi
    by_cases ha : i < n
    · simpa [r, ha.le, show i+1 ≤ n by omega] using h.link i ha
    · obtain rfl : i = n := by omega
      simpa [r] using (mem_nbr.mp hx).2

def Longest (V : Finset ℕ) (E : Edges) (n : ℕ) := ∀ {m q}, Path V E m q → m ≤ n

theorem exists_longest (hV : V.Nonempty) : ∃ n p, Path V E n p ∧ Longest V E n := by
  classical
  obtain ⟨a, ha⟩ := hV
  let P (m : ℕ) := ∃ q, Path V E m q
  have hz : P 0 := ⟨fun _ => a, fun _ _ => ha, by intros; omega, by intros; omega⟩
  obtain ⟨p, hp⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le V.card) hz
  refine ⟨_, p, hp, ?_⟩
  intro m q hq
  exact Nat.le_findGreatest (P := P) (by have := hq.length_bound; omega) ⟨q, hq⟩

theorem trapped (hl : Longest V E n) (h : Path V E n p) (hx : x ∈ nbr V E (p n)) :
    x ∈ verts n p := by
  by_contra hn
  obtain ⟨r, hr⟩ := h.extend hx hn
  have := hl hr
  omega

/-- Reverse the indices strictly after the pivot `k`. -/
def revIdx (n k i : ℕ) := if i ≤ k then i else n+k+1-i

theorem revIdx_le (hi : i ≤ n) : revIdx n k i ≤ n := by unfold revIdx; split <;> omega

theorem revIdx_twice (hi : i ≤ n) : revIdx n k (revIdx n k i) = i := by
  by_cases h : i ≤ k
  · simp [revIdx, h]
  · have h' : ¬ n+k+1-i ≤ k := by omega
    simp only [revIdx, if_neg h, if_neg h']; omega

def turn (n k : ℕ) (q : Word) : Word := fun i => q (revIdx n k i)

theorem turn_before (hi : i ≤ k) : turn n k q i = q i := by simp [turn, revIdx, hi]

theorem turn_end (hk : k < n) : turn n k q n = q (k+1) := by
  simp [turn, revIdx, hk.not_ge, show n+k+1-n = k+1 by omega]

theorem verts_turn : verts n (turn n k q) = verts n q := by
  ext x
  simp only [mem_verts]
  constructor <;> rintro ⟨i, hi, rfl⟩
  · exact ⟨_, revIdx_le hi, rfl⟩
  · exact ⟨revIdx n k i, revIdx_le hi, by simp [turn, revIdx_twice hi]⟩

/-- Membership as an unordered consecutive pair on a path. -/
def Link (n : ℕ) (q : Word) (e : Sym2 ℕ) := ∃ i < n, s(q i, q (i+1)) = e

/-- The only potentially new edge in the rotation joins pivot and old end. -/
theorem turn_link (hk : k < n) (hi : i < n) :
    s(turn n k q i, turn n k q (i+1)) = s(q k, q n) ∨
      Link n q s(turn n k q i, turn n k q (i+1)) := by
  rcases lt_trichotomy i k with hb | rfl | ha
  · exact Or.inr ⟨i, hi, by rw [turn_before hb.le, turn_before (by omega : i+1 ≤ k)]⟩
  · left
    simp [turn, revIdx, show n+i+1-(i+1) = n by omega]
  · let a := n+k+1-(i+1)
    have h1 : revIdx n k i = a+1 := by rw [revIdx, if_neg ha.not_ge]; dsimp [a]; omega
    have h2 : revIdx n k (i+1) = a := if_neg (by omega)
    exact Or.inr ⟨a, by dsimp [a]; omega, by simp only [turn, h1, h2]; exact Sym2.eq_swap⟩

theorem Path.turn (h : Path V E n q) (hk : k < n) (ha : s(q k,q n) ∈ E) :
    Path V E n (PR.turn n k q) := by
  constructor
  · exact fun _ hi => h.inside _ (revIdx_le hi)
  · intro i j hi hj he
    have hij := h.simple (revIdx_le hi) (revIdx_le hj) he
    simpa only [revIdx_twice hi, revIdx_twice hj] using congrArg (revIdx n k) hij
  · intro i hi
    rcases turn_link (q := q) hk hi with he | ⟨a, hlt, he⟩
    · rwa [he]
    · exact he ▸ h.link a hlt

/-- The orbit generated by rotations fixing index zero. -/
inductive Reach (E : Edges) (n : ℕ) (p : Word) : Word → Prop
  | base : Reach E n p p
  | step {q : Word} {k : ℕ} : Reach E n p q → k < n → s(q k,q n) ∈ E →
      Reach E n p (turn n k q)

theorem Reach.valid (h : Reach E n p q) (hp : Path V E n p) : Path V E n q := by
  induction h with
  | base => exact hp
  | step _ hk ha ih => exact ih.turn hk ha

theorem Reach.verts_eq (h : Reach E n p q) : verts n q = verts n p := by
  induction h with
  | base => rfl
  | step _ _ _ ih => exact verts_turn.trans ih

end EG184.PR
