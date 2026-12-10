import Submission.Base

/-! Longest paths and endpoint rotations. A path of `m` edges is represented
by its values at the indices `0, ..., m`; values outside this interval do not matter. -/
namespace EG184.RotProof
open Finset

structure Path (E : Edges) (V : Finset ℕ) (m : ℕ) (p : ℕ → ℕ) : Prop where
  support : ∀ i ≤ m, p i ∈ V
  inj : ∀ {i j}, i ≤ m → j ≤ m → p i = p j → i = j
  edge : ∀ i < m, s(p i, p (i+1)) ∈ E

variable {E : Edges} {V : Finset ℕ} {m : ℕ} {p q : ℕ → ℕ}

def Occurs (m : ℕ) (p : ℕ → ℕ) (x : ℕ) : Prop := ∃ i ≤ m, p i = x

lemma Path.bound (hp : Path E V m p) : m+1 ≤ V.card := by
  have hi : Set.InjOn p (↑(range (m+1)) : Set ℕ) := by
    intro i hi j hj he
    exact hp.inj (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj)) he
  have hs : (range (m+1)).image p ⊆ V := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hp.support i (Nat.le_of_lt_succ (mem_range.mp hi))
  simpa only [card_image_of_injOn hi, card_range] using card_le_card hs

def Maximal (E : Edges) (V : Finset ℕ) (m : ℕ) : Prop :=
  ∀ n q, Path E V n q → n ≤ m

lemma longest (E : Edges) (V : Finset ℕ) (hne : V.Nonempty) :
    ∃ m p, Path E V m p ∧ Maximal E V m := by
  classical
  let S (n : ℕ) := ∃ p, Path E V n p
  obtain ⟨v,hv⟩ := hne
  have h0 : S 0 := ⟨fun _ => v, ⟨fun _ _ => hv, by intros; omega, by intros; omega⟩⟩
  obtain ⟨p,hp⟩ := Nat.findGreatest_spec (P := S) (Nat.zero_le V.card) h0
  refine ⟨_,p,hp,fun n q hq => Nat.le_findGreatest (P := S) ?_ ⟨q,hq⟩⟩
  exact (Nat.le_succ n).trans hq.bound

/-- Appending a new vertex would contradict maximality. -/
lemma end_spans (hq : Path E V m q) (hm : Maximal E V m) (hOn : On E V)
    {x : ℕ} (hx : s(q m,x) ∈ E) : Occurs m q x := by
  by_contra hn
  have no : ∀ i ≤ m, q i ≠ x := fun i hi he => hn ⟨i,hi,he⟩
  let t i := if i ≤ m then q i else x
  have ht : Path E V (m+1) t := by
    constructor
    · intro i _
      dsimp only [t]; split_ifs with h
      · exact hq.support i h
      · exact (hOn _ _ hx).2.1
    · intro i j hi hj he
      dsimp only [t] at he
      split_ifs at he with h₁ h₂ h₃
      · exact hq.inj h₁ h₂ he
      · exact (no _ h₁ he).elim
      · exact (no _ h₃ he.symm).elim
      · omega
    · intro i hi
      by_cases hl : i < m
      · simpa only [t, if_pos hl.le, if_pos (Nat.succ_le_of_lt hl)] using hq.edge i hl
      · have : i = m := by omega
        subst i; simpa [t] using hx
  have := hm _ _ ht
  omega

/-- The index involution which reverses everything strictly after the pivot `k`. -/
def flipIdx (m k i : ℕ) : ℕ := if i ≤ k then i else m+k+1-i

lemma flip_le {k i : ℕ} (hi : i ≤ m) : flipIdx m k i ≤ m := by
  unfold flipIdx; split <;> omega

lemma flip_flip {k i : ℕ} (hi : i ≤ m) : flipIdx m k (flipIdx m k i) = i := by
  unfold flipIdx; split_ifs <;> omega

lemma flip_last {k : ℕ} (hk : k < m) : flipIdx m k m = k+1 := by
  simp only [flipIdx, if_neg (Nat.not_le.mpr hk)]; omega

def rotate (m k : ℕ) (q : ℕ → ℕ) (i : ℕ) := q (flipIdx m k i)

lemma rotate_prefix {i k : ℕ} (hi : i ≤ k) : rotate m k q i = q i := by
  simp [rotate,flipIdx,hi]

lemma rotate_last {k : ℕ} (hk : k < m) : rotate m k q m = q (k+1) := by
  rw [rotate,flip_last hk]

/-- The only possibly new edge is the pivot--old-end edge. -/
lemma rotate_edge {i k : ℕ} (hi : i < m) :
    s(rotate m k q i, rotate m k q (i+1)) = s(q k,q m) ∨
      ∃ a < m, s(rotate m k q i, rotate m k q (i+1)) = s(q a,q (a+1)) := by
  rcases lt_trichotomy i k with hl|rfl|hg
  · exact Or.inr ⟨i,hi,by rw [rotate_prefix hl.le,rotate_prefix (Nat.succ_le_of_lt hl)]⟩
  · left
    rw [rotate_prefix (le_refl i)]
    have hf : flipIdx m i (i+1) = m := by unfold flipIdx; split <;> omega
    rw [rotate,hf]
  · let a := flipIdx m k (i+1)
    have ha : a < m := by dsimp [a,flipIdx]; split <;> omega
    have he : flipIdx m k i = a+1 := by dsimp [a,flipIdx]; split_ifs <;> omega
    exact Or.inr ⟨a,ha,by change s(q (flipIdx m k i),q a) = _; rw [he]; exact Sym2.eq_swap⟩

lemma Path.rotate (hq : Path E V m q) {k : ℕ} (he : s(q k,q m) ∈ E) :
    Path E V m (RotProof.rotate m k q) := by
  constructor
  · intro i hi; exact hq.support _ (flip_le (k := k) hi)
  · intro i j hi hj h
    have heq := hq.inj (flip_le (k := k) hi) (flip_le (k := k) hj) h
    simpa only [flip_flip hi,flip_flip hj] using congrArg (flipIdx m k) heq
  · intro i hi
    rcases rotate_edge (q := q) (k := k) hi with h|⟨a,ha,h⟩
    · exact h ▸ he
    · exact h ▸ hq.edge a ha

/-- Rotations can pivot at index zero. Pivoting at `m-1` is harmless (identity). -/
inductive Reach (E : Edges) (m : ℕ) (p : ℕ → ℕ) : (ℕ → ℕ) → Prop
  | start : Reach E m p p
  | turn {q : ℕ → ℕ} (prev : Reach E m p q) (k : ℕ) (hk : k < m)
      (edge : s(q k,q m) ∈ E) : Reach E m p (rotate m k q)

lemma Reach.path (hr : Reach E m p q) (hp : Path E V m p) : Path E V m q := by
  induction hr with
  | start => exact hp
  | turn prev k hk edge ih => exact ih.rotate edge

lemma Reach.occurs (hr : Reach E m p q) (x : ℕ) : Occurs m q x ↔ Occurs m p x := by
  induction hr with
  | start => rfl
  | turn prev k hk edge ih =>
    rw [← ih]
    constructor
    · rintro ⟨i,hi,h⟩; exact ⟨_,flip_le (k := k) hi,h⟩
    · rintro ⟨i,hi,h⟩; exact ⟨_,flip_le (k := k) hi,by rwa [rotate,flip_flip hi]⟩

end EG184.RotProof
