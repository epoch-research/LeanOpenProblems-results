import FormalConjecturesUtil

/-! # Clean and rich path windows

A path is represented by an injective vertex tuple. A pair of endpoints is rich
at length `j` if a `j`-path between them may be routed avoiding any prescribed
set of at most the given number of interior vertices. A tuple is clean up to `k`
if none of its windows of lengths `2,...,k` have rich endpoints.
-/

open SimpleGraph Function
noncomputable section
namespace Erdos571.PathCount

abbrev Seq (V : Type*) (j : ℕ) := Fin (j+1) ↪ V

variable {V : Type*} {n : ℕ}

def Path (G : SimpleGraph V) {j : ℕ} (p : Seq V j) : Prop :=
  ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

def Avoid (G : SimpleGraph V) (j L : ℕ) (u z : V) : Prop :=
  ∀ B : Finset V, B.card ≤ L → ∃ p : Seq V j,
    p 0 = u ∧ p (Fin.last j) = z ∧ Path G p ∧
      ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ B

/-- A contiguous window of a tuple (edge length `j`, initial offset `o`). -/
def seg {n : ℕ} (p : Seq V n) (o j : ℕ) (h : o+j ≤ n) : Seq V j where
  toFun i := p ⟨o+i.val, by omega⟩
  inj' _ _ e := Fin.ext (Nat.add_left_cancel (congrArg Fin.val (p.injective e)))

@[simp] lemma seg_apply {p : Seq V n} {o j : ℕ} {h : o+j ≤ n} (i : Fin (j+1)) :
    seg p o j h i = p ⟨o+i.val, by omega⟩ := rfl

lemma Path.seg {G : SimpleGraph V} {p : Seq V n} (hp : Path G p)
    {o j} (h : o+j ≤ n) : Path G (seg p o j h) := by
  intro i
  exact hp ⟨o+i.val, by omega⟩

/-- A tuple with no rich subwindow of lengths between 2 and `k`, endpoints inclusive. -/
def Clean (G : SimpleGraph V) (M : ℕ → ℕ) (k : ℕ) {n : ℕ} (p : Seq V n) : Prop :=
  ∀ o j : ℕ, 2 ≤ j → j ≤ k → ∀ h : o+j ≤ n,
    ¬Avoid G j (M j) (p ⟨o, by omega⟩) (p ⟨o+j, by omega⟩)

lemma Clean.seg {G : SimpleGraph V} {M : ℕ → ℕ} {k n} {p : Seq V n} (hp : Clean G M k p)
    {o j} (h : o+j ≤ n) : Clean G M k (seg p o j h) := by
  intro l d hd hdk h' ha
  apply hp (o+l) d hd hdk (by omega)
  convert! ha using 1
  simp [Nat.add_assoc]

lemma Clean.mono {G : SimpleGraph V} {M : ℕ → ℕ} {k k' n} {p : Seq V n}
    (hp : Clean G M k p) (h : k' ≤ k) : Clean G M k' p :=
  fun o d hd hdk h' => hp o d hd (hdk.trans h) h'

open scoped Classical in
def chains [Fintype V] (G : SimpleGraph V) (n : ℕ) : Finset (Seq V n) :=
  Finset.univ.filter (Path G)

open scoped Classical in
def cleanChains [Fintype V] (G : SimpleGraph V) (M : ℕ → ℕ) (k n : ℕ) : Finset (Seq V n) :=
  (chains G n).filter (Clean G M k)

open scoped Classical in
def heavyChains [Fintype V] (G : SimpleGraph V) (M : ℕ → ℕ) (n : ℕ) : Finset (Seq V n) :=
  (cleanChains G M (n-1) n).filter fun p => Avoid G n (M n) (p 0) (p (Fin.last n))

open scoped Classical in
def endpoints [Fintype V] {l : ℕ} (s : Finset (Seq V l)) (x y : V) : Finset (Seq V l) :=
  s.filter fun p => p 0 = x ∧ p (Fin.last l) = y

@[simp] lemma mem_chains [Fintype V] {G : SimpleGraph V} {p : Seq V n} :
    p ∈ chains G n ↔ Path G p := by classical simp [chains]

@[simp] lemma mem_cleanChains [Fintype V] {G : SimpleGraph V} {M : ℕ → ℕ} {k}
    {p : Seq V n} : p ∈ cleanChains G M k n ↔ Path G p ∧ Clean G M k p := by
  classical simp [cleanChains]

@[simp] lemma mem_heavyChains [Fintype V] {G : SimpleGraph V} {M : ℕ → ℕ} {p : Seq V n} :
    p ∈ heavyChains G M n ↔ (Path G p ∧ Clean G M (n-1) p) ∧
      Avoid G n (M n) (p 0) (p (Fin.last n)) := by classical simp [heavyChains]

@[simp] lemma mem_endpoints [Fintype V] {s : Finset (Seq V n)} {x y : V} {p : Seq V n} :
    p ∈ endpoints s x y ↔ p ∈ s ∧ p 0 = x ∧ p (Fin.last n) = y := by
  classical simp [endpoints]

end Erdos571.PathCount
