import FormalConjecturesUtil

/-! Finite, naturally labeled graphs for constructing and combining partitions. -/
namespace E184

abbrev Nodes := Finset ℕ
abbrev Edge := Sym2 ℕ
abbrev Edges := Finset Edge

def IsGraph (v : Nodes) (e : Edges) : Prop :=
  ∀ ⦃x y : ℕ⦄, s(x,y) ∈ e → x ∈ v ∧ y ∈ v ∧ x ≠ y

def wordEdges : List ℕ → List Edge
  | a :: b :: p => s(a,b) :: wordEdges (b :: p)
  | _ => []

def pedges (p : List ℕ) : Edges := (wordEdges p).toFinset

def cedges (p : List ℕ) : Edges := pedges (p ++ p.head?.toList)

def CyclePiece (e : Edges) : Prop := ∃ p : List ℕ, p.Nodup ∧ 3 ≤ p.length ∧ e = cedges p

def Piece (e : Edges) : Prop := CyclePiece e ∨ ∃ x y : ℕ, x ≠ y ∧ e = {s(x,y)}

def Union (l : List Edges) : Edges := l.foldr (· ∪ ·) ∅

def Tiles (l : List Edges) (e : Edges) : Prop := l.Pairwise Disjoint ∧ Union l = e

def HasParts (e : Edges) (k : ℕ) : Prop :=
  ∃ l : List Edges, Tiles l e ∧ (∀ b ∈ l, Piece b) ∧ l.length ≤ k

def PathIn (e : Edges) (p : List ℕ) : Prop := p.Nodup ∧ 2 ≤ p.length ∧ pedges p ⊆ e

open scoped Classical in
noncomputable def cut (e : Edges) (a b : Nodes) : Edges :=
  e.filter (fun q => ∃ x ∈ a, ∃ y ∈ b, q = s(x,y))

def Expand (v : Nodes) (e : Edges) (h : ℕ) : Prop :=
  ∀ a ⊆ v, a.card ≤ (v \ a).card → h * a.card ≤ (cut e a (v \ a)).card

def nbrs (v : Nodes) (e : Edges) (x : ℕ) : Nodes := v.filter (fun y => s(x,y) ∈ e)

@[simp] theorem wordEdges_nil : wordEdges [] = [] := rfl
@[simp] theorem wordEdges_singleton (x : ℕ) : wordEdges [x] = [] := rfl
@[simp] theorem wordEdges_cons_cons (x y : ℕ) (l : List ℕ) :
    wordEdges (x :: y :: l) = s(x,y) :: wordEdges (y :: l) := rfl
@[simp] theorem pedges_nil : pedges [] = ∅ := rfl
@[simp] theorem pedges_singleton (x : ℕ) : pedges [x] = ∅ := rfl
@[simp] theorem pedges_cons_cons (x y : ℕ) (l : List ℕ) :
    pedges (x :: y :: l) = insert s(x,y) (pedges (y :: l)) := by simp [pedges]
@[simp] theorem union_nil : Union [] = ∅ := rfl
@[simp] theorem union_cons (e : Edges) (l : List Edges) : Union (e :: l) = e ∪ Union l := rfl

theorem union_append (l k : List Edges) : Union (l ++ k) = Union l ∪ Union k := by
  induction l with
  | nil => simp
  | cons e l ih => simp [ih, Finset.union_assoc]

@[simp] theorem mem_union_iff {x : Edge} {l : List Edges} :
    x ∈ Union l ↔ ∃ e ∈ l, x ∈ e := by
  induction l with
  | nil => simp
  | cons e l ih => simp [ih]

theorem tiles_append {l t : List Edges} {g h : Edges} (hl : Tiles l g) (ht : Tiles t h)
    (hd : Disjoint g h) : Tiles (l ++ t) (g ∪ h) := by
  refine ⟨List.pairwise_append.mpr ⟨hl.1, ht.1, ?_⟩, by rw [union_append, hl.2, ht.2]⟩
  intro x hx y hy
  apply Finset.disjoint_left.mpr
  intro z hz hzy
  apply (Finset.disjoint_left.mp hd)
  · rw [← hl.2, mem_union_iff]; exact ⟨x,hx,hz⟩
  · rw [← ht.2, mem_union_iff]; exact ⟨y,hy,hzy⟩

theorem hasParts_mono {e : Edges} {k k' : ℕ} (h : HasParts e k) (hle : k ≤ k') : HasParts e k' := by
  obtain ⟨l, hl, hgood, hlen⟩ := h
  exact ⟨l, hl, hgood, hlen.trans hle⟩

theorem hasParts_union {g h : Edges} {a b : ℕ} (ha : HasParts g a) (hb : HasParts h b)
    (hd : Disjoint g h) : HasParts (g ∪ h) (a+b) := by
  obtain ⟨l, hl, gl, ll⟩ := ha
  obtain ⟨k, hk, gk, lk⟩ := hb
  refine ⟨l++k, tiles_append hl hk hd, ?_, by simpa using Nat.add_le_add ll lk⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact gl e h
  · exact gk e h

end E184
