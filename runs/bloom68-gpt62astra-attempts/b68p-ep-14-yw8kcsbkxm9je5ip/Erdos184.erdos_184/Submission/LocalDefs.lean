import Submission.Core

/-! # Certificates for a one-sided dense piece
Integer scale `t` satisfies `t^1000 ≤ |A| ≤ 2*t^1000`.
Head and last are included in the vertex words of walks. -/
namespace EG184.Local

abbrev Hue := Fin 3

def common (A : Finset ℕ) (E : Edges) (x y : ℕ) := A.filter fun z => s(x,z) ∈ E ∧ s(y,z) ∈ E

def AdjC (t : ℕ) (A : Finset ℕ) (E : Edges) (x y : ℕ) : Prop :=
  x ≠ y ∧ t^994 ≤ (common A E x y).card

/-- A word from `x` to `y` with other letters in `U`. It need not be simple. -/
structure Via (x y : ℕ) (U : Finset ℕ) (m : ℕ) (p : Word) : Prop where
  ne : p ≠ []
  head : p.headD 0 = x
  last : p.getLastD 0 = y
  len : p.length ≤ m
  inside : ∀ z ∈ p, z = x ∨ z = y ∨ z ∈ U

structure Classes (t : ℕ) (A S : Finset ℕ) (E : Edges) where
  hubs : Finset ℕ
  hubs_sub : hubs ⊆ S
  hubs_card : hubs.card ≤ t^60
  forced : ℕ → Hue
  idx : ℕ → ℕ
  idx_lt : ∀ x ∈ S \ hubs, idx x < t^2
  via : ∀ x ∈ S \ hubs, ∀ y ∈ S \ hubs, idx x = idx y → ∀ (l : Hue) (bad : Finset ℕ), bad.card ≤ t^48 →
    ∃ p : Word, Via x y ((hubs.filter fun z => forced z = l) \ bad) (t^3) p ∧ p.IsChain (AdjC t A E)

/-- Data on a bridge stock; the order of a word gives its orientation. -/
structure StockOK (t : ℕ) (A S : Finset ℕ) (E : Edges) (C : Classes t A S E)
    (i j : ℕ) (B : Finset Word) : Prop where
  card_ge : t^1025 ≤ B.card
  card_le : B.card ≤ t^1025
  load : ∀ z, (B.filter fun w => z ∈ w).card ≤ t^930
  disj : (B : Set Word).PairwiseDisjoint edgeSet
  valid : ∀ w ∈ B, (2 ≤ w.length ∧ w.length ≤ 3) ∧ w.Nodup ∧ w.toFinset ⊆ A \ C.hubs ∧
    edgeSet w ⊆ E ∧ w.headD 0 ∈ S \ C.hubs ∧ w.getLastD 0 ∈ S \ C.hubs ∧
    C.idx (w.headD 0) = i ∧ C.idx (w.getLastD 0) = j

structure Stocks (t : ℕ) (A S : Finset ℕ) (E : Edges) (C : Classes t A S E) where
  marked : Finset ℕ
  marked_sub : marked ⊆ A
  marked_hubs : C.hubs ⊆ marked
  marked_card : marked.card ≤ t^130
  fringe : Edges
  fringe_card : fringe.card ≤ t^1030
  fringe_sub : fringe ⊆ E
  tag : ℕ → ℕ
  same : ∀ x ∈ S \ C.hubs, ∀ y ∈ S \ C.hubs, C.idx x = C.idx y → tag x = tag y
  body : ∀ x y, s(x,y) ∈ E \ fringe → x ∉ marked → y ∉ marked → tag x = tag y
  link : ℕ → ℕ → Prop
  link_lt : ∀ {i j}, link i j → i < t^2 ∧ j < t^2
  bank : ℕ → ℕ → Finset Word
  ok : ∀ {i j}, link i j → StockOK t A S E C i j (bank i j)
  hops : ∀ x ∈ S \ C.hubs, ∀ y ∈ S \ C.hubs, tag x = tag y → ∃ p : Word,
    p ≠ [] ∧ p.headD 0 = C.idx x ∧ p.getLastD 0 = C.idx y ∧ p.length ≤ t^2 ∧ p.IsChain link

/-- Channel-respecting assignment of vertex colors. -/
structure ColorsOK {t A S E} (C : Classes t A S E) (D : Stocks t A S E C) (col : ℕ → Hue) : Prop where
  pre : ∀ z ∈ C.hubs, col z = C.forced z
  common : ∀ x ∈ A, ∀ y ∈ A, AdjC t A E x y → ∀ l, t^993 ≤ ((Local.common A E x y).filter fun z => col z = l).card
  stock : ∀ {i j}, D.link i j → ∀ l, t^1024 ≤ ((D.bank i j).filter fun w => ∀ z ∈ w, col z = l).card

structure Reservoir {t A S E} (C : Classes t A S E) (D : Stocks t A S E C) (col : ℕ → Hue) where
  R : Hue → Edges
  sub : ∀ l, R l ⊆ E
  disj : ∀ {l k}, l ≠ k → Disjoint (R l) (R k)
  common : ∀ x ∈ A, ∀ y ∈ A, AdjC t A E x y → ∀ l,
    t^989 ≤ ((Local.common A (R l) x y).filter fun z => col z = l).card
  stock : ∀ {i j}, D.link i j → ∀ l, t^1021 ≤ ((D.bank i j).filter fun w => (∀ z ∈ w, col z = l) ∧ edgeSet w ⊆ R l).card

/-- Single call to the router. The body of channel `l` uses no vertex of color `l`.
Extending several requests only requires the number of used edges and the used degrees at the ends. -/
def Routes (t : ℕ) (A T : Finset ℕ) (tag : ℕ → ℕ) (col : ℕ → Hue) (R : Hue → Edges) : Prop :=
  ∀ (l : Hue) (x y : ℕ), x ∈ T → y ∈ T → x ≠ y → tag x = tag y → col x ≠ l → col y ≠ l →
    ∀ (used : Edges), used ⊆ R l → used.card ≤ t^1006 → degree used x ≤ 2*t^950 → degree used y ≤ 2*t^950 →
    ∀ (bad : Finset ℕ), bad.card ≤ t^5 → x ∉ bad → y ∉ bad →
    ∃ p : Word, Via x y ((A.filter fun z => col z = l) \ bad) (t^5) p ∧ p.Nodup ∧
      edgeSet p ⊆ R l \ used ∧ Disjoint p.toFinset bad

end EG184.Local
