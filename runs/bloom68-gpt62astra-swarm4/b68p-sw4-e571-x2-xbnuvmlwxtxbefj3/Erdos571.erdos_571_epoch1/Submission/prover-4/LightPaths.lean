import Mathlib

/-!
# Rich blocks and light five-edge paths

Finite counting tools for the heavy/light step of a two-sided length-two suspension.
All path counts are oriented. The rich-block hypothesis is local to each block; no
clique obstruction on the entire pair graph is required. No forbidden graph or
choice of a core graph is part of these results.
-/

namespace Erdos571.LightPaths

open Finset Function SimpleGraph

variable {α β V : Type*}

/-! ## Counting missing pairs in blocks -/

/-- Ordered distinct pairs in `s` satisfying `r`. -/
noncomputable def distinctPairs (s : Finset α) (r : α → α → Prop) : Finset (α × α) :=
  open Classical in (s ×ˢ s).filter fun p => p.1 ≠ p.2 ∧ r p.1 p.2

@[simp] theorem mem_distinctPairs {s : Finset α} {r : α → α → Prop} {p : α × α} :
    p ∈ distinctPairs s r ↔ (p.1 ∈ s ∧ p.2 ∈ s) ∧ p.1 ≠ p.2 ∧ r p.1 p.2 := by
  classical simp [distinctPairs]

/-- If every `m`-subset of `s` contains a designated distinct pair, many pairs
are designated. Count incidences of `m`-subsets with designated pairs: each pair
occurs in exactly `(s.card - 2).choose (m - 2)` subsets. -/
theorem choose_two_le_pairs_mul_choose (s : Finset α) (r : α → α → Prop) {m : ℕ}
    (hm : 2 ≤ m) (hms : m ≤ s.card)
    (hit : ∀ C ⊆ s, C.card = m → ∃ x ∈ C, ∃ x' ∈ C, x ≠ x' ∧ r x x') :
    s.card.choose 2 ≤ (distinctPairs s r).card * m.choose 2 := by
  classical
  let inc (C : Finset α) (p : α × α) := ({p.1, p.2} : Finset α) ⊆ C
  let t := distinctPairs s r
  have hlo (C) (hC : C ∈ s.powersetCard m) : 1 ≤ (t.bipartiteAbove inc C).card := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hC
    obtain ⟨x, hx, y, hy, hne, hr⟩ := hit C hs hc
    exact card_pos.mpr ⟨(x, y), (mem_bipartiteAbove _).mpr
      ⟨mem_distinctPairs.mpr ⟨⟨hs hx, hs hy⟩, hne, hr⟩, by simpa [inc, insert_subset_iff] using And.intro hx hy⟩⟩
  have hhi (p) (hp : p ∈ t) : ((s.powersetCard m).bipartiteBelow inc p).card ≤
      (s.card - 2).choose (m - 2) := by
    obtain ⟨⟨hx, hy⟩, hne, -⟩ := mem_distinctPairs.mp hp
    have he : ({p.1, p.2} : Finset α).card = 2 := card_pair hne
    have hsub : ({p.1, p.2} : Finset α) ⊆ s := by simpa [insert_subset_iff] using And.intro hx hy
    simp only [bipartiteBelow, inc, card_filter_powersetCard_subset _ _ _ hsub (he ▸ hm), he, le_refl]
  have hh : s.card.choose m ≤ t.card * (s.card - 2).choose (m - 2) := by
    simpa only [nsmul_eq_mul, Nat.cast_id, mul_one, card_powersetCard] using
      card_nsmul_le_card_nsmul inc hlo hhi
  apply Nat.le_of_mul_le_mul_right (c := (s.card - 2).choose (m - 2)) _
    (Nat.choose_pos (Nat.sub_le_sub_right hms 2))
  calc
    _ = s.card.choose m * m.choose 2 := (Nat.choose_mul hm).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hh
    _ = _ := by ring

/-- Quadratic form of the preceding sampling bound, with a loose absolute constant. -/
theorem sq_le_mul_distinctPairs (s : Finset α) (r : α → α → Prop) {m : ℕ}
    (hm : 2 ≤ m) (hms : m ≤ s.card)
    (hit : ∀ C ⊆ s, C.card = m → ∃ x ∈ C, ∃ x' ∈ C, x ≠ x' ∧ r x x') :
    s.card ^ 2 ≤ (2 * m ^ 2) * (distinctPairs s r).card := by
  have h := choose_two_le_pairs_mul_choose s r hm hms hit
  have two (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
    simpa [Nat.factorial, Nat.descFactorial_succ, mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
  have hs : s.card ≤ 2 * (s.card - 1) := by omega
  calc
    s.card ^ 2 ≤ s.card * (2 * (s.card - 1)) := by rw [sq]; gcongr
    _ = 2 * (2 * s.card.choose 2) := by rw [two]; ring
    _ ≤ 2 * (2 * ((distinctPairs s r).card * m.choose 2)) := by gcongr
    _ = 2 * (m * (m-1)) * (distinctPairs s r).card := by rw [← two]; ring
    _ ≤ _ := by rw [sq]; gcongr; exact Nat.sub_le _ _

/-- The indices of blocks containing both specified points. Multiplicity of identical
blocks with *different indices* is retained. -/
noncomputable def coBlocks (Z : Finset β) (S : β → Finset α) (x x' : α) : Finset β :=
  open Classical in Z.filter fun z => x ∈ S z ∧ x' ∈ S z

@[simp] theorem mem_coBlocks {Z : Finset β} {S : β → Finset α} {x x' : α} {z : β} :
    z ∈ coBlocks Z S x x' ↔ z ∈ Z ∧ x ∈ S z ∧ x' ∈ S z := by classical simp [coBlocks]

/-- Rich-block incidence bound. No finiteness or nonemptiness assumptions on ambient
types are needed. The hypothesis concerns `m`-subsets *inside individual blocks*. -/
theorem richBlock_incidence_le (X : Finset α) (Z : Finset β) (S : β → Finset α)
    {m h M : ℕ} (hm : 2 ≤ m) (hmM : m ≤ M) (hX : ∀ z ∈ Z, S z ⊆ X)
    (hM : ∀ z ∈ Z, M ≤ (S z).card)
    (hit : ∀ z ∈ Z, ∀ C ⊆ S z, C.card = m →
      ∃ x ∈ C, ∃ x' ∈ C, x ≠ x' ∧ (coBlocks Z S x x').card < h) :
    M * (∑ z ∈ Z, (S z).card) ≤ (2 * m ^ 2 * h) * X.card ^ 2 := by
  classical
  let r (x x' : α) := (coBlocks Z S x x').card < h
  let T := distinctPairs X r
  let inc (z : β) (p : α × α) := p.1 ∈ S z ∧ p.2 ∈ S z
  have localPairs (z) (hz : z ∈ Z) : distinctPairs (S z) r = T.bipartiteAbove inc z := by
    ext p
    simp only [T, mem_bipartiteAbove, mem_distinctPairs, inc]
    exact ⟨fun ⟨⟨hx, hy⟩, hr⟩ => ⟨⟨⟨hX z hz hx, hX z hz hy⟩, hr⟩, hx, hy⟩,
      fun ⟨⟨_, hr⟩, hxy⟩ => ⟨hxy, hr⟩⟩
  have hsum : (∑ z ∈ Z, (T.bipartiteAbove inc z).card) ≤ T.card * h := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    calc
      _ ≤ ∑ _ ∈ T, h := sum_le_sum fun p hp => (mem_distinctPairs.mp hp).2.2.le
      _ = _ := by simp
  have hT : T.card ≤ X.card ^ 2 := by
    simpa [sq, T, distinctPairs] using card_le_card (filter_subset (fun p : α × α => p.1 ≠ p.2 ∧ r p.1 p.2) (X ×ˢ X))
  calc
    _ = ∑ z ∈ Z, M * (S z).card := mul_sum ..
    _ ≤ ∑ z ∈ Z, (2 * m ^ 2) * (T.bipartiteAbove inc z).card := by
      apply sum_le_sum; intro z hz
      rw [← localPairs z hz]
      exact (show M * (S z).card ≤ (S z).card ^ 2 by rw [sq]; gcongr; exact hM z hz).trans
        (sq_le_mul_distinctPairs _ r hm (hmM.trans (hM z hz)) (hit z hz))
    _ = _ := (mul_sum ..).symm
    _ ≤ (2 * m ^ 2) * (X.card ^ 2 * h) := Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_right _ hT))
    _ = _ := by ring

/-! ## Neighborhood specialization (the interface to an embedding obstruction) -/

/-- Neighborhood, common block, rich endpoints (excluding the hub), and pair witnesses.
The last three definitions match the corresponding finsets in `HookPattern`, but do
not depend on that module. -/
noncomputable def nbr [Fintype α] (R : α → β → Prop) (y : β) : Finset α :=
  open Classical in univ.filter fun a => R a y

noncomputable def commonBlock [Fintype α] (R : α → β → Prop) (y z : β) : Finset α :=
  open Classical in univ.filter fun a => R a y ∧ R a z

noncomputable def richSet [Fintype α] [Fintype β] (R : α → β → Prop) (y : β) (M : ℕ) : Finset β :=
  open Classical in univ.filter fun z => z ≠ y ∧ M ≤ (commonBlock R y z).card

noncomputable def pairPool (R : α → β → Prop) (Z : Finset β) (a b : α) : Finset β :=
  open Classical in Z.filter fun z => R a z ∧ R b z

@[simp] theorem mem_nbr [Fintype α] {R : α → β → Prop} {a : α} {y : β} :
    a ∈ nbr R y ↔ R a y := by classical simp [nbr]

@[simp] theorem mem_commonBlock [Fintype α] {R : α → β → Prop} {a : α} {y z : β} :
    a ∈ commonBlock R y z ↔ R a y ∧ R a z := by classical simp [commonBlock]

@[simp] theorem mem_richSet [Fintype α] [Fintype β] {R : α → β → Prop} {y z : β} {M : ℕ} :
    z ∈ richSet R y M ↔ z ≠ y ∧ M ≤ (commonBlock R y z).card := by classical simp [richSet]

@[simp] theorem mem_pairPool {R : α → β → Prop} {Z : Finset β} {a b : α} {z : β} :
    z ∈ pairPool R Z a b ↔ z ∈ Z ∧ R a z ∧ R b z := by classical simp [pairPool]

/-- Exactly the negative clique-obstruction formulation: the pair witnesses are
counted across the rich endpoints, whereas the clique must lie in one common block. -/
def RichBlockFree [Fintype α] [Fintype β] (R : α → β → Prop) (y : β) (m h M : ℕ) : Prop :=
  ∀ z ∈ richSet R y M, ¬ ∃ C : Finset α, C ⊆ commonBlock R y z ∧ m ≤ C.card ∧
    ∀ a ∈ C, ∀ b ∈ C, a ≠ b → h ≤ (pairPool R (richSet R y M) a b).card

theorem richSet_incidence_le [Fintype α] [Fintype β] (R : α → β → Prop) (y : β)
    {m h M : ℕ} (hm : 2 ≤ m) (hmM : m ≤ M) (free : RichBlockFree R y m h M) :
    M * (∑ z ∈ richSet R y M, (commonBlock R y z).card) ≤ (2 * m ^ 2 * h) * (nbr R y).card ^ 2 := by
  classical
  apply richBlock_incidence_le _ _ _ hm hmM
  · intro z _ a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1⟩
  · intro z hz; exact (mem_filter.mp hz).2.2
  · intro z hz C hC hcm
    by_contra! hall
    apply free z hz ⟨C, hC, hcm.ge, ?_⟩
    intro a ha b hb hne
    apply (hall a ha b hb hne).trans (card_le_card ?_)
    intro w hw
    obtain ⟨hw, ha', hb'⟩ := mem_coBlocks.mp hw
    exact mem_filter.mpr ⟨hw, (mem_filter.mp ha').2.2, (mem_filter.mp hb').2.2⟩

section Graph
variable [Fintype V] (G : SimpleGraph V)

/-- Number of common neighbors of the two ends. -/
noncomputable def codeg (y z : V) := (commonBlock G.Adj y z).card

theorem codeg_eq_card_commonNeighbors [DecidableRel G.Adj] (y z : V) :
    codeg G y z = Fintype.card (G.commonNeighbors y z) := by
  classical
  rw [← Set.toFinset_card]
  change (commonBlock G.Adj y z).card = _
  congr 1
  ext a
  simp [commonBlock, SimpleGraph.mem_commonNeighbors, adj_comm]

/-- The oriented heavy nonbacktracking two-edge walks **from** `y`, given by their
(midpoint, endpoint). The threshold is inclusive for heavy, strict for light. -/
noncomputable def heavyTwoWalks (M : ℕ) (y : V) : Finset (V × V) :=
  open Classical in (richSet G.Adj y M).biUnion fun z => (commonBlock G.Adj y z).image (·, z)

@[simp] theorem mem_heavyTwoWalks {M : ℕ} {y : V} {p : V × V} : p ∈ heavyTwoWalks G M y ↔
    G.Adj y p.1 ∧ G.Adj p.1 p.2 ∧ p.2 ≠ y ∧ M ≤ codeg G y p.2 := by
  classical
  rcases p with ⟨a, z⟩
  constructor
  · intro hp
    obtain ⟨z', hz, ha⟩ := mem_biUnion.mp hp
    obtain ⟨a', hab, he⟩ := mem_image.mp ha
    have had : G.Adj a' y ∧ G.Adj a' z' := (mem_filter.mp hab).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨had.1.symm, had.2, (mem_filter.mp hz).2⟩
  · rintro ⟨hy, ha, hz, hm⟩
    exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz, hm⟩,
      mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hy.symm, ha⟩, rfl⟩⟩

theorem card_heavyTwoWalks (M : ℕ) (y : V) :
    (heavyTwoWalks G M y).card = ∑ z ∈ richSet G.Adj y M, (commonBlock G.Adj y z).card := by
  classical
  rw [heavyTwoWalks, card_biUnion]
  · exact sum_congr rfl fun z _ => card_image_of_injective _ fun _ _ he => congrArg Prod.fst he
  · intro z _ z' _ hne
    apply Finset.disjoint_left.mpr
    rintro _ ha hb
    obtain ⟨_, _, rfl⟩ := mem_image.mp ha
    obtain ⟨_, _, he⟩ := mem_image.mp hb
    exact hne (congrArg Prod.snd he).symm

/-- Automatic translation of the local block obstruction, with `X = N(y)`, to a
per-start heavy-walk bound. No bipartiteness is required for this counting step. -/
theorem heavyTwoWalks_le_of_richBlockFree [DecidableRel G.Adj] {m h M : ℕ} (y : V)
    (hm : 2 ≤ m) (hmM : m ≤ M) (free : RichBlockFree G.Adj y m h M) :
    M * (heavyTwoWalks G M y).card ≤ (2 * m ^ 2 * h) * (G.degree y) ^ 2 := by
  classical
  have he : nbr G.Adj y = G.neighborFinset y := by ext; simp [nbr, G.adj_comm y]
  simpa only [card_heavyTwoWalks, he, card_neighborFinset_eq_degree] using richSet_incidence_le G.Adj y hm hmM free

end Graph
/-! ## Exposing a walk in order -/

/-- Extend each prefix `p` in `P` by one of the choices `L p`, using encoding `f`. -/
noncomputable def extensions {γ : Type*} (P : Finset α) (L : α → Finset β)
    (f : α → β → γ) : Finset γ := open Classical in P.biUnion fun p => (L p).image (f p)

theorem mem_extensions {γ : Type*} {P : Finset α} {L : α → Finset β} {f : α → β → γ} {w : γ} :
    w ∈ extensions P L f ↔ ∃ p ∈ P, ∃ a ∈ L p, f p a = w := by classical simp [extensions]

/-- Exact prefix extension count when the prefix and the added data can be recovered. -/
theorem card_extensions {γ : Type*} (P : Finset α) (L : α → Finset β) {f : α → β → γ}
    (hf : Injective2 f) : (extensions P L f).card = ∑ p ∈ P, (L p).card := by
  classical
  rw [extensions, card_biUnion]
  · exact sum_congr rfl fun p _ => card_image_of_injective _ (hf.right p)
  · intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨a, _, he⟩ := mem_image.mp hw
    obtain ⟨b, _, he'⟩ := mem_image.mp hw'
    exact hpq (hf (he.trans he'.symm)).1

theorem card_extensions_le {γ : Type*} (P : Finset α) (L : α → Finset β) {f : α → β → γ}
    (hf : Injective2 f) {D : ℕ} (hD : ∀ p ∈ P, (L p).card ≤ D) :
    (extensions P L f).card ≤ P.card * D := by
  rw [card_extensions _ _ hf]; exact P.sum_le_card_nsmul _ _ hD

/-- Last vertex in a nonempty tuple. -/
abbrev endpoint {k : ℕ} (p : Fin (k+1) → V) := p (Fin.last k)

private abbrev snoc {k : ℕ} (p : Fin k → V) (a : V) : Fin (k+1) → V := Fin.snoc p a

private theorem snoc_injective2 {k : ℕ} : Injective2 (snoc (k := k) (V := V)) :=
  @Fin.snoc_injective2 k (fun _ => V)

private theorem snoc_mem {k : ℕ} {P : Finset (Fin k → V)} {L : (Fin k → V) → Finset V}
    {p : Fin (k+1) → V} : p ∈ extensions P L snoc ↔ Fin.init p ∈ P ∧ endpoint p ∈ L (Fin.init p) := by
  rw [mem_extensions]
  constructor
  · rintro ⟨q, hq, a, ha, rfl⟩; simpa [endpoint, snoc] using And.intro hq ha
  · rintro ⟨hq, ha⟩; exact ⟨_, hq, _, ha, Fin.snoc_init_self _⟩

private def snocPair {k : ℕ} (p : Fin k → V) (ab : V × V) : Fin (k+2) → V := snoc (snoc p ab.1) ab.2

private theorem snocPair_injective2 {k : ℕ} : Injective2 (snocPair (V := V) (k := k)) := by
  rintro p q ⟨a, b⟩ ⟨a', b'⟩ he
  change snoc (snoc p a) b = snoc (snoc q a') b' at he
  obtain ⟨he', rfl⟩ := snoc_injective2 he
  obtain ⟨rfl, rfl⟩ := snoc_injective2 he'
  exact ⟨rfl, rfl⟩

private theorem snocPair_mem {k : ℕ} {P : Finset (Fin k → V)} {L : (Fin k → V) → Finset (V × V)}
    {p : Fin (k+2) → V} : p ∈ extensions P L snocPair ↔ Fin.init (Fin.init p) ∈ P ∧
      (endpoint (Fin.init p), endpoint p) ∈ L (Fin.init (Fin.init p)) := by
  rw [mem_extensions]
  constructor
  · rintro ⟨q, hq, ⟨a,b⟩, ha, rfl⟩; simpa [snocPair, endpoint] using And.intro hq ha
  · rintro ⟨hq, ha⟩
    exact ⟨_, hq, _, ha, by simp [snocPair, snoc, endpoint]⟩

section Walks
variable [Fintype V] (G : SimpleGraph V)

/-- All oriented `k`-edge walks, recorded as `(k+1)`-tuples in traversal order. -/
noncomputable def walks (k : ℕ) : Finset (Fin (k+1) → V) :=
  open Classical in univ.filter fun p => ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)

@[simp] theorem mem_walks {k : ℕ} {p : Fin (k+1) → V} :
    p ∈ walks G k ↔ ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ) := by classical simp [walks]

theorem mem_walks_succ {k : ℕ} {p : Fin (k+2) → V} : p ∈ walks G (k+1) ↔
    Fin.init p ∈ walks G k ∧ G.Adj (endpoint (Fin.init p)) (endpoint p) := by
  rw [mem_walks, mem_walks]; exact Fin.forall_fin_succ'

@[simp] theorem card_walks_zero : (walks G 0).card = Fintype.card V := by
  classical simp [walks]

variable [DecidableRel G.Adj]

theorem card_walks_succ (k : ℕ) :
    (walks G (k+1)).card = ∑ p ∈ walks G k, G.degree (endpoint p) := by
  classical
  have he : walks G (k+1) = extensions (walks G k) (fun p => G.neighborFinset (endpoint p)) snoc := by
    ext p; rw [mem_walks_succ, snoc_mem, mem_neighborFinset]
  rw [he, card_extensions _ _ snoc_injective2]
  simp only [card_neighborFinset_eq_degree]

theorem card_walks_ge {d : ℕ} (hmin : ∀ x, d ≤ G.degree x) (k : ℕ) :
    Fintype.card V * d ^ k ≤ (walks G k).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [card_walks_succ, pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ ih).trans ((walks G k).card_nsmul_le_sum _ _ fun p _ => hmin _)

theorem card_walks_le {D : ℕ} (hmax : ∀ x, G.degree x ≤ D) (k : ℕ) :
    (walks G k).card ≤ Fintype.card V * D ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [card_walks_succ, pow_succ, ← mul_assoc]
    exact ((walks G k).sum_le_card_nsmul _ _ fun p _ => hmax _).trans (Nat.mul_le_mul_right _ ih)

/-- Walks with at least one repeated vertex (not merely a repeated edge). -/
noncomputable def collisions (k : ℕ) : Finset (Fin (k+1) → V) :=
  open Classical in (walks G k).filter fun p => ¬ Injective p

/-- A collision either persists from the prefix, or the final vertex occurs in
that prefix. There are at most `k+1` choices for the latter vertex. -/
theorem card_collisions_succ_le {D : ℕ} (hmax : ∀ x, G.degree x ≤ D) (k : ℕ) :
    (collisions G (k+1)).card ≤ (collisions G k).card * D + (walks G k).card * (k+1) := by
  classical
  let N (p : Fin (k+1) → V) := G.neighborFinset (endpoint p)
  let used (p : Fin (k+1) → V) := univ.image p
  have h : collisions G (k+1) ⊆ extensions (collisions G k) N snoc ∪ extensions (walks G k) used snoc := by
    intro p hp
    obtain ⟨hwalk, hbad⟩ := mem_filter.mp hp
    obtain ⟨hpref, hadj⟩ := (mem_walks_succ G).mp hwalk
    by_cases hi : Injective (Fin.init p)
    · apply mem_union_right _ <| snoc_mem.mpr ⟨hpref, ?_⟩
      have hr : endpoint p ∈ Set.range (Fin.init p) := by
        by_contra hn
        apply hbad
        simpa only [Fin.snoc_init_self] using Fin.snoc_injective_iff.mpr (And.intro hi hn)
      obtain ⟨i, he⟩ := hr
      exact mem_image.mpr ⟨i, mem_univ _, he⟩
    · exact mem_union_left _ (snoc_mem.mpr ⟨mem_filter.mpr ⟨hpref, hi⟩, (mem_neighborFinset ..).mpr hadj⟩)
  apply (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · exact card_extensions_le _ _ snoc_injective2 fun p _ => by simpa [N] using hmax (endpoint p)
  · exact card_extensions_le _ _ snoc_injective2 fun p _ => by
      simpa only [card_univ, Fintype.card_fin] using (card_image_le (s := univ) (f := p))

omit [DecidableRel G.Adj] in
@[simp] theorem collisions_zero : collisions G 0 = ∅ := by
  classical
  exact filter_eq_empty_iff.mpr fun p _ hn => hn (fun i j _ => Fin.ext (by omega))

/-- Union bound for repeated positions in a walk of any positive length.
For length five the coefficient is `6.choose 2 = 15`. -/
theorem card_collisions_le {D : ℕ} (hmax : ∀ x, G.degree x ≤ D) (k : ℕ) :
    (collisions G (k+1)).card ≤ (k+2).choose 2 * Fintype.card V * D ^ k := by
  induction k with
  | zero => simpa using card_collisions_succ_le G hmax 0
  | succ k ih =>
    apply (card_collisions_succ_le G hmax (k+1)).trans
    calc
      _ ≤ ((k+2).choose 2 * Fintype.card V * D^k) * D + (Fintype.card V * D^(k+1)) * (k+2) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_right _ (card_walks_le G hmax _))
      _ = _ := by rw [Nat.choose_succ_succ (k+2) 1, Nat.choose_one_right, pow_succ]; ring

end Walks

section HeavySegments
variable [Fintype V] (G : SimpleGraph V)

/-- Walks with a heavy two-edge segment with *distinct* ends. Backtracks, whether
heavy or not, are already counted by `collisions`. -/
noncomputable def heavyFaults (M k : ℕ) : Finset (Fin (k+1) → V) :=
  open Classical in (walks G k).filter fun p => ∃ i j : Fin (k+1), j.val = i.val + 2 ∧
    p j ≠ p i ∧ M ≤ codeg G (p i) (p j)

@[simp] theorem heavyFaults_one (M : ℕ) : heavyFaults G M 1 = ∅ := by
  classical
  apply filter_eq_empty_iff.mpr
  rintro p _ ⟨i, j, hij, _⟩
  omega

/-- Either a fault was visible one step earlier, or it is a heavy nonbacktracking
pair of steps from the endpoint of the prefix two steps earlier. This is why a
per-start bound suffices without any uniformity in the midpoint. -/
theorem card_heavyFaults_step_le [DecidableRel G.Adj] {M D H : ℕ} (hmax : ∀ x, G.degree x ≤ D)
    (hheavy : ∀ y, (heavyTwoWalks G M y).card ≤ H) (k : ℕ) :
    (heavyFaults G M (k+2)).card ≤ (heavyFaults G M (k+1)).card * D + (walks G k).card * H := by
  classical
  let N (p : Fin (k+2) → V) := G.neighborFinset (endpoint p)
  let L (p : Fin (k+1) → V) := heavyTwoWalks G M (endpoint p)
  have h : heavyFaults G M (k+2) ⊆ extensions (heavyFaults G M (k+1)) N snoc ∪
      extensions (walks G k) L snocPair := by
    intro p hp
    obtain ⟨hw, i, j, hij, hne, hm⟩ := mem_filter.mp hp
    obtain ⟨hw', hadj⟩ := (mem_walks_succ G).mp hw
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · change j'.val = i.val + 2 at hij
      let i' : Fin (k+2) := ⟨i.val, by omega⟩
      exact mem_union_left _ (snoc_mem.mpr ⟨mem_filter.mpr ⟨hw', i', j', hij, hne, hm⟩,
        (mem_neighborFinset ..).mpr hadj⟩)
    · change k+2 = i.val + 2 at hij
      have hi : i = (Fin.last k).castSucc.castSucc := Fin.ext (by change i.val = k; omega)
      subst i
      obtain ⟨hw'', hadj'⟩ := (mem_walks_succ G).mp hw'
      exact mem_union_right _ (snocPair_mem.mpr ⟨hw'', (mem_heavyTwoWalks G).mpr ⟨hadj', hadj, hne, hm⟩⟩)
  apply (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · exact card_extensions_le _ _ snoc_injective2 fun p _ => by simpa [N] using hmax (endpoint p)
  · exact card_extensions_le _ _ snocPair_injective2 fun p _ => hheavy _

/-- At length `k+2` there are `k+1` possible starting positions for a bad two-step. -/
theorem card_heavyFaults_le [DecidableRel G.Adj] {M D H : ℕ} (hmax : ∀ x, G.degree x ≤ D)
    (hheavy : ∀ y, (heavyTwoWalks G M y).card ≤ H) (k : ℕ) :
    (heavyFaults G M (k+2)).card ≤ (k+1) * Fintype.card V * H * D^k := by
  induction k with
  | zero => simpa using card_heavyFaults_step_le G hmax hheavy 0
  | succ k ih =>
    apply (card_heavyFaults_step_le G hmax hheavy (k+1)).trans
    calc
      _ ≤ ((k+1) * Fintype.card V * H * D^k) * D + (Fintype.card V * D^(k+1)) * H :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_right _ (card_walks_le G hmax _))
      _ = _ := by rw [pow_succ]; ring

/-- Injective oriented paths on which **every** two-edge segment has codegree `< M`. -/
noncomputable def lightPaths (M k : ℕ) : Finset (Fin (k+1) → V) :=
  open Classical in (walks G k).filter fun p => Injective p ∧
    ∀ i j : Fin (k+1), j.val = i.val + 2 → codeg G (p i) (p j) < M

/-- Concrete six-role interface. In traversal order the six entries are `u,a,x,z,b,v`. -/
theorem mem_lightPaths_five {M : ℕ} {p : Fin 6 → V} :
    p ∈ lightPaths G M 5 ↔ (∀ i : Fin 5, G.Adj (p i.castSucc) (p i.succ)) ∧
      Injective p ∧ ∀ i : Fin 4, codeg G (p i.castSucc.castSucc) (p i.succ.succ) < M := by
  classical
  rw [lightPaths, mem_filter, mem_walks]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i => h _ _ rfl, ?_⟩
  intro h i j hij
  let t : Fin 4 := ⟨i.val, by omega⟩
  have hj : j = t.succ.succ := Fin.ext hij
  exact hj ▸ h t

/-- Union of the two types of faults covers everything discarded. No independence
between the positions (or between the two types of faults) is used. -/
theorem card_walks_le_light_add_faults (M k : ℕ) : (walks G k).card ≤
    (lightPaths G M k).card + (collisions G k).card + (heavyFaults G M k).card := by
  classical
  have h : walks G k ⊆ (lightPaths G M k ∪ collisions G k) ∪ heavyFaults G M k := by
    intro p hp
    by_cases hi : Injective p
    · by_cases hl : ∀ i j : Fin (k+1), j.val = i.val + 2 → codeg G (p i) (p j) < M
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, hi, hl⟩))
      · push Not at hl
        obtain ⟨i, j, hij, hh⟩ := hl
        exact mem_union_right _ (mem_filter.mpr ⟨hp, i, j, hij, fun he => by
          have := congrArg Fin.val (hi he); omega, hh⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, hi⟩))
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

/-- Quantitative form before choosing thresholds: the collision loss costs at most
`15 n D⁴`, and the heavy-walk loss costs at most `4 n H D³`. -/
theorem lightPaths_five_budget [DecidableRel G.Adj] {d D M H : ℕ}
    (hmin : ∀ x, d ≤ G.degree x) (hmax : ∀ x, G.degree x ≤ D)
    (hheavy : ∀ y, (heavyTwoWalks G M y).card ≤ H) :
    Fintype.card V * d^5 ≤ (lightPaths G M 5).card + 15 * Fintype.card V * D^4 +
      4 * Fintype.card V * H * D^3 := by
  exact (card_walks_ge G hmin 5).trans ((card_walks_le_light_add_faults G M 5).trans
    (Nat.add_le_add (Nat.add_le_add_left (card_collisions_le G hmax 4) _) (card_heavyFaults_le G hmax hheavy 3)))

/-- At least half of `|V| d⁵` oriented walks are injective and light at all four
positions. The scaled heavy-count hypothesis is per start vertex and excludes
backtracks. Explicit thresholds suffice: `d ≥ 60K⁴` and `M > 16CK⁵`. -/
theorem many_lightPaths_five [DecidableRel G.Adj] {d D K M C : ℕ}
    (hmin : ∀ x, d ≤ G.degree x) (hmax : ∀ x, G.degree x ≤ D) (hreg : D ≤ K*d)
    (hheavy : ∀ y, M * (heavyTwoWalks G M y).card ≤ C * D^2)
    (hd : 60*K^4 ≤ d) (hM : 16*C*K^5 < M) :
    Fintype.card V * d^5 ≤ 2 * (lightPaths G M 5).card := by
  let n := Fintype.card V
  let H := C * D^2 / M
  have hpos : 0 < M := by omega
  have hH : ∀ y, (heavyTwoWalks G M y).card ≤ H := fun y =>
    (Nat.le_div_iff_mul_le hpos).mpr (by simpa only [mul_comm M] using hheavy y)
  have hMH : M * H ≤ C * D^2 := (Nat.mul_comm ..).trans_le (Nat.div_mul_le_self ..)
  have hc : 4 * (15*n*D^4) ≤ n*d^5 := calc
    _ ≤ 4 * (15*n*(K*d)^4) := by gcongr
    _ = (60*K^4) * (n*d^4) := by ring
    _ ≤ d * (n*d^4) := Nat.mul_le_mul_right _ hd
    _ = _ := by ring
  have hh : 4 * (4*n*H*D^3) ≤ n*d^5 := by
    apply Nat.le_of_mul_le_mul_left (c := M) _ hpos
    calc
      _ = 16*n*(M*H)*D^3 := by ring
      _ ≤ 16*n*(C*D^2)*D^3 := by gcongr
      _ = 16*n*C*D^5 := by ring
      _ ≤ 16*n*C*(K*d)^5 := by gcongr
      _ = (16*C*K^5) * (n*d^5) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hM.le
  have hb := lightPaths_five_budget G hmin hmax hH
  change n*d^5 ≤ (lightPaths G M 5).card + 15*n*D^4 + 4*n*H*D^3 at hb
  change n*d^5 ≤ _
  omega

/-- End-to-end counting corollary: feed the local rich-block obstruction at every
start into the heavy-walk bound with `X = N(y)`, then count light five-paths. -/
theorem many_lightPaths_five_of_richBlockFree [DecidableRel G.Adj] {d D K m h M : ℕ}
    (hmin : ∀ x, d ≤ G.degree x) (hmax : ∀ x, G.degree x ≤ D) (hreg : D ≤ K*d)
    (hm : 2 ≤ m) (hmM : m ≤ M) (free : ∀ y, RichBlockFree G.Adj y m h M)
    (hd : 60*K^4 ≤ d) (hM : 16*(2*m^2*h)*K^5 < M) :
    Fintype.card V * d^5 ≤ 2 * (lightPaths G M 5).card :=
  many_lightPaths_five G hmin hmax hreg (fun y => (heavyTwoWalks_le_of_richBlockFree G y hm hmM (free y)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hmax y) 2))) hd hM

end HeavySegments

/-! ## Changing from two-sorted incidence data to one-sorted walks -/

/-- Use a block obstruction stated on separate host sides directly, with no
comparison of clique predicates on sum types. It suffices that the neighbors
of the start have left labels and their neighbors have right labels. -/
theorem heavyTwoWalks_le_of_sides [Fintype α] [Fintype β] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : α ↪ V) (r : β ↪ V) (y : β)
    (fromR : ∀ v, G.Adj (r y) v → v ∈ Set.range l)
    (fromL : ∀ a v, G.Adj (l a) v → v ∈ Set.range r)
    {m h M : ℕ} (hm : 2 ≤ m) (hmM : m ≤ M)
    (free : RichBlockFree (fun a b => G.Adj (l a) (r b)) y m h M) :
    M * (heavyTwoWalks G M (r y)).card ≤ (2 * m^2 * h) * (G.degree (r y))^2 := by
  classical
  let R (a : α) (b : β) := G.Adj (l a) (r b)
  have hc (z : β) : codeg G (r y) (r z) = (commonBlock R y z).card := by
    have he : commonBlock G.Adj (r y) (r z) = (commonBlock R y z).map l := by
      ext v
      constructor
      · intro hv
        have hv' : G.Adj v (r y) ∧ G.Adj v (r z) := mem_commonBlock.mp hv
        obtain ⟨a, rfl⟩ := fromR v hv'.1.symm
        exact mem_map.mpr ⟨a, mem_commonBlock.mpr hv', rfl⟩
      · intro hv
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
        exact mem_commonBlock.mpr ((mem_commonBlock (R := R)).mp ha)
    rw [codeg, he, card_map]
  have sub : heavyTwoWalks G M (r y) ⊆ (richSet R y M).biUnion
      (fun z => (commonBlock R y z).image fun a => (l a, r z)) := by
    rintro ⟨v,w⟩ hvw
    obtain ⟨hyv, hvw, hne, hrich⟩ := (mem_heavyTwoWalks G).mp hvw
    obtain ⟨a,rfl⟩ := fromR v hyv
    obtain ⟨z,rfl⟩ := fromL a w hvw
    exact mem_biUnion.mpr ⟨z, mem_richSet.mpr ⟨fun he => hne (congrArg r he), (hc z) ▸ hrich⟩,
      mem_image.mpr ⟨a, mem_commonBlock.mpr ⟨hyv.symm, hvw⟩, rfl⟩⟩
  have hd : (nbr R y).card ≤ G.degree (r y) := by
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card_of_injOn l (fun a ha => (mem_neighborFinset ..).mpr
      (show G.Adj (l a) (r y) from (mem_nbr (R := R)).mp ha).symm) l.injective.injOn
  exact (Nat.mul_le_mul_left M ((card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)))).trans
    ((richSet_incidence_le R y hm hmM free).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)))

/-- Two-sorted version for a graph on tagged sides. For a relation graph the two
obstructions are simply those for the relation and its transpose. -/
theorem many_lightPaths_five_of_bipartite [Fintype α] [Fintype β] (G : SimpleGraph (α ⊕ β))
    [DecidableRel G.Adj] (bip : G ≤ completeBipartiteGraph α β) {d D K m h M : ℕ}
    (hmin : ∀ x, d ≤ G.degree x) (hmax : ∀ x, G.degree x ≤ D) (hreg : D ≤ K*d)
    (hm : 2 ≤ m) (hmM : m ≤ M)
    (freeL : ∀ x, RichBlockFree (fun b a => G.Adj (.inr b) (.inl a)) x m h M)
    (freeR : ∀ y, RichBlockFree (fun a b => G.Adj (.inl a) (.inr b)) y m h M)
    (hd : 60*K^4 ≤ d) (hM : 16*(2*m^2*h)*K^5 < M) :
    Fintype.card (α ⊕ β) * d^5 ≤ 2 * (lightPaths G M 5).card := by
  have hl (a : α) : ∀ v, G.Adj (.inl a) v → v ∈ Set.range (Sum.inr : β → α ⊕ β) := by
    rintro (a'|b) he
    · have := bip he; simp [completeBipartiteGraph] at this
    · exact ⟨_, rfl⟩
  have hr (b : β) : ∀ v, G.Adj (.inr b) v → v ∈ Set.range (Sum.inl : α → α ⊕ β) := by
    rintro (a|b') he
    · exact ⟨_, rfl⟩
    · have := bip he; simp [completeBipartiteGraph] at this
  apply many_lightPaths_five G hmin hmax hreg _ hd hM
  intro v
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hmax v) 2))
  cases v with
  | inl a => exact heavyTwoWalks_le_of_sides G Embedding.inr Embedding.inl a (hl a) hr hm hmM (freeL a)
  | inr b => exact heavyTwoWalks_le_of_sides G Embedding.inl Embedding.inr b (hr b) hl hm hmM (freeR b)

end Erdos571.LightPaths
