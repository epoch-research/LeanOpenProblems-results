import Submission.T.Rows

noncomputable section
namespace Erdos104.T
open Erdos104 D A M W

namespace OrderAux

/-- Rank the points in each row by counting predecessors of an injective key,
then cycle through those ranks. -/
theorem build (P : Finset Pair) (x : Pair → ℝ) {α : Type*} [LinearOrder α] (y : Pair → α)
    (hy : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → y p = y q → p = q)
    (hx : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → y p ≤ y q → x p ≤ x q) :
    ∃ b : Rows P x, ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → (b.r p ≤ b.r q ↔ y p ≤ y q) := by
  classical
  let r : Pair → ℕ := fun p => ((row P p.1).filter fun t => y t < y p).card
  have bound (p) (hp : p ∈ P) : r p < (row P p.1).card := by
    apply Finset.card_lt_card
    exact Finset.filter_ssubset.mpr ⟨p, mem_row.mpr ⟨hp, rfl⟩, lt_irrefl _⟩
  have strict (p) (hp : p ∈ P) (q : Pair) (h : p.1 = q.1) (hlt : y p < y q) : r p < r q := by
    dsimp only [r]
    rw [← h]
    apply Finset.card_lt_card
    constructor
    · intro t ht
      obtain ⟨ht, htp⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht, htp.trans hlt⟩
    · intro hsub
      have hp' := hsub (Finset.mem_filter.mpr ⟨mem_row.mpr ⟨hp, rfl⟩, hlt⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp hp').2
  have ord (p) (hp : p ∈ P) (q) (hq : q ∈ P) (h : p.1 = q.1) : r p ≤ r q ↔ y p ≤ y q := by
    constructor
    · exact fun h' => le_of_not_gt fun hlt => (strict q hq p h.symm hlt).not_ge h'
    · intro h'
      rcases h'.eq_or_lt with he | hlt
      · rw [hy p hp q hq h he]
      · exact (strict p hp q h hlt).le
  have inj (p) (hp : p ∈ P) (q) (hq : q ∈ P) (h : p.1 = q.1) (e : r p = r q) : p = q :=
    hy p hp q hq h (le_antisymm ((ord p hp q hq h).mp e.le) ((ord q hq p hp h.symm).mp e.ge))
  -- Distinct ranks in a row fill the whole range.
  have fill (l : V) (k : ℕ) (hk : k < (row P l).card) : ∃ q ∈ row P l, r q = k := by
    have eq : (row P l).image r = Finset.range (row P l).card := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hp, hl⟩ := mem_row.mp hp
        rw [← hl]
        exact Finset.mem_range.mpr (bound p hp)
      · have hi : Set.InjOn r ↑(row P l) := by
          intro p hp q hq
          obtain ⟨hp, hl⟩ := mem_row.mp hp
          obtain ⟨hq, hl'⟩ := mem_row.mp hq
          exact inj p hp q hq (hl.trans hl'.symm)
        rw [Finset.card_range, Finset.card_image_of_injOn hi]
    apply Finset.mem_image.mp
    rw [eq]
    exact Finset.mem_range.mpr hk
  have nextRank : ∀ p ∈ P, ∃ q ∈ P, q.1 = p.1 ∧ (r q = r p + 1 ∨
      (r q = 0 ∧ ∀ t ∈ P, p.1 = t.1 → r t ≤ r p)) := by
    intro p hp
    by_cases h : r p + 1 < (row P p.1).card
    · obtain ⟨q, hq, eq⟩ := fill _ _ h
      obtain ⟨hq, hl⟩ := mem_row.mp hq
      exact ⟨q, hq, hl, Or.inl eq⟩
    · obtain ⟨q, hq, eq⟩ := fill p.1 0 ((Nat.zero_le _).trans_lt (bound p hp))
      obtain ⟨hq, hl⟩ := mem_row.mp hq
      refine ⟨q, hq, hl, Or.inr ⟨eq, ?_⟩⟩
      intro t ht he
      have ht' := bound t ht
      rw [← he] at ht'
      omega
  choose! step hstep line suc using nextRank
  have bij : Set.BijOn step ↑P ↑P := by
    have maps : Set.MapsTo step ↑P ↑P := fun p hp => hstep p hp
    apply (P.finite_toSet.injOn_iff_bijOn_of_mapsTo maps).mp
    intro p hp q hq e
    have he := (line p hp).symm.trans ((congrArg Prod.fst e).trans (line q hq))
    apply inj p hp q hq he
    have er := congrArg r e
    rcases suc p hp with h₁ | ⟨h₁, hm₁⟩ <;> rcases suc q hq with h₂ | ⟨h₂, hm₂⟩
    · omega
    · omega
    · omega
    · exact le_antisymm (hm₂ p hp he.symm) (hm₁ q hq he)
  exact ⟨⟨step, bij, line, r, inj, fun p hp q hq h hr =>
    hx p hp q hq h ((ord p hp q hq h).mp hr), suc⟩, ord⟩

end OrderAux

theorem order (P : Finset Pair) (x : Pair → ℝ) : Nonempty (Rows P x) := by
  let tie : LinearOrder Pair := IsWellOrder.linearOrder WellOrderingRel
  let y : Pair → ℝ ×ₗ Pair := fun p => toLex (x p, p)
  obtain ⟨b, _⟩ := OrderAux.build P x y
    (fun _ _ _ _ _ h => congrArg (fun t : ℝ ×ₗ Pair => (ofLex t).2) h)
    (fun p _ q _ _ h => @Prod.Lex.monotone_fst ℝ Pair _ tie.toLE (y p) (y q) h)
  exact ⟨b⟩

variable {P : Finset Pair} {x : Pair → ℝ}

theorem Rows.restrict (b : Rows P x) {Q : Finset Pair} (h : Q ⊆ P) :
    ∃ c : Rows Q x, ∀ p ∈ Q, b.step p ∈ Q → c.step p = b.step p := by
  obtain ⟨c, ord⟩ := OrderAux.build Q x b.r
    (fun p hp q hq => b.inj p (h hp) q (h hq)) (fun p hp q hq => b.inc p (h hp) q (h hq))
  refine ⟨c, ?_⟩
  intro p hp hb
  have hc : c.step p ∈ Q := c.bij.mapsTo hp
  have lb := b.line p (h hp)
  have lc := c.line p hp
  apply b.inj _ (h hc) _ (h hb) (lc.trans lb.symm)
  -- Compare the two candidates with p and with one another in both rankings.
  have h₁ := ord _ hc p hp lc
  have h₂ := ord _ hb p hp lb
  have h₃ := ord _ hc _ hb (lc.trans lb.symm)
  rcases b.suc p (h hp) with hs | ⟨hz, hm⟩
  · rcases c.suc p hp with hs' | ⟨_, hm'⟩
    · omega
    · specialize hm' _ hb lb.symm
      omega
  · specialize hm _ (h hc) lc.symm
    rcases c.suc p hp with hs' | ⟨hz', _⟩ <;> omega

end Erdos104.T
