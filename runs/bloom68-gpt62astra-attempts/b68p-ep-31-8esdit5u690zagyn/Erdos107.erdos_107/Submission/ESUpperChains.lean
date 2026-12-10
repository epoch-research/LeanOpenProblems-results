import FormalConjecturesUtil

/-!
# The cups/caps recurrence

Only an abscissa and an edge labeling are used in the recurrence. The labels on
adjacent edges of an increasing triple must differ. Cups and caps are paths of
strictly increasing abscissa with strictly increasing/decreasing edge labels.
-/

namespace ES107Upper

variable {α : Type*}

/-- Only `pt 0, ..., pt (n-1)` belong to the chain. -/
structure Chain (X : α → ℝ) (s : α → α → ℝ) (r : ℝ → ℝ → Prop) (P : Finset α) (n : ℕ) where
  pt : ℕ → α
  mem : ∀ i, i < n → pt i ∈ P
  asc : ∀ i, i+1 < n → X (pt i) < X (pt (i+1))
  bend : ∀ i, i+2 < n → r (s (pt i) (pt (i+1))) (s (pt (i+1)) (pt (i+2)))

/-- Abscissas distinguish the points, and adjacent slopes cannot be equal. -/
structure SlopePosition (X : α → ℝ) (s : α → α → ℝ) (P : Finset α) : Prop where
  inj : (P : Set α).InjOn X
  ne : ∀ ⦃a b c⦄, a ∈ P → b ∈ P → c ∈ P → X a < X b → X b < X c → s a b ≠ s b c

variable {X : α → ℝ} {s : α → α → ℝ} {r : ℝ → ℝ → Prop} {P Q : Finset α} {n k : ℕ}

theorem SlopePosition.mono (h : SlopePosition X s P) (hQ : Q ⊆ P) : SlopePosition X s Q where
  inj := h.inj.mono (Finset.coe_subset.mpr hQ)
  ne _ _ _ ha hb hc := h.ne (hQ ha) (hQ hb) (hQ hc)

def Chain.weaken (C : Chain X s r Q n) (h : Q ⊆ P) : Chain X s r P n where
  pt := C.pt
  mem i hi := h (C.mem i hi)
  asc := C.asc
  bend := C.bend

/-- Any two points in abscissa order are a chain of either kind. -/
private def pair (a b : α) (ha : a ∈ P) (hb : b ∈ P) (hab : X a < X b) : Chain X s r P 2 where
  pt i := if i = 0 then a else b
  mem i _ := by split <;> assumption
  asc i hi := by
    obtain rfl : i = 0 := by omega
    simpa using hab
  bend i hi := by omega

private theorem pair_exists (h : SlopePosition X s P) (hc : 1 < P.card) :
    Nonempty (Chain X s r P 2) := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hc
  have hne : X a ≠ X b := fun e => hab (h.inj ha hb e)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨pair a b ha hb hlt⟩
  · exact ⟨pair b a hb ha hgt⟩

/-- Extend a chain by one edge satisfying the comparison at its right end. -/
def Chain.snoc (C : Chain X s r P (k+2)) (z : α) (hz : z ∈ P)
    (hx : X (C.pt (k+1)) < X z)
    (hb : r (s (C.pt k) (C.pt (k+1))) (s (C.pt (k+1)) z)) : Chain X s r P (k+3) where
  pt i := if i = k+2 then z else C.pt i
  mem i hi := by split <;> first | exact hz | apply C.mem; omega
  asc i hi := by
    by_cases h : i = k+1
    · subst i; simpa using hx
    · simp only [if_neg (show i ≠ k+2 by omega), if_neg (show i+1 ≠ k+2 by omega)]
      exact C.asc i (by omega)
  bend i hi := by
    by_cases h : i = k
    · subst i; simpa using hb
    · simp only [if_neg (show i ≠ k+2 by omega), if_neg (show i+1 ≠ k+2 by omega),
        if_neg (show i+2 ≠ k+2 by omega)]
      exact C.bend i (by omega)

/-- Extend a chain by one edge satisfying the comparison at its left end. -/
def Chain.cons (C : Chain X s r P (k+2)) (z : α) (hz : z ∈ P)
    (hx : X z < X (C.pt 0)) (hb : r (s z (C.pt 0)) (s (C.pt 0) (C.pt 1))) :
    Chain X s r P (k+3) where
  pt i := i.casesOn z C.pt
  mem i hi := by cases i with | zero => exact hz | succ i => exact C.mem i (by omega)
  asc i hi := by cases i with | zero => exact hx | succ i => exact C.asc i (by omega)
  bend i hi := by cases i with | zero => exact hb | succ i => exact C.bend i (by omega)

/-- If the end of a cup is the start of a cap, one of the two chains extends. -/
private theorem splice {a b : ℕ} (h : SlopePosition X s P)
    (C : Chain X s (· < ·) P (a+2)) (D : Chain X s (· > ·) P (b+2))
    (he : C.pt (a+1) = D.pt 0) :
    Nonempty (Chain X s (· < ·) P (a+3)) ∨ Nonempty (Chain X s (· > ·) P (b+3)) := by
  have hc := C.asc a (by omega)
  have hd := D.asc 0 (by omega)
  rw [he] at hc
  have hne := h.ne (C.mem a (by omega)) (D.mem 0 (by omega)) (D.mem 1 (by omega)) hc hd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    exact ⟨C.snoc (D.pt 1) (D.mem 1 (by omega)) (he ▸ hd) (by simpa only [he] using hlt)⟩
  · right
    exact ⟨D.cons (C.pt a) (C.mem a (by omega)) hc hgt⟩

/-- Erdős–Szekeres cups/caps bound. The two parts in the induction are the
endpoints of shorter cups and the non-endpoints. A shorter cap in the former
part splices with a shorter cup at its first point. -/
theorem cups_caps (X : α → ℝ) (s : α → α → ℝ) (a b : ℕ) :
    ∀ P : Finset α, SlopePosition X s P → (a+b).choose a < P.card →
      Nonempty (Chain X s (· < ·) P (a+2)) ∨ Nonempty (Chain X s (· > ·) P (b+2)) := by
  classical
  induction a generalizing b with
  | zero =>
    intro P h hc
    exact Or.inl (pair_exists h (by simpa using hc))
  | succ a ih =>
    induction b with
    | zero =>
      intro P h hc
      exact Or.inr (pair_exists h (by simpa using hc))
    | succ b ihb =>
      intro P h hc
      let E (z : α) : Prop := ∃ C : Chain X s (· < ·) P (a+2), C.pt (a+1) = z
      let R := P.filter E
      let L := P.filter (fun z => ¬ E z)
      have hr : R ⊆ P := Finset.filter_subset ..
      have hl : L ⊆ P := Finset.filter_subset ..
      have hc' : R.card + L.card = P.card := Finset.card_filter_add_card_filter_not E
      have hpas : (a+1+(b+1)).choose (a+1) =
          (a+(b+1)).choose a + (a+1+b).choose (a+1) := by
        rw [show a+1+(b+1) = a+(b+1)+1 by omega, Nat.choose_succ_succ',
          show a+1+b = a+(b+1) by omega]
      rw [hpas] at hc
      by_cases hL : (a+(b+1)).choose a < L.card
      · rcases ih (b+1) L (h.mono hl) hL with ⟨⟨C⟩⟩ | ⟨⟨D⟩⟩
        · have hn := (Finset.mem_filter.mp (C.mem (a+1) (by omega))).2
          exact (hn ⟨C.weaken hl, rfl⟩).elim
        · exact Or.inr ⟨D.weaken hl⟩
      · have hR : (a+1+b).choose (a+1) < R.card := by omega
        rcases ihb R (h.mono hr) hR with ⟨⟨C⟩⟩ | ⟨⟨D⟩⟩
        · exact Or.inl ⟨C.weaken hr⟩
        · obtain ⟨C,he⟩ := (Finset.mem_filter.mp (D.mem 0 (by omega))).2
          exact splice h C (D.weaken hr) he

end ES107Upper
