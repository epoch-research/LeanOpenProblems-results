import FormalConjecturesUtil

/-!
# Finite two-color hypergraph Ramsey theorem

For any type, sufficiently large finite sets contain a prescribed-size set all of
whose `r`-element subsets have the same Boolean color. The two prescribed sizes
may differ. The proof uses induction on `r`, followed by nested induction on the
two target sizes; it does not require an ordering or an infinitude assumption.
-/

namespace FiniteRamsey

universe u

variable {α : Type u}

/-- Every `r`-element subset of `t` has color `color`. -/
def Homogeneous (r : ℕ) (c : Finset α → Bool) (t : Finset α) (color : Bool) : Prop :=
  ∀ u ⊆ t, u.card = r → c u = color

/-- Homogeneity is inherited by subsets. -/
theorem Homogeneous.mono {r : ℕ} {c : Finset α → Bool}
    {s t : Finset α} {color : Bool} (hs : Homogeneous r c s color) (ht : t ⊆ s) :
    Homogeneous r c t color := by
  intro u hu hcard
  exact hs u (hu.trans ht) hcard

/-- A set with fewer than `r` elements is vacuously homogeneous. -/
theorem homogeneous_of_card_lt {r : ℕ} {c : Finset α → Bool}
    {t : Finset α} {color : Bool} (h : t.card < r) : Homogeneous r c t color := by
  intro u hu hcard
  have := Finset.card_le_card hu
  omega

/-- Adjoin a vertex when the old edges and the edges through that vertex agree. -/
theorem Homogeneous.insert [DecidableEq α] {r : ℕ} {c : Finset α → Bool}
    {t : Finset α} {v : α} {color : Bool}
    (ht : Homogeneous (r + 1) c t color)
    (hv : Homogeneous r (fun u => c (insert v u)) t color) :
    Homogeneous (r + 1) c (insert v t) color := by
  intro u hu hcard
  by_cases hvu : v ∈ u
  · have hsub : u.erase v ⊆ t := Finset.subset_insert_iff.mp hu
    have hcard' : (u.erase v).card = r := by
      have := Finset.card_erase_add_one hvu
      omega
    simpa only [Finset.insert_erase hvu] using hv (u.erase v) hsub hcard'
  · exact ht u ((Finset.subset_insert_iff_of_notMem hvu).mp hu) hcard

/-- `N` is a two-color Ramsey bound for uniformity `r` and target sizes `a`, `b`. -/
def Ramsey (α : Type u) (r a b N : ℕ) : Prop :=
  ∀ (s : Finset α), N ≤ s.card → ∀ (c : Finset α → Bool),
    (∃ t ⊆ s, t.card = a ∧ Homogeneous r c t false) ∨
    (∃ t ⊆ s, t.card = b ∧ Homogeneous r c t true)

/-- Any larger integer is also a Ramsey bound. -/
theorem Ramsey.mono {r a b N N' : ℕ} (h : Ramsey α r a b N) (hNN' : N ≤ N') :
    Ramsey α r a b N' := by
  intro s hs c
  exact h s (hNN'.trans hs) c

/-- A finite two-color hypergraph Ramsey bound exists for every uniformity and
both target sizes, including zero. -/
theorem exists_ramsey (α : Type u) (r a b : ℕ) : ∃ N, Ramsey α r a b N := by
  classical
  induction r generalizing a b with
  | zero =>
      refine ⟨max a b, ?_⟩
      intro s hs c
      cases hc : c ∅ with
      | false =>
          obtain ⟨t, ht, hcard⟩ :=
            Finset.exists_subset_card_eq ((le_max_left a b).trans hs)
          refine Or.inl ⟨t, ht, hcard, ?_⟩
          intro u _ hu
          simpa only [Finset.card_eq_zero.mp hu] using hc
      | true =>
          obtain ⟨t, ht, hcard⟩ :=
            Finset.exists_subset_card_eq ((le_max_right a b).trans hs)
          refine Or.inr ⟨t, ht, hcard, ?_⟩
          intro u _ hu
          simpa only [Finset.card_eq_zero.mp hu] using hc
  | succ r ihr =>
      induction a generalizing b with
      | zero =>
          refine ⟨0, ?_⟩
          intro s _ c
          exact Or.inl ⟨∅, Finset.empty_subset s, rfl,
            homogeneous_of_card_lt (by simp)⟩
      | succ a iha =>
          induction b with
          | zero =>
              refine ⟨0, ?_⟩
              intro s _ c
              exact Or.inr ⟨∅, Finset.empty_subset s, rfl,
                homogeneous_of_card_lt (by simp)⟩
          | succ b ihb =>
              obtain ⟨N₀, hN₀⟩ := iha (b + 1)
              obtain ⟨N₁, hN₁⟩ := ihb
              obtain ⟨M, hM⟩ := ihr N₀ N₁
              refine ⟨M + 1, ?_⟩
              intro s hs c
              obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
              have htail : M ≤ (s.erase v).card := by
                have := Finset.card_erase_add_one hv
                omega
              rcases hM (s.erase v) htail (fun u => c (insert v u)) with
                ⟨w, hw, hwcard, hwcolor⟩ | ⟨w, hw, hwcard, hwcolor⟩
              · rcases hN₀ w (by omega) c with
                  ⟨t, ht, htcard, htcolor⟩ | ⟨t, ht, htcard, htcolor⟩
                · have hvt : v ∉ t := fun h => Finset.notMem_erase v s (hw (ht h))
                  refine Or.inl ⟨insert v t, ?_, ?_, ?_⟩
                  · exact Finset.insert_subset_iff.mpr
                      ⟨hv, ht.trans (hw.trans (Finset.erase_subset v s))⟩
                  · rw [Finset.card_insert_of_notMem hvt, htcard]
                  · exact htcolor.insert (hwcolor.mono ht)
                · exact Or.inr
                    ⟨t, ht.trans (hw.trans (Finset.erase_subset v s)), htcard, htcolor⟩
              · rcases hN₁ w (by omega) c with
                  ⟨t, ht, htcard, htcolor⟩ | ⟨t, ht, htcard, htcolor⟩
                · exact Or.inl
                    ⟨t, ht.trans (hw.trans (Finset.erase_subset v s)), htcard, htcolor⟩
                · have hvt : v ∉ t := fun h => Finset.notMem_erase v s (hw (ht h))
                  refine Or.inr ⟨insert v t, ?_, ?_, ?_⟩
                  · exact Finset.insert_subset_iff.mpr
                      ⟨hv, ht.trans (hw.trans (Finset.erase_subset v s))⟩
                  · rw [Finset.card_insert_of_notMem hvt, htcard]
                  · exact htcolor.insert (hwcolor.mono ht)

/-- The finite two-color hypergraph Ramsey theorem, with the homogeneity
conditions written explicitly for direct use. -/
theorem exists_two_color (α : Type u) (r a b : ℕ) :
    ∃ N, ∀ (s : Finset α), N ≤ s.card → ∀ (c : Finset α → Bool),
      (∃ t ⊆ s, t.card = a ∧ ∀ u ⊆ t, u.card = r → c u = false) ∨
      (∃ t ⊆ s, t.card = b ∧ ∀ u ⊆ t, u.card = r → c u = true) :=
  exists_ramsey α r a b

end FiniteRamsey
