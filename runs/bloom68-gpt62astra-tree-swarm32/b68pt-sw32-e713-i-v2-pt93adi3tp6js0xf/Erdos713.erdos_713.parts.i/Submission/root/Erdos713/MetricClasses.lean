import FormalConjecturesUtil

/-!
# Clustering by separated pivots

An `r`-ball around a regular center has at least `lo` vertices, while the
concentric `2*r`-ball has at most `hi` vertices. A separated net and a
nearest-pivot rule then partition a set covering all regular centers into
classes with cardinalities between `lo` and `hi` and diameter at most `4*r`.
-/

namespace Lac713

open scoped Classical
noncomputable section

universe u
variable {V : Type u}

/-- A closed ball restricted to the ambient finite set `R`. -/
def classBall (d : V → V → ℝ) (R : Finset V) (r : ℝ) (p : V) : Finset V :=
  R.filter fun x => d p x ≤ r

private theorem separated_pivots (Y : Finset V) (d : V → V → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hself : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x) :
    ∃ P ⊆ Y, (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*r < d p q) ∧
      ∀ y ∈ Y, ∃ p ∈ P, d p y ≤ 2*r := by
  classical
  let sep (S : Finset V) := ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2*r < d p q
  let C := Y.powerset.filter sep
  have h0 : (∅ : Finset V) ∈ C := by simp [C, sep]
  obtain ⟨P, hP, hmax⟩ := C.exists_max_image Finset.card ⟨∅, h0⟩
  have hPY := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  have hsep : sep P := (Finset.mem_filter.mp hP).2
  refine ⟨P, hPY, hsep, ?_⟩
  intro y hy
  by_contra! h
  have hyP : y ∉ P := by
    intro hm
    have hc := h y hm
    rw [hself] at hc
    linarith
  have hi : insert y P ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy hPY), ?_⟩
    intro p hp q hq hpq
    rcases Finset.mem_insert.mp hp with rfl | hp0 <;>
      rcases Finset.mem_insert.mp hq with rfl | hq0
    · exact (hpq rfl).elim
    · rw [hsym]; exact h q hq0
    · exact h p hp0
    · exact hsep p hp0 q hq0 hpq
  have hc := hmax (insert y P) hi
  rw [Finset.card_insert_of_notMem hyP] at hc
  omega

/-- Given inner and outer ball size bounds at the centers `Y`, find disjoint
classes indexed by a subset of these centers. Each pivot owns its inner ball;
its class stays in the outer ball. Every center, not only every pivot, is
assigned to a class. The distance need not separate points. -/
theorem metricClasses (R Y : Finset V) (hYR : Y ⊆ R) (d : V → V → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hself : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (lo hi : ℕ)
    (hlo : ∀ y ∈ Y, lo ≤ (classBall d R r y).card)
    (hhi : ∀ y ∈ Y, (classBall d R (2*r) y).card ≤ hi) :
    ∃ P ⊆ Y, ∃ A : V → Finset V,
      (∀ p ∈ P, classBall d R r p ⊆ A p ∧ A p ⊆ classBall d R (2*r) p ∧
        A p ⊆ R ∧ lo ≤ (A p).card ∧ (A p).card ≤ hi ∧
        ∀ x ∈ A p, ∀ z ∈ A p, d x z ≤ 4*r) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (A p) (A q)) ∧
      ∀ y ∈ Y, ∃ p ∈ P, y ∈ A p := by
  classical
  obtain ⟨P, hPY, hsep, hcover⟩ := separated_pivots Y d hr hself hsym
  by_cases hP : P.Nonempty
  · have hchoose (x : V) := P.exists_min_image (fun p => d p x) hP
    choose π hπ hmin using hchoose
    let A (p : V) : Finset V := (classBall d R (2*r) p).filter fun x => π x = p
    refine ⟨P, hPY, A, ?_, ?_, ?_⟩
    · intro p hp
      have houter : A p ⊆ classBall d R (2*r) p := Finset.filter_subset _ _
      have hinner : classBall d R r p ⊆ A p := by
        intro x hx
        obtain ⟨hxR, hpx⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxR, by linarith⟩, ?_⟩
        by_contra hne
        have hfar := hsep (π x) (hπ x) p hp hne
        have hnear := htri (π x) x p
        rw [hsym x p] at hnear
        have hbest := hmin x p hp
        linarith
      refine ⟨hinner, houter, (fun _ hm => (Finset.mem_filter.mp (houter hm)).1),
        (hlo p (hPY hp)).trans (Finset.card_le_card hinner),
        (Finset.card_le_card houter).trans (hhi p (hPY hp)), ?_⟩
      intro x hx z hz
      have hpx := (Finset.mem_filter.mp (houter hx)).2
      have hpz := (Finset.mem_filter.mp (houter hz)).2
      have ht := htri x p z
      rw [hsym x p] at ht
      linarith
    · intro p _ q _ hpq
      refine Finset.disjoint_left.mpr ?_
      intro x hx hx'
      exact hpq ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx').2)
    · intro y hy
      obtain ⟨p, hp, hpy⟩ := hcover y hy
      refine ⟨π y, hπ y, Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨hYR hy, (hmin y p hp).trans hpy⟩
  · refine ⟨P, hPY, fun _ => ∅, ?_, ?_, ?_⟩
    · intro p hp; exact (hP ⟨p, hp⟩).elim
    · intro p hp; exact (hP ⟨p, hp⟩).elim
    · intro y hy
      obtain ⟨p, hp, _⟩ := hcover y hy
      exact (hP ⟨p, hp⟩).elim

end
end Lac713
