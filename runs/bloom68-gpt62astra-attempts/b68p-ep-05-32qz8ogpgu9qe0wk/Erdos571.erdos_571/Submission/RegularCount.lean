import Submission.PathBase

/-! Counting ordered edges on vertex finsets for the almost-regular reduction. -/
namespace Ex571.Regular
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} (G : SimpleGraph V)

/-- Degree into a specified vertex set. -/
def row (s : Finset V) (x : V) : ℕ := (s.filter (G.Adj x)).card

/-- Ordered edge count, so that the count from `s` to itself is twice the edge count. -/
def mass (s t : Finset V) : ℝ := ∑ x ∈ s, (row G t x : ℝ)

theorem mass_nonneg (s t : Finset V) : 0 ≤ mass G s t := by
  unfold mass
  positivity

@[simp] theorem mass_empty_left (t : Finset V) : mass G ∅ t = 0 := by simp [mass]

@[simp] theorem mass_singleton_left (x : V) (t : Finset V) :
    mass G {x} t = row G t x := by simp [mass]

theorem mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  unfold mass row
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [G.adj_comm x y]

theorem row_mono {s t : Finset V} (h : s ⊆ t) (x : V) : row G s x ≤ row G t x :=
  card_le_card (filter_subset_filter _ h)

theorem mass_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' := calc
  _ ≤ mass G s t' := sum_le_sum fun x _ => Nat.cast_le.mpr (row_mono G ht x)
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)

/-- Deleting `h` loses at most two orientations for each incidence from `h`. -/
theorem mass_le_delete {h s : Finset V} (hs : h ⊆ s) :
    mass G s s ≤ mass G (s \ h) (s \ h) + 2 * mass G h s := by
  have split (t : Finset V) : mass G (s \ h) t + mass G h t = mass G s t :=
    sum_sdiff hs
  have h₁ := split s
  have h₂ := split (s \ h)
  rw [mass_comm G (s \ h) s] at h₁
  have h₃ : mass G h (s \ h) ≤ mass G h s := mass_mono G Subset.rfl sdiff_subset
  linarith

theorem mass_univ [Fintype V] :
    mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  have hr (x : V) : row G univ x = G.degree x := by
    rw [row, SimpleGraph.degree, G.neighborFinset_eq_filter]
  simpa only [mass, hr, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (Nat.cast : ℕ → ℝ) G.sum_degrees_eq_twice_card_edges

/-- The degree in the induced graph is precisely the degree into the vertex set. -/
theorem degree_induced [Fintype V] (s : Finset V) (x : s) :
    (G.induce (s : Set V)).degree x = row G s x := by
  unfold SimpleGraph.degree row
  apply card_bij (fun (y : s) _ => (y : V))
  · intro y hy
    exact mem_filter.mpr ⟨y.property, ((G.induce (s : Set V)).mem_neighborFinset x y).mp hy⟩
  · intro y _ z _ heq
    exact Subtype.ext heq
  · intro y hy
    obtain ⟨hys, ha⟩ := mem_filter.mp hy
    exact ⟨⟨y, hys⟩, ((G.induce (s : Set V)).mem_neighborFinset x _).mpr ha, rfl⟩

/-- A fixed-size slice with at least the given average. Either it consists entirely
of above-average elements, or it contains all such elements. -/
theorem average_slice {s : Finset V} (f : V → ℝ) (b : ℝ) {k : ℕ} (hk : k ≤ s.card)
    (hs : (s.card : ℝ) * b ≤ ∑ x ∈ s, f x) :
    ∃ t ⊆ s, t.card = k ∧ (k : ℝ) * b ≤ ∑ x ∈ t, f x := by
  let p := s.filter (fun x => b ≤ f x)
  by_cases h : k ≤ p.card
  · obtain ⟨t, ht, hc⟩ := exists_subset_card_eq h
    refine ⟨t, ht.trans (filter_subset ..), hc, ?_⟩
    calc
      _ = ∑ _x ∈ t, b := by simp [hc]
      _ ≤ _ := sum_le_sum fun x hx => (mem_filter.mp (ht hx)).2
  · obtain ⟨t, hpt, ht, hc⟩ := exists_subsuperset_card_eq (filter_subset _ s : p ⊆ s)
        (le_of_not_ge h) hk
    have rem : ∑ x ∈ s \ t, f x ≤ ∑ _x ∈ s \ t, b := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_sdiff.mp hx
      exact le_of_not_ge fun hb => hx₂ (hpt (mem_filter.mpr ⟨hx₁, hb⟩))
    have eq₁ := sum_sdiff (f := f) ht
    have eq₂ := sum_sdiff (f := fun _ => b) ht
    simp only [sum_const, nsmul_eq_mul, hc] at eq₂ rem
    exact ⟨t, ht, hc, by linarith⟩

end
end Ex571.Regular
