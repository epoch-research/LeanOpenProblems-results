import Submission.FamilyThetaFinite

/-!
# A spanning bipartite half-edge subgraph

We prove the max-cut fact by averaging over all two-colourings.  Every
ordered edge crosses exactly half the colourings.  This is used in the next
file to discard non-bipartite forbidden graphs without changing a finite
family's extremal order of growth by more than a factor of two.
-/

open Finset

namespace E571FamilyTheta

variable {V : Type*}

/-- Keep exactly the edges whose endpoints have different colours. -/
def cutGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ c v ≠ c w
  symm := ⟨by
    rintro v w ⟨h, hne⟩
    exact ⟨h.symm, hne.symm⟩⟩
  loopless := ⟨by
    intro v h
    exact h.2 rfl⟩

theorem cutGraph_le (G : SimpleGraph V) (c : V → Bool) : cutGraph G c ≤ G := by
  intro v w h
  exact h.1

theorem cutGraph_bipartite (G : SimpleGraph V) (c : V → Bool) :
    (cutGraph G c).IsBipartite := by
  have h : (cutGraph G c).IsBipartiteWith {v | c v = true} {v | c v = false} := by
    constructor
    · apply Set.disjoint_left.mpr
      intro v hv hw
      simp only [Set.mem_ofPred_eq] at hv hw
      rw [hv] at hw
      cases hw
    · intro v w h
      rcases h with ⟨_, hne⟩
      cases hv : c v <;> cases hw : c w <;> simp_all
  exact h.isBipartite

variable [DecidableEq V]

/-- Flip just one vertex of a two-colouring. -/
def flipColour (u : V) (c : V → Bool) (v : V) : Bool :=
  if v = u then !c v else c v

@[simp] theorem flipColour_self (u : V) (c : V → Bool) :
    flipColour u c u = !c u := by
  simp [flipColour]

@[simp] theorem flipColour_other (u v : V) (c : V → Bool) (h : v ≠ u) :
    flipColour u c v = c v := by
  simp [flipColour, h]

@[simp] theorem flipColour_involutive (u : V) (c : V → Bool) :
    flipColour u (flipColour u c) = c := by
  funext v
  by_cases hv : v = u
  · subst v
    simp [flipColour]
  · simp [flipColour, hv]

theorem flipColour_diff_iff_same (u v : V) (h : u ≠ v) (c : V → Bool) :
    flipColour u c u ≠ flipColour u c v ↔ c u = c v := by
  rw [flipColour_self, flipColour_other u v c h.symm]
  cases c u <;> cases c v <;> decide

theorem flipColour_same_iff_diff (u v : V) (h : u ≠ v) (c : V → Bool) :
    flipColour u c u = flipColour u c v ↔ c u ≠ c v := by
  rw [flipColour_self, flipColour_other u v c h.symm]
  cases c u <;> cases c v <;> decide

variable [Fintype V]

/-- The involution at one endpoint pairs crossing and non-crossing
colourings of any two distinct vertices. -/
theorem twice_card_colourings_separating (u v : V) (h : u ≠ v) :
    2 * ((univ : Finset (V → Bool)).filter (fun c => c u ≠ c v)).card =
      Fintype.card (V → Bool) := by
  classical
  have hbij : ((univ : Finset (V → Bool)).filter (fun c => c u ≠ c v)).card =
      ((univ : Finset (V → Bool)).filter (fun c => c u = c v)).card := by
    refine Finset.card_bij' (fun c _ => flipColour u c) (fun c _ => flipColour u c)
      ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact (flipColour_same_iff_diff u v h c).mpr hc
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact (flipColour_diff_iff_same u v h c).mpr hc
    · intro c _
      exact flipColour_involutive u c
    · intro c _
      exact flipColour_involutive u c
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (V → Bool))) (fun c => c u ≠ c v)
  simp only [not_not, Finset.card_univ] at hpart
  omega

open Classical in
/-- Every finite graph has a spanning bipartite subgraph retaining at least
half of its edges. -/
theorem exists_cutGraph_half (G : SimpleGraph V) :
    ∃ c : V → Bool, G.edgeFinset.card ≤ 2 * (cutGraph G c).edgeFinset.card := by
  classical
  let C : Finset (V → Bool) := univ
  let E : Finset (V × V) := univ.filter (fun xy => G.Adj xy.1 xy.2)
  let r : (V → Bool) → (V × V) → Prop := fun c xy => c xy.1 ≠ c xy.2
  let f : (V → Bool) → ℕ := fun c => (E.bipartiteAbove r c).card
  have hcE (xy : V × V) (hxy : xy ∈ E) :
      2 * (C.bipartiteBelow r xy).card = C.card := by
    have hadj : G.Adj xy.1 xy.2 := (Finset.mem_filter.mp hxy).2
    simpa [C, r, Finset.bipartiteBelow] using
      twice_card_colourings_separating xy.1 xy.2 hadj.ne
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := C) (t := E)
  have hsum : 2 * (∑ c ∈ C, f c) = E.card * C.card := by
    calc
      2 * (∑ c ∈ C, f c) = 2 * (∑ xy ∈ E, (C.bipartiteBelow r xy).card) := by
        rw [hdouble]
      _ = ∑ xy ∈ E, 2 * (C.bipartiteBelow r xy).card := Finset.mul_sum _ _ _
      _ = ∑ _xy ∈ E, C.card := by
        apply Finset.sum_congr rfl
        intro xy hxy
        exact hcE xy hxy
      _ = E.card * C.card := by simp
  have hC : C.Nonempty := ⟨fun _ => false, by simp [C]⟩
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image C f hC
  have hsum_le := Finset.sum_le_card_nsmul C f (f c) hmax
  simp only [nsmul_eq_mul] at hsum_le
  have hprod : E.card * C.card ≤ (2 * f c) * C.card := by
    calc
      E.card * C.card = 2 * (∑ c ∈ C, f c) := hsum.symm
      _ ≤ 2 * (C.card * f c) := Nat.mul_le_mul_left 2 hsum_le
      _ = (2 * f c) * C.card := by ring
  have hineq : E.card ≤ 2 * f c :=
    Nat.le_of_mul_le_mul_right hprod (Finset.card_pos.mpr hC)
  have hE : E.card = 2 * G.edgeFinset.card := by
    simpa [E] using G.two_mul_card_edgeFinset.symm
  have hf : f c = 2 * (cutGraph G c).edgeFinset.card := by
    have hfilter : E.bipartiteAbove r c =
        (univ : Finset (V × V)).filter (fun xy => (cutGraph G c).Adj xy.1 xy.2) := by
      ext ⟨v, w⟩
      simp only [Finset.bipartiteAbove, E, r, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    change (E.bipartiteAbove r c).card = 2 * (cutGraph G c).edgeFinset.card
    rw [hfilter]
    exact (cutGraph G c).two_mul_card_edgeFinset.symm
  refine ⟨c, ?_⟩
  rw [hE, hf] at hineq
  omega

end E571FamilyTheta
