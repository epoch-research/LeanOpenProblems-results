import Submission.Proof.PlaceEqual
import Submission.Proof.PlaceAnti

/-! Exhaust the mixed marks **at one place** before counting. The exceptional
residues are tested in the tied pair, not in an unrelated pair of spokes.
Slot permutations and the axis used for a tied maximum may vary by mark. -/
namespace MixedJoin
noncomputable section
open PlaceOrder SecantZoom Finset Audit104.Height
open scoped Classical
universe u v
variable {k : Type v} {K : Type u} [Field k] [Field K] [Algebra k K]
variable {T : Table}

/-- The negation of the actual three-order equality, not pairwise inequality. -/
def Nonconstant (o : Fin 3 → ℤ) := ¬(o 0 = o 1 ∧ o 1 = o 2)

theorem slots (o : Fin 3 → ℤ) (mixed : Nonconstant o) : Function.Injective o ∨
    ∃ σ : Equiv.Perm (Fin 3), o (σ 0) = o (σ 1) ∧ o (σ 1) ≠ o (σ 2) := by
  by_cases a : o 0 = o 1
  · exact Or.inr ⟨1,a,fun b ↦ mixed ⟨a,b⟩⟩
  by_cases b : o 1 = o 2
  · refine Or.inr ⟨Equiv.swap 0 2,?_⟩
    simpa [Equiv.swap_apply_def] using And.intro b.symm (Ne.symm a)
  by_cases c : o 0 = o 2
  · refine Or.inr ⟨Equiv.swap 1 2,?_⟩
    simpa [Equiv.swap_apply_def] using And.intro c (Ne.symm b)
  left; intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | contradiction | exact False.elim (a e.symm) | exact False.elim (b e.symm) | exact False.elim (c e.symm)

def equalMark (P : Place k K) (B : Bars (K:=K) T) (h : ℂ) :=
  PlaceEqual.PlaceLow P B h ∨ PlaceEqual.PlaceLow P B.swap h

def antiMark (P : Place k K) (B : Bars (K:=K) T) (h : ℂ) :=
  let R := PlaceAnti.Raw.ofBars B
  PlaceAnti.PlaceLow P R h ∨ PlaceAnti.PlaceLow P R.swap h

/-- Classification in the actual three upstream predicates. For a tied
maximum use the checked reciprocal/negated-order lemma at the *same* place. -/
theorem classify (P : Place k K) (B : Bars (K:=K) T) {h : ℂ} (hh : h∈T.sites)
    (hm : Nonconstant (B.order (PlaceEqual.placeClock P) h)) :
    Excluded B (PlaceEqual.placeClock P) h ∨ equalMark P B h ∨ antiMark P B h := by
  let C := PlaceEqual.placeClock P
  let R := PlaceAnti.Raw.ofBars B
  rcases slots (B.order C h) hm with inj | ⟨σ,eq,ne⟩
  · exact Or.inl (Or.inl inj)
  let u := PlaceEqual.spoke B h (σ 0); let w := PlaceEqual.spoke B h (σ 1)
  by_cases plus : Res C (u/w) 1
  · apply Or.inr; left
    rcases lt_or_gt_of_ne ne with low|high
    · exact Or.inl ((PlaceEqual.placeLow_iff ..).mpr ⟨σ,eq,low,plus⟩)
    · exact Or.inr ((PlaceEqual.placeLow_iff ..).mpr (PlaceEqual.low_of_high hh σ eq high plus))
  by_cases minus : Res C (u/w) (-1)
  · apply Or.inr; right
    rcases lt_or_gt_of_ne ne with low|high
    · exact Or.inl ((PlaceAnti.placeLow_iff P R h).mpr ⟨σ,eq,low,minus⟩)
    · exact Or.inr ((PlaceAnti.placeLow_iff P R.swap h).mpr (PlaceAnti.low_of_high (C:=C) (B:=R) hh σ eq high minus))
  left; right
  rcases lt_or_gt_of_ne ne with low|high
  · exact Or.inl ⟨σ,eq,low,plus,minus⟩
  · exact Or.inr (PlaceOrder.low_of_high hh σ eq high ⟨plus,minus⟩)

/-- Uniform threshold, prior to the fields, exact place, and table. The
three prices use the same `n` and each uses only `ε/3`. -/
theorem mixed_square (order : DedicatedInput) (anti : PlaceAnti.PairInput) (ε : ℝ) (he : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {k : Type v} [Field k] [CharZero k] {K : Type u} [Field K]
      [Algebra k K] (P : Place k K) (T : Table) (B : Bars (K:=K) T), T.pins.card ≤ n →
      (∀ h∈T.sites, Nonconstant (B.order (PlaceEqual.placeClock P) h)) →
      (T.sites.card : ℝ) ≤ ε*(n:ℝ)^2 := by
  have ep : 0 < ε/3 := by positivity
  obtain ⟨N₀,ord⟩ := PlaceOrder.excluded_square.{u} order (ε/3) ep
  obtain ⟨N₁,equal⟩ := PlaceEqual.place_square.{u,v} order (ε/3) ep
  obtain ⟨N₂,opp⟩ := PlaceAnti.place_square.{u,v} anti (ε/3) ep
  refine ⟨max N₀ (max N₁ N₂),?_⟩
  intro n hn k _ _ K _ _ P T B hp mix
  let C := PlaceEqual.placeClock P
  let : CharZero C.k := PlaceEqual.place_charZero P
  let A := T.sites.filter (Excluded B C)
  let E := T.sites.filter (equalMark P B)
  let U := T.sites.filter (antiMark P B)
  have used {S} (hs : S⊆T.sites) : (T.restrict S hs).pins.card ≤ n :=
    (card_le_card (T.used_subset hs)).trans hp
  have b₀ : (A.card:ℝ) ≤ ε/3*(n:ℝ)^2 := ord n (by omega) C T B hp
  have b₁ : (E.card:ℝ) ≤ ε/3*(n:ℝ)^2 := equal n (by omega) P T B E (filter_subset ..)
    (used _) (fun _ hh ↦ (mem_filter.mp hh).2)
  have b₂ : (U.card:ℝ) ≤ ε/3*(n:ℝ)^2 := opp n (by omega) P T (PlaceAnti.Raw.ofBars B) U
    (filter_subset ..) (used _) (fun _ hh ↦ (mem_filter.mp hh).2)
  have cover : T.sites ⊆ A ∪ E ∪ U := by
    intro h hh
    simpa only [A,E,U,mem_union,mem_filter,and_iff_right hh,or_assoc] using classify P B hh (mix h hh)
  have bill : (T.sites.card:ℝ) ≤ A.card + E.card + U.card := by
    exact_mod_cast (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  linarith only [bill,b₀,b₁,b₂]

end
end MixedJoin
