import FormalConjecturesUtil

/-!
# Chambers of a finite family of closed sets

Away from the frontiers, the list of states whose closed sets contain a point
is locally constant. These lists index the chambers. A unit-contact law for
minimal states lets us choose one color per occupied chamber.
-/

open Set

namespace HNReg

/-- A state records a set of colors. -/
abbrev CPState := Finset (Fin 5)

/-- The open region with state pattern `M` for a family of closed sets `F`. -/
noncomputable def chamber (F : CPState → Set ℂ) (M : Finset CPState) : Set ℂ :=
  ⋂ T, if T ∈ M then interior (F T) else (F T)ᶜ

/-- Separate the positive and negative membership conditions of a chamber. -/
theorem mem_chamber_iff_interior {F : CPState → Set ℂ} {M : Finset CPState} {x : ℂ} :
    x ∈ chamber F M ↔ (∀ T ∈ M, x ∈ interior (F T)) ∧ (∀ T ∉ M, x ∉ F T) := by
  simp only [chamber, mem_iInter]
  constructor
  · intro h
    exact ⟨fun T hT ↦ by simpa [hT] using h T, fun T hT ↦ by simpa [hT] using h T⟩
  · rintro ⟨hin, hout⟩ T
    split_ifs with hT
    · exact hin T hT
    · exact hout T hT

/-- At a point of a chamber, `M` lists exactly the sets containing the point. -/
theorem mem_iff_of_mem_chamber {F : CPState → Set ℂ} {M : Finset CPState} {x : ℂ}
    (hx : x ∈ chamber F M) (T : CPState) : x ∈ F T ↔ T ∈ M := by
  obtain ⟨hin, hout⟩ := mem_chamber_iff_interior.mp hx
  exact ⟨fun hxT ↦ by_contra fun hT ↦ hout T hT hxT, fun hT ↦ interior_subset (hin T hT)⟩

/-- Openness uses finiteness of the state space. -/
theorem isOpen_chamber (F : CPState → Set ℂ) (hclosed : ∀ T, IsClosed (F T))
    (M : Finset CPState) : IsOpen (chamber F M) := by
  unfold chamber
  refine isOpen_iInter_of_finite fun T ↦ ?_
  split_ifs
  · exact isOpen_interior
  · exact (hclosed T).isOpen_compl

/-- Chamber membership means the same state pattern holds on a whole ball,
with one radius working simultaneously for all states. -/
theorem mem_chamber_iff (F : CPState → Set ℂ) (hclosed : ∀ T, IsClosed (F T))
    (M : Finset CPState) (x : ℂ) :
    x ∈ chamber F M ↔ ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ T, y ∈ F T ↔ T ∈ M := by
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_chamber F hclosed M) x hx
    exact ⟨r, hr, fun y hy T ↦ mem_iff_of_mem_chamber (hball hy) T⟩
  · rintro ⟨r, hr, hball⟩
    refine mem_chamber_iff_interior.mpr ⟨fun T hT ↦ ?_, ?_⟩
    · exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
        ⟨r, hr, fun y hy ↦ (hball y hy T).mpr hT⟩)
    · exact fun T hT hxT ↦ hT ((hball x (Metric.mem_ball_self hr) T).mp hxT)

/-- Without closedness, membership still has a statewise ball test. -/
theorem mem_chamber_iff_statewise_ball {F : CPState → Set ℂ} {M : Finset CPState} {x : ℂ} :
    x ∈ chamber F M ↔
      (∀ T ∈ M, ∃ r > 0, Metric.ball x r ⊆ F T) ∧ (∀ T ∉ M, x ∉ F T) := by
  simp only [mem_chamber_iff_interior, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]

/-- Outside the finitely many frontiers, every point lies in a chamber. -/
theorem dense_iUnion_chamber (F : CPState → Set ℂ) (hclosed : ∀ T, IsClosed (F T)) :
    Dense (⋃ M, chamber F M) := by
  classical
  let U (T : CPState) : Set ℂ := (frontier (F T))ᶜ
  have hd : Dense (⋂ T, U T) := by
    rw [← sInter_range U]
    refine (finite_range U).dense_sInter (forall_mem_range.mpr ?_) (forall_mem_range.mpr ?_)
    · exact fun T ↦ isClosed_frontier.isOpen_compl
    · exact fun T ↦ interior_eq_empty_iff_dense_compl.mp (interior_frontier (hclosed T))
  apply hd.mono
  intro x hx
  let M := Finset.univ.filter fun T : CPState ↦ x ∈ F T
  refine mem_iUnion.mpr ⟨M, mem_chamber_iff_interior.mpr ⟨?_, ?_⟩⟩
  · intro T hT
    have hxT : x ∈ F T := (Finset.mem_filter.mp hT).2
    exact (mem_interior_iff_notMem_frontier hxT).mpr (mem_iInter.mp hx T)
  · intro T hT hxT
    exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hxT⟩)

/-- In an occupied chamber, minimize the cardinality of a state. The cover
ensures there is a state to minimize over, and `F ∅ = ∅` ensures that the
minimizer supplies a color. -/
private lemma exists_chamber_label {F : CPState → Set ℂ}
    (hcover : ∀ x : ℂ, x ∈ ⋃ T, F T) (hempty : F ∅ = ∅)
    {M : Finset CPState} (hocc : (chamber F M).Nonempty) :
    ∃ (V : CPState) (i : Fin 5),
      V ∈ M ∧ (∀ W ∈ M, W ⊆ V → W = V) ∧ i ∈ V := by
  obtain ⟨x, hx⟩ := hocc
  obtain ⟨T, hxT⟩ := mem_iUnion.mp (hcover x)
  have hM : M.Nonempty := ⟨T, (mem_iff_of_mem_chamber hx T).mp hxT⟩
  obtain ⟨V, hV, hcard⟩ := M.exists_min_image Finset.card hM
  have hne : V.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simpa only [hempty, mem_empty_iff_false] using (mem_iff_of_mem_chamber hx ∅).mpr hV
  obtain ⟨i, hi⟩ := hne
  exact ⟨V, i, hV, fun W hW hWV ↦ Finset.eq_of_subset_of_card_le hWV (hcard W hW), hi⟩

/-- Choose one color from a minimal state per occupied chamber. The resulting
open color classes cover a dense set and have no monochromatic unit pair. -/
theorem exists_open_colors (F : CPState → Set ℂ) (hclosed : ∀ T, IsClosed (F T))
    (hcover : ∀ x : ℂ, x ∈ ⋃ T, F T) (hempty : F ∅ = ∅)
    (hcontact : ∀ M N, ∀ x ∈ chamber F M, ∀ y ∈ chamber F N, dist x y = 1 →
      ∀ V ∈ N, (∀ W ∈ N, W ⊆ V → W = V) → ∀ T ∈ M, Disjoint V T) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
      (∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) := by
  classical
  let Occupied := {M : Finset CPState // (chamber F M).Nonempty}
  choose V label hV hmin hlabel using
    fun M : Occupied ↦ exists_chamber_label hcover hempty M.2
  let O (i : Fin 5) : Set ℂ := ⋃ (M : Occupied) (_ : label M = i), chamber F M.1
  refine ⟨O, fun _ ↦ isOpen_iUnion (fun M ↦ isOpen_iUnion (fun _ ↦ isOpen_chamber F hclosed M.1)),
    ?_, ?_⟩
  · apply (dense_iUnion_chamber F hclosed).mono
    intro x hx
    obtain ⟨M, hxM⟩ := mem_iUnion.mp hx
    let A : Occupied := ⟨M, x, hxM⟩
    simp only [O, mem_iUnion, exists_prop]
    exact ⟨label A, A, rfl, hxM⟩
  · intro i x hx y hy hxy
    simp only [O, mem_iUnion, exists_prop] at hx hy
    obtain ⟨M, hM, hxM⟩ := hx
    obtain ⟨N, hN, hyN⟩ := hy
    have hd := hcontact M.1 N.1 x hxM y hyN hxy (V N) (hV N) (hmin N) (V M) (hV M)
    exact Finset.disjoint_left.mp hd (hN ▸ hlabel N : i ∈ V N) (hM ▸ hlabel M)

end HNReg
