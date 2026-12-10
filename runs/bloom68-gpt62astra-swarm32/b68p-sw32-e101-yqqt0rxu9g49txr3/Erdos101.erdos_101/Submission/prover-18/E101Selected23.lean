import Submission.QuotientFactorChoice32
import Submission.E101Outside23

/-! Select a minimal quotient and an ergodic ordinary observer over the original
connected ray overlay. Ordered outside witnesses are tested on the **selected**
law, by its exact physical marginal; no absolute continuity over the raw flat
law, and no choice of a strict version of the overlay, is needed. -/
namespace Erdos101.SyncTerminal
noncomputable section
open Filter Set MeasureTheory NumberField Ordinary29 QuotientChoice PackModel
open E101QuotChart24 E101Minimal24 E101MaxFlat24 E101Kernel24
open scoped MatrixGroups E101Minimal24

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : IntermediateField ℚ ℝ} {r : ℕ}

/-- The root event supplied by `Connected` has a live, nonzero column. -/
theorem overlay_rank_pos (O : OrdinaryModel lattice μ) (D : ChartClosure29.RayOverlay O F r)
    (hc : ∀ᵐ x ∂μ, ChartClosure29.Connected (O.layout.sample x)) : 0 < r := by
  cases r with
  | zero =>
    obtain ⟨x, ⟨e, _⟩, hn⟩ := (hc.and D.nz).exists
    exact False.elim (hn _ (O.layout.live x e e.2 0) (Subsingleton.elim _ _))
  | succ => exact Nat.succ_pos _

variable [Countable F]

/-- `η` is the initial stationary flat lift. `C.law`, generally different from
`η`, is the selected ergodic law. All four physical tests below are on `C.law`. -/
structure Selected (O : OrdinaryModel lattice μ) (D : ChartClosure29.RayOverlay O F r) where
  d : ℕ
  hd : 0 < d
  η : Measure (X × Flat F (Fin r) d)
  hη : IsLift μ (qStep T D.move d) η
  hN : NoFlat T D.move μ d
  C : Selection D.move d μ η (fun _ => True) univ
  hR : ∀ᵐ z ∂C.law, ∀ R : ℝ, (ordinary C O hη).layout.slab z R = O.layout.slab (C.loc z).1 R
  hInc : ∀ᵐ z ∂C.law, (ordinary C O hη).layout.line z ⊆ O.layout.line (C.loc z).1
  hPerm : let N := ordinary C O hη
    ∀ g : Site, ∀ᵐ z ∂C.law, ∀ i ∈ N.layout.line z,
      N.lineMove.perm g z i = O.lineMove.perm g (C.loc z).1 i
  outside : let N := ordinary C O hη
    ∃ᵐ z ∂C.law, ∃ i ∈ N.layout.line z, proj (C.loc z).2 (D.col (C.loc z).1 i) ≠ 0 ∧
      ∃ j ∈ N.layout.line z, proj (C.loc z).2 (D.col (C.loc z).1 j) ≠ 0 ∧ N.layout.m z i < N.layout.m z j

/-- Choose the quotient first; only then choose the ergodic state with `E = univ`.
The rank proof from arithmetic descent may be supplied, or inferred from connectedness. -/
theorem exists_selected [ErgodicVAdd Site X μ] (O : OrdinaryModel lattice μ)
    (D : ChartClosure29.RayOverlay O F r) (hc : ∀ᵐ x ∂μ, ChartClosure29.Connected (O.layout.sample x))
    (hr : 0 < r := overlay_rank_pos O D hc) : Nonempty (Selected O D) := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨d, hd, η, hη, hN, choose⟩ := exists_minimal_selection O D.move
    (fun g => measurable_to_countable' (D.hmove g)) D.mul
  let : IsProbabilityMeasure η := hη.1
  obtain ⟨C⟩ := choose (fun _ => True) univ (ae_of_all _ fun _ => trivial) MeasurableSet.univ (by simp)
  refine ⟨⟨d, hd, η, hη, hN, C, ae_of_all _ (fun _ _ => rfl), ae_of_all _ (fun _ => Subset.rfl),
    fun _ => ae_of_all _ (fun _ _ _ => rfl), ?_⟩⟩
  have h := C.projects.quasiMeasurePreserving.ae (outside_every_flat O D hc hd)
  exact (h.mono fun z hz => hz (C.loc z).2).frequently

namespace Selected
variable {O : OrdinaryModel lattice μ} {D : ChartClosure29.RayOverlay O F r} (s : Selected O D)

/-- Not an arbitrary ordinary model: this is the pullback of `O` on `s.C.law`. -/
abbrev N : OrdinaryModel lattice s.C.law := ordinary s.C O s.hη

theorem loc_cov (g : Site) : s.C.loc ∘ T g =ᵐ[s.C.law] qStep T D.move s.d g ∘ s.C.loc :=
  ae_of_all _ (s.C.loc_shift g)

/-- Feed the frame proved for this very selection to the post-synchronization terminal. -/
theorem false_of_frame [NumberField F] (hc : ∀ᵐ x ∂μ, ChartClosure29.Connected (O.layout.sample x))
    (frame : ∃ f : s.C.State → PGL(s.d,F), Measurable f ∧ ∃ P : Finset (FinitePlace F),
      ∀ g : Site, ∀ᵐ z ∂s.C.law, ProjectiveAway P (PackBridge.rechartChange T D.move s.C.loc f g z)) : False :=
  no_overlay_sync O D hc s.hd s.N s.C.loc s.hN s.C.loc_measurable s.C.projects.map_eq s.loc_cov frame

end Selected
end
end Erdos101.SyncTerminal
