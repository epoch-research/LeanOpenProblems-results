import Submission.Regular.Optimize
import Submission.Regular.Rim
import Submission.Regular.ScoreOpen
import Submission.Regular.Saturate

/-! # Pinning five open unit-independent sets

For a dense union it suffices to pin each processed name from the outside: ban
it off the closure of its optimized open set. The last spatial coloring then
lies almost everywhere in the finite union of the closures, which is closed.
-/

namespace Erdos508.Regular
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- An open set contained in one color modulo area zero has no unit-distance
pair, even though the spatial coloring is only proper in incidence measure. -/
theorem Spatial.independent_of_isOpen {R : Rim} {V : Bans} {c : Coloring} (hc : Spatial R V c)
    {a : Name} {O : Set ℂ} (hO : IsOpen O) (hcol : ∀ᵐ x : ℂ, x ∈ O → c x = a) :
    ∀ x ∈ O, ∀ y ∈ O, dist x y ≠ 1 := by
  have hroot : ∀ᵐ p ∂ (volume : Measure ℂ).prod R.law, p.1 ∈ O → c p.1 = a :=
    Measure.quasiMeasurePreserving_fst.ae hcol
  have hend : ∀ᵐ t : ℂ, ∀ᵐ e ∂ R.law, t + e ∈ O → c (t + e) = a :=
    Measure.ae_ae_of_ae_prod ((measurePreserving_add_prod volume R.law).quasiMeasurePreserving.ae hroot)
  have hedge : ∀ᵐ t : ℂ, t ∈ O → ∀ᵐ e ∂ R.law, t + e ∉ O := by
    filter_upwards [hcol, hend, hc.proper] with t ht hn hp
    intro htO
    filter_upwards [hn, hp] with e he hne using fun heO => hne ((ht htO).trans (he heO).symm)
  intro x hx y hy hxy
  let d := y - x
  have hd : ‖d‖ = 1 := (dist_eq_norm y x).symm.trans ((dist_comm y x).trans hxy)
  -- Perturb the root while keeping both endpoints in the open set.
  let W := O ∩ (fun t : ℂ => t + d) ⁻¹' O
  have hW : IsOpen W := hO.inter (hO.preimage (continuous_id.add continuous_const))
  have hxW : x ∈ W := ⟨hx, by change x + (y - x) ∈ O; rwa [add_comm, sub_add_cancel]⟩
  obtain ⟨t, ⟨ht, htd⟩, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hW.measure_ne_zero volume ⟨x, hxW⟩) (ae_restrict_of_ae hedge)
  -- From this good root, a whole neighborhood of the unit step lands in `O`.
  exact R.support_unit d hd ((t + ·) ⁻¹' O)
    ((hO.preimage (continuous_const.add continuous_id)).mem_nhds htd)
    (measure_eq_zero_iff_ae_notMem.2 (hgood ht))

private theorem exists_weight : ∃ w : ℂ → ℝ, Integrable w ∧ ∀ᵐ x : ℂ, 0 < w x := by
  obtain ⟨w, hp, hm, hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite (volume : Measure ℂ)
    (ε := ⊤) ENNReal.top_ne_zero
  exact ⟨fun x => (w x : ℝ), integrable_toReal_of_lintegral_ne_top hm.coe_nnreal_ennreal.aemeasurable
    hi.ne, .of_forall hp⟩

/-- Starting with an empty-ban spatial coloring and the existence principle for
open-ban minimizers, pin one unit-independent open set for each name. -/
theorem exists_open_pins_of_spatial (R : Rim)
    (minimize : ∀ (K : Rim) (V : Bans), (∀ i, IsOpen (V i)) → ∀ w : ℂ → ℝ, Integrable w →
      (∀ᵐ x : ℂ, 0 < w x) → ∀ a : Name, (∃ c, Spatial K V c) → ∃ c, Minimizes K V w a c)
    (initial : ∃ c, Spatial R (fun _ => ∅) c) :
    ∃ U : Fin 5 → Set ℂ, (∀ i, IsOpen (U i)) ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≠ 1) ∧ (∀ x : ℂ, ∃ i, x ∈ closure (U i)) := by
  classical
  obtain ⟨w, hw, hp⟩ := exists_weight
  -- The initial mask `univ` imposes no ban. At insertion only the new name's
  -- mask changes, so every earlier exterior ban remains in force.
  have pin (s : Finset Name) :
      ∃ U : Bans, (∀ i ∈ s, IsOpen (U i) ∧ ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≠ 1) ∧
        ∃ c, Spatial R (fun i => (closure (U i))ᶜ) c := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => univ, by simp, by simpa using initial⟩
    | insert a s _ ih =>
      obtain ⟨U, hU, hsp⟩ := ih
      let V : Bans := fun i => (closure (U i))ᶜ
      have hV (i : Name) : IsOpen (V i) := isClosed_closure.isOpen_compl
      obtain ⟨c, hm⟩ := minimize R V hV w hw hp a hsp
      let O := {x | 0 < score R V c a x}
      have hO : IsOpen O := isOpen_score R V hV c hm.meas a
      have hcol : ∀ᵐ x : ℂ, x ∈ O ↔ c x = a := saturate R V hV w hw hp a c hm
      have hind := hm.toSpatial.independent_of_isOpen hO (hcol.mono fun _ h => h.1)
      refine ⟨Function.update U a O, ?_, c, hm.meas, hm.proper, ?_⟩
      · intro i hi
        rcases eq_or_ne i a with rfl | hia
        · simpa only [Function.update_self] using And.intro hO hind
        · rw [Function.update_of_ne hia]
          exact hU i ((Finset.mem_insert.1 hi).resolve_left hia)
      · filter_upwards [hcol, hm.allowed] with x hx hprev
        by_cases he : c x = a
        · rw [he, Function.update_self]
          exact fun hn => hn (subset_closure (hx.2 he))
        · rw [Function.update_of_ne he]
          exact hprev
  obtain ⟨U, hU, c, hc⟩ := pin Finset.univ
  refine ⟨U, fun i => (hU i (Finset.mem_univ i)).1, fun i => (hU i (Finset.mem_univ i)).2, ?_⟩
  have hfull : ∀ᵐ x : ℂ, x ∈ ⋃ i, closure (U i) :=
    hc.allowed.mono fun x hx => mem_iUnion.2 ⟨c x, not_not.mp hx⟩
  have hclosed : IsClosed (⋃ i, closure (U i)) := isClosed_iUnion_of_finite fun _ => isClosed_closure
  exact iUnion_eq_univ_iff.1 <|
    (hclosed.ae_eq_univ_iff_eq (μ := volume)).1 (eventuallyEq_univ.2 hfull)

/-- Any pointwise proper five-coloring of the complex plane, not assumed
measurable, yields five open unit-independent sets whose closures cover it. -/
theorem exists_open_pins (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) :
    ∃ U : Fin 5 → Set ℂ, (∀ i, IsOpen (U i)) ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≠ 1) ∧ (∀ x : ℂ, ∃ i, x ∈ closure (U i)) := by
  obtain ⟨R⟩ := rim_nonempty
  exact exists_open_pins_of_spatial R exists_minimizes (exists_initial R c hc)

end Erdos508.Regular
