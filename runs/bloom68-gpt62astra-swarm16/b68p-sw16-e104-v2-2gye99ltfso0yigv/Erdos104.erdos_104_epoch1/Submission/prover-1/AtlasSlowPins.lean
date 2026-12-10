import Submission.BookOfCharts9
import Submission.WeakSMT.InterpolatingJet

/-!
# Fixed pins on a differential Laurent atlas

Reindex the weak SMT bill by distinct pin abscissas. At bidegree `(48,48)` the
interpolation space has dimension `2401 > 2304`, and the error slope is
`144 = 2304 / 16`. Thus the contact bound in `charts_truncated_cline` is a
conclusion of weak SMT, not an assumption on the moving point.
-/

namespace Erdos104

variable {K F V : Type*} [Field K] [Field F] [CharZero F]

/-- The weak SMT estimate for a family indexed by `Fin m`. The constant is
uniform in the moving abscissa and the finite set of places. -/
theorem Disc.Atlas.weak_SMT_fin (G : Disc.Atlas K F V) {m : ℕ}
    (a : Fin m → K) (ha : Function.Injective a) (d l : ℕ) (hm : m < (d + 1) * (l + 1)) :
    ∃ C : ℕ, ∀ (s : K) (T : Finset V),
      ∑ v ∈ T, ∑ i, (((G.c v).e (s - a i)).order.toNat - 1) ≤ (d + 2*l) * G.h s + C := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, fun s T => by simp [Finset.eq_empty_of_isEmpty T]⟩
  · have : CharZero (LaurentSeries F) :=
      (RingHom.charZero_iff (algebraMap F (LaurentSeries F)).injective).mp inferInstance
    have : CharZero K := (G.c hV.some).e.charZero
    let S := Finset.univ.image a
    have hcard : S.card = m := by
      simp only [S, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
    obtain ⟨C, hC⟩ := Disc.weak_SMT G S d l (by simpa only [hcard] using hm)
    refine ⟨C, fun s T => ?_⟩
    simpa only [Disc.Atlas.bill, S, Finset.sum_image ha.injOn, Disc.Chart.excess] using hC s T

namespace SlowPins

/-- On a differential Laurent atlas, 2304 fixed pins with distinct abscissas
force a uniform height bound or a cline equation through three distinct pins.
Only height domination and the per-pin square discriminants are needed of `(s,r)`. -/
theorem atlas_height_or_cline (G : Disc.Atlas K F V)
    (pins : Fin 2304 → K × K) (hinj : Function.Injective (Prod.fst ∘ pins)) :
    ∃ B : ℕ, ∀ s r : K, G.h r ≤ G.h s →
      (∀ i, let D := (s - (pins i).1) * (r - (pins i).2); IsSquare (D * (D - 4))) →
      G.h s ≤ B ∨ ∃ i j k : Fin 2304, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (cline (pins i) (pins j) (pins k)).eval s r = 0 := by
  obtain ⟨C, hC⟩ := G.weak_SMT_fin (Prod.fst ∘ pins) hinj 48 48 (by decide)
  have h := charts_truncated_cline (fun v => (G.c v).e) G.finite_order
    (fun x => (G.hzero x).symm.trans (G.hpole x)) pins hinj
    ⟨C, fun s T => by simpa only [Function.comp_apply, G.hpole, Disc.pole] using hC s T⟩
  simpa only [G.hpole, Disc.pole] using h

/-- Incidence version: an actual common unit-bar center at each pin supplies
its square discriminant in `K` itself. -/
theorem atlas_unit_bars_height_or_cline (G : Disc.Atlas K F V)
    (pins : Fin 2304 → K × K) (hinj : Function.Injective (Prod.fst ∘ pins)) :
    ∃ B : ℕ, ∀ s r : K, G.h r ≤ G.h s →
      (∀ i, ∃ z w : K, ((pins i).1 - z) * ((pins i).2 - w) = 1 ∧ (s-z)*(r-w) = 1) →
      G.h s ≤ B ∨ ∃ i j k : Fin 2304, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (cline (pins i) (pins j) (pins k)).eval s r = 0 := by
  obtain ⟨B, hB⟩ := atlas_height_or_cline G pins hinj
  refine ⟨B, fun s r hr bars => hB s r hr fun i => ?_⟩
  obtain ⟨z, w, ha, hs⟩ := bars i
  exact square_of_unit_bars _ _ _ _ z w ha hs

end SlowPins
end Erdos104
