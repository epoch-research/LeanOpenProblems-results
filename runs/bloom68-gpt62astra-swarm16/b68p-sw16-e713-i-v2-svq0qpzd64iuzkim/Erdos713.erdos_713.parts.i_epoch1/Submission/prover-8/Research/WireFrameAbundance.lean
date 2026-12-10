import Submission.Research.WireNearTrim
import Submission.Research.RobustChart

/-! # Quantitative anti-Fano frames on the intermediate square orders -/

namespace Erdos713.WireNearTrim

open FanoChart Finset PartialLatin MetricRounding RigidityNums
open scoped Classical

private theorem small_mass_budget {q B c n : ℕ} (hq : 2^60 ≤ q)
    (hc : q^5 ≤ 2*c) (hB : 2^32 * B ≤ q^4) (hn : 2^60*n ≤ q^8) :
    144*B*q^4 + 39*c*q^2 + 9*n ≤ c*chartBudget q := by
  have hs : 128^3 * (144*B*q^4 + 39*c*q^2 + 9*n) ≤ c*q^3 := by
    linarith only [hn, Nat.mul_le_mul_right (q^4) hB, Nat.mul_le_mul_right (q^3) hc,
      Nat.mul_le_mul_left (c*q^2) hq, Nat.zero_le (c*q^3)]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128^3)
  calc _ ≤ c*q^3 := hs
       _ ≤ c*(128^3*chartBudget q) := Nat.mul_le_mul_left _ (cube_le_scaled_budget (by omega))
       _ = _ := by ring

/-- Small total mass of exact occurrences would still round the chart order to a
nearby power of two.  In particular the intermediate orders need a *positive
fraction* on the `q^8` scale, not merely more than all folded occurrences. -/
theorem occurrences_abundant {P L : Type*} [Fintype P] [Fintype L] {k q : ℕ}
    (Γ : Geometry P L q) (hP : Fintype.card P = q^2) (hL : Fintype.card L = q^2)
    (hm : q = 3*2^k) (hq : 2^60 ≤ q)
    (he : (1 - 1 / (2:ℝ)^50) * (q:ℝ)^3 ≤ Trim.incidences Γ.I) :
    q^8 < 2^60 * Nat.card (AntiWitness.Occurrence Γ.I) := by
  classical
  rw [Nat.card_eq_fintype_card]
  by_contra! hn
  have hcap := Trim.incidences_le_of_degree_le hP Γ.degree_le
  obtain ⟨hp, hl⟩ := Trim.missingPairs_bounds (I := Γ.I) (by exact fun _ _ _ _ ↦ Γ.linear') hP hL hcap
  obtain ⟨T, hT⟩ := total_error_le_add_occurrences Γ hP hp hl
  have hc := card_chart_large Γ hL (show 64 ≤ q by omega) (by have := scaled_deficit_of_density he; omega)
  have hB := scaled_missing_pairs hq (scaled_deficit_of_density he) (le_refl (2*q*(q^3-Trim.incidences Γ.I)+q^3))
  have hsum := hT.trans (small_mass_budget hq hc hB hn)
  have hne : (univ : Finset (Chart Γ)).Nonempty := by
    apply card_pos.mp
    rw [card_univ]
    have : 0 < q^5 := pow_pos (by omega) _
    omega
  obtain ⟨C, -, hC⟩ := exists_le_of_sum_le (f := fun C ↦ 9*relativeRowError (T C)+3*q*tableError (T C))
    (g := fun _ ↦ chartBudget q) hne (by simpa using hsum)
  obtain ⟨hs, hd⟩ := scale_bounds (show 0 < q by omega)
  apply no_pow_two hm
  simpa only [Fintype.card_fin] using latin_relative_two_order (T C) (by simpa using hs)
    (by simpa using hd) (by simpa only [Fintype.card_fin, relativeRowError, chartBudget, pow_two] using hC)

/-- After subtracting every cross-role collision, the actual wire API still has
at least `2^-61 q^8` ordinarily separated, positive (non-induced) frames. -/
theorem frames_abundant {P : Type*} [Fintype P] {k q : ℕ} (Γ : Geometry P P q)
    (hP : Fintype.card P = q^2) (hm : q = 3*2^k) (hq : 2^70 ≤ q)
    (he : (1 - 1 / (2:ℝ)^50) * (q:ℝ)^3 ≤ Trim.incidences Γ.I) :
    q^8 ≤ 2^61 * Nat.card (WT.Frame Γ.I) := by
  classical
  let O := AntiWitness.Occurrence Γ.I
  let collided (F : O) := ∃ i j, F.pts i = F.lines j
  have hA := occurrences_abundant Γ hP hP hm (by omega) he
  have hF := occurrence_collision_bound Γ hP
  have hsplit := Fintype.card_subtype_compl (p := collided)
  have hframes := card_separatedOccurrence_le Γ.I
  have hs : Nat.card {F : O // ¬collided F} ≤ Nat.card (WT.Frame Γ.I) := by
    simpa only [O, collided, not_exists] using hframes
  rw [Nat.card_eq_fintype_card] at hA hs
  change Fintype.card {F : O // collided F} ≤ _ at hF
  have hco := Fintype.card_subtype_le collided
  have htotal : Fintype.card O ≤ Nat.card (WT.Frame Γ.I) + 56*q^7 := by omega
  linarith only [hA, Nat.mul_le_mul_left (2^60) htotal, Nat.mul_le_mul_right (q^7) hq,
    Nat.zero_le (q^8), Nat.zero_le (Nat.card (WT.Frame Γ.I))]

/-- Finite interface used by the star-wire disproof. No symmetry or completion
of the trimmed relation is assumed. The loss in the missing-pair budget may be
chosen arbitrarily, independently of the absolute frame fraction. -/
theorem exists_abundant_trim {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ k q : ℕ, q = 3*2^k → N ≤ q →
      ∀ G : SimpleGraph (Fin (q^2)), (SimpleGraph.cycleGraph 4).Free G →
      (1-η)*(q:ℝ)^3 ≤ 2*(G.edgeFinset.card:ℝ) →
      ∃ J, IsNearTrim G q δ J ∧ q^8 ≤ 2^61*Nat.card (WT.Frame J) := by
  obtain ⟨η,hη,N,hN⟩ := exists_nearTrim hδ
  refine ⟨η,hη,max N (2^70),?_⟩
  intro k q hm hq G hG he
  obtain ⟨J,hJ⟩ := hN q ((le_max_left ..).trans hq) G hG he
  exact ⟨J,hJ,frames_abundant hJ.geometry (Fintype.card_fin _) hm ((le_max_right ..).trans hq) hJ.retained⟩

end Erdos713.WireNearTrim
