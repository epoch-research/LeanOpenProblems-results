import Submission.GlobalRecursion

/-!
# Products of distinct positive dyadic charge levels

The free level `L₀` is deliberately omitted. A product of `L₁, …, Lₖ` has
nonzero even short charge, while its normalized index is the product of the
individual normalized indices.
-/

open scoped BigOperators

namespace Erdos1Disproof.Global

/-- A pure short charge determines a ternary digit, zero exactly for a zero
component. This uses no assertion that a nonzero short vector exists. -/
theorem exists_charge_digit {I : Type*} [Fintype I]
    (P : AddSubgroup (I → ℤ)) (g : ℤ) (hg : 0 < g) (hpure : PureCharge P g)
    (v : I → ℤ) (hv : v ∈ P) (ht : Ternary v) :
    ∃ e : ℤ, |e| ≤ 1 ∧ (∑ i, v i) = e * g ∧ (e = 0 ↔ v = 0) := by
  classical
  by_cases hzero : v = 0
  · subst v
    exact ⟨0, by norm_num, by simp, by simp⟩
  · rcases (abs_eq hg.le).mp (hpure v hv ht hzero) with hpos | hneg
    · exact ⟨1, by norm_num, by simpa using hpos, by simp [hzero]⟩
    · exact ⟨-1, by norm_num, by simpa using hneg, by simp [hzero]⟩

/-- Distinct positive dyadic levels cannot cancel on a nonzero ternary vector. -/
theorem chargeGap_sigmaProduct {k : ℕ} {J : Fin k → Type*}
    [∀ j, Fintype (J j)] (P : ∀ j, AddSubgroup (J j → ℤ))
    (hpure : ∀ j, PureCharge (P j) ((2 : ℤ) ^ ((j : ℕ) + 1))) :
    ∀ v ∈ sigmaProduct P, Ternary v → v ≠ 0 → 2 ≤ |∑ p, v p| := by
  intro v hv ht hn
  have hmem := (mem_sigmaProduct P v).mp hv
  have hdigits : ∀ j : Fin k, ∃ e : ℤ, |e| ≤ 1 ∧
      (∑ i, v ⟨j, i⟩) = e * (2 : ℤ) ^ ((j : ℕ) + 1) ∧
      (e = 0 ↔ (fun i => v ⟨j, i⟩) = 0) := by
    intro j
    exact exists_charge_digit (P j) _ (by positivity) (hpure j)
      (fun i => v ⟨j, i⟩) (hmem j) (fun i => ht ⟨j, i⟩)
  choose e he hsum hzero using hdigits
  have hne : e ≠ 0 := by
    intro hezero
    apply hn
    funext p
    exact congrFun ((hzero p.1).mp (congrFun hezero p.1)) p.2
  rw [Fintype.sum_sigma]
  simpa only [hsum] using dyadic_charge_gap e he hne

theorem density_sigmaProduct_lt {I : Type*} [Fintype I] [Nonempty I]
    {J : I → Type*} [∀ i, Fintype (J i)]
    (P : ∀ i, AddSubgroup (J i → ℤ)) (hfinite : ∀ i, (P i).FiniteIndex)
    (hD : ∀ i, density (P i) < 2 / 3) :
    density (sigmaProduct P) < (2 / 3 : ℝ) ^ Fintype.card I := by
  rw [density_sigmaProduct]
  calc
    _ < ∏ _i : I, (2 / 3 : ℝ) :=
      Finset.prod_lt_prod_of_nonempty (fun i _ => density_pos (P i) (hfinite i))
        (fun i _ => hD i) Finset.univ_nonempty
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

/-- Assemble exactly the levels `1, …, k`, then relabel their dependent
coordinates by `Fin` without changing index or charge. -/
theorem exists_dyadic_product
    (blocks : ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, 0 < d ∧
      ∃ B : ParityBlock d, 2 * latticeDensity B.lattice < 1 + δ)
    (k : ℕ) (hk : 0 < k) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : AddSubgroup (Fin d → ℤ),
      P.FiniteIndex ∧ HasChargeGap P ∧ latticeDensity P < (2 / 3 : ℝ) ^ k := by
  choose n hn L hfinite hpure hD using
    fun j : Fin k => exists_pure_level blocks ((j : ℕ) + 1)
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let P := sigmaProduct L
  refine ⟨Fintype.card (Σ j : Fin k, Fin (n j)), ?_, toFin P,
    finiteIndex_toFin P (finiteIndex_sigmaProduct L hfinite), ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨⟨⟨0, hk⟩, ⟨0, hn ⟨0, hk⟩⟩⟩⟩
  · exact short_toFin P (fun s => 2 ≤ |s|) (chargeGap_sigmaProduct L hpure)
  · rw [latticeDensity_toFin]
    have hbound := density_sigmaProduct_lt L hfinite (fun j => by simpa using hD j)
    simpa only [Fintype.card_fin] using hbound

end Erdos1Disproof.Global
