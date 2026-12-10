import Submission.TuranPartial.KST
import Submission.TuranLower
import Mathlib.Analysis.Asymptotics.Theta

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Erdős 571 at the rational exponents `2 - 1/s`

Root a star at its `s` leaves. Its ordinary `t`-power is exactly `K_{s,t}`:
only the center is copied. Thus `ordinary_power_lower` and the KST star count
apply to the **same single forbidden graph**. The threshold for `t` depends
on `s`, not on the host order `n`.

`TuranPartial.biclique_theta` gives the family bound; `Erdos571.erdos_571_two_sub_one_div_int`
gives the existential conclusion on `Fin q`. From the project root, run `./TuranPartial/verify.sh`.
-/

open Filter SimpleGraph

namespace TuranPartial
open TuranLower

/-- The leaves are the roots `inl i`; `inr 0` is the one nonroot. -/
def rootedStar (s : ℕ) : Pattern s 1 s where
  src := Sum.inl
  dst := fun _ ↦ .inr 0
  loopFree := by simp
  simple := by intro i j h; simpa [Sym2.eq_iff] using h
  touchesFree := fun _ ↦ ⟨0, Or.inr rfl⟩

/-- Before removing the redundant `Fin 1` label, every cross edge is present
and every edge is a cross edge. -/
theorem rootedStar_power_eq (s t : ℕ) :
    (rootedStar s).power t = completeBipartiteGraph (Fin s) (Fin t × Fin 1) := by
  apply le_antisymm
  · apply (fromEdgeSet_le _).mpr
    rintro _ ⟨⟨⟨j, i⟩, rfl⟩, _⟩
    change (completeBipartiteGraph (Fin s) (Fin t × Fin 1)).Adj (.inl i) (.inr (j, 0))
    simp
  · have cross (i : Fin s) (j : Fin t) (u : Fin 1) :
        ((rootedStar s).power t).Adj (.inl i) (.inr (j, u)) := by
      rw [Fin.fin_one_eq_zero u]
      exact (rootedStar s).power_adj j i
    rintro (i | ⟨j, u⟩) (k | ⟨l, v⟩) h
    · simp at h
    · exact cross i l v
    · exact (cross k j u).symm
    · simp at h

/-- Remove the unique nonroot label: the ordinary power is isomorphic to `K_{s,t}`. -/
def starPowerIso (s t : ℕ) : (rootedStar s).power t ≃g biclique s t := by
  rw [rootedStar_power_eq]
  exact completeBipartiteGraphCongr (Equiv.refl _) (Equiv.prodUnique _ _)

/-- The lower bound even has constants uniform over all multiplicities above the threshold. -/
theorem biclique_lower {s : ℕ} (hs : 2 ≤ s) :
    ∃ (T n₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ t ≥ T, ∀ n ≥ n₀,
      c * (n : ℝ) ^ (2 - 1 / (s : ℝ)) ≤ extremalNumber n (biclique s t) := by
  obtain ⟨T, n₀, c, hc, h⟩ := ordinary_power_lower (r := s) (a := 1) (b := s)
    (by decide) (by omega) (by omega)
  refine ⟨T, n₀, c, hc, fun t ht n hn ↦ ?_⟩
  simpa only [Nat.cast_one, extremalNumber_congr_right (starPowerIso s t)] using
    h (rootedStar s) t ht n hn

/-- For *every fixed* `t` above a threshold depending only on `s`, the ordinary extremal
number of `K_{s,t}` has exponent `2 - 1/s`. -/
theorem biclique_theta (s : ℕ) (hs : 2 ≤ s) :
    ∃ T : ℕ, s ≤ T ∧ ∀ t ≥ T,
      Asymptotics.IsTheta atTop
        (fun n : ℕ ↦ (extremalNumber n (biclique s t) : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ ((2 - 1 / (s : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨T, n₀, c, hc, hlo⟩ := biclique_lower hs
  refine ⟨max s T, le_max_left .., fun t ht ↦ ?_⟩
  push_cast
  constructor
  · exact kst_isBigO (by omega) t
  · refine Asymptotics.isBigO_iff''.mpr ⟨c, hc, eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩⟩
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)]
      using hlo t ((le_max_right ..).trans ht) n hn

end TuranPartial

namespace Erdos571
open TuranPartial

/-- The conclusion of Erdős 571 specialized to `α = 2 - 1/s`.
Take one sufficiently large `t`, and relabel `K_{s,t}` onto `Fin (s+t)`. -/
theorem erdos_571_two_sub_one_div (s : ℕ) (hs : 2 ≤ s) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ ↦ (extremalNumber n G : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ ((2 - 1 / (s : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨t, _, ht⟩ := biclique_theta s hs
  let e := Iso.map finSumFinEquiv (biclique s t)
  refine ⟨s + t, (biclique s t).map finSumFinEquiv, (colorable_congr e).mp ?_, ?_⟩
  · simpa using (CompleteBipartiteGraph.bicoloring (Fin s) (Fin t)).colorable
  · simpa only [← extremalNumber_congr_right e] using ht t le_rfl

/-- The same specialization with a literal integer parameter. -/
theorem erdos_571_two_sub_one_div_int (s : ℤ) (hs : 2 ≤ s) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ ↦ (extremalNumber n G : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ ((2 - 1 / (s : ℚ) : ℚ) : ℝ)) := by
  have he : (s.toNat : ℚ) = (s : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ s by omega)
  simpa only [he] using erdos_571_two_sub_one_div s.toNat (by omega)

end Erdos571
