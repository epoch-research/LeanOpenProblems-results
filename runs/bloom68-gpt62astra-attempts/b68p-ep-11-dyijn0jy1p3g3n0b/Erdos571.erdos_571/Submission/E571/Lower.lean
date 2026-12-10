import Submission.E571.HostDim
import Submission.E571.HostUltra
import Submission.E571.HostCount

/-! A clean-power lower bound.  Use polynomial graphs over binary finite fields; their
visible coordinates and left vertex determine an edge. If no fixed power could be
excluded, generic coefficients on a subsequence of fields admitting arbitrarily large
powers would give competing transcendence-degree bounds in an ultraproduct. -/

namespace Erdos571
open SimpleGraph Filter Asymptotics Function
open scoped Asymptotics
open Trees Host Extract

/-- Eventually one can choose the coefficients so as to exclude a fixed clean power. -/
theorem eventually_free_power {a b r : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (T : RootedGraph (Fin r) (Fin a)) (enum : Fin b ≃ T.graph.edgeSet) :
    ∃ t d : ℕ, ∀ᶠ k : ℕ in atTop, ∃ c : CIdx a b d → BinaryField k,
      (T.power t).Free (graph hab c) := by
  classical
  let s := b*r+1
  let d := s*b
  by_contra! hn
  have bad (i : ℕ) : ∃ k ≥ i, ∀ c : CIdx a b d → BinaryField k,
      (T.power (i+1)).IsContained (graph hab c) := by
    have freq := hn (i+1) d
    rw [frequently_atTop] at freq
    simpa only [SimpleGraph.Free, not_not] using freq i
  choose g hge hall using bad
  let K (i : ℕ) := BinaryField (g i)
  let U := hyperfilter ℕ
  letI := baseAlgebra U K (ZMod 2)
  have hg : Tendsto g atTop atTop := tendsto_atTop_mono (f := id) hge tendsto_id
  have hKg : Tendsto (fun i => Nat.card (K i)) U atTop :=
    (binary_card_growth.comp hg).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨c,hc⟩ := exists_generic_coefficients (ZMod 2) hKg (CIdx a b d)
  obtain ⟨f,hinj,hmap,hlo⟩ := extract_graph ha hab T c (fun i => hall i (fun j => c j i)) s
  have hhi := dim_bound hab (hd := Nat.sub_le _ _) T enum (ofSeq U ∘ c) f hinj hmap hc
  have hle : (s : Cardinal) ≤ (b * r : ℕ) := by simpa only [Nat.cast_mul] using hlo.trans hhi
  exact (show ¬s ≤ b*r by dsimp [s]; omega) (by exact_mod_cast hle)

/-- The ordinary (single forbidden graph) lower half for rooted powers. -/
theorem clean_power_lower {a b r : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (T : RootedGraph (Fin r) (Fin a)) (enum : Fin b ≃ T.graph.edgeSet) :
    ∃ t : ℕ, (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/b)) =O[atTop]
      (fun n : ℕ => (extremalNumber n (T.finPower t) : ℝ)) := by
  obtain ⟨t,d,h⟩ := eventually_free_power ha hab T enum
  refine ⟨t, ?_⟩
  have lower := isBigO_extremalNumber_of_eventually_free (ha.trans_le hab) hab (T.power t) h
  simpa only [← extremalNumber_congr_right (T.finPowerIso t)] using lower

/-- Conditional reduction of the interior of Erdős 571 to matching singleton upper bounds. -/
theorem realization_of_power_upper {a b r : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (T : RootedGraph (Fin r) (Fin a)) (enum : Fin b ≃ T.graph.edgeSet) (bip : T.graph.IsBipartite)
    (upper : ∀ t : ℕ, (fun n : ℕ => (extremalNumber n (T.finPower t) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (2-(a : ℝ)/b))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧ IsTheta atTop
      (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ (2-(a : ℝ)/b)) := by
  obtain ⟨t,ht⟩ := clean_power_lower ha hab T enum
  exact ⟨r+t*a, T.finPower t, T.finPower_isBipartite bip t, upper t, ht⟩

end Erdos571
