import Submission.Trident.Trim
import Submission.Trident.OpenLimit
import Submission.Trident.OffGrid

/-!
# Failure of a monomial asymptotic for the trident graph

The upper bound and binary-plane lower examples lock the normalized limit, if a
positive monomial equivalent exists. Extremizers on the intermediate orders then
have design quotients, which the arithmetic snap excludes.
-/

namespace Trident
open SimpleGraph Filter Asymptotics
open scoped Topology

private theorem extremizers (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), tri.graph.Free G ∧ Trim.edgeRatio G =
      2 * (extremalNumber n tri.graph : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  have hne : tri.graph ≠ ⊥ := by
    intro h
    have ha : tri.graph.Adj (.inl (.inl (tri.owner 0))) (.inr (.inl 0)) := rfl
    rw [h] at ha; exact ha
  obtain ⟨G, d, h⟩ := exists_isExtremal_free (V := Fin n) hne
  obtain ⟨hf, he⟩ := isExtremal_free_iff.mp h
  refine ⟨G, hf, ?_⟩
  rw [Fintype.card_fin] at he
  rw [Trim.edgeRatio, Trim.edgeScale, Fintype.card_fin, ← he]
  congr 4
  ext e; simp

/-- Normalized extremal numbers cannot tend to the binary peak at every order. -/
theorem not_limit_peak : ¬ Tendsto (fun n : ℕ => 2 * (extremalNumber n tri.graph : ℝ) /
    (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 5) := by
  classical
  intro hp
  let n (i : ℕ) := 50 * 4 ^ i
  have hn : Tendsto n atTop atTop :=
    Tendsto.const_mul_atTop' (by decide) (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  choose G hf he using fun i => extremizers (n i)
  have hg : Tendsto (fun i => Trim.edgeRatio (G i)) atTop (𝓝 5) :=
    (hp.comp hn).congr fun i => (he i).symm
  obtain ⟨K, _, hl, hx⟩ := Trim.fan_trim_sequence tri tri_capped n G hn hf
  let S i := Trim.degreeTrim (G i) (K i)
  have hs (i : ℕ) : S i ≤ G i := Trim.degreeTrim_le ..
  have hF (i : ℕ) : tri.graph.Free (S i) := fun h => hf i (h.mono_right (hs i))
  have hv : Tendsto (fun i => Trim.edgeRatio (S i)) atTop (𝓝 5) := by
    apply (show Tendsto _ atTop (𝓝 (5 : ℝ)) by
      simpa only [mul_zero, sub_zero] using hg.sub (hl.const_mul 2)).congr
    intro i
    change Trim.edgeRatio (G i) - 2 * Trim.lossRatio (G i) (S i) = _
    rw [Trim.edgeRatio_add_loss (G i) (S i) (hs i)]; ring
  have hvol : Tendsto (fun i => (Descent.vol (S i) : ℝ) / (n i : ℝ)^(3/2 : ℝ))
      atTop (𝓝 (Real.sqrt (25:ℝ))) := by
    norm_num only [show Real.sqrt 25 = (5:ℝ) by norm_num]
    simpa only [Trim.edgeRatio, Trim.edgeScale, Fintype.card_fin,
      Descent.vol_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat] using hv
  have hex : Tendsto (fun i => (excess 25 (S i) : ℝ) / (n i : ℝ)^2) atTop (𝓝 0) := by
    simpa only [S, Trim.excessRatio, Fintype.card_fin] using hx
  obtain ⟨H, D, refi⟩ := Descent.exists_refine_degree n S hn (k := 25) (by decide)
    (Descent.peak_volume_of_rpow n S (by decide) hvol) hex
  have hh i : tri.graph.Free (H i) := fun h => hF i (h.mono_right (refi.le_graph i))
  obtain ⟨m, Q, d⟩ := Descent.exists_design_quotient_of_open hn refi hh
    (OpenTriple.open_scarce_refined tri tri_capped hn refi hh)
  exact Descent.no_low_design m Q d

/-- The ordinary extremal number of the explicit trident has no positive power equivalent. -/
theorem trident_no_power (α c : ℝ) (hc : 0 < c) : ¬
    (fun n : ℕ => (extremalNumber n tri.graph : ℝ)) ~[atTop]
      (fun n : ℕ => c * (n : ℝ) ^ α) := by
  intro h
  exact not_limit_peak (power_lock hc h ⟨_, Trim.rough_extremalNumber tri⟩ peak_lower
    Trim.tri_limsup_twice_extremal)

end Trident
