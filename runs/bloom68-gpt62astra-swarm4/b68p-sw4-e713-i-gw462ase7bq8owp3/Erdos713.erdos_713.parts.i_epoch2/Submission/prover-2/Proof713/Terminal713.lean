import Submission.Proof713.Twins713.Bridge
import Submission.Proof713.AliasDLift
import Submission.Proof713.LatinExtract713.LimitSeq
import Submission.Proof713.Rich713.BackHigh
import Submission.Proof713.AliasFillSeq

/-! # The ordinary-host contradiction at the midpoint orders

`eventually_contains_of_critical` is the late-branch interface in `Seq713` notation.
It allows varying `n k ∼ 4 * 4^(t k)`. The split-Fano graph is first found in a
spanning core of the quotient. Its copy lifts into the **ambient** double, which
is ordinarily contained in the given graph. No change of quotient order and no
cap estimate for the core are needed.

`no_free_at_midpoint` discharges the late-branch hypotheses by sharp clipping and
the loose-pair theorem. `no_free_four_pow` is its exact-order specialization.
-/

namespace Erdos713.Terminal
open Filter SimpleGraph
open scoped Classical Topology

/-- A general entry point when an ordinary copy of the full double has already
been extracted. Accept the actual adjacency decider used to compute the cap. -/
theorem eventually_contains_of_double {R V : ℕ → Type*} [∀ k, Fintype (R k)]
    {n t : ℕ → ℕ} (J : (k : ℕ) → SimpleGraph (R k)) (G : (k : ℕ) → SimpleGraph (V k))
    (dec : (k : ℕ) → DecidableRel (J k).Adj)
    (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun k ↦ 2 * (Fintype.card (R k) : ℝ) / n k) atTop (𝓝 1))
    (horder : Tendsto (fun k ↦ (n k : ℝ) / (4 * (4 : ℝ)^t k)) atTop (𝓝 1))
    (hd : Tendsto (fun k ↦ Seq.density (J k)) atTop (𝓝 1))
    (he : Seq.Rare (n := fun k ↦ Fintype.card (R k)) (fun k ↦ Seq.exc (J k) 1) 2)
    (hcap : Tendsto (fun k ↦ ((@SimpleGraph.maxDegree _ (J k) _ (dec k)) : ℝ) /
      Real.sqrt (Fintype.card (R k))) atTop (𝓝 1))
    (hsub : ∀ᶠ k in atTop, Alias.double (J k) ⊑ G k) : ∀ᶠ k in atTop, Alias.H ⊑ G k := by
  have hdec : dec = fun k x y ↦ Classical.propDecidable ((J k).Adj x y) := Subsingleton.elim _ _
  subst dec
  have hg := LatinExtract.quotient_grows_of_double hn hm
  have hc := LatinExtract.eventually_contains_seq_core (C := fun k ↦ AliasDLift.core (J k))
    (J := J) hn hm horder (.of_forall fun k ↦ AliasDLift.core_le (J k))
    (AliasDLift.core_density J hg hd he) he hcap
  filter_upwards [hc, AliasDLift.eventually_room J hg hd he, hsub] with k hD hr hs
  obtain ⟨e⟩ := hD
  exact IsContained.trans ⟨AliasDLift.lift hr e⟩ hs

section Critical
variable {n t : ℕ → ℕ} (G : (k : ℕ) → SimpleGraph (Fin (n k)))
    (hn : Tendsto n atTop atTop)
    (horder : Tendsto (fun k ↦ (n k : ℝ) / (4 * (4 : ℝ)^t k)) atTop (𝓝 1))
    (hd : Tendsto (fun k ↦ Seq.density (G k)) atTop (𝓝 (Real.sqrt 2)))
    (he : Seq.Rare (n := n) (fun k ↦ Seq.exc (G k) 2) 2)
    (hcap : Tendsto (fun k ↦ ((G k).maxDegree : ℝ) / Real.sqrt (n k)) atTop (𝓝 (Real.sqrt 2)))
    (hl : ∀ δ : ℝ, 0 < δ → Seq.Rare (n := n) (fun k ↦ Seq.loose (G k) δ) 2)

include hn horder hd he hcap hl in
/-- The extracted twins force a genuine copy in the original host, eventually. -/
theorem eventually_contains_of_critical : ∀ᶠ k in atTop, Alias.H ⊑ G k := by
  let Q := Twins.base_properties G hn hd he hcap hl
  exact eventually_contains_of_double (R := Twins.baseType G) (Twins.base G) G
    (fun k ↦ inferInstanceAs (DecidableRel (Twins.base G k).Adj)) hn Q.twice_order_ratio
    horder Q.dense Q.rare Q.cap (.of_forall Q.contained)

include hn horder hd he hcap hl in
/-- In particular an eventually `H`-free sequence in the critical branch is impossible. -/
theorem no_free_of_critical (hf : ∀ᶠ k in atTop, Alias.H.Free (G k)) : False := by
  obtain ⟨k, hfree, hcopy⟩ :=
    (hf.and (eventually_contains_of_critical G hn horder hd he hcap hl)).exists
  exact hfree hcopy

include hn hd in
/-- A one-sided, near-sharp cap suffices. There is no rate or lower bound on
`maxDegree` in the hypothesis. Its lower limit follows from the mean degree. -/
theorem sharp_cap_of_upper (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ((G k).maxDegree : ℝ) ≤ (Real.sqrt 2 + ε) * Real.sqrt (n k)) :
    Tendsto (fun k ↦ ((G k).maxDegree : ℝ) / Real.sqrt (n k)) atTop (𝓝 (Real.sqrt 2)) := by
  have hp := hn.eventually_gt_atTop 0
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hp, hd.eventually_const_lt ha] with k hk h
    have hb := LatinExtract.flagRatio_le_capRatio (G k) (G k).maxDegree
      (fun x ↦ (LatinExtract.deg_eq_degree (G k) x).le.trans ((G k).degree_le_maxDegree x))
      (show 0 < LatinExtract.ordR (Fin (n k)) by simpa [LatinExtract.ordR] using hk)
    have hf : LatinExtract.flagRatio (G k) = Seq.density (G k) := Twins.flag_density _
    rw [hf] at hb
    exact h.trans_le (by simpa only [LatinExtract.capRatio, LatinExtract.ordR, Fintype.card_fin] using hb)
  · intro b hb
    have hε : 0 < (b - Real.sqrt 2) / 2 := half_pos (sub_pos.mpr hb)
    filter_upwards [hp, hu _ hε] with k hk h
    have hpos : 0 < Real.sqrt (n k) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
    exact ((div_le_iff₀ hpos).mpr h).trans_lt (by linarith)

include hn horder hd he hl in
/-- Near-sharp cap variant, excluding even frequently free indices. -/
theorem no_free_of_near_cap (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ((G k).maxDegree : ℝ) ≤ (Real.sqrt 2 + ε) * Real.sqrt (n k))
    (hf : ∃ᶠ k in atTop, Alias.H.Free (G k)) : False := by
  obtain ⟨k, hfree, hcopy⟩ := (hf.and_eventually
    (eventually_contains_of_critical G hn horder hd he (sharp_cap_of_upper G hn hd hu) hl)).exists
  exact hfree hcopy

include hn horder hd in
/-- Raw sequence interface: sharp clipping supplies the critical statistics, and
loose pairs are rare on that same clip. The order hypothesis stays on `n`. -/
theorem no_free_at_midpoint (hf : ∀ᶠ k in atTop, Alias.H.Free (G k)) : False := by
  obtain ⟨_, C, _, _, hfC, _, hdC, heC, hcapC, hdegC⟩ := BackHigh.critical_clip G hn hf hd
  have hf' : ∀ᶠ k in atTop, Alias.H.Free (C k) := .of_forall hfC
  exact no_free_of_critical C hn horder hdC heC hcapC
    (fun _ hδ ↦ AliasFill.loose_rare_of_free C hn hdC heC (.of_forall hdegC) hf' hδ) hf'
end Critical

/-- Exact orders, with neither an auxiliary scale-limit hypothesis nor a
growth premise left for the caller. -/
theorem no_free_four_pow (G : (k : ℕ) → SimpleGraph (Fin (4 * 4^k)))
    (hd : Tendsto (fun k ↦ Seq.density (G k)) atTop (𝓝 (Real.sqrt 2)))
    (hf : ∀ᶠ k in atTop, Alias.H.Free (G k)) : False := by
  apply no_free_at_midpoint (t := id) G _ _ hd hf
  · apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (4 : ℝ))).const_mul_atTop
        (by norm_num : 0 < (4 : ℝ))
  · apply tendsto_const_nhds.congr
    intro k
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, id_eq, div_self (by positivity :
      (4 : ℝ) * 4^k ≠ 0)]

end Erdos713.Terminal
