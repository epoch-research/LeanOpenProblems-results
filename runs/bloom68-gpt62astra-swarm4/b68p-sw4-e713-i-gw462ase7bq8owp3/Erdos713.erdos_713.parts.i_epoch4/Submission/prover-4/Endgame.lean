import Submission.EndgameUpper
import Submission.EndgameLimits
import Submission.BasePrune

/-! # Conditional assembly for the singleton obstruction

The inputs are energy cleanup, capped near-equality extraction, and scale rigidity of
the two-forbidden-graph family. None is asserted by this module. The finite extraction
input needs only a `J`-free eight-clone, not a `B`-free base. The conclusion is the
literal universal negation; this module does not import the problem specification.
-/

open Filter SimpleGraph
open scoped Topology

namespace E713.Endgame

open scoped Classical in
/-- The multiplication-form bounds produced by clone compression at tolerance `ε`. -/
def CloneBaseAt (n : ℕ) (ε : ℝ) : Prop := ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
  (1 - ε) * (n : ℝ) ≤ 8 * (m : ℝ) ∧ 8 * m ≤ n ∧
  SqFree F ∧ J.Free (eightClone F) ∧ (1 - ε) * CapClip.rate m ≤ 2 * (F.edgeFinset.card : ℝ)

open scoped Classical in
/-- Quantitative option for the capped near-equality input. Thresholds may depend on
`ε`: no uniformity as the tolerance shrinks or as a degree cap grows is required. -/
def CappedBaseFinite : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ δ : ℝ, 0 < δ ∧
  ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), J.Free G →
    (∀ v, (G.degree v : ℝ) ≤ 2 * Real.sqrt (8 * (n : ℝ))) →
    (Real.sqrt 8 - δ) * CapClip.rate n ≤ 2 * (G.edgeFinset.card : ℝ) → CloneBaseAt n ε

open scoped Classical in
/-- Sequence option for capped near-equality extraction. -/
def CappedBases : Prop := ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))),
  Tendsto n atTop atTop → (∀ i, J.Free (G i)) →
  (∀ i v, ((G i).degree v : ℝ) ≤ 2 * Real.sqrt (8 * (n i : ℝ))) →
  Tendsto (fun i ↦ 2 * ((G i).edgeFinset.card : ℝ) / CapClip.rate (n i)) atTop (𝓝 (Real.sqrt 8)) →
  ∃ (m : ℕ → ℕ) (F : (i : ℕ) → SimpleGraph (Fin (m i))), Tendsto m atTop atTop ∧
    Tendsto (fun i ↦ (m i : ℝ) / ((n i : ℝ) / 8)) atTop (𝓝 1) ∧
    (∀ i, SqFree (F i)) ∧ (∀ i, B.Free (F i)) ∧ LowerDense m (fun i ↦ (F i).edgeFinset.card)

open scoped Classical in
/-- The family scale input only needs to apply to cofinal orders and one-sided
lower bounds `(1-ε)m√m ≤ 2e`. -/
def FamilyScale : Prop := ∀ (m : ℕ → ℕ) (F : (i : ℕ) → SimpleGraph (Fin (m i))),
  Tendsto m atTop atTop → (∀ i, SqFree (F i)) → (∀ i, B.Free (F i)) →
  LowerDense m (fun i ↦ (F i).edgeFinset.card) → ∃ a : ℕ → ℕ,
    Tendsto (fun i ↦ Real.sqrt (m i : ℝ) / (2 : ℝ) ^ (a i)) atTop (𝓝 1)

open scoped Classical in
/-- Finite prefixes are harmless: the empty base always meets the error-one bounds. -/
theorem cloneBaseAt_one (n : ℕ) : CloneBaseAt n 1 := by
  refine ⟨0, ⊥, by simp, by simp, fun {a} ↦ Fin.elim0 a, ?_, by simp⟩
  simpa only [eightClone, SimpleGraph.comap_bot] using (free_bot (β := Fin 0 × Fin 8) J_ne_bot)

open scoped Classical in
/-- The bounded-degree pruning theorem costs only a vanishing fraction at base scale. -/
theorem prune_base_sequence {m : ℕ → ℕ} (F : (i : ℕ) → SimpleGraph (Fin (m i)))
    (hm : Tendsto m atTop atTop) (hsq : ∀ i, SqFree (F i)) (hj : ∀ i, J.Free (eightClone (F i)))
    (hd : LowerDense m (fun i ↦ (F i).edgeFinset.card)) :
    ∃ F' : (i : ℕ) → SimpleGraph (Fin (m i)), (∀ i, F' i ≤ F i) ∧
      (∀ i, SqFree (F' i)) ∧ (∀ i, B.Free (F' i)) ∧ LowerDense m (fun i ↦ (F' i).edgeFinset.card) := by
  choose F' hle hs hb he using fun i ↦ prune_clone_base (F i) (hsq i) (hj i)
  exact ⟨F', hle, hs, hb, hd.of_linear_loss (K := 10000) hm
    (Eventually.of_forall fun i ↦ by simpa only [Fintype.card_fin] using he i)⟩

open scoped Classical in
/-- Pass from finite estimates to bases on the full sequence, then prune the bases.
In particular, the choice of base at a given index is the same for all subsequent limits. -/
theorem cappedBases_of_finite (hb : CappedBaseFinite) : CappedBases := by
  intro n G hn hf hcap hp
  have h (ε : ℝ) (hε : 0 < ε) (h1 : ε < 1) : ∀ᶠ i in atTop, CloneBaseAt (n i) ε := by
    obtain ⟨δ, hδ, N, hN⟩ := hb ε hε h1
    filter_upwards [hn.eventually_ge_atTop N, hn.eventually_gt_atTop 0,
      hp.eventually_const_lt (sub_lt_self (Real.sqrt 8) hδ)] with i hi hi' hnear
    exact hN _ hi _ (hf i) (hcap i) ((le_div_iff₀ (CapClip.rate_pos hi')).mp hnear.le)
  obtain ⟨η, hη, hw⟩ := diagonal_error (fun i ↦ cloneBaseAt_one (n i)) h
  choose m F hlo hhi hs hj he using fun i ↦ (hw i).2
  obtain ⟨hm, hr⟩ := block_size_squeeze (by decide : 0 < 8) hn hη (.of_forall hlo) (.of_forall hhi)
  obtain ⟨F', _, hs', hb', he'⟩ := prune_base_sequence F hm hs hj (lowerDense_of_error hη (.of_forall he))
  exact ⟨m, F', hm, hr, hs', hb', he'⟩

/-- Any cofinal extremal density peak forces `√(n/8)` to approach the dyadic scale.
This also applies to subsequences of the valley orders. -/
theorem scale_of_peak (hu : CapClip.CappedUpper J (Real.sqrt 8))
    (hc : CapClip.CappedEnergyCleanup J (Real.sqrt 8)) (hb : CappedBases) (hs : FamilyScale)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hp : Tendsto (Obstruction.dens (fun j ↦ extremalNumber j J) ∘ n) atTop (𝓝 (Real.sqrt 8))) :
    ∃ a : ℕ → ℕ, Tendsto (fun i ↦ Real.sqrt ((n i : ℝ) / 8) / (2 : ℝ)^(a i)) atTop (𝓝 1) := by
  obtain ⟨G, hfree, hcap, hnear⟩ := capped_peak_hosts hn hu hc hp
  obtain ⟨m, F, hm, hr, hsq, hf, hd⟩ := hb n G hn hfree hcap hnear
  obtain ⟨a, ha⟩ := hs m F hm hsq hf hd
  exact ⟨a, sqrt_scale_transfer ((hm.eventually_gt_atTop 0).mono fun i hi ↦ Nat.cast_pos.mpr hi) hr ha⟩

open scoped Classical in
/-- The three remaining graph-theoretic inputs suffice for the specification's disproof statement. -/
theorem spec_negation (hc : CapClip.CappedEnergyCleanup J (Real.sqrt 8)) (hb : CappedBases)
    (hs : FamilyScale) : ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite →
      2 ≤ G.edgeFinset.card → ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent atTop
        (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ c * (n : ℝ)^α)) := by
  have hu := cappedUpper_of_cleanup (Real.sqrt_nonneg _) hc
  exact Obstruction.spec_negation_of_peak_rigidity (genuine_peaks hu)
    (scale_of_peak hu hc hb hs Obstruction.tendsto_v_atTop)

end E713.Endgame
