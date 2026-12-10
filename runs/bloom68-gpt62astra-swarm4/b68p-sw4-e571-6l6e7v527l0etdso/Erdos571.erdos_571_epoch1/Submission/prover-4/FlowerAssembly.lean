import Submission.FlowerLower
import Submission.FlowerArithmetic
import Submission.FlowerConfigExtension
import Submission.FlowerEarTopology

/-!
# Conditional assembly for Erdős problem 571

`EarUpper` is the upper bound needed at each ear extension. The construction
keeps the number of roots uniform in the number of petals, so that the latter
can be chosen by `exists_configuration_lower` after the exponent is fixed.
-/

namespace Erdos571.Flower

open Asymptotics Filter Function SimpleGraph

/-- The upper-bound step for adjoining ears to a properly two-colored graph. -/
def EarUpper : Prop :=
  ∀ {V : Type} [Fintype V] (H : SimpleGraph V) (c : V → Bool) (ℓ : ℕ) {x : ℝ},
    H.Connected → H.edgeSet.Nonempty → (∀ ⦃u v⦄, H.Adj u v → c u ≠ c v) →
    0 ≤ x → x < 1 →
    ((fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] fun n ↦ (n : ℝ) ^ (1 + x)) →
    (fun n : ℕ ↦ (extremalNumber n (EarGraph H c ℓ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (1 + 1 / ((ℓ : ℝ) + 2 - x))

/-- A fixed root count works for every positive petal count. The Bool coloring
witnesses bipartiteness and the injectivity of all petal slots allows extension. -/
private def P (a b : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ ∃ r : ℕ, ∀ t : ℕ, 0 < t →
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
      H.Connected ∧ H.edgeSet.Nonempty ∧ Nonempty (H.Coloring Bool) ∧
      (∃ cfg : Configuration H r a b t, Injective (uncurry cfg.pet)) ∧
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop]
        fun n ↦ (n : ℝ) ^ (1 + (1 - (a : ℝ) / b))

private lemma star_connected (t : ℕ) : (completeBipartiteGraph (Fin 1) (Fin t)).Connected := by
  refine (connected_iff_exists_forall_reachable _).2 ⟨.inl 0, ?_⟩
  rintro (i | j)
  · obtain rfl := Subsingleton.elim i 0
    exact .rfl
  · exact Adj.reachable (by simp)

private lemma base : P 1 1 := by
  refine ⟨by decide, le_rfl, 1, ?_⟩
  intro t ht
  refine ⟨Fin 1 ⊕ Fin t, inferInstance, completeBipartiteGraph _ _, star_connected t, ?_,
    ⟨CompleteBipartiteGraph.bicoloring _ _⟩, star_configuration t, ?_⟩
  · exact ⟨s(Sum.inl (0 : Fin 1), Sum.inr (⟨0, ht⟩ : Fin t)), by simp⟩
  · simpa using extremalNumber_star_isBigO t ht

/-- The excess over one for the new pair is the reciprocal in `EarUpper`. -/
private lemma excess_step (a b ℓ : ℕ) (hb : 0 < b) :
    1 - ((a + ℓ * b : ℕ) : ℝ) / (((ℓ + 1) * b + a : ℕ) : ℝ) =
      1 / ((ℓ : ℝ) + 2 - (1 - (a : ℝ) / b)) := by
  push_cast
  have hden : (ℓ : ℝ) + 2 - (1 - (a : ℝ) / b) = (((ℓ : ℝ) + 1) * b + a) / b := by
    field_simp
    ring
  rw [hden, one_div_div]
  field_simp
  ring

private lemma step (upper : EarUpper) (a b ℓ : ℕ) (h : P a b) :
    P (a + ℓ * b) ((ℓ + 1) * b + a) := by
  classical
  obtain ⟨ha, hab, r, hr⟩ := h
  have hb : 0 < b := ha.trans_le hab
  refine ⟨Nat.add_pos_left ha _, ?_, r + 2, ?_⟩
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  intro t ht
  obtain ⟨V, instV, H, hH, hE, ⟨c⟩, ⟨cfg, hpet⟩, hUpper⟩ := hr t ht
  have hc : ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v := fun ⦃_ _⦄ hxy ↦ c.valid hxy
  obtain ⟨c', hc'⟩ := earGraph_exists_bool_coloring H c ℓ hc
  refine ⟨EarVert H ℓ, inferInstance, EarGraph H c ℓ, earGraph_connected H c ℓ hH hE hc,
    ?_, ⟨Coloring.mk c' (fun hxy ↦ hc' hxy)⟩, cfg.extend hpet c ℓ, ?_⟩
  · obtain ⟨v⟩ := hH.nonempty
    exact ⟨Ear.spoke H c v, earGraph_adj_spoke H c v⟩
  · have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
    have hx₀ : 0 ≤ 1 - (a : ℝ) / b :=
      sub_nonneg.mpr ((div_le_one hbR).mpr (by exact_mod_cast hab))
    have hx₁ : 1 - (a : ℝ) / b < 1 := sub_lt_self _ (div_pos (by exact_mod_cast ha) hbR)
    rw [excess_step a b ℓ hb]
    exact upper H c ℓ hH hE hc hx₀ hx₁ hUpper

/-- Subject only to the ear upper bound, every rational exponent in `[1, 2)`
is realized by the extremal number of a finite bipartite graph. -/
theorem conditional_erdos571 (upper : EarUpper) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  classical
  intro α h₁ h₂
  obtain ⟨a, b, ⟨_, _, r, hr⟩, _, hb, hα⟩ :=
    exists_pair_of_rational_degree P base (step upper) α h₁ h₂
  obtain ⟨t, ht, hLower⟩ := exists_configuration_lower r a b hb
  obtain ⟨V, instV, H, _, _, ⟨c⟩, ⟨cfg, _⟩, hUpper⟩ := hr t ht
  let e := Fintype.equivFin V
  let G := H.map e
  let iso : H ≃g G := Iso.map e H
  refine ⟨Fintype.card V, G, ?_, ?_⟩
  · apply Colorable.of_hom iso.symm.toHom
    simpa only [Fintype.card_bool] using c.colorable
  · have hn (n : ℕ) : extremalNumber n G = extremalNumber n H :=
      extremalNumber_congr rfl iso.symm
    have hα' : 1 + (1 - (a : ℝ) / b) = (α : ℝ) := by linarith only [hα]
    simp only [hn]
    exact ⟨by simpa only [hα'] using hUpper, by simpa only [hα] using hLower cfg⟩

end Erdos571.Flower
