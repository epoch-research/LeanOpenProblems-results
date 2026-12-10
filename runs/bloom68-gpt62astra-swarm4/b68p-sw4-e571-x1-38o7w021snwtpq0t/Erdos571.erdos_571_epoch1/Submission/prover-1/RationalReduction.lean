import Submission.Reciprocal

/-!
# Lower witnesses at every rational exponent, and a reduction to upper bounds

Write the defect `2 - α` in lowest terms as `(k+1)/b`. The floor-labelled
caterpillar for this ratio has the right extremal **lower** bound, not just for
one power but for every larger power. Consequently it is enough to prove upper
bounds for arbitrarily large powers of these *same* caterpillars. When `k = 0`
the reciprocal theorem already gives the two-sided conclusion.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos571
namespace Pattern

/-- Including the copy indices includes the corresponding rooted powers. -/
theorem power_isContained_of_le {R U E : Type*} (T : Pattern R U E) {t u : ℕ} (htu : t ≤ u) :
    T.power t ⊑ T.power u :=
  ⟨T.powerHom (Fin.castLEEmb htu), Function.injective_id.sumMap
    ((Fin.castLEEmb htu).injective.prodMap Function.injective_id)⟩

/-- A lower bound for one power works unchanged for every larger power. -/
theorem power_bigO_lower_mono {R U E : Type*} (T : Pattern R U E) {t u : ℕ} (htu : t ≤ u)
    {f : ℕ → ℝ} (h : f =O[atTop] (fun n : ℕ => (extremalNumber n (T.power t) : ℝ))) :
    f =O[atTop] (fun n : ℕ => (extremalNumber n (T.power u) : ℝ)) := by
  apply h.trans_le
  intro n
  simpa only [Real.norm_natCast, Nat.cast_le] using
    (T.power_isContained_of_le htu).extremalNumber_le (n := n)

/-- The named certificate from `AllRatPatterns` gives matching lower witnesses
for every power beyond a single threshold, including the ratio `(k+1)/b = 1`. -/
theorem ratCaterpillar_eventual_lower {k b : ℕ} (hab : k+1 ≤ b) :
    ∃ t₀ > 0, ∀ t ≥ t₀,
      (fun n : ℕ => (n : ℝ) ^ (2 - ((k+1 : ℕ) : ℝ) / b)) =O[atTop]
        (fun n : ℕ => (extremalNumber n ((ratCaterpillar hab).power t) : ℝ)) := by
  obtain ⟨hbal, hEnd, hse, hnl, _, _, hni⟩ := ratCaterpillar_properties hab
  obtain ⟨t₀, hpos, hlower⟩ := (ratCaterpillar hab).exists_power_bigO_lower
    hbal hse hEnd hnl hni (by simpa using hab)
  refine ⟨t₀, hpos, fun t ht => (ratCaterpillar hab).power_bigO_lower_mono ht ?_⟩
  simpa only [Fintype.card_fin] using hlower

end Pattern

/-- Reduced positive numerator and denominator for the defect of a rational in `[1,2)`. -/
theorem exists_defect_ratio (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ k b : ℕ, k+1 ≤ b ∧ (k+1).Coprime b ∧ α = 2 - ((k+1 : ℕ) : ℚ) / b := by
  let δ := 2 - α
  have hn : 0 < δ.num := Rat.num_pos.mpr (sub_pos.mpr h₂)
  have he : (δ.num.natAbs : ℤ) = δ.num := Int.natAbs_of_nonneg hn.le
  have hfrac : (δ.num.natAbs : ℚ) / δ.den = δ := by
    rw [← Int.cast_natCast, he, Rat.num_div_den]
  have hle : (δ.num.natAbs : ℚ) ≤ δ.den :=
    (div_le_one (by exact_mod_cast δ.den_pos)).1 (hfrac.trans_le (by dsimp [δ]; linarith))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := δ.num.natAbs) (by omega)
  change δ.num.natAbs = k+1 at hk
  refine ⟨k, δ.den, ?_, ?_, ?_⟩
  · rw [← hk]; exact_mod_cast hle
  · rw [← hk]; exact δ.reduced
  · rw [← hk, hfrac]; dsimp [δ]; ring

/-- At every exponent of the conjecture, one balanced rooted tree gives a whole
tail of powers with the required lower bound. The same tree is used for all `t`. -/
theorem exists_tree_power_lower (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ (k b : ℕ) (T : Pattern (Fin (b-k)) (Fin (k+1)) (Fin b)),
      α = 2 - ((k+1 : ℕ) : ℚ) / b ∧ T.Balanced ∧ (T.power 1).IsTree ∧
        (∀ t, (T.power t).IsBipartite) ∧ ∃ t₀ > 0, ∀ t ≥ t₀,
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) =O[atTop]
            (fun n : ℕ => (extremalNumber n (T.power t) : ℝ)) := by
  obtain ⟨k, b, hab, _, rfl⟩ := exists_defect_ratio α h₁ h₂
  obtain ⟨hbal, _, _, _, htree, hbip, _⟩ := Pattern.ratCaterpillar_properties hab
  exact ⟨k, b, _, rfl, hbal, htree, hbip, by simpa using Pattern.ratCaterpillar_eventual_lower hab⟩

/-- The lower half of Erdős 571 on `Fin q`, unconditionally. -/
theorem erdos_571_lower (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) =O[atTop] (fun n : ℕ => (extremalNumber n G : ℝ)) := by
  obtain ⟨_, _, T, _, _, _, hbip, t, _, h⟩ := exists_tree_power_lower α h₁ h₂
  let e := (T.power t).overFinIso rfl
  exact ⟨_, _, Colorable.of_hom e.symm.toHom (hbip t), by
    simpa only [extremalNumber_congr_right e] using h t le_rfl⟩

/-- The remaining *upper* hypothesis for this construction. It suffices to bound
cofinally many powers of the explicit caterpillar for each reduced nonreciprocal ratio. -/
def RatCaterpillarUpper : Prop :=
  ∀ (k b : ℕ) (_ : 0 < k) (hab : k+1 < b), (k+1).Coprime b →
    ∀ t₀ : ℕ, ∃ t ≥ t₀,
      (fun n : ℕ => (extremalNumber n ((Pattern.ratCaterpillar hab.le).power t) : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (2 - ((k+1 : ℕ) : ℝ) / b))

/-- Conditional reduction with exactly the rational, `Fin q`, and `IsTheta` conclusion
of the Spec. No upper hypothesis is used on the reciprocal family (including `α = 1`). -/
theorem erdos_571_of_ratCaterpillarUpper (upper : RatCaterpillarUpper) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α h₁ h₂
  obtain ⟨k, b, hab, hcop, rfl⟩ := exists_defect_ratio α h₁ h₂
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using erdos_571_reciprocal b (by omega)
  have hlt : k+1 < b := hab.lt_of_ne fun heq => by
    rw [← heq, Nat.coprime_self] at hcop
    omega
  obtain ⟨t₀, _, hl⟩ := Pattern.ratCaterpillar_eventual_lower hab
  obtain ⟨t, ht, hu⟩ := upper k b hk hlt hcop t₀
  obtain ⟨_, _, _, _, _, hbip, _⟩ := Pattern.ratCaterpillar_properties hab
  exact exists_fin_isTheta_of_isBipartite (hbip t) ⟨by simpa using hu, by simpa using hl t ht⟩

end Erdos571
