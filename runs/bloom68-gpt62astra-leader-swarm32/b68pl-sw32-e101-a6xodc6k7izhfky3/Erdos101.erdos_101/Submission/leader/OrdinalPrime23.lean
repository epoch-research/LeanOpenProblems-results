import Submission.OrdinalCore23
import Submission.PrimeWindow23

/-! Uniform cofinite charts on an ordinal web, using actual frequent inward rows. -/
namespace Erdos101.Seed.Ordinal.Web

open Filter Erdos101.FrequencyPrime23
noncomputable section

variable {L E Λ : Type*} (W : Web L E) (P : W.Params)

/-- For a monotone count, a lower density at geometric observation radii gives a
positive lower density at all sufficiently large real radii. -/
lemma geometric_lower {a b : ℝ} (ha : 1<a) (hb : 0 < b) (f : ℝ → ℝ) (hm : Monotone f)
    (h : ∀ᶠ n : ℕ in atTop, b*(a^n)^2 ≤ f (a^n)) :
    ∀ᶠ R : ℝ in atTop, (b/a^2)*R^2 ≤ f R := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (a^N)] with R hR
  have ha' : 0 < a := zero_lt_one.trans ha
  have hp : ∃n : ℕ, R < a^n := pow_unbounded_of_one_lt R ha
  let n := Nat.find hp
  have hnext : R < a^n := Nat.find_spec hp
  obtain ⟨m, he⟩ := Nat.exists_eq_succ_of_ne_zero (n:=n) (by
    intro h0
    rw [h0,pow_zero] at hnext
    exact hnext.not_ge ((one_le_pow₀ ha.le).trans hR))
  have hmR : a^m ≤ R := le_of_not_gt (Nat.find_min hp (m:=m) (by omega : m<n))
  have hmN : N ≤ m := by
    by_contra! hn
    have := (pow_right_mono₀ ha.le (Nat.succ_le_of_lt hn)).trans hR
    exact hnext.not_ge (he ▸ this)
  calc
    b/a^2 * R^2 ≤ b/a^2 * (a^(m+1))^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((pow_pos ha' N).le.trans hR)
        (by simpa only [←he] using hnext.le : R ≤ a^m.succ) 2) (div_nonneg hb.le (sq_nonneg _))
    _ = b*(a^m)^2 := by rw [pow_succ a m, mul_pow]; field_simp
    _ ≤ f _ := hN m hmN
    _ ≤ f _ := hm hmR

/-- The geometric WGP seed is tested at one growing geometric radius in each
requested accuracy. All finite-place exceptions may depend on that one radius.
`U` may be a proper supporting subspace. The mixed count, including outside-`U`
labels of mixed events, is tested in the same disk as the area normalization. -/
theorem geometric_cofinite_gap {ι : Λ → Type*} (T : W.Tails P.ε)
    (hp : PairLinear (fun l e => l ∈ W.rows e)) (U : Set L) (M : (v : Λ) → ι v → Set L)
    {β : ℝ} (hβ : 0<β)
    (hpos : ∀ᶠ n : ℕ in atTop, β*((1+P.η)^n)^2 ≤ (incs W.rows (W.inside ((1+P.η)^n)) U : ℝ))
    (hrare : ∀ θ > (0:ℝ), ∃ X : ℝ, ∀ᶠ v : Λ in cofinite, ∀ r ≥ X, ∀ i : ι v,
      ((mixed W.rows (W.inside r) (M v i)).card : ℝ) ≤ θ*r^2)
    (hseed : ∀ ε > (0:ℝ), ∃ᶠ n : ℕ in atTop, ∀ᶠ v : Λ in cofinite, ∀ i : ι v,
      (incs W.rows (W.inside ((1+P.η)^n)) (M v i) : ℝ) ≤ ε * ((1+P.η)^n)^2) :
    ∀ᶠ v : Λ in cofinite, Gap (fun n => (n:ℝ)^2) (fun n => incs W.rows (W.inside n) U)
      (fun n i => incs W.rows (W.inside n) (M v i)) := by
  let a := 1 + P.η
  have ha : 1 < a := lt_add_of_pos_right _ P.ηpos
  have ha0 := zero_lt_one.trans ha
  have hmo : Monotone fun R : ℝ => (incs W.rows (W.inside R) U : ℝ) :=
    fun _ _ h => Nat.cast_le.mpr (incs_mono _ U (W.inside_mono h))
  apply cofinite_gap W.rows W.inside W.inside_mono U M ha (half_pos P.σpos)
    (div_pos hβ (sq_pos_of_pos ha0)) (geometric_lower ha hβ _ hmo hpos)
    (fun e => (W.card_rows e).le) (W.freq_pairs hp) (W.bad P) (W.inward_frequent P)
    (fun _ hθ => W.global_bad P T hθ)
  · intro θ hθ
    obtain ⟨X,hX⟩ := hrare (θ/a^2) (by positivity)
    refine ⟨X/a,?_⟩
    filter_upwards [hX] with v hv r hr i
    have hr' : X ≤ a*r := by simpa only [mul_comm] using (div_le_iff₀ ha0).mp hr
    exact (hv (a*r) hr' i).trans_eq (by field_simp)
  · intro ε hε
    exact (tendsto_pow_atTop_atTop_of_one_lt ha).frequently (hseed ε hε)

#print axioms geometric_cofinite_gap
end
end Erdos101.Seed.Ordinal.Web
