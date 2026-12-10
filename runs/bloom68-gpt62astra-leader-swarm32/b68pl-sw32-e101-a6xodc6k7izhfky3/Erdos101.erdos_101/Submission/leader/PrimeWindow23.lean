import Submission.FrequencyPrime23

namespace Erdos101.FrequencyPrime23
open Finset Filter
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The barrier at a single good starting radius extrapolates to all large real radii. -/
lemma geometric_barrier {a x ε : ℝ} (ha : 1 < a) (hx : 0 < x) (hε : 0 < ε) (f : ℝ → ℝ)
    (hm : Monotone f) (h0 : f x ≤ ε*x^2)
    (hs : ∀r ≥ x, f r ≤ ε*r^2 → f (a*r) ≤ ε*(a*r)^2) :
    ∀r ≥ x, f r ≤ ε*a^2*r^2 := by
  have ha0 := (zero_lt_one).trans ha
  have hxn (n : ℕ) : x ≤ a^n*x := by nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ ha.le (n:=n)) hx.le]
  have h (n : ℕ) : f (a^n*x) ≤ ε*(a^n*x)^2 := by
    induction n with
    | zero => simpa using h0
    | succ n ih => simpa [pow_succ',mul_assoc] using hs (a^n*x) (hxn n) ih
  intro r hr
  have hp : ∃n : ℕ, r ≤ a^n*x := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r/x) ha
    exact ⟨n,(div_lt_iff₀ hx).mp hn |>.le⟩
  let n := Nat.find hp
  have hn : r ≤ a^n*x := Nat.find_spec hp
  have hn' : a^n*x ≤ a*r := by
    cases he : n with
    | zero => simp; nlinarith only [hr,mul_le_mul_of_nonneg_right ha.le (hx.le.trans hr)]
    | succ j =>
      have hj := Nat.find_min hp (m := j) (show j < n by omega)
      push Not at hj
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left hj.le ha0.le
  calc f r ≤ f (a^n*x) := hm hn
       _ ≤ ε*(a^n*x)^2 := h n
       _ ≤ ε*(a*r)^2 := by gcongr
       _ = ε*a^2*r^2 := by ring

variable {E V Λ : Type*} (A : E → Finset V)

lemma incs_mono (H : Set V) : Monotone fun Q : Finset E => incs A Q H :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg h (by intros; exact Nat.zero_le _)

/-- Backward amplification needed when the source weak-position subspace
must be selected and the source masks themselves could change with radius. -/
theorem jump8 (I O B : Finset E) (H : Set V) {t Z : ℝ}
    (hZ : 0 < Z) (ht : 0 < t) (hsmall : 512*Z ≤ t^2) (hout : Z ≤ incs A O H)
    (hbad : 8*((B.card : ℝ) + (mixed A O H).card) ≤ Z)
    (hw : ∀e ∈ O, (A e).card ≤ 4)
    (hc : ∀ {e f} (_ : e ∈ O) (_ : f ∈ O) {a b}, a ∈ A e → a ∈ A f → b ∈ A e → b ∈ A f → a ≠ b → e=f)
    (hin : ∀ e ∈ O, e ∉ B → ∃ a ∈ nearby A I t, ∃ b ∈ nearby A I t, a ∈ A e ∧ b ∈ A e ∧ a ≠ b) :
    8 * Z ≤ incs A I H := by
  let N : ℝ := ((nearby A I t).filter (· ∈ H)).card
  have hN : 0≤N := by positivity
  have ho : (incs A O H : ℝ) ≤ 4*((B.card:ℝ)+(mixed A O H).card+N^2) := by
    dsimp [N]; exact_mod_cast count_outer A I O B H t hw hc hin
  have hs : Z/8 ≤ N^2 := by linarith
  have he := mul_le_mul hsmall hs (by positivity : 0 ≤ Z/8) (sq_nonneg t)
  have hn : 8 * Z ≤ t*N := by nlinarith only [he,hZ, mul_nonneg ht.le hN, sq_nonneg (8*Z + t*N)]
  exact hn.trans (near_weight A I H t)

/-- For sufficiently large radii in an ordinal web, with a uniform robust inward
catalog, assume sparse mixed events outside finitely many places. It suffices to
verify sparse hyperplane occupancies at *one* large radius for all but finitely
many places (allowed to depend on that finite window). Then there are stable
charts at all but finitely many places. The total incidence uses a supporting
subset `U`, e.g. a minimal heavy actual subspace; no re-pruning that subspace is
required. The input `M v i` then means the entire `IN` predicate on all labels,
including membership in `U`. -/
theorem cofinite_gap {ι : Λ → Type*} (Q : ℝ → Finset E) (hm : Monotone Q) (U : Set V)
    (M : (v : Λ) → ι v → Set V) {a τ β : ℝ} (ha : 1 < a) (hτ : 0 < τ) (hβ : 0 < β)
    (hpos : ∀ᶠ r : ℝ in atTop, β*r^2 ≤ incs A (Q r) U)
    (hw : ∀e, (A e).card ≤ 4)
    (hc : ∀{e f a b}, a ∈ A e → a ∈ A f → b ∈ A e → b ∈ A f → a ≠ b → e=f)
    (B : ℝ → Finset E)
    (hgeo : ∀ᶠ r : ℝ in atTop, ∀e∈Q (a*r), e ∉ B r → ∃u∈nearby A (Q r) (τ*r),
      ∃w∈nearby A (Q r) (τ*r), u∈A e ∧ w∈A e ∧ u≠w)
    (hbad : ∀ θ > (0:ℝ), ∀ᶠ r : ℝ in atTop, ((B r).card:ℝ) ≤ θ*r^2)
    (hrare : ∀ θ > (0:ℝ), ∃ X : ℝ, ∀ᶠ v : Λ in cofinite, ∀ r ≥ X,
      ∀ i : ι v, ((mixed A (Q (a*r)) (M v i)).card:ℝ) ≤ θ*r^2)
    (hseed : ∀ ε > (0:ℝ), ∃ᶠ x : ℝ in atTop, ∀ᶠ v : Λ in cofinite,
      ∀i : ι v, (incs A (Q x) (M v i) : ℝ) ≤ ε*x^2) :
    ∀ᶠ v : Λ in cofinite, Gap (fun n => (n:ℝ)^2) (fun n => incs A (Q n) U)
      (fun n i => incs A (Q n) (M v i)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  let ε := min (τ^2/(8*a^2)) (β/(4*a^2))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have h1 := (le_div_iff₀ (show 0 < 8*a^2 by positivity)).mp (show ε ≤ _ from min_le_left ..)
  have h2 := (le_div_iff₀ (show 0 < 4*a^2 by positivity)).mp (show ε ≤ _ from min_le_right ..)
  have hθ : 0 < ε/16 := by positivity
  obtain ⟨X,hX⟩ := hrare (ε/16) hθ
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hgeo.and (hbad (ε/16) hθ))
  obtain ⟨x,hx,hgood,hx'⟩ := ((hseed ε hε).and_eventually ((eventually_ge_atTop (max X Y)).and (eventually_ge_atTop 1))).exists
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx'
  filter_upwards [hx,hX] with v hseedv hrv
  have hall (i : ι v) (r : ℝ) (hr : x≤r) : (incs A (Q r) (M v i):ℝ) ≤ ε*a^2*r^2 := by
    refine geometric_barrier ha hx0 hε (fun r => (incs A (Q r) (M v i) : ℝ)) (fun _ _ h => Nat.cast_le.mpr (incs_mono A (M v i) (hm h))) (hseedv i) ?_ _ hr
    intro s hs his
    have hsX := ((le_max_left X Y).trans hgood).trans hs
    have hsY := ((le_max_right X Y).trans hgood).trans hs
    have ⟨hg,hb⟩ := hY s hsY
    have hmix := hrv s hsX i
    have hs0 := hx0.trans_le hs
    have hfac := mul_le_mul_of_nonneg_right ha.le hs0.le
    simp only [one_mul] at hfac
    have hsq := pow_le_pow_left₀ hs0.le hfac 2
    apply no_first_crossing A (Q s) (Q (a*s)) (B s) (M v i) (t := τ*s)
    · positivity
    · positivity
    · nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg s)]
    · exact his.trans (mul_le_mul_of_nonneg_left hsq hε.le)
    · nlinarith only [hb,hmix,mul_le_mul_of_nonneg_left hsq hε.le]
    · exact fun e _ => hw e
    · exact fun _ _ => hc
    · exact hg
  refine ⟨β/2, half_pos hβ, ?_⟩
  have hNat : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hNat.eventually hpos, hNat.eventually (eventually_ge_atTop x)] with n hn hxn i
  nlinarith only [hall i n hxn, hn, mul_le_mul_of_nonneg_right h2 (sq_nonneg (n:ℝ))]

#print axioms jump8
#print axioms cofinite_gap
end
end Erdos101.FrequencyPrime23
