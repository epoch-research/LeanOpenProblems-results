import Submission.HTPatchLinksLow713

/-! Positive density of robust links in a dense oriented flag class.
No bipartition of the actual labels is needed: the pruning is on two copies, while
robustness uses a single forbidden set of actual labels. -/
open Finset Filter
open scoped Classical
namespace HTTrain713
open Links

private lemma density_algebra {n s c k m l t D T p : ℝ}
    (hs : 0 < s) (hsq : s^2 = n) (hn : 0 ≤ n) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hD₀ : 0 ≤ D) (hT₀ : 0 ≤ T) (hp : 0 ≤ p)
    (hD : D ≤ k*s) (hT : T ≤ m*n*s)
    (herr : 2*t*l + 2*(m+k)*k ≤ c^3*s)
    (h : (c*s)^2*(2*c*n*s) ≤ p*(D*l) + n^2*(2*t*l) + 2*((T+n*D)*D)) :
    c^3/(k*l+1)*n^2 ≤ p := by
  have hb : 0 < k*l+1 := by positivity
  have hbig : 2*c^3*n^2*s ≤ p*(k*l+1)*s + (c^3*s)*n^2 := calc
    2*c^3*n^2*s = (c*s)^2*(2*c*n*s) := by rw [← hsq]; ring
    _ ≤ _ := h
    _ ≤ p*(k*s*l) + n^2*(2*t*l) + 2*((m*n*s+n*(k*s))*(k*s)) := by
      gcongr
      exact add_nonneg (hT₀.trans hT) (by positivity)
    _ = p*(k*l)*s + (2*t*l + 2*(m+k)*k)*n^2 := by rw [← hsq]; ring
    _ ≤ _ := by gcongr; linarith
  have hcan : (c^3*n^2)*s ≤ (p*(k*l+1))*s := by linarith
  calc
    _ = (c^3*n^2)/(k*l+1) := by ring
    _ ≤ _ := (div_le_iff₀ hb).mpr (le_of_mul_le_mul_right hcan hs)

/-- Any frequently occurring oriented flag relation in a bounded-degree host with
controlled high-codegree tail admits minimum-degree pools with quadratically many
endpoint pairs supporting walks that survive deletion of any t labels. -/
theorem exists_dense_links (K M L t : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)) (R : Fin n → Fin n → Prop),
        (∀ x, ((hood G x).card : ℝ) ≤ (K : ℝ) * Real.sqrt n) →
        (tail G L : ℝ) ≤ (M : ℝ) * n * Real.sqrt n →
        (∀ x y, R x y → G.Adj x y) →
        ε * n * Real.sqrt n ≤ ((relset R).card : ℝ) →
        ∃ X Y : Finset (Fin n), MinPool R X Y t ∧
          μ * (n : ℝ)^2 ≤ ((relset (Link R X Y t)).card : ℝ) := by
  let c := ε/4
  have hc : 0 < c := by dsimp [c]; positivity
  let C : ℝ := 2*(t:ℝ)*L + 2*((M:ℝ)+K)*K
  refine ⟨c^3 / ((K:ℝ)*L + 1), by positivity, ?_⟩
  have tend : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually_gt_atTop ((t:ℝ)/c), tend.eventually_ge_atTop (C/c^3),
    tend.eventually_gt_atTop 0] with n ht herr hs
  let s := Real.sqrt n
  change (t:ℝ)/c < s at ht
  change C/c^3 ≤ s at herr
  change 0 < s at hs
  have ht' : (t:ℝ) < c*s := by simpa [mul_comm] using (div_lt_iff₀ hc).mp ht
  have herr' : C ≤ c^3*s := by simpa [mul_comm] using (div_le_iff₀ (pow_pos hc 3)).mp herr
  intro G R hdeg htail he hedge
  obtain ⟨X,Y,hm,hx,hy⟩ := prune R (c*s) (by positivity)
  simp only [Fintype.card_fin] at hm
  have hf : 2*c*n*s ≤ (flags R X Y : ℝ) := by
    change ε*n*s ≤ _ at hedge
    rw [show ε = 4*c by dsimp [c]; ring] at hedge
    linarith
  refine ⟨X,Y,⟨?_,?_⟩,?_⟩
  · intro x h
    exact_mod_cast ht'.trans_le (hx x h)
  · intro y h
    exact_mod_cast ht'.trans_le (hy y h)
  · have hlo := lower_walk (restrict R X Y) (c*s) (by positivity) (by
      intro w v h
      rw [restrict_col R X Y v h.2.1, restrict_row R X Y w, if_pos h.1]
      exact ⟨hy v h.2.1,hx w h.1⟩)
    rw [restrict_card] at hlo
    let D := ⌊(K:ℝ)*s⌋₊
    have hD : ∀ x, (hood G x).card ≤ D := fun x => Nat.le_floor (hdeg x)
    have hu := upper_walk G L D t hD R he X Y
    simp only [Fintype.card_fin] at hu
    have hu' : (mass (Walk (restrict R X Y)) : ℝ) ≤
        (relset (Link R X Y t)).card * ((D:ℝ)*L) + (n:ℝ)^2*(2*(t:ℝ)*L) +
        2*(((tail G L : ℝ) + n*(D:ℝ))*D) := by exact_mod_cast hu
    exact density_algebra hs (Real.sq_sqrt (by positivity)) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (Nat.floor_le (by positivity) : (D:ℝ) ≤ (K:ℝ)*s) htail herr'
      ((mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans (hlo.trans hu'))

end HTTrain713
