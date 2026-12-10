import Submission.E66NativeInput
import Submission.E66NearCaps

/-! Receiver for the deterministic native supply on the actual clipped, priced near window. -/
noncomputable section
open Finset Filter MeasureTheory E66Layout E66Layout.SitePlan E66Near
open scoped Topology Classical
namespace E66NativeInput
variable {P : SitePlan} {ε : ℕ → ℝ} {C : E66Time.Calendar} {level : ℕ → ℕ}

theorem normalizedMask_eq_mask (P : SitePlan) (s a : ℕ) : P.normalizedMask s a = mask P s a := by
  simp [normalizedMask, inactiveMask, InactivePass, inactiveLinks, LinkPass, primeProduct, mask]

theorem Supply.eventually_siteOK (sup : Supply P nearStart ε)
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t)
    (g : C.Geometry (E66Time.width level)) (hj : ∀ n, level n ≤ n)
    (hd : E66Time.PolyBound (E66Time.pieces level)) (hN : E66Time.PolyBound C.N) (hL : E66Time.PolyBound C.L) :
    ∀ᶠ a : ℕ in atTop, SiteOK P.withModelPrices a := by
  filter_upwards [g.age_superpolylog hj hd hN hL 2, eventually_ge_atTop 4, sup.prime_le] with a ha ha₄ hp
  refine ⟨fun e _ ↦ sup.unit e _, P.withModelPrices_priceAt (E66NearCaps.macroPrice_le_one_of_age (sup.regular _) hp ?_)⟩
  have hk : 2 ≤ a.log2 := (Nat.le_log2 (by omega)).2 ha₄
  have hl : a.log2+2 ≤ a.log2^2 := by nlinarith only [hk, Nat.zero_le ((a.log2-2)*a.log2), Nat.sub_add_cancel hk]
  apply (E66NearCaps.logShift_le_dyad (a := a) Nat.lt_log2_self).trans
  change (a.log2:ℝ)+2 ≤ (a / (P.layout (P.era a)).period : ℕ)
  rw [hq, he]
  exact_mod_cast hl.trans ha

theorem Supply.eventually_localMean (sup : Supply P nearStart ε)
    (hsite : ∀ᶠ a : ℕ in atTop, SiteOK P.withModelPrices a)
    (hcover : ∀ᶠ k : ℕ in atTop, ∀ n, 2^k ≤ n → n < 2^(k+1) → ∀ a ∈ leftnear P n k nearStart,
       Covered P (P.era a) (P.era (n-a))) :
    ∀ᶠ k : ℕ in atTop, ∀ n, 2^k ≤ n → n < 2^(k+1) → LocalMean P.withModelPrices n k (ε k) false := by
  obtain ⟨A,hA⟩ := hsite.exists_forall_of_atTop
  filter_upwards [sup.rangeSum,hcover, E66Time.nearStart_tendsto.eventually_ge_atTop A] with k hr hc h₀ n hn hnu
  have hab {a : ℕ} (ha : a ∈ leftnear P n k nearStart) : nearStart k ≤ a ∧ a < n-a :=
    ⟨(mem_leftnear_iff.mp ha).1,leftnear_ordered ha⟩
  constructor
  · intro a ha
    exact ⟨hA _ (h₀.trans (hab ha).1), hA _ ((h₀.trans (hab ha).1).trans (hab ha).2.le)⟩
  · rintro s t ⟨a,ha,rfl,rfl⟩
    have h := hab ha
    have H := hr a h.1 (by omega) (n-a) (by omega) (by omega) n (by omega) (hc n hn hnu a ha)
    change PeriodCheck P.withModelPrices n (P.era a) (P.era (n-a)) (ε k)
    apply PeriodCheck.of_slotsFit (P := P.withModelPrices) (P.withModelPrices.inactiveSlotsFit_of_regular _ (sup.regular _))
      (P.withModelPrices.inactiveSlotsFit_of_regular _ (sup.regular _)) (sup.tagDiv _) (sup.tagDiv _)
    change ∑ r ∈ range (pairQ P (P.era a) (P.era (n-a))), P.normalizedMask (P.era a) r * P.normalizedMask (P.era (n-a)) (n-r) ∈ Set.Icc ((1-ε k)*pairQ P (P.era a) (P.era (n-a))) ((1+ε k)*pairQ P (P.era a) (P.era (n-a)))
    simp only [normalizedMask_eq_mask]
    exact ⟨by linarith only [(abs_le.mp H).1], by linarith only [(abs_le.mp H).2]⟩

/-- f115 gives the full near limit on f59's actual host, not a density in a finite group. -/
theorem Supply.full_near (sup : Supply P nearStart ε)
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t)
    (g : C.Geometry (E66Time.width level)) (hj : ∀ n, level n ≤ n)
    (hd : E66Time.PolyBound (E66Time.pieces level)) (hN : E66Time.PolyBound C.N) (hL : E66Time.PolyBound C.L)
    (hspace : ∀ᶠ n : ℕ in atTop, (n+1)^4 ≤ C.L n)
    (hcover : ∀ᶠ k : ℕ in atTop, ∀ n, 2^k ≤ n → n < 2^(k+1) → ∀ a ∈ leftnear P n k nearStart,
       Covered P (P.era a) (P.era (n-a))) :
    let Q := P.withModelPrices
    Tendsto (fun n : ℕ ↦ E66BiGate.mean Q n (leftnear Q n n.log2 nearStart) / Real.log n) atTop (𝓝 (Real.pi/2)) :=
  tendsto_leftnear_mean_of_time he hq g hj hd hN hL hspace sup.zero (Eventually.of_forall sup.nonneg)
    (sup.eventually_localMean (sup.eventually_siteOK he hq g hj hd hN hL) hcover)

end E66NativeInput
