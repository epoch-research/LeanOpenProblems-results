import Submission.E66MixedWindow
import Submission.E66GateMean

/-! # Expected true-shift mass of the mixed near bad clip

This module uses the existing row/table expectation, not a new shift model.
`integral_badClip_band_le` takes a menu of *represented era pairs*, not a
period estimate for the entire mean. Arbitrary clips inside the common trimmed
interval are allowed; no alignment of its endpoints, table periodicity or
cross-pair independence is required.
-/

noncomputable section
namespace E66MixedBad
open E66Layout E66NearKey E66Window E66Weight Finset Real MeasureTheory

variable {P : SitePlan} {L : Layout} {s t M n lo hi H k : ℕ}

/-- f75's own zero-offset mask; both decision procedures and the additive
`denom*0` in `LinkPass` are accounted for. -/
theorem normalized_eq_normalizedMask (P : SitePlan) (s a : ℕ) : normalized P s a = P.normalizedMask s a := by
  classical
  unfold SitePlan.normalizedMask SitePlan.inactiveMask
  apply normalized_eq_indicator
  simp only [SitePlan.InactivePass,SitePlan.LinkPass,SitePlan.inactiveLinks,Pass,inactive,E66BadFiber.Flat,mul_zero,add_zero]

/-- Definitionally the site test of `E66Near.SiteOK` (f101). No condition on
unused or off-layout active links. -/
abbrev GateOK (P : SitePlan) (a : ℕ) := P.DenomsNonzero (P.era a) a (P.activeLinks (P.era a)) ∧ P.PriceAt (P.era a) a

private def summand (P : SitePlan) (s t n a : ℕ) := (normalized P s a * normalized P t (n-a)) *
  (P.roundedWeight s a * P.roundedWeight t (n-a))

private theorem sum_le (g : Geometry P L s t M) (hu : Units P s t M n) (B G : Flags L)
    (hB : B.tags ⊆ range M) (hG : G.tags ⊆ range M) (A : Finset ℕ) (sub : A ⊆ Ico lo hi)
    (hlo : H≤lo) (hhi : hi+H≤n+1) (buf : L.period≤H+1) (hit : ∀ a ∈ A, B.Hit P M a ∨ G.Hit P M (n-a)) :
    ∑ a ∈ A, summand P s t n a ≤ budget P L M B G * ((2*π+2)*logShift n) := by
  apply model_window_le g hu B G hB hG A sub hlo hhi buf hit
  have hr (u x : ℕ) : P.roundedWeight u x ≤ w x := w_antitone ((nextGrid_upTo (P.layout u).period_pos le_rfl x).1)
  exact fun a _ ↦ mul_le_mul (hr s a) (hr t (n-a)) (w_pos _).le (w_pos _).le

private theorem true_sum (A : Finset ℕ) (ord : ∀ a ∈ A, a<n-a) (adr : ∀ a ∈ A, P.addr a ≠ P.addr (n-a))
    (ok : ∀ a ∈ A, GateOK P a ∧ GateOK P (n-a)) :
    (∫ x, (P.host (P.shift x)).mass n (A ∩ (P.host (P.shift x)).pool n) ∂P.tableLaw) =
    ∑ a ∈ A, summand P (P.era a) (P.era (n-a)) n a := by
  simp_rw [P.poolMass_inter_eq n A ord,SitePlan.pricedGateAt_era]
  simpa only [summand,normalized_eq_normalizedMask] using P.integral_sum_price_gate A n adr
    (fun a ha ↦ (ok a ha).1.1) (fun a ha ↦ (ok a ha).2.1) (fun a ha ↦ (ok a ha).1.2) (fun a ha ↦ (ok a ha).2.2)

/-- The actual expected pool mass on any exceptional fixed-era clip. In
particular no pointwise bound on either endpoint's normalized mask occurs. -/
theorem integral_flags_le (g : Geometry P L s t M) (hu : Units P s t M n) (B G : Flags L)
    (hB : B.tags ⊆ range M) (hG : G.tags ⊆ range M) (A : Finset ℕ) (sub : A ⊆ Ico lo hi)
    (hlo : H≤lo) (hhi : hi+H≤n+1) (buf : L.period≤H+1) (hit : ∀ a ∈ A, B.Hit P M a ∨ G.Hit P M (n-a))
    (eras : ∀ a ∈ A, P.era a=s ∧ P.era (n-a)=t) (ord : ∀ a ∈ A, a<n-a)
    (adr : ∀ a ∈ A, P.addr a ≠ P.addr (n-a)) (ok : ∀ a ∈ A, GateOK P a ∧ GateOK P (n-a)) :
    (∫ x, (P.host (P.shift x)).mass n (A ∩ (P.host (P.shift x)).pool n) ∂P.tableLaw) ≤
      budget P L M B G * ((2*π+2)*logShift n) := by
  rw [true_sum A ord adr ok]
  apply le_trans (le_of_eq (sum_congr rfl fun a ha ↦ by rw [(eras a ha).1,(eras a ha).2]))
  exact sum_le g hu B G hB hG A sub hlo hhi buf hit

/-- Checks per represented fixed-era pair: literal coarse geometry, unit slopes,
the two reconstruction frames, one coarse period fitting in the endpoint margin,
and a *numerical* bound on `128^#links * (costL+2*costR)`. The latter consists
only of finite tag counts and native guard/radix data, not a masked mass claim. -/
def Check (P : SitePlan) (s t n H : ℕ) (δ : ℝ) : Prop :=
  ∃ L M, Geometry P L s t M ∧ Units P s t M n ∧ Frame P s t ∧ Frame P t s ∧ L.period ≤ H+1 ∧
    budget P L M (clipFlags P L s t M n) (clipFlags P L t s M n) ≤ δ

/-- Simultaneous real shift expectation for multiple eras; the calendar and
checking hypotheses are only tested on pairs actually represented in the clip.
`T` can be the Cartesian square of the two near eras, of cardinality four. -/
theorem integral_badClip_menu_le (S : Finset ℕ) (sub : S ⊆ Ico lo hi) (hlo : H≤lo) (hhi : hi+H≤n+1)
    (T : Finset (ℕ × ℕ)) (menu : ∀ a ∈ S, (P.era a,P.era (n-a)) ∈ T) {δ : ℝ} (hδ : 0≤δ)
    (check : ∀ a ∈ S, Check P (P.era a) (P.era (n-a)) n H δ)
    (ord : ∀ a ∈ S, a<n-a) (adr : ∀ a ∈ S, P.addr a ≠ P.addr (n-a))
    (ok : ∀ a ∈ S, GateOK P a ∧ GateOK P (n-a)) :
    (∫ x, (P.host (P.shift x)).mass n (badClip P n S ∩ (P.host (P.shift x)).pool n) ∂P.tableLaw) ≤
      T.card * δ * ((2*π+2)*logShift n) := by
  classical
  let A := badClip P n S
  let pair (a : ℕ) := (P.era a,P.era (n-a))
  have hm : A ⊆ S := fun _ ha ↦ (mem_badClip.mp ha).1
  rw [true_sum A (fun a ha ↦ ord a (hm ha)) (fun a ha ↦ adr a (hm ha)) (fun a ha ↦ ok a (hm ha))]
  rw [←sum_fiberwise_of_maps_to (g := pair) (s := A) (t := T) (fun a ha ↦ menu a (hm ha))]
  have pos : 0 ≤ (2*π+2)*logShift n := by positivity [pi_pos,logShift_pos n]
  calc
    _ ≤ ∑ _ ∈ T, δ * ((2*π+2)*logShift n) := by
      apply sum_le_sum; intro st _
      let D := A.filter fun a ↦ pair a=st
      obtain hd|⟨x,hx⟩ := D.eq_empty_or_nonempty
      · change (∑ a ∈ D, _) ≤ _; rw [hd,sum_empty]; exact mul_nonneg hδ pos
      have inc (a) (ha : a ∈ D) : a ∈ A := (mem_filter.mp ha).1
      have he (a) (ha : a ∈ D) : P.era a=st.1 ∧ P.era (n-a)=st.2 := Prod.mk.inj (mem_filter.mp ha).2
      obtain ⟨L,M,g,hu,fl,fr,buf,hC⟩ := (he x hx).1 ▸ (he x hx).2 ▸ check x (hm (inc x hx))
      calc
        _ = ∑ a ∈ D, summand P st.1 st.2 n a := sum_congr rfl fun a ha ↦ by rw [(he a ha).1,(he a ha).2]
        _ ≤ _ := sum_le g hu _ _ badWide_sub badWide_sub D (fun a ha ↦ sub (hm (inc a ha))) hlo hhi buf
          (fun a ha ↦ badClip_hit g fl fr (inc a ha) (by have := ord a (hm (inc a ha)); omega) (he a ha))
        _ ≤ _ := mul_le_mul_of_nonneg_right hC pos
    _ = _ := by simp only [sum_const,nsmul_eq_mul,mul_assoc]

/-- Uniform `O(menu size * K_d * loss * k)` band estimate on the original law.
There is no term independent of `δ`, even for clips lying wholly in a cut block. -/
theorem integral_badClip_band_le (S : Finset ℕ) (sub : S ⊆ Ico lo hi) (hlo : H≤lo) (hhi : hi+H≤n+1)
    (T : Finset (ℕ × ℕ)) (menu : ∀ a ∈ S, (P.era a,P.era (n-a)) ∈ T) {δ : ℝ} (hδ : 0≤δ)
    (check : ∀ a ∈ S, Check P (P.era a) (P.era (n-a)) n H δ) (hn : n < 2^(k+1))
    (ord : ∀ a ∈ S, a<n-a) (adr : ∀ a ∈ S, P.addr a ≠ P.addr (n-a))
    (ok : ∀ a ∈ S, GateOK P a ∧ GateOK P (n-a)) :
    (∫ x, (P.host (P.shift x)).mass n (badClip P n S ∩ (P.host (P.shift x)).pool n) ∂P.tableLaw) ≤
      T.card * δ * ((2*π+2)*((k:ℝ)+2)) :=
  (integral_badClip_menu_le S sub hlo hhi T menu hδ check ord adr ok).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (logShift_le_band hn) (by positivity [pi_pos])) (by positivity))

end E66MixedBad
