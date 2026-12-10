import Submission.E66NearMean
import Submission.E66Time

/-! Optional direct application of the actual numerical era calendar (f79).
Use the standalone `E66NearMean` where only its projected calendar facts are available. -/
noncomputable section
open E66Layout E66Layout.SitePlan Filter MeasureTheory
open scoped Topology
namespace E66Near

/-- At every eligible midpoint the intrinsic cut equals the requested formula with
`C.cut`, including epoch zero. Incoming alignment puts the whole macro floor at or
after the physical cut, even though the calendar labels its initial prefix zero. -/
theorem centralStart_eq_time {C : E66Time.Calendar} {P : SitePlan} {w : ℕ → ℕ} (h : C.Geometry w)
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t) {n : ℕ} (hn : C.cut 0 ≤ n/2) :
    centralStart P n = max (C.cut (C.era (n/2))) (C.age (n/2) * C.Q (C.era (n/2))) := by
  let e := C.era (n/2)
  have hfirst : eraStart P (n/2) ≤ C.cut e := eraStart_le (by rw [he]; exact h.era_cut e)
  have hf : C.cut e ≤ C.age (n/2) * C.Q e := by
    have hx := Nat.mul_le_mul_right (C.Q e) ((h.macro_iff.mp (h.era_bounds hn)).1)
    rwa [Nat.div_mul_cancel (C.Q_dvd_cut e)] at hx
  change max (eraStart P (n/2)) (n/2 / (P.layout (P.era (n/2))).period * (P.layout (P.era (n/2))).period) = _
  rw [hq, he]
  exact (max_eq_right (hfirst.trans hf)).trans (max_eq_right hf).symm

/-- Two right epochs and two right macro choices, with both native tags encoded by
a *single* wide tag. The calendar proves period monotonicity, not a raw edge bound. -/
theorem card_central_addrPairs_of_time {C : E66Time.Calendar} {P : SitePlan} {w : ℕ → ℕ} (h : C.Geometry w)
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t)
    {n k M : ℕ} (hc : NearDyad P k) (hroom : nearStart k ≤ n/2) (hn : n < 2^(k+1))
    {S : Finset ℕ} (hS : S ⊆ central P n) (hM : 0 < M) (hl : P.tagMod (midEra P n) ∣ M)
    (hr : ∀ a ∈ S, P.tagMod (P.era (n-a)) ∣ M) :
    (S.image (fun a ↦ (P.addr a, P.addr (n-a)))).card ≤ 4*M := by
  let s := P.era (nearStart k)
  let T : Finset ℕ := {s,s+1}
  have hm : Monotone P.era := he ▸ C.era_mono
  have ho (a : ℕ) (ha : a ∈ S) : a < n-a := ((mem_central_iff hm).mp (hS ha)).1
  have hT (a : ℕ) (ha : a ∈ S) : P.era (n-a) ∈ T := by
    rcases hc.menu (n-a) (hroom.trans (by have := ho a ha; omega)) ((Nat.sub_le n a).trans_lt hn) with ht | ht <;>
      simp [T, s, ht]
  have hQ (a : ℕ) (ha : a ∈ S) : midQ P n ≤ (P.layout (P.era (n-a))).period := by
    unfold midQ midEra
    simp only [hq, he]
    exact Nat.le_of_dvd (C.Q_pos _) (h.Q_dvd_Q (C.era_mono (by have := ho a ha; omega)))
  exact (card_central_addrPairs hm hS hM hl hT hr hQ).trans_eq (by simp [T]; omega)

/-- Transport the real two-epoch menu and buffer to an actual `SitePlan`; the two
identifications concern the physical clock and grid, not any putative near score. -/
theorem eventually_nearDyad_of_time {C : E66Time.Calendar} {P : SitePlan} {level : ℕ → ℕ}
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t)
    (h : C.Geometry (E66Time.width level)) (hj : ∀ n, level n ≤ n)
    (hd : E66Time.PolyBound (E66Time.pieces level)) (hN : E66Time.PolyBound C.N)
    (hL : E66Time.PolyBound C.L) (hspace : ∀ᶠ n in atTop, (n+1)^4 ≤ C.L n) :
    ∀ᶠ k in atTop, NearDyad P k := by
  filter_upwards [h.eventually_near_dyads hj hd hN hL hspace] with k hk
  constructor
  · intro x hx hu; rw [he]; exact (hk x hx hu).1
  · intro x hx hu; rw [hq, he]; exact (hk x hx hu).2

theorem tendsto_leftnear_mean_of_time {C : E66Time.Calendar} {P : SitePlan} {level : ℕ → ℕ}
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t)
    (h : C.Geometry (E66Time.width level)) (hj : ∀ n, level n ≤ n)
    (hd : E66Time.PolyBound (E66Time.pieces level)) (hN : E66Time.PolyBound C.N)
    (hL : E66Time.PolyBound C.L) (hspace : ∀ᶠ n in atTop, (n+1)^4 ≤ C.L n)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (h₀ : ∀ᶠ k in atTop, 0 ≤ δ k) {common : Bool}
    (hlocal : ∀ᶠ k in atTop, ∀ n, 2^k ≤ n → n < 2^(k+1) → LocalMean P n k (δ k) common) :
    Tendsto (fun n : ℕ ↦ (∫ x, (P.host (P.shift x)).mass n
      (leftnear P n n.log2 nearStart ∩ (P.host (P.shift x)).pool n) ∂P.tableLaw) / Real.log n) atTop (𝓝 (Real.pi/2)) :=
  tendsto_leftnear_mean (he ▸ C.era_mono) (eventually_nearDyad_of_time he hq h hj hd hN hL hspace) hδ h₀ hlocal
end E66Near
