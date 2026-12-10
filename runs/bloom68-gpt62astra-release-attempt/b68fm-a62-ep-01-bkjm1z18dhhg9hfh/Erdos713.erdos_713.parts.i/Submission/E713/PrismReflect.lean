import Submission.E713.PRFGraph
import Submission.E713.PRFScale
import Submission.E713.PLODipOrders

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Reflection at the prism peak

The flag cap and the handshaking identity make the total failed reflection
charge negligible. The local proof works in actual neighborhoods, by a word
of four affine evaluations rather than an inverse theorem for doubling.
-/
open Filter Topology
open scoped Classical
namespace Erdos713Partial.Prism

/-- On the ambient group, for all but a vanishing fraction of ordered pairs
`(x,y)`, either `2 • (x-y) = 0` or `3 • x = g`. -/
theorem labels_reflection_ua (hs : Hosts) (h : Covered hs) (labels : Labels h) (hp : AtPeak hs) :
    UA (fun i (p : labels.K i × labels.K i) ↦
      letI := labels.groupK i
      2 • (p.1 - p.2) = 0 ∨ 3 • p.1 = labels.g i) := by
  let : ∀ i, AddCommGroup (labels.K i) := labels.groupK
  let : ∀ i, Fintype (labels.K i) := labels.finiteK
  let E i := PRF.Affine (h.t i) (labels.keep i) (labels.f i) (labels.g i)
  let n (i : ℕ) : ℝ := hs.n i
  let k (i : ℕ) : ℝ := Nat.card (labels.K i)
  let s i := (hs.edges i : ℝ) / (n i)^(3/2 : ℝ)
  let c i := k i / n i
  have hn : ∀ᶠ i in atTop, 0 < hs.n i := hs.grows.eventually (eventually_gt_atTop 0)
  have hn' : ∀ᶠ i in atTop, Nonempty (Fin (hs.n i) × Fin (hs.n i)) :=
    hn.mono fun _ hi ↦ ⟨⟨⟨0,hi⟩,⟨0,hi⟩⟩⟩
  have ha : UA E := labels.almost.mono (by rintro i ⟨x,y⟩ he; exact he)
  have hE : Tendsto (fun i ↦ rate (E i)) atTop (𝓝 1) := (ua_iff_rate_tendsto_one hn').mp ha
  have hs' : Tendsto s atTop (𝓝 (Real.sqrt 3 / 2)) := hp
  have hc : Tendsto c atTop (𝓝 1) := labels.cardRatio
  let lower i := (37*rate (E i) - 24*Real.sqrt 3*s i) / (c i)^2
  have hlim : Tendsto lower atTop (𝓝 ((37*1 - 24*Real.sqrt 3*(Real.sqrt 3 / 2)) / 1^2)) :=
    (((tendsto_const_nhds (x := (37:ℝ))).mul hE).sub
      ((tendsto_const_nhds (x := 24*Real.sqrt 3)).mul hs')).div (hc.pow 2) (by norm_num)
  have hval : (37*1 - 24*Real.sqrt 3*(Real.sqrt 3 / 2)) / 1^2 = 1 := by
    norm_num only [mul_one,one_pow,div_one]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [hval] at hlim
  change UA (fun i ↦ PRF.Allowed (labels.g i))
  apply (ua_iff_rate_tendsto_one (.of_forall (fun i ↦ inferInstance))).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds _
    (.of_forall fun i ↦ rate_le_one (PRF.Allowed (labels.g i)))
  filter_upwards [hn] with i hni
  have hinc : 37 * (num (E i) : ℝ) ≤ (num (PRF.Allowed (labels.g i)) : ℝ) +
      24 * Real.sqrt (3 * n i) * hs.edges i := by
    simpa only [Nat.card_fin, n, E, Hosts.edges] using
      PRF.incidence_bound (hs.G i) (h.t i) (h.closed i) (labels.keep i) (labels.f i) (labels.g i) (labels.inj i)
  have hki : 0 < k i := Nat.cast_pos.mpr Nat.card_pos
  have hlow := PRF.scale_lower (Nat.cast_pos.mpr hni) hki hinc
  simpa only [lower, s, c, n, k, rate, Nat.card_prod, Nat.card_fin, Nat.cast_mul, ← sq, Nat.cast_pow] using hlow

/-- The order is eventually a power of one of the two primes. The base may
vary with the index; there is no parity condition on the exponent. -/
theorem labels_card_pow (hs : Hosts) (h : Covered hs) (labels : Labels h) (hp : AtPeak hs) :
    ∀ᶠ i in atTop, (∃ a : ℕ, Nat.card (labels.K i) = 2^a) ∨ ∃ b : ℕ, Nat.card (labels.K i) = 3^b := by
  let : ∀ i, AddCommGroup (labels.K i) := labels.groupK
  let : ∀ i, Fintype (labels.K i) := labels.finiteK
  have hlim : Tendsto (fun i ↦ rate (fun p ↦ ¬PRF.Allowed (labels.g i) p)) atTop (𝓝 0) :=
    labels_reflection_ua hs h labels hp
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with i hi
  exact PRF.pow_card_of_rate (labels.g i) hi

/-- In particular even an eventually reindexed sequence of the separated test
orders cannot be a peak sequence with such labels. -/
theorem labels_not_atPeak_dipOrder (hs : Hosts) (h : Covered hs) (labels : Labels h)
    (s : ℕ → ℕ) (hd : ∀ᶠ i in atTop, hs.n i = dipOrder (s i)) : ¬AtPeak hs := by
  intro hp
  apply dipOrder_not_equivalent s (fun i ↦ Nat.card (labels.K i)) (labels_card_pow hs h labels hp)
  apply Asymptotics.IsEquivalent.symm
  have hn : ∀ᶠ i in atTop, (dipOrder (s i) : ℝ) ≠ 0 := by
    filter_upwards [hd, hs.grows.eventually (eventually_gt_atTop 0)] with i he hi
    rw [← he]; exact_mod_cast hi.ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hn).mpr
  exact labels.cardRatio.congr' (hd.mono fun i hi ↦ by dsimp; rw [hi])

end Erdos713Partial.Prism
