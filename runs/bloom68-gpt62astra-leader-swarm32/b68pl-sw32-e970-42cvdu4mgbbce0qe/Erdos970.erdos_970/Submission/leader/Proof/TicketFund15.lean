import Submission.Proof.Norm15
import Submission.Proof.AuditThin2

/-!
# A funded thinning test on a bad signed quotient row

The tiny survivors are computed before thinning. The sampling law and both the
observed and model marks use the same natural-prime mask; the period bound is
an event under that very law, not a second choice of mask.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.SlotCost15
open Finset Filter HistLink15 Row15 PrimeBank15
open ThinJoin16 (BinsOK charge recip)
open scoped Classical
noncomputable section

/-- The sparse histogram defect on the actual tiny survivors, with unit weight
at every slot. Only the medium-prime marks (including the model marks) are masked. -/
abbrev SparseDefect (H : ℕ → ℕ → Prop) (w : ℝ) (n : ℕ) (r : List ℕ)
    (S : Finset ℕ) : ℝ :=
  Catalog16.defect (lc w) (labels w) r (avoid H (small w) n) (fun _ ↦ 1)
    (fun j ↦ Catalog16.mark (medium w) S (hits H j)) (Catalog16.mark (medium w) S recip)

/-- Even before a cost function or a bin is chosen, the harmonic mass of the
entire medium prime band is eventually less than `3/4`. -/
theorem fund_bin_cap : ∀ᶠ w : ℝ in atTop, ∀ (c : ℕ → ℕ) (k : ℕ),
    (∑ p ∈ medium w, charge c k p) ≤ 3/4 := by
  have hlim := (power_mass 1 2 (by norm_num) (by norm_num)).eventually_lt_const
    (show Real.log (2/1 : ℝ) < 3/4 by rw [div_one]; linarith only [Real.log_two_lt_d9])
  filter_upwards [hlim] with w hw c k
  calc
    _ ≤ ∑ p ∈ medium w, (p : ℝ)⁻¹ := by
      apply sum_le_sum; intro p _
      by_cases h : c p = k <;> simp [charge, recip, h, one_div]
    _ ≤ 3/4 := by simpa only [medium, Real.rpow_one, Real.rpow_two] using hw.le

/-- Specializing the empirical thinning theorem to a ticket uses no cap or
fiscal hypothesis: the price, prime atoms, raw bin masses and expected mask
size all come from the actual shelves. This form retains the sign of the full
histogram on the successful mask. -/
theorem fund_ticket_signed (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∀ᶠ w : ℝ in atTop,
      ∀ (H : ℕ → ℕ → Prop) (n t : ℕ) (r : List ℕ), Ticket w n K t r →
      (n : ℝ) ≤ w^(K+1) →
      let U : ℝ := (avoid H (small w) n).card
      0 < U → ε*U ≤ |typedDefect H w n r| →
      w^(-((K+2 : ℕ) : ℝ)) ≤ CostMask.pr (medium w) (rate w ∘ primeCost w) (fun S ↦
        (S ⊆ medium w ∧ BinsOK (medium w) S (primeCost w) r (rate w) η ∧
          ThinJoin16.Detects (typedDefect H w n r) ((r.map (rate w)).prod*(ε*U/2))
            (SparseDefect H w n r S)) ∧
        ((primorial ⌊w⌋₊ * ∏ p ∈ S, p : ℕ) : ℝ) ≤ Real.exp (4*w)) := by
  obtain ⟨η, hη, hηmax, hemp⟩ := AuditThin2.empirical (ι := ℕ) K hε
  refine ⟨η, hη, hηmax, ?_⟩
  filter_upwards [hemp, budget_mass, fund_bin_cap, eventually_ge_atTop (1 : ℝ)] with
    w h hmass hraw hw H n t r tk hmax U hU hbad
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  obtain ⟨hl, hfull, ho⟩ := labels_data w hw
  have hJ : (avoid H (small w) n).Nonempty := card_pos.mp (Nat.cast_pos.mp hU)
  have hn : 0 < n := by
    obtain ⟨j, hj⟩ := hJ
    exact Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp hj).1)
  have hP (p : ℕ) (hp : p ∈ medium w) : p.Prime ∧ (p : ℝ) ≤ w^2 := by
    have hb := (Mertens10.mem_primeBand hw₀.le (sq_nonneg w)).mp hp
    exact ⟨hb.1, hb.2.2⟩
  exact h (medium w) (primeCost w) (labels w) r (avoid H (small w) n) (hits H) (rate w) n
    hl hfull ho tk.order tk.length hn hmax tk.observation hP
    (fun _ ↦ Real.rpow_pos_of_pos hw₀ _) (fun _ hp ↦ (atom w hw hp).2.1) hmass
    (fun _ hp ↦ by simpa only [recip, one_div] using (atom w hw hp).2.2.1)
    (fun k _ ↦ hraw (primeCost w) k)
    (fun j _ p _ ↦ by simp only [hits]; split <;> norm_num) hJ hbad

/-- A bad signed mesh row is either already anomalous on its tiny core, or has
an affordable ticket on which the *same* random mask controls the bins, sees
the sparse defect, and fits the actual primorial-times-selected-primes period.
Both tolerances are fixed before the desired core comparison `B, ν` and before
the mesh, row, or mask. -/
theorem funded_anomaly (K : ℕ) (δ c₀ : ℝ) (hd : 0 < δ) (hc₀ : 0 < c₀) :
    ∃ ε > 0, ∃ η > 0, η ≤ 1/4 ∧ ∀ B ν : ℝ, 0 < ν → ∀ᶠ w : ℝ in atTop,
    ∀ (b N Y d e : ℕ) (a : ℤ),
      1 < b → 0 < N → w = base b N → 0 < d → 0 < e → d ≤ Y.sqrt → e ≤ Y.sqrt →
      let q := d.lcm e
      let t := level b Y.sqrt d e / N
      let n := size a Y q
      let U : ℝ := (avoid (slotHit a q) (small w) n).card
      t ≤ K → w^c₀ ≤ n → (∀ p ∈ small (w^2), ¬p ∣ q) →
      (Y : ℝ)*V (small w)*(clip w t+δ)/q < |disc (Z a Y (small (w^2))) ((Y : ℝ)*V (small (w^2))) q| →
      (n : ℝ) ≤ w^(K+1) ∧
      (ε*n*V (small w) < |U-n*V (small w)| ∨
       ∃ r, Ticket w n K t r ∧ 0 < U ∧ B*w^(-ν)*n ≤ U ∧
         w^(-((K+2 : ℕ) : ℝ)) ≤ CostMask.pr (medium w) (rate w ∘ primeCost w) (fun S ↦
           S ⊆ medium w ∧ BinsOK (medium w) S (primeCost w) r (rate w) η ∧
           (r.map (rate w)).prod*(ε*U/2) ≤ |SparseDefect (slotHit a q) w n r S| ∧
           ((primorial ⌊w⌋₊ * ∏ p ∈ S, p : ℕ) : ℝ) ≤ Real.exp (4*w))) := by
  obtain ⟨ε, hε, hrow⟩ := normalized_anomaly K δ c₀ hd hc₀
  obtain ⟨η, hη, hηmax, hfund⟩ := fund_ticket_signed K hε
  refine ⟨ε, hε, η, hη, hηmax, fun B ν hν ↦ ?_⟩
  filter_upwards [hrow B ν hν, hfund, eventually_ge_atTop (1 : ℝ)] with w hrow hfund hw
  intro b N Y d e a hb hN hbN hd he hdY heY q t n U ht hn hfree hbad
  obtain ⟨hmax, hcore | ⟨hU, hscale, r, tk, _, _, hfull⟩⟩ :=
    hrow b N Y d e a hb hN hbN hd he hdY heY ht hn hfree hbad
  · exact ⟨hmax, Or.inl hcore⟩
  refine ⟨hmax, Or.inr ⟨r, tk, hU, hscale, ?_⟩⟩
  have hsigned := hfund (slotHit a q) n t r tk hmax hU hfull.le
  refine hsigned.trans (ThinJoin16.pr_mono _ _ (fun p hp ↦ (atom w hw hp).1.le)
    (fun p hp ↦ (atom w hw hp).2.1) ?_)
  rintro S _ ⟨⟨hS, hbins, hdet⟩, hperiod⟩
  exact ⟨hS, hbins, hdet.abs, hperiod⟩

end
end Erdos970.SlotCost15
