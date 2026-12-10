import Submission.Proof.Supply126Gain

/-! # Absolute gain constants, Extraction's parameter schedule and defect masks -/
namespace Erdos970.Research.Supply126
open Finset Real Filter
open scoped Topology
noncomputable section

/-- A bank can be thinned to a prescribed small positive mass, at the cost
of at most one atom. No random thinning or independence. -/
theorem thin_recip (F : Finset ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (atom : ∀ p ∈ F, (p:ℝ)⁻¹ ≤ δ) (enough : ε ≤ recip F) :
    ∃ D ⊆ F, ε ≤ recip D ∧ recip D ≤ ε+δ := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,enough,by simp [recip]; linarith⟩
  | @insert p F hp ih =>
    by_cases h : ε ≤ recip F
    · obtain ⟨D,hD,h₁,h₂⟩ := ih (fun q hq => atom q (mem_insert_of_mem hq)) h
      exact ⟨D,hD.trans (subset_insert ..),h₁,h₂⟩
    · refine ⟨insert p F,Subset.rfl,enough,?_⟩
      rw [recip,sum_insert hp]; change (p:ℝ)⁻¹+recip F ≤ _
      linarith only [atom p (mem_insert_self ..),lt_of_not_ge h]

theorem reciprocal_split {S U : Finset ℕ} (h : S ⊆ U) : recip (U \ S) + recip S = recip U := sum_sdiff h

/-- Lower bounds for either marked bank multiply, they do not exponentiate
with `r`. In particular mass `1/2` in the target and `ε/2` in the defect
give coefficient `ε/2048`. -/
theorem mask_coefficient {Q P : Finset ℕ} {q₀ t₀ a : ℝ} (hq₀ : 0 ≤ q₀) (ht₀ : 0 ≤ t₀) (ha : 0 ≤ a)
    (hq : q₀ ≤ recip Q) (ht : t₀ ≤ recip P) : q₀*t₀*a/512 ≤ recip Q*recip P*(a/512) := by
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul hq ht ht₀ (hq₀.trans hq)) (div_nonneg ha (by norm_num : (0:ℝ)≤512))

/-- Unrestricted version of (3), with an absolute coefficient `1/1024`.
The masks and the defect variant use `extraction` directly. -/
theorem unrestricted {A M α B x : ℝ} {r : ℕ} (hA : 0<A) (hM : 0<M) (ha : 0<α)
    (hB : 40*(r:ℝ) ≤ log B) (hB₀ : 0<B) (hr : 1 ≤ r) (sep : α*B ≤ M) (hx : 0<x) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℝ in atTop, let L := log N; let ℓ := log L; let W := L^A
      let T := fullBank L M (2*M); let S := fullBank L α (α*B)
      ∀ H : ℝ, N^x ≤ sqrt H → let G := phiMass (combined T ∅ S T {1} r ⌊sqrt H/L^10⌋₊ (sqrt H) W)
        log H/2 - 10*ℓ + A*ℓ/1024 ≤ G ∧ G ≤ log H/2 + A*ℓ + C := by
  obtain ⟨C,hC,he⟩ := extraction (x:=x) (u:=0) hA hM ha hB hB₀ hr sep le_rfl hx
  refine ⟨C,hC,?_⟩
  filter_upwards [he,tendsto_log_atTop.eventually (target_bank hM),tendsto_log_atTop.eventually_ge_atTop 1] with N h hm hL
  dsimp only at h ⊢
  intro H hH
  let L := log N; let T := fullBank L M (2*M); let S := fullBank L α (α*B)
  have hgain := h H ∅ S T {1} hH (by simp) Subset.rfl Subset.rfl (Or.inl rfl) (by simp) (Or.inr (by change recip (S \ S) ≤ _; simp [recip])) (by norm_num [recip])
  have hcoeff := mask_coefficient (Q:=T) (P:={1}) (a:=A*log L) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1)
    (mul_nonneg hA.le (log_nonneg hL)) (by linarith only [hm.1] : 1/2 ≤ recip T) (by norm_num [recip])
  refine ⟨le_trans ?_ hgain.1,hgain.2⟩
  apply add_le_add le_rfl
  change A*log L/1024 ≤ recip T*recip {1}*(A*log L/512)
  linarith only [hcoeff]

/-- Choose the aperture *before* the orders and banks. This also applies
with coefficient `ε/2048` instead of `1/1024`. -/
theorem choose_aperture (K : ℝ) {c : ℝ} (hc : 0<c) :
    ∃ A : ℕ, 10 ≤ A ∧ 2*K+40 < c*A := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 10 ((2*K+40)/c))
  refine ⟨n,?_,?_⟩
  · exact_mod_cast ((le_max_left ..).trans_lt hn).le
  · simpa only [mul_comm c] using (div_lt_iff₀ hc).mp ((le_max_right ..).trans_lt hn)

/-- Parameter choices in (2) after fixing `A` large enough. -/
def signalLoss (A : ℝ) := 7*A+30
def order (A : ℝ) : ℕ := ⌈500*(signalLoss A+1)⌉₊
def lowerSlot (A : ℝ) := 20*(A+signalLoss A+10)
def span (A : ℝ) := exp (40*(order A:ℝ))

theorem scheduled {A M x : ℝ} (hA : 10 ≤ A) (hx : 0 < x)
    (hM : 10000*(lowerSlot A*span A+signalLoss A+order A+1) < M) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℝ in atTop, let L := log N; let ℓ := log L
      let T := fullBank L M (2*M); let S := fullBank L (lowerSlot A) (lowerSlot A*span A)
      ∀ H : ℝ, N^x ≤ sqrt H → let G := phiMass (combined T ∅ S T {1} (order A) ⌊sqrt H/L^10⌋₊ (sqrt H) (L^A))
        log H/2 - 10*ℓ + A*ℓ/1024 ≤ G ∧ G ≤ log H/2 + A*ℓ + C := by
  have hb : 0 < signalLoss A := by dsimp [signalLoss]; linarith only [hA]
  have hα : 0 < lowerSlot A := by dsimp [lowerSlot]; linarith only [hb,hA]
  have hs : 0 < span A := exp_pos _
  have hr : 1 ≤ order A := Nat.ceil_pos.mpr (by linarith only [hb])
  have hpr := mul_pos hα hs
  apply unrestricted (by linarith only [hA]) (by linarith only [hM,hpr,hb,Nat.cast_nonneg (α:=ℝ) (order A)]) hα
    (by simp [span]) hs hr (by linarith only [hM,hpr,hb,Nat.cast_nonneg (α:=ℝ) (order A)]) hx

end
end Erdos970.Research.Supply126
