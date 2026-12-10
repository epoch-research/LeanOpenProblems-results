import Submission.BSG773
import Submission.PeakEnergy773

/-! # Selecting two BSG pieces on the actual matched rows

If no lag occurs too often, we do not need a partition of an entire spectrum. We extract
just one polynomial-size BSG piece on the *observed* nodes of the first slot, restrict the
rows to that piece, and repeat on those very rows in the second slot. This never reselects
frequencies on a row.
-/

namespace Erdos773.ObservedBSG

open Finset
open scoped Pointwise

/-- Choose one actual row for every observed value, preserving a polynomial fraction under
a pointwise fiber bound. -/
theorem transversal {ι H : Type*} [DecidableEq ι] [DecidableEq H]
    (R : Finset ι) (l : ι → H) (K : ℕ)
    (hc : ∀ h ∈ R.image l, (R.filter fun r => l r = h).card ≤ K) :
    ∃ S ⊆ R, Set.InjOn l (S : Set ι) ∧ R.card ≤ K*S.card := by
  classical
  choose g hg using fun (h : ↥(R.image l)) => mem_image.mp h.property
  let e : ↥(R.image l) ↪ ι := ⟨g, fun h j he => Subtype.ext <| by
    simp only [← (hg h).2, ← (hg j).2, he]⟩
  refine ⟨univ.map e, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨h,_,rfl⟩ := mem_map.mp hr
    exact (hg h).1
  · intro x hx y hy hxy
    obtain ⟨h,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    have he : h = j := Subtype.ext <| (hg h).2.symm.trans (hxy.trans (hg j).2)
    rw [he]
  · simpa using R.card_le_mul_card_image K hc

section Cyclic
variable {P : ℕ} [NeZero P] {ι : Type*} [DecidableEq ι]

abbrev Node (p : ℕ) := ZMod p × ZMod p

/-- Uniform bounds after extracting a piece in one slot. -/
def nextK (k : ℕ) := 16*k^8
/-- Doubling constant from the one-slot extraction. -/
def doubling (k : ℕ) := 2^88*k^204

theorem le_nextK (k : ℕ) (hk : 0 < k) : k ≤ nextK k := by
  calc
    k = k^1 := by simp
    _ ≤ k^8 := Nat.pow_le_pow_right hk (by decide)
    _ ≤ _ := by simp only [nextK]; omega

theorem doubling_mono : Monotone doubling := by
  intro a b h
  dsimp [doubling]; gcongr

/-- The selected cyclic node host contains every surviving row, contains only actual
observed nodes, is a graph, and has explicitly bounded doubling. -/
structure Piece (v : ι → Node P) (R S : Finset ι) (Y : Finset (Node P)) (C : ℕ) : Prop where
  reaches : ∀ r ∈ S, v r ∈ Y
  used : Y ⊆ R.image v
  graph : Set.InjOn Prod.fst (Y : Set (Node P))
  small : (Y+Y).card ≤ C * Y.card

/-- Hereditary graph energy converted to a natural-number density budget. -/
theorem energy_budget (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (A : Finset (Node P)) (K L : ℕ) (hK : 0 < K) (hsize : P ≤ L * A.card)
    (hpk : ∀ p ∈ A, (P:ℝ) ≤ K * PeakEnergy773.peak f p.1 p.2) :
    A.card^3 ≤ (L*K^4)*A.addEnergy A := by
  have hp0 : (0:ℝ)<P := Nat.cast_pos.mpr (NeZero.pos P)
  have hk0 : (0:ℝ)<K := Nat.cast_pos.mpr hK
  have ha : 0 < A.card := by by_contra! hh; have := NeZero.pos P; rw [Nat.eq_zero_of_le_zero hh, Nat.mul_zero] at hsize; omega
  have h := PeakEnergy773.graph_energy f hf A (τ := 1/(K:ℝ)) (by positivity) (fun p hp => by
    rw [one_div_mul_eq_div, div_le_iff₀ hk0]; simpa [mul_comm] using hpk p hp)
  have h1 : (A.card:ℝ)^4 ≤ A.addEnergy A * ((P:ℝ)*(K:ℝ)^4) := by
    rw [div_le_iff₀ hp0, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hk0 4)] at h
    linarith only [h]
  have hL : (P:ℝ) ≤ (L:ℝ)*(A.card:ℝ) := by exact_mod_cast hsize
  have h2 : (A.card:ℝ)^3*(A.card:ℝ) ≤ (((L:ℝ)*(K:ℝ)^4)*(A.addEnergy A:ℝ))*(A.card:ℝ) := calc
    _ = (A.card:ℝ)^4 := by ring
    _ ≤ _ := h1
    _ ≤ (A.addEnergy A:ℝ) * (((L:ℝ)*(A.card:ℝ))*(K:ℝ)^4) := by gcongr
    _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_right h2 (Nat.cast_pos.mpr ha))

/-- Graph and row selection at one cyclic slot; all losses polynomial in `K`. -/
theorem single (R : Finset ι) (v : ι → Node P) (f : ZMod P → ℂ)
    (K : ℕ) (hk : 0 < K) (hd : P ≤ K * R.card) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hc : ∀ h, (R.filter (fun r => (v r).1 = h)).card ≤ K)
    (hp : ∀ r ∈ R, (P:ℝ) ≤ K * PeakEnergy773.peak f (v r).1 (v r).2) :
    ∃ S ⊆ R, ∃ Y, Piece v R S Y (doubling K) ∧ P ≤ nextK K * S.card ∧
      R.card ≤ (16*K^7)*S.card ∧ S.card = Y.card := by
  classical
  obtain ⟨T,hTR,hinj,ht⟩ := transversal R (fun r => (v r).1) K (fun h _ => hc h)
  let A := T.image v
  have hv : Set.InjOn v (T:Set ι) := fun _ hx _ hy he => hinj hx hy (congrArg Prod.fst he)
  have hA : A.card = T.card := card_image_of_injOn hv
  have hden : P ≤ K^2 * A.card := calc
    P ≤ K*R.card := hd
    _ ≤ K*(K*T.card) := Nat.mul_le_mul_left _ ht
    _ = _ := by rw [hA]; ring
  have hne : A.Nonempty := by
    apply card_pos.mp
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, Nat.mul_zero] at hden
    exact (NeZero.pos P).not_ge hden
  have he := energy_budget f hf A K (K^2) hk hden (fun p h => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact hp r (hTR hr))
  rw [← pow_add] at he
  obtain ⟨Y,hY,hsize,_,hplus⟩ := BSG.exists_small_doubling A (K^6) (by positivity) hne he
  let S := T.filter (fun r => v r ∈ Y)
  have hST : S ⊆ T := filter_subset _ _
  have hSY : S.image v = Y := by
    ext p; constructor
    · intro h; obtain ⟨r,hr,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hr).2
    · intro h; obtain ⟨r,hr,rfl⟩ := mem_image.mp (hY h); exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,h⟩,rfl⟩
  have hs : Y.card = S.card := hSY ▸ card_image_of_injOn (hv.mono hST)
  have hR : R.card ≤ (16*K^7)*S.card := calc
    _ ≤ _ := ht
    _ ≤ K*((16*K^6)*Y.card) := Nat.mul_le_mul_left K (hA ▸ hsize)
    _ = _ := by rw [hs]; ring
  refine ⟨S,hST.trans hTR,Y,⟨fun r hr => (mem_filter.mp hr).2, hY.trans (image_subset_image hTR), ?_, ?_⟩, ?_, hR, hs.symm⟩
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hY hx)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (hY hy)
    exact congrArg v (hinj ha hb hxy)
  · simpa only [doubling, ← pow_mul] using hplus
  · exact hd.trans <| (Nat.mul_le_mul_left K hR).trans_eq (by dsimp [nextK]; ring)

/-- Two independent hosts found on the same actual rows. Note that no energy or doubling
of a union of the two hosts is required. -/
theorem paired (R : Finset ι) (v₁ v₂ : ι → Node P) (f₁ f₂ : ZMod P → ℂ)
    (K : ℕ) (hk : 0 < K) (hd : P ≤ K * R.card)
    (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hf₂ : ∀ x, ‖f₂ x‖ ≤ 1)
    (hc₁ : ∀ h, (R.filter (fun r => (v₁ r).1 = h)).card ≤ K)
    (hc₂ : ∀ h, (R.filter (fun r => (v₂ r).1 = h)).card ≤ K)
    (hp₁ : ∀ r ∈ R, (P:ℝ) ≤ K * PeakEnergy773.peak f₁ (v₁ r).1 (v₁ r).2)
    (hp₂ : ∀ r ∈ R, (P:ℝ) ≤ K * PeakEnergy773.peak f₂ (v₂ r).1 (v₂ r).2) :
    ∃ S ⊆ R, ∃ Y₁ Y₂, Piece v₁ R S Y₁ (doubling K) ∧
      Piece v₂ R S Y₂ (doubling (nextK K)) ∧ P ≤ nextK (nextK K) * S.card ∧
      R.card ≤ ((16*K^7) * (16*(nextK K)^7))*S.card := by
  obtain ⟨T,hTR,Y₁,h₁,ht,hRt,_⟩ := single R v₁ f₁ K hk hd hf₁ hc₁ hp₁
  have hk' := le_nextK K hk
  obtain ⟨S,hST,Y₂,h₂,hs,hTs,_⟩ := single T v₂ f₂ (nextK K) (hk.trans_le hk') ht hf₂
    (fun h => ((card_le_card (filter_subset_filter _ hTR)).trans (hc₂ h)).trans hk')
    (fun r hr => (hp₂ r (hTR hr)).trans <| mul_le_mul_of_nonneg_right (by exact_mod_cast hk') (norm_nonneg _))
  exact ⟨S,hST.trans hTR,Y₁,Y₂,⟨fun r hr => h₁.reaches r (hST hr), h₁.used,h₁.graph,h₁.small⟩,
    ⟨h₂.reaches,h₂.used.trans (image_subset_image hTR),h₂.graph,h₂.small⟩,hs,
    hRt.trans ((Nat.mul_le_mul_left _ hTs).trans_eq (mul_assoc ..).symm)⟩

end Cyclic
end Erdos773.ObservedBSG
