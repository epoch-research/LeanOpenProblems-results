import Submission.E713.MildRegular
import Submission.E713.MildBound

/-! # Records and an all-orders polylogarithmic bound -/
namespace E713.MildProof
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- Positive-order normalization, with the standard zero value at `n = 0`. -/
def ratio (g : ℕ → ℕ) (n : ℕ) : ℝ := g n / ((n : ℝ) * Real.sqrt n)

/-- Pick a positive maximum-ratio order in `[1,N]`. The division-free part of
the conclusion also covers `i = 0`, as needed for sampling the empty set. -/
theorem select_record (g : ℕ → ℕ) (g0 : g 0 = 0) {N : ℕ} (hN : 0 < N) :
    ∃ n, 0 < n ∧ n ≤ N ∧ ratio g N ≤ ratio g n ∧
      ∀ i ≤ n, g i ^ 2 * n^3 ≤ g n ^ 2 * i^3 := by
  obtain ⟨n,hn,hm⟩ := exists_max_image (Icc 1 N) (ratio g) (nonempty_Icc.mpr hN)
  obtain ⟨hn,hnN⟩ := mem_Icc.mp hn
  refine ⟨n,hn,hnN,hm _ (mem_Icc.mpr ⟨hN,le_rfl⟩),?_⟩
  intro i hi; rcases Nat.eq_zero_or_pos i with rfl | hip
  · simp [g0]
  have h := hm i (mem_Icc.mpr ⟨hip,hi.trans hnN⟩)
  have hc := (div_le_div_iff₀ (by positivity : 0 < (i : ℝ)*Real.sqrt i)
    (by positivity : 0 < (n : ℝ)*Real.sqrt n)).mp h
  have hs := pow_le_pow_left₀ (by positivity) hc 2
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  exact_mod_cast (show (g i : ℝ)^2 * (n : ℝ)^3 ≤ (g n : ℝ)^2 * (i : ℝ)^3 by nlinarith only [hs])

lemma extremal_zero {W : Type*} (F : SimpleGraph W) : extremalNumber 0 F = 0 := by
  apply Nat.eq_zero_of_le_zero; rw [← Fintype.card_fin 0, extremalNumber_le_iff]
  intro G _ _; simpa using (card_edgeFinset_le_card_choose_two (G := G))

lemma extremizer_pos {W : Type*} (F : SimpleGraph W) {n : ℕ} (hp : 0 < extremalNumber n F) :
    ∃ G : SimpleGraph (Fin n), F.Free G ∧ G.edgeFinset.card = extremalNumber n F := by
  have h : extremalNumber n F - 1 < extremalNumber (Fintype.card (Fin n)) F := by rw [Fintype.card_fin]; omega
  obtain ⟨G,inst,hf,hlo⟩ := (lt_extremalNumber_iff ..).mp h
  have hhi := card_edgeFinset_le_extremalNumber hf
  rw [Fintype.card_fin] at hhi
  refine ⟨G,hf,?_⟩
  convert! (show G.edgeFinset.card = extremalNumber n F by omega)

lemma bound_at_record {n : ℕ} (hn : 0 < n)
    (hrec : ∀ i ≤ n, extremalNumber i J ^ 2 * n^3 ≤ extremalNumber n J ^ 2 * i^3) :
    (extremalNumber n J : ℝ) ≤ 32000000*(levels (n^2) : ℝ)^3*((n : ℝ)*Real.sqrt n) := by
  rcases Nat.eq_zero_or_pos (extremalNumber n J) with hz | hp
  · rw [hz,Nat.cast_zero]; positivity
  obtain ⟨G,hf,hE⟩ := extremizer_pos J hp
  obtain ⟨s,t,D,hdis,hcut,hreg,dx,dy⟩ := regular_cut hf (Fintype.card_fin n) hE hp hrec
  have free : freeRel (cutRel G s t) := MixedLink.free_cut hf hdis ∅ ∅ ⊥
  have hx : Fintype.card s ≤ n := by simpa using card_le_univ s
  have hy : Fintype.card t ≤ n := by simpa using card_le_univ t
  have h := regular_bound (cutRel G s t) free hn hx hy dx dy hreg
  have hc : (extremalNumber n J : ℝ) ≤ 4*edges (cutRel G s t) := by exact_mod_cast hcut
  nlinarith only [h,hc]

/-- All-orders quantitative form of §2, before the logarithm is absorbed. -/
theorem polylog_bound (N : ℕ) : (extremalNumber N J : ℝ) ≤
    32000000*(levels (N^2) : ℝ)^3*((N : ℝ)*Real.sqrt N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [extremal_zero]
  let g := fun n ↦ extremalNumber n J
  obtain ⟨n,hn,hnN,hcmp,hrec⟩ := select_record g (extremal_zero _) hN
  have hb := bound_at_record hn hrec
  have hd : ratio g n ≤ 32000000*(levels (n^2) : ℝ)^3 := (div_le_iff₀ (by positivity)).mpr hb
  have hB : levels (n^2) ≤ levels (N^2) := Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_left hnN _))
  apply (div_le_iff₀ (by positivity)).mp
  apply (hcmp.trans hd).trans; gcongr

end
end E713.MildProof
