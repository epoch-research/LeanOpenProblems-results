import Submission.RegularDensity
import Submission.RegularPrune
import Submission.RegularScale

/-! Jiang–Seiver reduction from arbitrary finite graphs to almost-regular induced subgraphs. -/
namespace TurEx
open SimpleGraph Finset

namespace Regular

/-- The two pruning operations at a density maximizer give a degree parameter `d`
which simultaneously exceeds the absolute and power-law thresholds. -/
lemma regular_set (x : ℝ) (hx : 0 < x) {k : ℕ} (hk : 0 < k)
    (scale : ∀ n : ℝ, 0 ≤ n → (k : ℝ) * (3*n/k)^(1+x) ≤ n^(1+x)/4)
    (D : ℕ) (C : ℝ) (hC : 0 < C) {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (he : 8*((D : ℝ)+C+1) * (Fintype.card W : ℝ)^(1+x) < G.edgeFinset.card) :
    ∃ (t : Finset W) (d : ℕ), t.Nonempty ∧ D ≤ d ∧ C*(t.card : ℝ)^x < d ∧
      ∀ v ∈ t, d ≤ degIn G t v ∧ degIn G t v ≤ 8*k*d := by
  classical
  have hL : 0 < 8*((D : ℝ)+C+1) := by positivity
  obtain ⟨s, r, hs, hLr, hfull, bound⟩ := maximizer G hL he
  have hr := hL.trans hLr
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let u := r * (s.card : ℝ)^x
  have hu : 0 < u := mul_pos hr (Real.rpow_pos_of_pos hn _)
  have havg : mass G s s = (s.card : ℝ) * u := by
    rw [hfull, Real.rpow_add hn, Real.rpow_one]; dsimp only [u]; ring
  obtain ⟨l, hls, hmass, hmax⟩ := drop_high G hx hr.le hu hk scale s havg hfull bound
  have hprune : (u/4) * l.card < mass G l l := calc
    _ ≤ (u/4) * s.card := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hls) (by positivity)
    _ < mass G s s / 2 := by rw [havg]; nlinarith only [mul_pos hn hu]
    _ ≤ _ := hmass
  obtain ⟨t, htl, ht, hpr⟩ := prune G l hprune
  obtain ⟨v₀, hv₀, hmin⟩ := t.exists_min_image (degIn G t) ht
  let d := degIn G t v₀
  have hud : u ≤ 8*(d : ℝ) := by dsimp only [d]; linarith only [hpr v₀ hv₀]
  have h1 : 1 ≤ (s.card : ℝ)^x := Real.one_le_rpow (by exact_mod_cast hs.card_pos) hx.le
  have hD : 8*(D : ℝ) < u := calc
    _ < r := by linarith only [hLr, hC]
    _ ≤ _ := le_mul_of_one_le_right hr.le h1
  have hCs : (8*C) * (s.card : ℝ)^x < u :=
    mul_lt_mul_of_pos_right (by linarith only [hLr, Nat.cast_nonneg (α := ℝ) D])
      (Real.rpow_pos_of_pos hn _)
  have hts := htl.trans hls
  refine ⟨t, d, ht, ?_, ?_, fun v hv ↦ ⟨hmin v hv, ?_⟩⟩
  · exact_mod_cast (show (D : ℝ) ≤ d by linarith only [hD, hud])
  · have hpow : (t.card : ℝ)^x ≤ (s.card : ℝ)^x := Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast card_le_card hts) hx.le
    exact (mul_le_mul_of_nonneg_left hpow hC.le).trans_lt (by linarith only [hCs, hud])
  · have hdeg : (degIn G t v : ℝ) ≤ (k : ℝ)*u :=
      (Nat.cast_le.mpr (degIn_mono G hts v)).trans (hmax v (htl hv))
    exact_mod_cast calc (degIn G t v : ℝ) ≤ (k : ℝ)*u := hdeg
                        _ ≤ (k : ℝ)*(8*d) := mul_le_mul_of_nonneg_left hud (Nat.cast_nonneg _)
                        _ = 8*(k : ℝ)*d := by ring

/-- An occurrence restricts to an induced subgraph exactly when all its
vertices lie in the inducing set. Forgetting that range condition promotes it. -/
lemma occ_induce_iff (P : Pat) {W : Type} (G : SimpleGraph W) (s : Set W) :
    P.Occ (G.induce s) ↔ ∃ f : P.V ↪ W, (∀ v, f v ∈ s) ∧
      ∀ e, G.Adj (f (P.left e)) (f (P.right e)) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.trans (.subtype (· ∈ s)), fun v ↦ (f v).property, hf⟩
  · rintro ⟨f, hs, hf⟩
    exact ⟨⟨fun v ↦ ⟨f v, hs v⟩, fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩, hf⟩

end Regular

/-- An upper bound on all sufficiently dense almost-regular graphs gives the
ordinary extremal upper bound at every excess exponent strictly between zero and one. -/
theorem regular_upper (P : Pat) (x : ℝ) (hx : 0<x) (hx' : x<1)
    (H : ∀ K : ℕ, 0<K → ∃ D : ℕ, ∃ C : ℝ, 0<C ∧
      ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
        D ≤ d → Degrees G d K → C*(Fintype.card W : ℝ)^x < (d : ℝ) → P.Occ G) : P.Upper x := by
  classical
  obtain ⟨k, hk, scale⟩ := Regular.exists_scale x hx hx'
  obtain ⟨D, C, hC, hforce⟩ := H (8*k) (by positivity)
  refine ⟨8*((D : ℝ)+C+1), by positivity, ?_⟩
  intro W instW G instG he
  obtain ⟨t, d, ht, hD, hC', hdeg⟩ := Regular.regular_set x hx hk scale D C hC G he
  let _ : Nonempty ↥t := ht.to_subtype
  have hd : Degrees (G.induce (t : Set W)) d (8*k) := by
    intro v
    rw [Regular.degree_induced G t v]
    exact hdeg v v.property
  have hocc := hforce ↥t (G.induce (t : Set W)) d hD hd (by simpa only [Fintype.card_coe] using hC')
  obtain ⟨f, _, hf⟩ := (Regular.occ_induce_iff P G (t : Set W)).mp hocc
  exact ⟨f, hf⟩

end TurEx
