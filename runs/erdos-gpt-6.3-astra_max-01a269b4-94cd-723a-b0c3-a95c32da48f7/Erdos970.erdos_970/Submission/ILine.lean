import Submission.ILineSlope

/-!
# From popular lines to a short list of centres

Process each certificate separately. While many points remain, popularity gives
a line containing at least `X/J^11` of them. Charge the new centre to those
points and remove them. Both the centre counts and the exceptional sets can
then be combined by union bounds, even if certificates overlap.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Inc
open Zip Real Finset

variable {X J P H : ℝ} {a : ℤ} {B : Finset ℕ} {D : Finset (ℕ × ℕ)}

/-- Above the stopping threshold, the popular line is large enough for `Line`. -/
private lemma rich_line (hp : Popular) (hl : Line) (hJ : 10 ≤ J) (hX : J^100 ≤ X)
    (hH : 1 ≤ H) (hHJ : H ≤ J) (hP : 1000*H^6*log X ≤ P)
    (hD : (D.card:ℝ) ≤ P*H) (hB : B ⊆ seg X)
    (hhits : ∀ d ∈ B, P/H ≤ ((certHits P D (shift a d)).card:ℝ))
    (hN : X/J^4 < B.card) :
    ∃ L : Finset ℕ, L ⊆ B ∧ X/J^11 ≤ L.card ∧
      ∃ c : Centre, sizeOK X J c ∧ ∀ d ∈ L, aligns a c d := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hX2 : 2 ≤ X := by
    calc
      2 ≤ J^1 := by rw [pow_one]; linarith
      _ ≤ X := (pow_le_pow_right₀ hJ1 (by decide : 1 ≤ 100)).trans hX
  have hscale : 10*H^6 ≤ J^7 := by
    rw [pow_succ' J 6]
    exact mul_le_mul hJ (pow_le_pow_left₀ hH0 hHJ 6) (by positivity) hJ0.le
  have hpop : 10*H^6 ≤ B.card := by
    refine hscale.trans (le_trans ?_ hN.le)
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact (pow_le_pow_right₀ hJ1 (by decide : 7 + 4 ≤ 100)).trans hX
  obtain ⟨i, _, j, _, hij, hsize⟩ := hp X P H hX2 hH hP a B hB hpop D hD hhits
  let L := B.filter fun d ↦ delta a i j d = 0
  have hL : L ⊆ B := filter_subset _ _
  have hline : X/J^11 ≤ L.card := by
    calc
      X/J^11 = X/J^4/J^7 := by rw [div_div, ← pow_add]
      _ ≤ (L.card:ℝ) := by
        rw [div_le_iff₀ (by positivity), mul_comm]
        refine (hN.le.trans hsize).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
        exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 10) (by positivity)).trans hscale
  exact ⟨L, hL, hline, hl X J hJ hX a L (hL.trans hB) hline i j hij
    (fun _ hd ↦ (mem_filter.mp hd).2)⟩

/-- Greedy deletion for one certificate. Keep the cost per centre on the left
so that the inductive bound adds directly to the size of the deleted line. -/
private lemma cover_one (hp : Popular) (hl : Line) (hJ : 10 ≤ J) (hX : J^100 ≤ X)
    (hH : 1 ≤ H) (hHJ : H ≤ J) (hP : 1000*H^6*log X ≤ P)
    (hD : (D.card:ℝ) ≤ P*H) (hB : B ⊆ seg X)
    (hhits : ∀ d ∈ B, P/H ≤ ((certHits P D (shift a d)).card:ℝ)) :
    ∃ G : Finset Centre, (G.card:ℝ) * (X/J^11) ≤ B.card ∧
      (∀ c ∈ G, sizeOK X J c) ∧
      ((B.filter (fun d ↦ ¬ covered a G d)).card:ℝ) ≤ X/J^4 := by
  have hJ0 : 0 < J := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hcost : 0 < X/J^11 := by positivity
  induction B using Finset.strongInductionOn with | _ B ih
  by_cases hN : (B.card:ℝ) ≤ X/J^4
  · exact ⟨∅, by simp, by simp, (Nat.cast_le.mpr (card_filter_le _ _)).trans hN⟩
  obtain ⟨L, hL, hLN, c, hc, ha⟩ :=
    rich_line hp hl hJ hX hH hHJ hP hD hB hhits (not_le.mp hN)
  have hne : L.Nonempty := card_pos.mp (Nat.cast_pos.mp (hcost.trans_le hLN))
  obtain ⟨G, hG, hs, hu⟩ := ih (B \ L) (sdiff_ssubset hL hne)
    (sdiff_subset.trans hB) (fun d hd ↦ hhits d (sdiff_subset hd))
  refine ⟨insert c G, ?_, (forall_mem_insert _ _ _).mpr ⟨hc, hs⟩, ?_⟩
  · calc
      _ ≤ ((G.card:ℝ) + 1) * (X/J^11) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_insert_le c G) hcost.le
      _ = (G.card:ℝ) * (X/J^11) + X/J^11 := by rw [add_mul, one_mul]
      _ ≤ ((B \ L).card:ℝ) + L.card := add_le_add hG hLN
      _ = B.card := by exact_mod_cast card_sdiff_add_card_eq_card hL
  · -- A point missed by the enlarged cover was not on the deleted line.
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans hu
    intro d hd
    obtain ⟨hdB, hmiss⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hdB, ?_⟩, ?_⟩
    · exact fun hdL ↦ hmiss ⟨c, mem_insert_self _ _, ha d hdL⟩
    · rintro ⟨e, he, halign⟩
      exact hmiss ⟨e, mem_insert_of_mem he, halign⟩

/-- A union bound with a real-valued uniform upper estimate. -/
private lemma card_union_le_real {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) {C : ℝ} (h : ∀ i ∈ s, ((f i).card:ℝ) ≤ C) :
    ((s.biUnion f).card:ℝ) ≤ (s.card:ℝ)*C := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ s, C := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Combine the lists for all certificates. Each contributes at most `J^11`
centres and at most `X/J^4` uncovered points. -/
theorem alignment (hp : Popular) (hl : Line) : Alignment := by
  intro X J P H hJ hX hH hHJ hP a B hB F hF hD hcert
  have hJ0 : 0 < J := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  let S (D : Finset (ℕ × ℕ)) := B.filter fun d ↦ P/H ≤ ((certHits P D (shift a d)).card:ℝ)
  have hcover (D) (hd : D ∈ F) :
      ∃ G : Finset Centre, (G.card:ℝ) ≤ J^11 ∧ (∀ c ∈ G, sizeOK X J c) ∧
        (((S D).filter (fun d ↦ ¬ covered a G d)).card:ℝ) ≤ X/J^4 := by
    have hS : S D ⊆ seg X := (filter_subset _ _).trans hB
    obtain ⟨G, hG, hs, hu⟩ := cover_one hp hl hJ hX hH hHJ hP (hD D hd) hS
      (a := a) (fun _ h ↦ (mem_filter.mp h).2)
    refine ⟨G, ?_, hs, hu⟩
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < X/J^11)).mp
    rw [mul_div_cancel₀ X (by positivity : J^11 ≠ 0)]
    refine hG.trans ((Nat.cast_le.mpr (card_le_card hS)).trans ?_)
    rw [ColAux.card_seg]
    exact Nat.floor_le hX0.le
  choose! G hcard hsize hmiss using hcover
  refine ⟨F.biUnion G, ?_, ?_, ?_⟩
  · refine (card_union_le_real F G hcard).trans ?_
    rw [pow_succ' J 11]
    exact mul_le_mul_of_nonneg_right hF (by positivity)
  · intro c hc
    obtain ⟨D, hd, hcD⟩ := mem_biUnion.mp hc
    exact hsize D hd c hcD
  · let E (D) := (S D).filter fun d ↦ ¬ covered a (G D) d
    have hsub : B.filter (fun d ↦ ¬ covered a (F.biUnion G) d) ⊆ F.biUnion E := by
      intro d hd
      obtain ⟨hdB, hnc⟩ := mem_filter.mp hd
      obtain ⟨D, hdF, hhit⟩ := hcert d hdB
      refine mem_biUnion.mpr ⟨D, hdF, mem_filter.mpr ⟨mem_filter.mpr ⟨hdB, hhit⟩, ?_⟩⟩
      rintro ⟨c, hc, ha⟩
      exact hnc ⟨c, mem_biUnion.mpr ⟨D, hdF, hc⟩, ha⟩
    calc
      _ ≤ ((F.biUnion E).card:ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ (F.card:ℝ)*(X/J^4) := card_union_le_real F E hmiss
      _ ≤ J*(X/J^4) := mul_le_mul_of_nonneg_right hF (by positivity)
      _ = X/J^3 := by field_simp

end E970.Inc
