import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Deterministic repeated hitting sets

Choose a point of maximum incidence with the unhit lists. Double counting
shows that each choice hits at least the prescribed density of the remaining
lists. Repeat the same covering procedure after discarding all forbidden
vertices and all previous choices.
-/

namespace Erdos184.Pool

variable {V I : Type*} [DecidableEq V]

private theorem exists_hits_fraction (s : Finset V) (hs : s.Nonempty)
    (J : Finset I) (L : I → Finset V) {q : ℝ}
    (hL : ∀ i ∈ J, L i ⊆ s) (hmin : ∀ i ∈ J, q * (s.card : ℝ) ≤ ((L i).card : ℝ)) :
    ∃ x ∈ s, q * (J.card : ℝ) ≤ ((J.filter (fun i ↦ x ∈ L i)).card : ℝ) := by
  let h (x : V) := (J.filter (fun i ↦ x ∈ L i)).card
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s h hs
  have htotal : ∑ i ∈ J, (L i).card = ∑ v ∈ s, h v := by
    have he (i : I) (hi : i ∈ J) : L i = s.filter (fun v ↦ v ∈ L i) := by
      ext v
      exact ⟨fun hv ↦ Finset.mem_filter.mpr ⟨hL i hi hv, hv⟩, fun hv ↦ (Finset.mem_filter.mp hv).2⟩
    calc
      _ = ∑ i ∈ J, (s.filter (fun v ↦ v ∈ L i)).card := Finset.sum_congr rfl fun i hi ↦ by rw [← he i hi]
      _ = _ := by simp only [h, Finset.card_filter]; exact Finset.sum_comm
  have htotal' : ∑ i ∈ J, ((L i).card : ℝ) = ∑ v ∈ s, (h v : ℝ) := by exact_mod_cast htotal
  have hbound : q * (J.card : ℝ) * (s.card : ℝ) ≤ (h x : ℝ) * (s.card : ℝ) := by
    calc
      _ = ∑ _i ∈ J, q * (s.card : ℝ) := by simp [nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ J, ((L i).card : ℝ) := Finset.sum_le_sum hmin
      _ = ∑ v ∈ s, (h v : ℝ) := htotal'
      _ ≤ ∑ _v ∈ s, (h x : ℝ) := Finset.sum_le_sum fun v hv ↦ by exact_mod_cast hmax v hv
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  exact ⟨x, hx, le_of_mul_le_mul_right hbound (by exact_mod_cast hs.card_pos)⟩

open scoped Classical in
private theorem exists_partial_hitting (s : Finset V) (hs : s.Nonempty)
    (L : I → Finset V) {q : ℝ} (hq' : q ≤ 1) (t : ℕ) (J : Finset I)
    (hL : ∀ i ∈ J, L i ⊆ s) (hmin : ∀ i ∈ J, q * (s.card : ℝ) ≤ ((L i).card : ℝ)) :
    ∃ P ⊆ s, P.card ≤ t ∧ ((J.filter (fun i ↦ Disjoint P (L i))).card : ℝ) ≤
      (1 - q) ^ t * (J.card : ℝ) := by
  induction t generalizing J with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ t ih =>
    obtain ⟨x, hx, hxc⟩ := exists_hits_fraction s hs J L hL hmin
    let J' := J.filter (fun i ↦ x ∉ L i)
    have hsub : J' ⊆ J := Finset.filter_subset _ _
    obtain ⟨P, hP, hPt, hPc⟩ := ih J' (fun i hi ↦ hL i (hsub hi)) (fun i hi ↦ hmin i (hsub hi))
    have hJ : (J'.card : ℝ) + ((J.filter (fun i ↦ x ∈ L i)).card : ℝ) = J.card := by
      rw [← Nat.cast_add, add_comm, Finset.card_filter_add_card_filter_not]
    have hshrink : (J'.card : ℝ) ≤ (1 - q) * (J.card : ℝ) := by linarith only [hJ, hxc]
    have he : J.filter (fun i ↦ Disjoint (insert x P) (L i)) =
        J'.filter (fun i ↦ Disjoint P (L i)) := by
      ext i
      simp only [J', Finset.mem_filter, Finset.disjoint_insert_left]
      tauto
    refine ⟨insert x P, Finset.insert_subset_iff.mpr ⟨hx, hP⟩,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hPt), ?_⟩
    rw [he, pow_succ, mul_assoc]
    exact hPc.trans (mul_le_mul_of_nonneg_left hshrink (pow_nonneg (sub_nonneg.mpr hq') _))

/-- A deterministic hitting set of size at most `t`. Each list has density
at least `q` in the universe, and `t` geometric decreases suffice to hit
all lists. -/
theorem exists_hitting_set (s : Finset V) (hs : s.Nonempty) (J : Finset I) (L : I → Finset V)
    {q : ℝ} (hq' : q ≤ 1) {t : ℕ}
    (hL : ∀ i ∈ J, L i ⊆ s) (hmin : ∀ i ∈ J, q * (s.card : ℝ) ≤ ((L i).card : ℝ))
    (hdecay : (1 - q) ^ t * (J.card : ℝ) < 1) :
    ∃ P ⊆ s, P.card ≤ t ∧ ∀ i ∈ J, ((L i) ∩ P).Nonempty := by
  classical
  obtain ⟨P, hP, hPt, hmiss⟩ := exists_partial_hitting s hs L hq' t J hL hmin
  refine ⟨P, hP, hPt, fun i hi ↦ ?_⟩
  by_contra h
  have hdisj : Disjoint P (L i) := (Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.not_nonempty_iff_eq_empty.mp h)).symm
  have hmem : i ∈ J.filter (fun i ↦ Disjoint P (L i)) := Finset.mem_filter.mpr ⟨hi, hdisj⟩
  have hc : 1 ≤ ((J.filter (fun i ↦ Disjoint P (L i))).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i, hmem⟩)
  exact (not_le_of_gt (hmiss.trans_lt hdecay)) hc

/-- Produce `r` hits per list, avoiding a forbidden set `F`. Each of the `r`
passes uses at most `t` vertices. The room hypothesis pays for all previous
passes and leaves at least `m` candidates at every pass. -/
theorem exists_multihitting_avoiding (s : Finset V) (J : Finset I) (L : I → Finset V)
    (F : Finset V) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {r t m : ℕ} (hm : 0 < m)
    (hL : ∀ i ∈ J, L i ⊆ s) (hdens : q * (s.card : ℝ) ≤ (m : ℝ))
    (hdecay : (1 - q) ^ t * (J.card : ℝ) < 1)
    (hroom : ∀ i ∈ J, r * t + m ≤ ((L i) \ F).card) :
    ∃ P ⊆ s \ F, P.card ≤ r * t ∧ ∀ i ∈ J, r ≤ ((L i) ∩ P).card := by
  classical
  by_cases hne : J.Nonempty
  swap
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  induction r with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ r ih =>
    have hroom' : ∀ i ∈ J, r * t + m ≤ ((L i) \ F).card := by
      intro i hi
      have h := hroom i hi
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨P, hP, hPt, hPhit⟩ := ih hroom'
    let S := (s \ F) \ P
    let L' (i : I) := ((L i) \ F) \ P
    have hL' : ∀ i ∈ J, L' i ⊆ S := by
      intro i hi v hv
      simp only [L', Finset.mem_sdiff] at hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hL i hi hv.1.1, hv.1.2⟩, hv.2⟩
    have hsize (i : I) (hi : i ∈ J) : m ≤ (L' i).card := by
      have h := hroom' i hi
      have hb := Finset.card_le_card_sdiff_add_card (s := (L i) \ F) (t := P)
      change ((L i) \ F).card ≤ (L' i).card + P.card at hb
      omega
    obtain ⟨i, hi⟩ := hne
    have hSn : S.Nonempty := (Finset.card_pos.mp (hm.trans_le (hsize i hi))).mono (hL' i hi)
    have hSs : S ⊆ s := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hmin (i : I) (hi : i ∈ J) : q * (S.card : ℝ) ≤ ((L' i).card : ℝ) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hSs) hq).trans
        (hdens.trans (by exact_mod_cast hsize i hi))
    obtain ⟨Q, hQ, hQt, hQhit⟩ := exists_hitting_set S hSn J L' hq' hL' hmin hdecay
    have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun _ hp hqv ↦ (Finset.mem_sdiff.mp (hQ hqv)).2 hp
    refine ⟨P ∪ Q, Finset.union_subset hP (hQ.trans Finset.sdiff_subset), ?_, fun i hi ↦ ?_⟩
    · rw [Finset.card_union_of_disjoint hPQ, Nat.succ_mul]
      exact Nat.add_le_add hPt hQt
    · have he : L i ∩ (P ∪ Q) = (L i ∩ P) ∪ (L i ∩ Q) := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      have hdisj : Disjoint (L i ∩ P) (L i ∩ Q) := hPQ.mono Finset.inter_subset_right Finset.inter_subset_right
      have hQn : (L i ∩ Q).Nonempty := (hQhit i hi).mono (Finset.inter_subset_inter
        (Finset.sdiff_subset.trans Finset.sdiff_subset) Finset.Subset.rfl)
      rw [he, Finset.card_union_of_disjoint hdisj]
      exact Nat.add_le_add (hPhit i hi) hQn.card_pos

/-- Top up both disjoint seeds while keeping them disjoint. The final
combined size is at most the size of the seeds plus `2*r*t`. -/
theorem exists_disjoint_topups {s A B : Finset V} (hA : A ⊆ s) (hB : B ⊆ s)
    (hAB : Disjoint A B) (J : Finset I) (L : I → Finset V)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {r t m : ℕ} (hm : 0 < m)
    (hL : ∀ i ∈ J, L i ⊆ s) (hdens : q * (s.card : ℝ) ≤ (m : ℝ))
    (hdecay : (1 - q) ^ t * (J.card : ℝ) < 1)
    (hroom : ∀ i ∈ J, A.card + B.card + 2 * (r * t) + m ≤ (L i).card) :
    ∃ W₀ W₁ : Finset V, A ⊆ W₀ ∧ B ⊆ W₁ ∧ W₀ ⊆ s ∧ W₁ ⊆ s ∧ Disjoint W₀ W₁ ∧
      W₀.card + W₁.card ≤ A.card + B.card + 2 * (r * t) ∧
      ∀ i ∈ J, r ≤ ((L i) ∩ W₀).card ∧ r ≤ ((L i) ∩ W₁).card := by
  let F := A ∪ B
  have hFc : F.card = A.card + B.card := Finset.card_union_of_disjoint hAB
  have hroom₀ (i : I) (hi : i ∈ J) : r * t + m ≤ ((L i) \ F).card := by
    have h := hroom i hi
    have hb := Finset.card_le_card_sdiff_add_card (s := L i) (t := F)
    omega
  obtain ⟨P, hP, hPc, hPhit⟩ := exists_multihitting_avoiding s J L F hq hq' hm hL hdens hdecay hroom₀
  let F' := F ∪ P
  have hdFP : Disjoint F P := Finset.disjoint_left.mpr fun _ hf hp ↦ (Finset.mem_sdiff.mp (hP hp)).2 hf
  have hF'c : F'.card = A.card + B.card + P.card := (Finset.card_union_of_disjoint hdFP).trans (by rw [hFc])
  have hroom₁ (i : I) (hi : i ∈ J) : r * t + m ≤ ((L i) \ F').card := by
    have h := hroom i hi
    have hb := Finset.card_le_card_sdiff_add_card (s := L i) (t := F')
    omega
  obtain ⟨Q, hQ, hQc, hQhit⟩ := exists_multihitting_avoiding s J L F' hq hq' hm hL hdens hdecay hroom₁
  have hAF : A ⊆ F := Finset.subset_union_left
  have hBF : B ⊆ F := Finset.subset_union_right
  have hAP : Disjoint A P := hdFP.mono_left hAF
  have hBP : Disjoint B P := hdFP.mono_left hBF
  have hdFQ : Disjoint F' Q := Finset.disjoint_left.mpr fun _ hf hqv ↦ (Finset.mem_sdiff.mp (hQ hqv)).2 hf
  have hAQ : Disjoint A Q := hdFQ.mono_left (hAF.trans Finset.subset_union_left)
  have hBQ : Disjoint B Q := hdFQ.mono_left (hBF.trans Finset.subset_union_left)
  have hPQ : Disjoint P Q := hdFQ.mono_left Finset.subset_union_right
  refine ⟨A ∪ P, B ∪ Q, Finset.subset_union_left, Finset.subset_union_left,
    Finset.union_subset hA (hP.trans Finset.sdiff_subset), Finset.union_subset hB (hQ.trans Finset.sdiff_subset),
    ?_, ?_, fun i hi ↦ ?_⟩
  · exact (hAB.sup_right hAQ).sup_left (hBP.symm.sup_right hPQ)
  · rw [Finset.card_union_of_disjoint hAP, Finset.card_union_of_disjoint hBQ]
    omega
  · exact ⟨(hPhit i hi).trans (Finset.card_le_card
        (Finset.inter_subset_inter Finset.Subset.rfl Finset.subset_union_right)),
      (hQhit i hi).trans (Finset.card_le_card
        (Finset.inter_subset_inter Finset.Subset.rfl Finset.subset_union_right))⟩

end Erdos184.Pool
