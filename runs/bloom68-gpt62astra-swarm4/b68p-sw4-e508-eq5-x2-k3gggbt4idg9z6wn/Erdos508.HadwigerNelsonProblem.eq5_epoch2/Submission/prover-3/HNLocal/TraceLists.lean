import Submission.HNLocal.TraceRoots

namespace HNLocal
open Set MeasureTheory Filter Metric Complex
open scoped ENNReal Topology

namespace Trace

theorem chord_step (t : ℝ) : dist (phase t) (phase (t + step)) = 1 := by
  rw [dist_comm, dist_eq_norm, phase_add, ← mul_sub_one, norm_mul, norm_phase, one_mul]
  unfold phase
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
  norm_num [show step / 2 = Real.pi / 6 by unfold step; ring, Real.sin_pi_div_six]

theorem slot_next (t : ℝ) (j : Slot) :
    phase (t + (j.val : ℝ) * step + step) = phase (t + ((j+1 : Slot).val : ℝ) * step) := by
  by_cases h : j.val < 5
  · have he : (j + 1 : Slot).val = j.val + 1 := by
      rw [Fin.val_add, Nat.mod_eq_of_lt]; · rfl
      change j.val + 1 < 6; omega
    rw [he, Nat.cast_add, Nat.cast_one]; congr 1; ring
  · have hj : j.val = 5 := by omega
    have he : (j+1 : Slot).val = 0 := by rw [Fin.val_add, hj]; rfl
    rw [he, hj]; norm_num
    convert! phase_periodic t using 2; unfold step; ring

theorem omit_of_sparse {C : Ink → Set ℂ} (hC : Core C) {p : ℂ} {T : Finset Ink} (hT : Sparse C p T) :
    CanOmit (lists C p) T := by
  obtain ⟨x,_,hx⟩ := actual_roots hC hT
  have h (j : Slot) := (measurePreserving_add_right volume ((j.val : ℝ) * step)).quasiMeasurePreserving.ae hx
  filter_upwards [ae_all_iff.2 h] with t ht
  obtain ⟨n,hn⟩ := (eventually_all.2 ht).exists
  choose w hl ho hc using hn
  refine ⟨w,⟨hl,?_⟩,ho⟩
  intro j hEq
  have hi := hc (j+1); rw [← hEq] at hi
  apply hC.indep (w j) _ (hc j) _ hi
  rw [dist_add_left, ← slot_next]
  exact chord_step _

theorem sparse_singleton {C : Ink → Set ℂ} {p : ℂ} {i : Ink} (hi : Active C p i) : Sparse C p {i} := by
  simpa [Sparse, Active] using hi

end Trace
open Trace

theorem trace_omit_edge {C : Ink → Set ℂ} (hC : Core C) {p : ℂ} {i j : Ink} (hij : (graph C p).Adj i j) :
    CanOmit (lists C p) {i,j} := by
  apply omit_of_sparse hC
  simpa [Sparse, hij.1] using hij.2

theorem trace_omit_active {C : Ink → Set ℂ} (hC : Core C) {p : ℂ} {i : Ink} (hi : Active C p i) :
    CanOmit (lists C p) {i} := omit_of_sparse hC (sparse_singleton hi)

theorem trace_nonempty {C : Ink → Set ℂ} (hC : Core C) (p : ℂ) : ∀ᵐ t : ℝ, (lists C p t).Nonempty := by
  filter_upwards [omit_of_sparse hC (sparse_empty C p)] with t ⟨w,hw,_⟩
  exact ⟨w 0, by simpa using hw.1 0⟩

namespace Trace

theorem not_sparse_triple {C : Ink → Set ℂ} (hC : Core C) {p : ℂ} (hno : NoAlt (lists C p))
    {T : Finset Ink} (hT : T.card = 3) : ¬ Sparse C p T := by
  intro hs
  have htc : Tᶜ.card = 2 := by simp [Finset.card_compl,hT, Ink]
  obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.1 htc
  apply hno a b hab
  filter_upwards [omit_of_sparse hC hs] with t ⟨w,hw,ho⟩
  refine ⟨w,hw,fun j => ?_⟩
  have h : w j ∈ Tᶜ := Finset.mem_compl.2 (ho j)
  simpa [heq] using h

private theorem local_floor {C : Ink → Set ℂ} (hC : Core C) (p : ℂ) (hno : NoAlt (lists C p))
    {T : Finset Ink} (hT : T.card = 3) :
    ∃ r > 0, ∃ δ > 0, ∀ᵐ x : ℂ, x ∈ ball p r → δ ≤ ∑ i ∈ T, mass (C i) x := by
  have h := not_sparse_triple hC hno hT
  simp only [Sparse, not_forall, not_lt, nonpos_iff_eq_zero, exists_prop] at h
  obtain ⟨r,hr,δ,hδ,h⟩ := h
  exact ⟨r,hr,δ,hδ, by simpa [ae_iff, Set.inter_def] using h⟩

end Trace

/-- Uniform essential triple floor on a given compact window. -/
theorem trace_triple_floor {C : Ink → Set ℂ} (hC : Core C) (hno : ∀ p, NoAlt (lists C p))
    {T : Finset Ink} (hT : T.card = 3) {K : Set ℂ} (hK : IsCompact K) :
    ∃ δ > 0, ∀ᵐ x : ℂ, x ∈ K → δ ≤ ∑ i ∈ T, mass (C i) x := by
  choose r hr d hd hl using fun p => Trace.local_floor hC p (hno p) hT
  obtain ⟨U,_,hU⟩ := hK.elim_nhds_subcover (fun p => ball p (r p)) (fun p _ => ball_mem_nhds _ (hr p))
  by_cases h : U.Nonempty
  · refine ⟨U.inf' h d,(Finset.lt_inf'_iff h).2 (fun i _ => hd i),?_⟩
    have ha (i : U) := hl i
    filter_upwards [ae_all_iff.2 ha] with x hx hKx
    obtain ⟨i,hi,hix⟩ := Set.mem_iUnion₂.1 (hU hKx)
    exact (Finset.inf'_le d hi).trans (hx ⟨i,hi⟩ hix)
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, subset_empty_iff] at hU
    exact ⟨1,one_pos,ae_of_all _ (by simp [hU])⟩

/-- The positive constant can be chosen for all distinct triples at once. -/
theorem trace_all_triple_floor {C : Ink → Set ℂ} (hC : Core C) (hno : ∀ p, NoAlt (lists C p))
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ δ > 0, ∀ᵐ x : ℂ, x ∈ K → ∀ T : Finset Ink, T.card = 3 → δ ≤ ∑ i ∈ T, mass (C i) x := by
  classical
  have h (T : Finset Ink) : ∃ d > 0, ∀ᵐ x : ℂ, x ∈ K → T.card = 3 → d ≤ ∑ i ∈ T, mass (C i) x := by
    by_cases ht : T.card = 3
    · obtain ⟨d,hd,ha⟩ := trace_triple_floor hC hno ht hK
      exact ⟨d,hd,ha.mono fun x hx hk _ => hx hk⟩
    · exact ⟨1,one_pos,ae_of_all _ (fun _ _ h => (ht h).elim)⟩
  choose d hd ha using h
  refine ⟨Finset.univ.inf' Finset.univ_nonempty d,(Finset.lt_inf'_iff _).2 (fun T _ => hd T),?_⟩
  filter_upwards [ae_all_iff.2 ha] with x hx hk T ht
  exact (Finset.inf'_le d (Finset.mem_univ T)).trans (hx T hk ht)

namespace Trace

theorem rim_floor {C : Ink → Set ℂ} (hC : Core C) (hno : ∀ p, NoAlt (lists C p)) (p : ℂ)
    {T : Finset Ink} (hT : T.card = 3) :
    ∃ δ > 0, ∀ᵐ t : ℝ, δ ≤ ∑ i ∈ T, mass (C i) (p + phase t) := by
  obtain ⟨δ,hδ,hd⟩ := trace_triple_floor hC hno hT (isCompact_closedBall p 2)
  obtain ⟨x,hx,hw,hl,_⟩ := roots hC.meas (sparse_empty C p) (ae_rim_of_ae hd)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ae_all_iff.2 hw, hl] with t ht hm
  apply ge_of_tendsto (tendsto_finsetSum T (fun i _ => hm i))
  filter_upwards [Metric.tendsto_nhds.1 hx 1 one_pos] with n hn
  apply ht n
  rw [mem_closedBall_iff_norm, show x n + phase t - p = (x n-p) + phase t by ring]
  exact (norm_add_le ..).trans (by rw [norm_phase, ← dist_eq_norm]; linarith)

end Trace

theorem trace_lists {C : Ink → Set ℂ} (hC : Core C) (hno : ∀ p, NoAlt (lists C p)) (p : ℂ) :
    ∀ᵐ t : ℝ, (lists C p t).Nonempty ∧ (lists C p t).card ≤ 2 := by
  classical
  have h (T : Finset Ink) : ∀ᵐ t : ℝ, T.card = 3 → ¬T ⊆ lists C p t := by
    by_cases hh : T.card = 3
    · obtain ⟨δ,hδ,hd⟩ := rim_floor hC hno p hh
      filter_upwards [hd] with t ht _ hsub
      have he := Finset.sum_eq_zero (s := T) (fun i hi => mem_lists.1 (hsub hi))
      exact hδ.not_ge (he ▸ ht)
    · simp [hh]
  filter_upwards [trace_nonempty hC p, ae_all_iff.2 h] with t ht hT
  refine ⟨ht,?_⟩
  by_contra! h3
  obtain ⟨T,hsub,heq⟩ := Finset.le_card_iff_exists_subset_card.mp (show 3 ≤ (lists C p t).card by omega)
  exact hT T heq hsub

end HNLocal
