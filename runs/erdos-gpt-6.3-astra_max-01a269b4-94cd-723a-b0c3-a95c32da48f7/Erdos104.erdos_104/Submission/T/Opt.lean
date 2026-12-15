import Submission.T.Base

noncomputable section
namespace Erdos104.T
open Filter Topology

lemma pickU {s : Stream} {α : Type} [Nonempty α] {P : ℕ → α → Prop} (h : ∀ᶠ i in s.U, ∃ x, P i x) :
    ∃ x : ℕ → α, ∀ᶠ i in s.U, P i (x i) := by
  classical
  choose! x hx using (show ∀ i, (∃ a, P i a) → ∃ a, P i a from fun _ a => a)
  exact ⟨x, h.mono hx⟩

/-- Optimize a score subject to an asymptotically vanishing cost. -/
theorem attain (s : Stream) {α : Type} [Nonempty α] (P : ℕ → α → Prop) (cost score : ℕ → α → ℝ)
    (hz : ∀ᶠ i in s.U, ∀ x, P i x → 0 ≤ cost i x)
    (hb : ∃ B, ∀ᶠ i in s.U, ∀ x, P i x → score i x ≤ B)
    (h0 : ∃ x : ℕ → α, ∃ t : ℝ, ∀ᶠ i in s.U, P i (x i) ∧ cost i (x i) = 0 ∧ t ≤ score i (x i)) :
    ∃ x : ℕ → α, ∃ t : ℝ, (∀ᶠ i in s.U, P i (x i)) ∧
      Tendsto (fun i => cost i (x i)) s.U (𝓝 0) ∧ Tendsto (fun i => score i (x i)) s.U (𝓝 t) ∧
      ∀ y : ℕ → α, (∀ᶠ i in s.U, P i (y i)) → Tendsto (fun i => cost i (y i)) s.U (𝓝 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U, score i (y i) ≤ t + ε := by
  classical
  let Q (r : ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U, ∃ y, P i y ∧ cost i y ≤ ε ∧ r ≤ score i y
  let S : Set ℝ := {r | Q r}
  let t := sSup S
  obtain ⟨w,b,hb'⟩ := h0
  have hne : S.Nonempty := ⟨b,fun ε he => hb'.mono fun i hi =>
    ⟨w i,hi.1,hi.2.1.trans_le he.le,hi.2.2⟩⟩
  obtain ⟨B,hB⟩ := hb
  have hu : BddAbove S := by
    refine ⟨B,fun r hr => ?_⟩
    obtain ⟨i,h,y,hy,_,h'⟩ := (hB.and ((show Q r from hr) 1 one_pos)).exists
    exact h'.trans (h y hy)
  have hi (y : ℕ → α) (hp : ∀ᶠ i in s.U, P i (y i)) (hc : Tendsto (fun i => cost i (y i)) s.U (𝓝 0))
      (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in s.U, score i (y i) ≤ t + ε := by
    by_contra h
    have hlt := Ultrafilter.eventually_not.mpr h
    have hs : t+ε ∈ S := by
      intro d hd
      filter_upwards [hp,hlt,hc.eventually (gt_mem_nhds hd)] with i h1 h2 h3
      exact ⟨y i,h1,le_of_lt h3,le_of_not_ge h2⟩
    exact (lt_add_of_pos_right t he).not_ge (le_csSup hu hs)
  have hh (j : ℕ) : ∀ᶠ i in s.U, ∃ y, P i y ∧ cost i y ≤ 1/(j+1:ℝ) ∧ t-1/(j+1:ℝ) ≤ score i y := by
    obtain ⟨r,hr,hr'⟩ := exists_lt_of_lt_csSup hne (sub_lt_self t (show 0 < 1/(j+1:ℝ) by positivity))
    filter_upwards [(show Q r from hr) _ (show 0 < 1/(j+1:ℝ) by positivity)] with i h'
    obtain ⟨y,hy,hc,hy'⟩ := h'
    exact ⟨y,hy,hc,hr'.le.trans hy'⟩
  let P' (i j : ℕ) := ∃ y, P i y ∧ cost i y ≤ 1/(j+1:ℝ) ∧ t-1/(j+1:ℝ) ≤ score i y
  let A (i : ℕ) := (Finset.range (i+1)).filter (P' i)
  let J (i : ℕ) := (A i).sup id
  have hJ : Tendsto J s.U atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [s.Utop (eventually_ge_atTop j),hh j] with i h1 h2
    exact Finset.le_sup (f := id) (show j ∈ A i from Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),h2⟩)
  have hP : ∀ᶠ i in s.U, P' i (J i) := by
    filter_upwards [hh 0] with i h0
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup (A i)
      ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h0⟩⟩ id
    unfold J; rw [he]; exact (Finset.mem_filter.mp hj).2
  have hX : ∃ x : ℕ → α, ∀ᶠ i in s.U, P i (x i) ∧ cost i (x i) ≤ 1/(J i+1:ℝ) ∧
      t-1/(J i+1:ℝ) ≤ score i (x i) := by
    unfold P' at hP
    exact pickU (s := s) hP
  obtain ⟨x,hx⟩ := hX
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hJ
  have hc : Tendsto (fun i => cost i (x i)) s.U (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      ((hz.and hx).mono fun _ h => h.1 _ h.2.1) (hx.mono fun _ h => h.2.1)
  have hp := hx.mono fun i h => h.1
  refine ⟨x,t,hp,hc,tendsto_order.mpr ⟨?_,?_⟩,hi⟩
  · intro r hr
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hr)), hx] with i h h'
    refine lt_of_lt_of_le ?_ h'.2.2
    change 1/(J i+1:ℝ) < t-r at h; linarith
  · intro r hr
    have hd := sub_pos.mpr hr
    exact (hi x hp hc _ (half_pos hd)).mono fun i h => lt_of_le_of_lt h (by linarith)
end Erdos104.T
