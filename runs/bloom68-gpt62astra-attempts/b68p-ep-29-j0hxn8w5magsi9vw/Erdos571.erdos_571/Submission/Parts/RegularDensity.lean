import Submission.Parts.RegularCount

/-! Density maximization and almost-regularization of a finite graph. -/
namespace ET.Regular
open Finset

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Pick an induced graph of maximum normalized density among subsets of the original set. -/
lemma maximise (s₀ : Finset V) {g C : ℝ} (hC : 0 < C)
    (he : C * (s₀.card : ℝ) ^ (1+g) < mass G s₀ s₀) :
    ∃ (s : Finset V) (D : ℝ), s ⊆ s₀ ∧ s.Nonempty ∧ C < D ∧
      mass G s s = D * (s.card : ℝ) ^ (1+g) ∧
      ∀ t ⊆ s, mass G t t ≤ D * (t.card : ℝ) ^ (1+g) := by
  let f (s : Finset V) := mass G s s / (s.card : ℝ) ^ (1+g)
  have hpos : 0 < mass G s₀ s₀ := (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)).trans_lt he
  have hs₀ : s₀.Nonempty := by
    rcases s₀.eq_empty_or_nonempty with rfl | h
    · simp at hpos
    · exact h
  have hbase : C < f s₀ := (lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hs₀.card_pos) _)).mpr he
  obtain ⟨s, hs, hmax⟩ := s₀.powerset.exists_max_image f s₀.powerset_nonempty
  have hD := hbase.trans_le (hmax s₀ (mem_powerset.mpr Subset.rfl))
  have hs' : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h, f] at hD; linarith
    · exact h
  have hp : 0 < (s.card : ℝ) ^ (1+g) := Real.rpow_pos_of_pos (by exact_mod_cast hs'.card_pos) _
  refine ⟨s, f s, mem_powerset.mp hs, hs', hD, (div_mul_cancel₀ _ hp.ne').symm, ?_⟩
  intro t ht
  rcases t.eq_empty_or_nonempty with rfl | h
  · exact (mass_empty G ∅).le.trans (mul_nonneg (hC.trans hD).le (Real.rpow_nonneg (by positivity) _))
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast h.card_pos) _)).mp
      (hmax _ (mem_powerset.mpr (ht.trans (mem_powerset.mp hs))))

/-- An equipartition into `b` parts gains a factor `b^g` over the linear cost of
summing over the parts. `36` absorbs the enlargement by the high-degree set. -/
private lemma block_scale {b n g : ℝ} (hb : 0 < b) (hn : 0 < n) (hg₁ : g ≤ 1)
    (hbig : 36 ≤ b ^ g) : b * (3*n/b) ^ (1+g) ≤ n ^ (1+g) / 4 := by
  have h₃ : (3 : ℝ) ^ (1+g) ≤ 9 := calc
    _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by norm_num
  have hp := Real.rpow_pos_of_pos hb g
  have hc : (3 : ℝ) ^ (1+g) / b^g ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
  calc
    b * (3*n/b) ^ (1+g) = (3 : ℝ) ^ (1+g) / b^g * n^(1+g) := by
      rw [Real.div_rpow (by positivity) hb.le, Real.mul_rpow (by norm_num) hn.le,
        Real.rpow_add hb, Real.rpow_one]; field_simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn.le (1+g))]

/-- In a density maximizer the high-degree vertices meet few edges: partition all the
vertices into `b` almost equal parts and bound the edges to each part by maximality. -/
lemma trim [DecidableEq V] (s : Finset V) {D g : ℝ} {b : ℕ}
    (hg : 0 < g) (hg₁ : g ≤ 1) (hb : 0 < b) (hbig : 36 ≤ (b : ℝ)^g)
    (hbsize : b ≤ s.card) (hD : 0 < D)
    (he : mass G s s = D * (s.card : ℝ) ^ (1+g))
    (hmax : ∀ t ⊆ s, mass G t t ≤ D * (t.card : ℝ) ^ (1+g)) :
    ∃ l ⊆ s, mass G s s / 2 ≤ mass G l l ∧
      ∀ v ∈ l, (degIn G v s : ℝ) ≤ b * (D * (s.card : ℝ)^g) := by
  classical
  let n : ℝ := s.card
  let a := D * n^g
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hb.trans_le hbsize
  have ha : 0 < a := mul_pos hD (Real.rpow_pos_of_pos hn _)
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have htot : mass G s s = a*n := by
    rw [he, Real.rpow_add hn, Real.rpow_one]; dsimp only [a, n]; ring
  let H := s.filter (fun v => b * a < (degIn G v s : ℝ))
  have hHs : H ⊆ s := filter_subset _ _
  have hsmall : (H.card : ℝ) ≤ n/b := by
    have hh : (H.card : ℝ) * ((b : ℝ)*a) ≤ mass G H s := calc
      _ = ∑ _v ∈ H, (b : ℝ)*a := by simp
      _ ≤ _ := by rw [mass_sum]; exact sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    apply (le_div_iff₀ hb').mpr
    apply (mul_le_mul_iff_left₀ ha).mp
    calc (H.card : ℝ)*b*a = (H.card : ℝ) * (b*a) := by ring
         _ ≤ mass G s s := hh.trans (mass_mono G hHs Subset.rfl)
         _ = n*a := htot.trans (mul_comm _ _)
  obtain ⟨Q, hQ, hQc⟩ := Finpartition.exists_equipartition_card_eq s hb.ne' hbsize
  have hpart (t : Finset V) (ht : t ∈ Q.parts) : mass G H t ≤ D * (3*n/b)^(1+g) := by
    have htc := hQ.card_part_le_average_add_one ht
    rw [hQc] at htc
    have hdiv : ((s.card / b : ℕ) : ℝ) ≤ n/b := Nat.cast_div_le
    have hratio : 1 ≤ n/b := (one_le_div hb').mpr (by dsimp [n]; exact_mod_cast hbsize)
    have hcard : ((H ∪ t).card : ℝ) ≤ 3*n/b := by
      have ht' : (t.card : ℝ) ≤ ((s.card / b : ℕ) : ℝ) + 1 := by exact_mod_cast htc
      have hu : ((H ∪ t).card : ℝ) ≤ H.card + (t.card : ℝ) := by exact_mod_cast card_union_le H t
      linarith only [hsmall, hu, ht', hdiv, hratio, show 3*n/(b : ℝ) = 3*(n/b) by ring]
    calc
      mass G H t ≤ mass G (H ∪ t) (H ∪ t) := mass_mono G subset_union_left subset_union_right
      _ ≤ D * ((H ∪ t).card : ℝ)^(1+g) := hmax _ (union_subset hHs (Q.le ht))
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcard (by linarith)) hD.le
  have hH : mass G H s ≤ mass G s s / 4 := calc
    _ = ∑ t ∈ Q.parts, mass G H t := mass_parts G Q H
    _ ≤ ∑ _t ∈ Q.parts, D * (3*n/b)^(1+g) := sum_le_sum hpart
    _ = D * ((b : ℝ) * (3*n/b)^(1+g)) := by simp only [sum_const, nsmul_eq_mul, hQc]; ring
    _ ≤ D * (n^(1+g)/4) := mul_le_mul_of_nonneg_left (block_scale hb' hn hg₁ hbig) hD.le
    _ = _ := by rw [he]; dsimp only [n]; ring
  let L := s \ H
  have hsplit (t : Finset V) : mass G H t + mass G L t = mass G s t := by
    rw [← mass_union G disjoint_sdiff, union_sdiff_of_subset hHs]
  refine ⟨L, sdiff_subset, ?_, ?_⟩
  · have h₁ := hsplit s
    have h₂ := hsplit L
    rw [mass_comm G s L] at h₂
    have h₃ := mass_mono G (Subset.rfl : H ⊆ H) (sdiff_subset : L ⊆ s)
    linarith
  · intro v hv; exact le_of_not_gt fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩)

end ET.Regular
