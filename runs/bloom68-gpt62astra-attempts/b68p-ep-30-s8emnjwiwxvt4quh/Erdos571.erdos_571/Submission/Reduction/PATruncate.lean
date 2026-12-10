import Submission.Reduction.PACount

/-! # Truncating high degrees in a maximizing set

If `a` is the average degree in `s`, the vertices of degree greater than
`k*a` occupy at most `|s|/k` places. Covering their incidences with the `k`
induced sets `x ∪ block` costs at most a quarter of the ordered edges.
Thus *both* ends can be required to have bounded degree at a cost of at most half. -/
namespace PP.PA
open SimpleGraph Finset
noncomputable section
open Classical

variable {V : Type} (G : SimpleGraph V)

theorem truncate_maximal {β A a : ℝ} {k : ℕ} {s : Finset V}
    (hb : 0 ≤ β) (hA : 0 ≤ A) (ha : 0 < a) (hk : 0 < k) (hks : k ≤ s.card)
    (hcost : (k : ℝ) * (3/(k : ℝ))^(1+β) ≤ 1/4)
    (hav : (arcs G s s : ℝ) = (s.card : ℝ)*a)
    (heq : (arcs G s s : ℝ) = A*(s.card : ℝ)^(1+β))
    (hmax : ∀ w : Finset V, (arcs G w w : ℝ) ≤ A*(w.card : ℝ)^(1+β)) :
    ∃ l : Finset V, l ⊆ s ∧ arcs G s s ≤ 2 * arcs G l l ∧
      ∀ v ∈ l, (row G l v : ℝ) ≤ (k : ℝ)*a := by
  let x := s.filter fun v => (k : ℝ)*a < row G s v
  have hx : x ⊆ s := filter_subset ..
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hks' : (k : ℝ) ≤ s.card := by exact_mod_cast hks
  -- Counting by the first endpoint bounds the number of high vertices.
  have hrow : (x.card : ℝ)*((k : ℝ)*a) ≤ arcs G x s := calc
    _ = ∑ _ ∈ x, (k : ℝ)*a := by simp
    _ ≤ ∑ v ∈ x, (row G s v : ℝ) := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    _ = _ := by rw [arcs_rows,Nat.cast_sum]
  have hsize : (x.card : ℝ) ≤ (s.card : ℝ)/k := by
    have h := hrow.trans (Nat.cast_le.mpr (arcs_mono G hx (Subset.rfl : s ⊆ s)))
    rw [hav, ← mul_assoc] at h
    exact (le_div_iff₀ hk').mpr ((mul_le_mul_iff_left₀ ha).mp h)
  obtain ⟨P,hP,hnum⟩ := Finpartition.exists_equipartition_card_eq s hk.ne' hks
  -- Every edge from x into a block is counted inside their (small) union.
  have hpiece (b : Finset V) (hb' : b ∈ P.parts) :
      (arcs G x b : ℝ) ≤ A * (((3/(k : ℝ)) * s.card)^(1+β)) := by
    have hn := hP.card_part_le_average_add_one hb'
    rw [hnum] at hn
    have hbn : (b.card : ℝ) ≤ (s.card : ℝ)/k+1 := calc
      _ ≤ ((s.card/k : ℕ) : ℝ)+1 := by exact_mod_cast hn
      _ ≤ _ := by linarith only [Nat.cast_div_le (m := s.card) (n := k) (α := ℝ)]
    have hone : (1 : ℝ) ≤ (s.card : ℝ)/k := (le_div_iff₀ hk').mpr (by simpa using hks')
    have hU : ((x ∪ b).card : ℝ) ≤ (3/(k : ℝ))*s.card := calc
      _ ≤ (x.card : ℝ)+b.card := by exact_mod_cast card_union_le x b
      _ ≤ 3*((s.card : ℝ)/k) := by linarith only [hsize,hbn,hone]
      _ = _ := by ring
    calc (arcs G x b : ℝ) ≤ arcs G (x ∪ b) (x ∪ b) := by
           exact_mod_cast arcs_mono G (subset_union_left : x ⊆ x ∪ b) (subset_union_right : b ⊆ x ∪ b)
         _ ≤ _ := hmax _
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hU (by linarith)) hA
  -- Sum over the second endpoint's unique block; maximality is used on each union.
  have hmass : (arcs G x s : ℝ) ≤ (arcs G s s : ℝ)/4 := calc
    _ = ∑ b ∈ P.parts, (arcs G x b : ℝ) := by exact_mod_cast Rel.card_interedges_finpartition_right G.Adj x P
    _ ≤ ∑ _ ∈ P.parts, A * (((3/(k : ℝ))*s.card)^(1+β)) := sum_le_sum hpiece
    _ = (A*(s.card : ℝ)^(1+β)) * ((k : ℝ)*(3/(k : ℝ))^(1+β)) := by
      rw [sum_const,nsmul_eq_mul,hnum,Real.mul_rpow (by positivity) (by positivity)]; ring
    _ ≤ _ := by rw [← heq]; linarith only [mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (arcs G s s) (α := ℝ))]
  refine ⟨s \ x,sdiff_subset,?_,?_⟩
  · have hd := arcs_delete_le G s x
    have h4 : 4 * arcs G x s ≤ arcs G s s := by exact_mod_cast (show 4 * (arcs G x s : ℝ) ≤ arcs G s s by linarith only [hmass])
    omega
  · intro v hv
    have hh := mem_sdiff.mp hv
    exact (Nat.cast_le.mpr (row_mono G sdiff_subset v)).trans (le_of_not_gt (fun hh' => hh.2 (mem_filter.mpr ⟨hh.1,hh'⟩)))

end
end PP.PA
