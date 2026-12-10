import Submission.RegularCount

/-! The partition (capture) step of almost-regularization. If all small vertex sets carry little
edge mass, the edges incident with very high-degree vertices cannot dominate. -/

namespace E571.Regular
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Let `a` be the average degree on `s`. The set of vertices above `q*a` has size at most
`|s|/q`. Each of its interactions with one of `q` almost equal parts of `s` is contained in a
small vertex set. Thus an upper bound on the internal mass of small sets bounds the total loss. -/
lemma trim_high (s : Finset V) (q : ℕ) (hq : 0 < q) (hqn : q ≤ s.card)
    (a : ℝ) (ha : 0 < a) (havg : mass G s s = s.card * a)
    (hsmall : ∀ t : Finset V, (t.card : ℝ) ≤ 4 * ((s.card : ℝ) / q) →
      mass G t t ≤ mass G s s / (4 * q)) :
    ∃ l ⊆ s, mass G s s / 2 ≤ mass G l l ∧
      ∀ v ∈ l, (degIn G s v : ℝ) ≤ q * a := by
  classical
  let B := s.filter (fun v ↦ (q : ℝ) * a < degIn G s v)
  have hBs : B ⊆ s := filter_subset ..
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hB : (B.card : ℝ) ≤ (s.card : ℝ) / q := by
    have h : (B.card : ℝ) * ((q : ℝ) * a) ≤ s.card * a := calc
      _ = ∑ _v ∈ B, (q : ℝ) * a := by simp
      _ ≤ ∑ v ∈ B, (degIn G s v : ℝ) := sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le
      _ = mass G B s := (mass_eq_sum G B s).symm
      _ ≤ mass G s s := mass_mono G hBs Subset.rfl
      _ = _ := havg
    rwa [← mul_assoc, mul_le_mul_iff_left₀ ha, ← le_div_iff₀ hq'] at h
  obtain ⟨P, heq, hcard⟩ := Finpartition.exists_equipartition_card_eq s hq.ne' hqn
  have hone : 1 ≤ (s.card : ℝ) / q := (one_le_div hq').mpr (by exact_mod_cast hqn)
  have hcap (t : Finset V) (ht : t ∈ P.parts) :
      mass G B t ≤ mass G s s / (4 * q) := by
    have hpart := heq.card_part_le_average_add_one ht
    rw [hcard] at hpart
    have ht' : (t.card : ℝ) ≤ ((s.card / q : ℕ) : ℝ) + 1 := by exact_mod_cast hpart
    have hround := Nat.cast_div_le (α := ℝ) (m := s.card) (n := q)
    have hunion : ((B ∪ t).card : ℝ) ≤ (B.card : ℝ) + t.card := by
      exact_mod_cast card_union_le B t
    exact (mass_mono G (subset_union_left (s₂ := t)) subset_union_right).trans
      (hsmall (B ∪ t) (by linarith))
  have hsum : mass G B s ≤ mass G s s / 4 := calc
    _ = ∑ t ∈ P.parts, mass G B t := by
      unfold mass SimpleGraph.interedges
      exact_mod_cast Rel.card_interedges_finpartition_right G.Adj B P
    _ ≤ ∑ _t ∈ P.parts, mass G s s / (4 * q) := sum_le_sum hcap
    _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]; field_simp
  have hc := mass_remove G (t := s \ B) sdiff_subset (sdiff_union_of_subset hBs).ge
  refine ⟨s \ B, sdiff_subset, by linarith, ?_⟩
  intro v hv
  have hv' := mem_sdiff.mp hv
  exact le_of_not_gt (fun h ↦ hv'.2 (mem_filter.mpr ⟨hv'.1,h⟩))

/-- Prune the low-degree vertices after the high-degree trim. All bounds are stated in terms
of the same original average `a`. -/
lemma extract_core (s : Finset V) (q : ℕ) (hq : 0 < q) (hqn : q ≤ s.card)
    (a : ℝ) (ha : 0 < a) (havg : mass G s s = s.card * a)
    (hsmall : ∀ t : Finset V, (t.card : ℝ) ≤ 4 * ((s.card : ℝ) / q) →
      mass G t t ≤ mass G s s / (4 * q)) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t,
      a / 8 ≤ degIn G t v ∧ (degIn G t v : ℝ) ≤ q * a := by
  obtain ⟨l, hls, hm, hd⟩ := trim_high G s q hq hqn a ha havg hsmall
  have hlcard : (l.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hls
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast hq.trans_le hqn
  have hl : 2 * (a / 8) * l.card < mass G l l := by
    rw [havg] at hm
    nlinarith [mul_nonneg (sub_nonneg.mpr hlcard) ha.le, mul_pos hpos ha]
  obtain ⟨t, htl, hne, hd'⟩ := prune G l (a / 8) hl
  refine ⟨t, htl.trans hls, hne, fun v hv ↦ ⟨hd' v hv, ?_⟩⟩
  exact (Nat.cast_le.mpr (degIn_mono G (htl.trans hls) v)).trans (hd v (htl hv))

end E571.Regular
