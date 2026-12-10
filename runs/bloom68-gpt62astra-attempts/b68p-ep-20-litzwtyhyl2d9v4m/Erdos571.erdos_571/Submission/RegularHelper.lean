import Submission.RegularSpec

/-! Finite counting for almost-regularization. We count ordered adjacent pairs,
so that their count on a square is the sum of the internal degrees. -/

namespace E571.Regular
noncomputable section
open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree into a vertex set, as a real number for comparison with thresholds. -/
def degOn (s : Finset V) (v : V) : ℝ := ∑ w ∈ s, if G.Adj v w then 1 else 0

/-- Number of ordered adjacent pairs in `s × t`. -/
def mass (s t : Finset V) : ℝ := ∑ v ∈ s, degOn G t v

theorem degOn_mono {s t : Finset V} (hst : s ⊆ t) (v : V) :
    degOn G s v ≤ degOn G t v := by
  simp only [degOn, sum_boole]
  exact_mod_cast card_le_card (filter_subset_filter (G.Adj v) hst)

theorem mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  unfold mass degOn
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

theorem mass_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' := by
  calc
    _ ≤ mass G s t' := sum_le_sum fun v _ => degOn_mono G ht v
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun v _ _ => by simp [degOn]

/-- Removing `X` costs no more than twice the sum of its degrees. -/
theorem mass_remove [DecidableEq V] {s X : Finset V} (hX : X ⊆ s) :
    mass G s s ≤ mass G (s \ X) (s \ X) + 2 * mass G X s := by
  have split (u : Finset V) : mass G (s \ X) u + mass G X u = mass G s u := sum_sdiff hX
  have h₁ := split s
  have h₂ := split (s \ X)
  rw [mass_comm G s (s \ X)] at h₂
  linarith [mass_mono G (Subset.rfl : X ⊆ X) (sdiff_subset : s \ X ⊆ s)]

/-- Peel off one vertex at a time. Positive excess over `2 * r * |s|` survives
any deletion of a vertex whose internal degree is below `r`. -/
theorem peel (s : Finset V) (r : ℝ) (h : 2 * r * s.card < mass G s s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t, r ≤ degOn G t v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ok : ∀ v ∈ s, r ≤ degOn G s v
    · refine ⟨s, Subset.rfl, ?_, ok⟩
      by_contra! he
      simp [he, mass] at h
    push Not at ok
    obtain ⟨v, hv, hd⟩ := ok
    have hl := mass_remove G (singleton_subset_iff.mpr hv)
    simp only [sdiff_singleton_eq_erase, mass, sum_singleton] at hl
    have hc : ((s.erase v).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hv
    have hh : 2 * r * (s.erase v).card < mass G (s.erase v) (s.erase v) := by
      rw [← hc] at h
      unfold mass at h ⊢
      linarith
    obtain ⟨t, ht, htne, hdeg⟩ := ih _ (erase_ssubset hv) hh
    exact ⟨t, ht.trans (erase_subset ..), htne, hdeg⟩

/-- If no set of at most `|s| / k` vertices accounts for more than a quarter
of the total degree, we can both cap and floor the internal degrees. -/
theorem degree_core (s : Finset V) (k : ℕ) (hs : s.Nonempty) (hpos : 0 < mass G s s)
    (hsmall : ∀ X ⊆ s, X.card * k ≤ s.card → 4 * mass G X s ≤ mass G s s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t,
      (mass G s s / s.card) / 8 ≤ degOn G t v ∧
      degOn G t v ≤ k * (mass G s s / s.card) := by
  classical
  let a := mass G s s / s.card
  have hm : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have ha : 0 < a := div_pos hpos hm
  have hae : a * s.card = mass G s s := div_mul_cancel₀ _ hm.ne'
  let X := s.filter fun v => (k : ℝ) * a < degOn G s v
  have hX : X ⊆ s := filter_subset _ _
  have hhi : (X.card : ℝ) * (k * a) ≤ mass G X s := calc
    _ = ∑ _v ∈ X, (k : ℝ) * a := by simp
    _ ≤ _ := sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
  have hXc : X.card * k ≤ s.card := by
    have hle : ((X.card : ℝ) * k) * a ≤ (s.card : ℝ) * a := calc
      _ = (X.card : ℝ) * (k * a) := mul_assoc ..
      _ ≤ _ := hhi.trans (mass_mono G hX Subset.rfl)
      _ = _ := hae.symm.trans (mul_comm ..)
    exact_mod_cast le_of_mul_le_mul_right hle ha
  have hrem := mass_remove G hX
  have hcap := hsmall X hX hXc
  have hc : ((s \ X).card : ℝ) ≤ s.card := by exact_mod_cast card_le_card sdiff_subset
  have hpeel : 2 * (a / 8) * (s \ X).card < mass G (s \ X) (s \ X) := by
    linarith only [mul_le_mul_of_nonneg_left hc ha.le, hae, hpos, hrem, hcap]
  obtain ⟨t, ht, htne, hfloor⟩ := peel G _ _ hpeel
  refine ⟨t, ht.trans sdiff_subset, htne, fun v hv => ⟨hfloor v hv, ?_⟩⟩
  have hv' := mem_sdiff.mp (ht hv)
  apply (degOn_mono G (ht.trans sdiff_subset) v).trans
  exact le_of_not_gt fun hgt => hv'.2 (mem_filter.mpr ⟨hv'.1, hgt⟩)

/-- Suppose all *proper* subsets of `s` obey the proposed edge bound. Split `s`
into `k` almost equal parts. The mass from a small exceptional set `X` to any
one part is bounded by applying the hypothesis to their union. -/
theorem small_set_mass {s X : Finset V} {k : ℕ} {A z : ℝ} (hA : 0 ≤ A)
    (hz : 0 ≤ 1 + z) (hk : 3 < k) (hscale : 4 * (k : ℝ) * (3 / k) ^ (1 + z) ≤ 1)
    (ih : ∀ u ⊂ s, mass G u u ≤ A * (u.card : ℝ) ^ (1 + z))
    (hXs : X ⊆ s) (hc : X.card * k ≤ s.card) :
    4 * mass G X s ≤ A * (s.card : ℝ) ^ (1 + z) := by
  classical
  have hnonneg : 0 ≤ A * (s.card : ℝ) ^ (1 + z) := mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  obtain rfl | hX := X.eq_empty_or_nonempty
  · simpa [mass] using hnonneg
  have hk₀ : 0 < k := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk₀
  have hks : k ≤ s.card := (Nat.le_mul_of_pos_left k (card_pos.mpr hX)).trans hc
  have hs : 0 < s.card := hk₀.trans_le hks
  obtain ⟨P, heq, hnum⟩ := Finpartition.exists_equipartition_card_eq s hk₀.ne' hks
  let B := A * ((3 / (k : ℝ)) * s.card) ^ (1 + z)
  have hpart (p : Finset V) (hp : p ∈ P.parts) : mass G p X ≤ B := by
    have hpc := heq.card_part_le_average_add_one hp
    rw [hnum] at hpc
    have hsize : (p ∪ X).card * k ≤ 3 * s.card := calc
      _ ≤ (p.card + X.card) * k := Nat.mul_le_mul_right _ (card_union_le ..)
      _ = p.card * k + X.card * k := Nat.add_mul ..
      _ ≤ (s.card / k + 1) * k + s.card := Nat.add_le_add (Nat.mul_le_mul_right _ hpc) hc
      _ ≤ _ := by rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self s.card k; omega
    have hlt : (p ∪ X).card < s.card := Nat.lt_of_mul_lt_mul_right (hsize.trans_lt (by
      simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hk hs))
    have hsub : p ∪ X ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨union_subset (P.le hp) hXs, fun h => hlt.ne (congrArg Finset.card h)⟩
    have hsize' : ((p ∪ X).card : ℝ) ≤ 3 / (k : ℝ) * s.card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk']
      exact_mod_cast hsize
    exact (mass_mono G subset_union_left subset_union_right).trans ((ih _ hsub).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize' hz) hA))
  have htotal : mass G X s ≤ (k : ℝ) * B := calc
    _ = mass G s X := mass_comm ..
    _ = ∑ p ∈ P.parts, mass G p X := by
      unfold mass
      conv_lhs => rw [← P.biUnion_parts, sum_biUnion P.supIndep.pairwiseDisjoint]
      rfl
    _ ≤ P.parts.card • B := sum_le_card_nsmul _ _ _ hpart
    _ = _ := by rw [hnum, nsmul_eq_mul]
  calc
    4 * mass G X s ≤ 4 * ((k : ℝ) * B) := by linarith only [htotal]
    _ = (4 * (k : ℝ) * (3 / k) ^ (1 + z)) * (A * (s.card : ℝ) ^ (1 + z)) := by
      dsimp only [B]
      rw [Real.mul_rpow (by positivity : 0 ≤ 3 / (k : ℝ)) (by positivity)]
      ring
    _ ≤ 1 * (A * (s.card : ℝ) ^ (1 + z)) := mul_le_mul_of_nonneg_right hscale hnonneg
    _ = _ := one_mul _

/-- The internal degree agrees with the simple-graph degree on the subtype. -/
theorem degOn_induce [Fintype V] (s : Finset V) (v : s) :
    degOn G s v = ((G.induce (s : Set V)).degree v : ℝ) := by
  unfold degOn
  rw [← sum_attach s]
  change (∑ w : s, if (G.induce (s : Set V)).Adj v w then (1 : ℝ) else 0) = _
  rw [sum_boole, ← SimpleGraph.neighborFinset_eq_filter]
  rfl

/-- The full directed count is twice the usual edge count. -/
theorem mass_univ [Fintype V] : mass G univ univ = 2 * G.edgeFinset.card := by
  simp only [mass, degOn, sum_boole, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

end
end E571.Regular
