import Submission.PathBase
import Submission.RegularDensity

/-! An induced almost-regular subgraph of a graph with superlinear edge count. -/
namespace Ex571
open Finset SimpleGraph Regular
open scoped Classical
noncomputable section

/-- Maximize the excess of ordered edges over a linear vertex cost. Deleting any
single vertex cannot increase the excess, hence its degree is at least half the cost. -/
private theorem prune_regular {V : Type} (G : SimpleGraph V) {l : Finset V} {b : ℝ}
    (hl : b * l.card < mass G l l) :
    ∃ w ⊆ l, w.Nonempty ∧ ∀ x ∈ w, b ≤ 2 * (row G w x : ℝ) := by
  let excess (u : Finset V) := mass G u u - b * u.card
  have hlmem : l ∈ l.powerset := mem_powerset.mpr Subset.rfl
  obtain ⟨w, hw, hmax⟩ := l.powerset.exists_max_image excess ⟨l, hlmem⟩
  have hwl := mem_powerset.mp hw
  have hpos : 0 < excess w := (sub_pos.mpr hl).trans_le (hmax l hlmem)
  have hne : w.Nonempty := by
    rcases w.eq_empty_or_nonempty with rfl | hn
    · simp [excess] at hpos
    · exact hn
  refine ⟨w, hwl, hne, ?_⟩
  intro x hx
  have hdel := mass_le_delete G (singleton_subset_iff.mpr hx)
  rw [sdiff_singleton_eq_erase, mass_singleton_left] at hdel
  have hopt := hmax (w.erase x) (mem_powerset.mpr ((erase_subset ..).trans hwl))
  have hcard : ((w.erase x).card : ℝ) + 1 = w.card := by exact_mod_cast card_erase_add_one hx
  dsimp only [excess] at hopt
  rw [← hcard] at hopt
  linarith

/-- Maximize the normalized density, discard the high vertices, and prune the
remaining graph. The resulting degree ratio is uniform in the requested density `P`. -/
theorem regular_lemma : RegularLemma := by
  intro v hv _
  let t := (1 / 8 : ℝ) ^ v⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have htpow : t ^ v = 1 / 8 := Real.rpow_inv_rpow (by norm_num) hv.ne'
  obtain ⟨K, hK⟩ := exists_nat_ge (16 / t)
  refine ⟨K, ?_⟩
  intro P
  let p := max 1 P
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let C := 8 * p
  have hC : 0 < C := mul_pos (by norm_num) hp
  refine ⟨C, hC, ?_⟩
  intro V _ G he
  have hmass : C * (Fintype.card V : ℝ) ^ (1 + v) < mass G univ univ := by
    rw [mass_univ]
    linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
  obtain ⟨s, c, hn, hc, opt, cap⟩ := maximize_density G hC hmass
  have hcpos := hC.trans hc
  obtain ⟨l, hls, hleft, hupper⟩ := discard_high G hv hcpos ht htpow hn opt cap
  let a := c * (s.card : ℝ) ^ v
  have sp : 0 < (s.card : ℝ) := by exact_mod_cast hn.card_pos
  have ap : 0 < a := mul_pos hcpos (Real.rpow_pos_of_pos sp _)
  have hm : mass G s s = a * s.card := by
    rw [opt, Real.rpow_one_add' sp.le (by linarith : 1 + v ≠ 0)]; dsimp [a]; ring
  have hcost : (a / 4) * (l.card : ℝ) < mass G l l := calc
    _ ≤ (a / 4) * s.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hls)) (by positivity)
    _ < mass G s s / 2 := by rw [hm]; linarith [mul_pos ap sp]
    _ ≤ _ := hleft
  obtain ⟨w, hwl, hwne, hlow⟩ := prune_regular G hcost
  let J : SimpleGraph w := G.induce (w : Set V)
  let : Nonempty (↑w : Type) := nonempty_coe_sort.mpr hwne
  let d := J.minDegree
  obtain ⟨z, hz⟩ := J.exists_minimal_degree_vertex
  have low : a ≤ 8 * (d : ℝ) := by
    have had := hlow z.val z.property
    rw [← degree_induced G w z] at had
    dsimp only [d]; rw [hz]
    change a / 4 ≤ 2 * (J.degree z : ℝ) at had
    linarith
  refine ⟨w, inferInstance, J, Copy.induce G (w : Set V), d, inferInstance, ?_, ?_⟩
  · rw [Fintype.card_coe]
    have hs : (w.card : ℝ) ^ v ≤ (s.card : ℝ) ^ v := Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (card_le_card (hwl.trans hls))) hv.le
    calc
      P * (w.card : ℝ) ^ v ≤ p * (w.card : ℝ) ^ v :=
        mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
      _ ≤ p * (s.card : ℝ) ^ v := mul_le_mul_of_nonneg_left hs hp.le
      _ < a / 8 := by
        apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
        calc
          _ = C * (s.card : ℝ) ^ v := by dsimp only [C]; ring
          _ < _ := mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos sp _)
      _ ≤ d := by linarith only [low]
  · intro x
    refine ⟨J.minDegree_le_degree x, ?_⟩
    have hr : (row G w x : ℝ) ≤ row G s x := Nat.cast_le.mpr (row_mono G (hwl.trans hls) x)
    have hdeg := (mul_le_mul_of_nonneg_left hr ht.le).trans (hupper x (hwl x.property))
    have hk := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hK) (Nat.cast_nonneg (α := ℝ) d)
    have hfin : (row G w x : ℝ) ≤ (K : ℝ) * d := by
      apply le_of_mul_le_mul_left (a := t) _ ht
      change t * row G w x ≤ 2 * a at hdeg
      linarith only [hdeg, low, hk]
    exact (degree_induced G w x).le.trans (by exact_mod_cast hfin)

end
end Ex571
