import Submission.DensePattern

/-! # The coalescent source in site-count and integer-density form -/

namespace Erdos104.Collapse

/-- The number of marked centers in a proper snapshot is at most the square of the
number of site labels. This lets us use arbitrariness of the center count to obtain
arbitrarily large site rosters. -/
theorem marked_le_sites_sq {N M : ℕ} (A : Pattern N M) (ha : Populated A) (hlim : HasLimit A) :
    M ≤ A.1.val ^ 2 := by
  classical
  obtain ⟨p, q, _, hpi, hqi, hh, _⟩ := hlim
  let f : Fin A.1.val ↪ Pt := ⟨p 0, hpi 0⟩
  let g : Fin M ↪ Pt := ⟨q 0, hqi 0⟩
  let P := Finset.univ.map f
  let Q := Finset.univ.map g
  have hrich : ∀ c ∈ Q, 2 < (Trimming.sites P c).card := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hc
    have hs : (A.2 j).map f ⊆ Trimming.sites P (g j) := by
      intro _ hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
      refine Trimming.mem_sites.mpr ⟨Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
      change ((q 0 j).1 - (p 0 i).1)^2 + ((q 0 j).2 - (p 0 i).2)^2 = 1
      simpa only [← neg_sub ((p 0 i).1), ← neg_sub ((p 0 i).2), neg_sq] using
        (show ((p 0 i).1 - (q 0 j).1)^2 + ((p 0 i).2 - (q 0 j).2)^2 = 1 from hh 0 j i hi)
    have hc' := Finset.card_le_card hs
    simp only [Finset.card_map, ha.1 j] at hc'
    omega
  have ht := Trimming.tail_bound hrich
  simp only [Q, P, Finset.card_map, Finset.card_univ, Fintype.card_fin] at ht
  omega

/-- An obstruction for every fixed integer density with sufficiently many sites
rules out `CircleSweep.CoalescentDense`. -/
def ArbitrarilyDensePatterns : Prop := ∃ d : ℕ, 0 < d ∧ ∀ n₀ : ℕ,
  ∃ N M : ℕ, ∃ A : Pattern N M, n₀ ≤ A.1.val ∧ A.1.val^2 ≤ d * M ∧
    Populated A ∧ HasLimit A

theorem integer_patterns (h : CircleSweep.CoalescentDense) : ArbitrarilyDensePatterns := by
  obtain ⟨δ, hd, h⟩ := h
  obtain ⟨d, hd'⟩ := exists_nat_ge (1/δ)
  have h1 : 1 ≤ (d:ℝ)*δ := (div_le_iff₀ hd).mp hd'
  have dpos : 0 < d := by exact_mod_cast lt_of_lt_of_le (one_div_pos.mpr hd) hd'
  refine ⟨d, dpos, fun k => ?_⟩
  obtain ⟨N,M,A,hm,hr,hp,hl⟩ := h (k^2)
  have hm' := marked_le_sites_sq A hp hl
  have hnn := sq_nonneg (A.1.val:ℝ)
  refine ⟨N,M,A, ?_, ?_, hp,hl⟩
  · nlinarith
  · exact_mod_cast (show (A.1.val:ℝ)^2 ≤ d * (M:ℝ) from calc
      _ = 1 * (A.1.val:ℝ)^2 := by ring
      _ ≤ ((d:ℝ)*δ)*(A.1.val:ℝ)^2 := mul_le_mul_of_nonneg_right h1 hnn
      _ = d*(δ*(A.1.val:ℝ)^2) := mul_assoc ..
      _ ≤ d * (M:ℝ) := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg d))

end Erdos104.Collapse
