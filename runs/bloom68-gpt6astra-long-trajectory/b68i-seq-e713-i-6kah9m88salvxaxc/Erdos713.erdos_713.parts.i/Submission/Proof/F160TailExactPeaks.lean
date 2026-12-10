import Submission.Proof.F160TailPeaks

/-! Closed exact counts for the ACTUAL binary orthogonal polarity graph.
The loops at absolute points are excluded, exactly as in the legacy definition. -/
noncomputable section
namespace F160.Tail.BinaryCount
open BinaryPolarity Matrix SimpleGraph Finset
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0

variable {K : Type*} [Field K]

/-- A nonzero projective linear form has at most |K|+1 normalized zeros.
This is an explicit finite encoding, not an assumed projective-plane count. -/
lemma perp_encoding (v : Fin 3 → K) (hv : v ≠ 0) :
    ∃ enc : Point K → K ⊕ Unit, ∀ x y,
      v ⬝ᵥ BinaryPolarity.vec x = 0 → v ⬝ᵥ BinaryPolarity.vec y = 0 → enc x = enc y → x = y := by
  by_cases h2 : v 2 = 0
  · by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro hz
        apply hv
        ext i
        fin_cases i <;> simp_all
      let enc : Point K → K ⊕ Unit
        | .inl _ => .inr ()
        | .inr (.inl a) => .inl a
        | .inr (.inr _) => .inr ()
      refine ⟨enc, ?_⟩
      rintro (⟨a,b⟩ | a | u) (⟨c,d⟩ | c | z) hx hy he <;>
        simp_all [enc, BinaryPolarity.vec, dotProduct, Fin.sum_univ_succ]
    · let enc : Point K → K ⊕ Unit
        | .inl (_,b) => .inl b
        | .inr _ => .inr ()
      refine ⟨enc, ?_⟩
      rintro (⟨a,b⟩ | a | u) (⟨c,d⟩ | c | z) hx hy he <;>
        simp [enc, BinaryPolarity.vec, dotProduct, Fin.sum_univ_succ, h2, h1] at hx hy he ⊢
      subst d
      refine ⟨?_, rfl⟩
      exact mul_left_cancel₀ h1 (by linear_combination hx - hy)
  · let enc : Point K → K ⊕ Unit
      | .inl (a,_) => .inl a
      | .inr _ => .inr ()
    refine ⟨enc, ?_⟩
    rintro (⟨a,b⟩ | a | u) (⟨c,d⟩ | c | z) hx hy he <;>
      simp [enc, BinaryPolarity.vec, dotProduct, Fin.sum_univ_succ, h2] at hx hy he ⊢
    · subst c
      refine ⟨rfl, ?_⟩
      exact mul_left_cancel₀ h2 (by linear_combination hx - hy)
    · exact mul_left_cancel₀ h2 (by linear_combination hx - hy)

variable [Fintype K]

/-- Every actual perpendicular projective line has exactly q+1 points. -/
theorem card_perp_exact (p : Point K) :
    Fintype.card {x : Point K // BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec x = 0} = Fintype.card K + 1 := by
  apply le_antisymm ?_ (card_perp_lower K p)
  obtain ⟨enc, he⟩ := perp_encoding (BinaryPolarity.vec p) (vec_ne_zero p)
  let f : {x : Point K // BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec x = 0} → K ⊕ Unit := fun x => enc x.val
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (he x.val y.val x.property y.property h)
  simpa using Fintype.card_le_of_injective f hi

/-- Removing the possible self-orthogonal point is exactly the loop deletion. -/
theorem degree_add_absolute (p : Point K) :
    (polarity K).degree p + (if BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec p = 0 then 1 else 0) = Fintype.card K + 1 := by
  let P : Finset (Point K) := univ.filter (fun x => BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec x = 0)
  have hcard : P.card = Fintype.card K + 1 := by
    simpa only [Fintype.card_subtype] using card_perp_exact p
  have hset : P.erase p = (polarity K).neighborFinset p := by
    ext x
    simp [P, mem_neighborFinset, polarity_adj_iff, ne_comm]
  rw [← card_neighborFinset_eq_degree, ← hset]
  by_cases ha : BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec p = 0
  · rw [if_pos ha, card_erase_add_one (by simp [P, ha])]
    exact hcard
  · rw [if_neg ha, add_zero, erase_eq_of_notMem (by simp [P, ha])]
    exact hcard

omit [Fintype K] in
/-- In characteristic two, absolute points form the actual perpendicular line
to the normalized point (1,1,1). -/
lemma absolute_iff_perp [CharP K 2] (p : Point K) :
    BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec p = 0 ↔ BinaryPolarity.vec (.inl (1,1) : Point K) ⬝ᵥ BinaryPolarity.vec p = 0 := by
  have hsq : (BinaryPolarity.vec (.inl (1,1) : Point K) ⬝ᵥ BinaryPolarity.vec p)^2 = BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec p := by
    rcases p with ⟨a,b⟩ | a | u <;>
      simp [BinaryPolarity.vec, dotProduct, Fin.sum_univ_succ, CharTwo.add_sq] <;> ring
  rw [← hsq, sq_eq_zero_iff]

/-- Exactly q+1 absolute vertices (whose loops are NOT graph edges). -/
theorem card_absolute [CharP K 2] :
    Fintype.card {p : Point K // BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec p = 0} = Fintype.card K + 1 := by
  let e : {p : Point K // BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec p = 0} ≃
      {p : Point K // BinaryPolarity.vec (.inl (1,1) : Point K) ⬝ᵥ BinaryPolarity.vec p = 0} :=
    { toFun := fun p => ⟨p.val, (absolute_iff_perp p.val).mp p.property⟩
      invFun := fun p => ⟨p.val, (absolute_iff_perp p.val).mpr p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (card_perp_exact (.inl (1,1)))

/-- Exact binary polarity edge formula: 2e = q(q+1)^2 for the loopless graph. -/
theorem polarity_edge_exact [CharP K 2] :
    2 * (polarity K).edgeFinset.card = Fintype.card K * (Fintype.card K + 1)^2 := by
  have ha : (∑ p : Point K, if BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec p = 0 then 1 else 0 : ℕ) =
      Fintype.card K + 1 := by
    simpa only [Finset.sum_boole, Nat.cast_id, Fintype.card_subtype] using (card_absolute (K := K))
  have h : (∑ p : Point K, (polarity K).degree p) +
      (∑ p : Point K, if BinaryPolarity.vec p ⬝ᵥ BinaryPolarity.vec p = 0 then 1 else 0 : ℕ) =
      (Fintype.card K^2 + Fintype.card K + 1)*(Fintype.card K + 1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _p : Point K, (Fintype.card K + 1) :=
        sum_congr rfl (fun p _ => degree_add_absolute p)
      _ = _ := by simp only [sum_const, card_univ, card_point, smul_eq_mul]
  rw [(polarity K).sum_degrees_eq_twice_card_edges, ha] at h
  have hid : (Fintype.card K^2 + Fintype.card K + 1)*(Fintype.card K + 1) =
      Fintype.card K*(Fintype.card K+1)^2+(Fintype.card K+1) := by ring
  rw [hid] at h
  omega

end F160.Tail.BinaryCount

namespace F160.Tail
open BinaryPolarity
attribute [local instance] Classical.propDecidable
attribute [local instance] binaryFintype

/-- Closed exact edge count for the actual GF(2^k) full-three construction. -/
theorem binaryThree_edge_exact (k : ℕ) (hk : 0 < k) :
    2 * (binaryThreeGraph k).edgeFinset.card = 9 * 2^k * (2^k+1)^2 := by
  have h := BinaryCount.polarity_edge_exact (K := GaloisField 2 k)
  rw [binary_field_card k hk] at h
  rw [binaryThree_edgecard]
  nlinarith

/-- Equivalent exact integer edge formula, with ordinary Nat division by two. -/
theorem binaryThree_edge_formula (k : ℕ) (hk : 0 < k) :
    (binaryThreeGraph k).edgeFinset.card = (9 * 2^k * (2^k+1)^2) / 2 := by
  have h := binaryThree_edge_exact k hk
  omega

/-- Sharper exact-construction lower bound for the actual Mathlib extremal number. -/
theorem extremal_peak_exact_lower (k : ℕ) (hk : 0 < k) :
    9 * 2^k * (2^k+1)^2 ≤ 2 * SimpleGraph.extremalNumber (peakOrder k) F160.graph := by
  have h := SimpleGraph.card_edgeFinset_le_extremalNumber (binaryThree_free k)
  rw [binaryThree_vertexcard k hk] at h
  rw [← binaryThree_edge_exact k hk]
  exact Nat.mul_le_mul_left 2 h

open Filter
open scoped Topology

/-- Even the ACTUAL normalized edge counts (not just a lower surrogate) tend
to sqrt(3)/2 along the positive binary-field orders. -/
theorem binaryThree_normalized_edges_tendsto :
    Tendsto (fun k : ℕ => ((binaryThreeGraph k).edgeFinset.card : ℝ) /
      (peakOrder k : ℝ)^(3/2 : ℝ)) atTop (𝓝 (Real.sqrt 3 / 2)) := by
  let factor : ℕ → ℝ := fun k => ((2 : ℝ)^k+1)^2 / (((2 : ℝ)^k)^2+(2 : ℝ)^k+1)
  have hq : Tendsto (fun k : ℕ => (2 : ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hi : Tendsto (fun k : ℕ => ((2 : ℝ)^k)⁻¹) atTop (𝓝 0) := hq.inv_tendsto_atTop
  have hnum : Tendsto (fun k : ℕ => (1 + ((2 : ℝ)^k)⁻¹)^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hi).pow 2
  have hden : Tendsto (fun k : ℕ => 1 + ((2 : ℝ)^k)⁻¹ + (((2 : ℝ)^k)⁻¹)^2)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hi).add (hi.pow 2)
  have hfactor : Tendsto factor atTop (𝓝 1) := by
    have hh := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    simp only [div_one] at hh
    apply hh.congr
    intro k
    have hkq : (0 : ℝ) < (2 : ℝ)^k := by positivity
    change (1 + ((2 : ℝ)^k)⁻¹)^2 /
      (1 + ((2 : ℝ)^k)⁻¹ + (((2 : ℝ)^k)⁻¹)^2) =
      ((2 : ℝ)^k+1)^2 / (((2 : ℝ)^k)^2+(2 : ℝ)^k+1)
    field_simp
  have hlim := peakLowerRatio_tendsto.mul hfactor
  simp only [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have he : 2 * ((binaryThreeGraph k).edgeFinset.card : ℝ) =
      9 * (2 : ℝ)^k * ((2 : ℝ)^k+1)^2 := by exact_mod_cast binaryThree_edge_exact k hk
  have hb : (0 : ℝ) < ((2 : ℝ)^k)^2 + (2 : ℝ)^k + 1 := by positivity
  dsimp only [peakLowerRatio]
  rw [div_mul_eq_mul_div]
  congr 1
  calc
    _ = 9 * (2 : ℝ)^k * ((2 : ℝ)^k+1)^2 / 2 := by
      rw [peakOrder_cast]
      dsimp only [factor]
      field_simp
      ring
    _ = _ := by linarith

end F160.Tail
