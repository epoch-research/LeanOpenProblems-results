import Submission.D713LatinClosure

/-! # Near-maximal ordered intercalates force near-binary order

The count uses triples `(r,r',c)` in the original partial table. The two
permutation completions used in the proof do **not** form a Latin completion.
See `PartialLatin.finite_binary` for a finite, quantitative version.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Latin
open Filter
open scoped Classical Topology
noncomputable section

/-- Explicit estimate with adjustable tolerance: if the ordered intercalate
fraction is at least `1-e²/15`, the order is trapped near a power of two. -/
theorem PartialLatin.finite_binary {X : Type*} [Fintype X] [Nonempty X]
    {T : X → X → X → Prop} (L : PartialLatin T) {e : ℝ} (he : 0 < e) (he' : e < 1/256)
    (hδ : 15*(1 - ((intercalates T).card:ℝ)/(Fintype.card X:ℝ)^3) ≤ e^2) :
    ∃ j : ℕ, (1-e)*Fintype.card X ≤ (2:ℝ)^j ∧ (2:ℝ)^j*(1-8*e) ≤ Fintype.card X := by
  obtain ⟨f,p,ht⟩ := L.tests
  rw [← deficit_eq T] at hδ
  obtain ⟨M⟩ := ht.model he (by linarith) hδ
  exact M.binary he'

/-- Sequence version for partial Latin relations on `Fin (h i)`. No hypotheses
about completions, predicted products or approximate groups are required. -/
theorem near_maximal_intercalates {h : ℕ → ℕ} (hh : Tendsto h atTop atTop)
    (T : (i : ℕ) → Fin (h i) → Fin (h i) → Fin (h i) → Prop) (L : ∀ i, PartialLatin (T i))
    (hI : Tendsto (fun i ↦ ((intercalates (T i)).card:ℝ)/(h i:ℝ)^3) atTop (𝓝 1)) :
    ∃ j : ℕ → ℕ, Tendsto (fun i ↦ (h i:ℝ)/(2:ℝ)^(j i)) atTop (𝓝 1) := by
  let δ i := deficit (T i)
  let e i := Real.sqrt (15*δ i) + 1/(h i:ℝ)
  have pos : ∀ᶠ i in atTop, 0 < h i := hh.eventually (eventually_gt_atTop 0)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hh' := hI.const_sub 1; rw [sub_self] at hh'
    apply hh'.congr'; filter_upwards [pos] with i hi
    let : Nonempty (Fin (h i)) := ⟨⟨0,hi⟩⟩
    simpa [δ,Fintype.card_fin] using (deficit_eq (T i)).symm
  have he : Tendsto e atTop (𝓝 0) := by
    have ht := (hδ.const_mul 15).sqrt
    have h' : Tendsto (fun i ↦ (h i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hh
    simpa only [mul_zero,Real.sqrt_zero,zero_add] using ht.add (h'.const_div_atTop 1)
  let ready (i : ℕ) := 0 < h i ∧ e i < 1/256
  have eventually_ready : ∀ᶠ i in atTop, ready i := pos.and (he.eventually_lt_const (by norm_num))
  have choose_j (i) (hr : ready i) : ∃ j : ℕ,
      (1-e i)*(h i:ℝ) ≤ (2:ℝ)^j ∧ (2:ℝ)^j*(1-8*e i) ≤ h i := by
    let : Nonempty (Fin (h i)) := ⟨⟨0,hr.1⟩⟩
    have hs := Real.sqrt_nonneg (15*δ i)
    have hp : 0 < (h i:ℝ) := Nat.cast_pos.mpr hr.1
    have hpos : 0 < e i := add_pos_of_nonneg_of_pos hs (by positivity)
    have hs' := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 15) (deficit_nn (T i)))
    have hsq : 15*δ i ≤ e i ^ 2 := calc
      _ = (Real.sqrt (15*δ i))^2 := hs'.symm
      _ ≤ _ := by apply pow_le_pow_left₀ hs; dsimp only [e]; linarith only [one_div_pos.mpr hp]
    simpa only [Fintype.card_fin] using (L i).finite_binary hpos hr.2 (by rwa [← deficit_eq])
  let j (i : ℕ) := if hr : ready i then (choose_j i hr).choose else 0
  have hj (i) (hr : ready i) : (1-e i)*(h i:ℝ) ≤ (2:ℝ)^(j i) ∧ (2:ℝ)^(j i)*(1-8*e i) ≤ h i := by
    simpa only [j,dif_pos hr] using (choose_j i hr).choose_spec
  refine ⟨j,?_⟩
  have lo := (he.const_mul 8).const_sub 1
  have den := he.const_sub 1
  simp only [mul_zero,sub_zero] at lo den
  have hi := tendsto_const_nhds.div den (by norm_num : (1:ℝ) ≠ 0) (a := (1:ℝ))
  rw [div_one] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ready] with i hr
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [(hj i hr).2])
  · filter_upwards [eventually_ready] with i hr
    have H : 0 < 1 - e i := by linarith only [hr.2]
    exact (div_le_div_iff₀ (by positivity) H).mpr (by linarith only [(hj i hr).1])

end
end D713.Latin
