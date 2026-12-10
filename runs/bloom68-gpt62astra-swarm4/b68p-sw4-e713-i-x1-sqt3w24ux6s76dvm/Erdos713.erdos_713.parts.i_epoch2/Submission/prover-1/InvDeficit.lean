import Submission.InvParam
import Submission.InvTrimCount

/-!
# Transfer of common-neighbor exceptions to a restricted graph

All counts are ordered. An old exception is tested in `G`, with both endpoints
in `U`. A new bad pair is tested in `R`, using the family of rich sets from
`G`. Even an arbitrary spanning subgraph `R ≤ restrict G U` is allowed.
-/

namespace Inv713
open SimpleGraph Finset Filter
open scoped Classical Topology
noncomputable section

variable {V : Type*} [Fintype V]

/-- The codegree-weighted old exceptions, on the shore `U`, before deletion. -/
def deficitOld (G : SimpleGraph V) (U : Finset V) (b r : ℕ) : ℕ :=
  badMass G U (fun v w ↦ r < cd G v w ∨ (cd G v w = r ∧ ¬rich G U b 5 (co G v w)))

/-- The new exceptional wedge mass on the full vertex set. The candidate
cliques and the richness test still refer to the original graph `G`. -/
def deficitBad (G R : SimpleGraph V) (U : Finset V) (b r : ℕ) : ℕ :=
  badMass R univ (fun v w ↦ co R v w ∉ invCliques G U b r)

/-- Wedges with distinct, ordered endpoints. -/
def deficitWedges (R : SimpleGraph V) : ℕ :=
  ∑ v, ∑ w, if v ≠ w then cd R v w else 0

/-- The subtraction-free form of the deficit charge. On a non-exceptional
old pair its contribution on the left is at most `r²`: below `r` we have
`r*c + c ≤ r*(c+1) ≤ r²`, and at equality the old and new common sets agree. -/
theorem deficit_wedge_bound (G R : SimpleGraph V) (U : Finset V) (b r : ℕ)
    (hR : R ≤ restrict G U) :
    r * deficitWedges R + deficitBad G R U b r ≤
      r^2 * (Fintype.card V)^2 + (r+1) * deficitOld G U b r := by
  let E (v w : V) := r < cd G v w ∨ (cd G v w = r ∧ ¬rich G U b 5 (co G v w))
  let f (v w : V) := if v ≠ w ∧ E v w then cd G v w else 0
  let F (v w : V) := if v ∈ U ∧ w ∈ U then f v w else 0
  let B (v w : V) := if v ≠ w ∧ co R v w ∉ invCliques G U b r then cd R v w else 0
  have pair (v w : V) : r * (if v ≠ w then cd R v w else 0) + B v w ≤
      r^2 + (r+1) * F v w := by
    by_cases he : v = w
    · subst w; simp [B]
    by_cases hz : cd R v w = 0
    · simp [hz, B]
    obtain ⟨z, hz'⟩ := card_pos.mp (Nat.pos_of_ne_zero hz : 0 < (co R v w).card)
    obtain ⟨hv, hw⟩ := (mem_co ..).mp hz'
    have hU : v ∈ U ∧ w ∈ U := ⟨(hR hv).2.1, (hR hw).2.1⟩
    have hsub : co R v w ⊆ co G v w := by
      intro x hx
      obtain ⟨hvx, hwx⟩ := (mem_co ..).mp hx
      exact (mem_co ..).mpr ⟨(hR hvx).1, (hR hwx).1⟩
    have hcd : cd R v w ≤ cd G v w := card_le_card hsub
    have hB : B v w ≤ cd R v w := by dsimp [B]; split_ifs <;> simp
    simp only [if_pos he, F, if_pos hU, f]
    by_cases hE : E v w
    · rw [if_pos (And.intro he hE)]
      calc
        _ ≤ r * cd R v w + cd R v w := Nat.add_le_add_left hB _
        _ = (r+1) * cd R v w := by ring
        _ ≤ (r+1) * cd G v w := Nat.mul_le_mul_left _ hcd
        _ ≤ _ := Nat.le_add_left _ _
    rw [if_neg (fun hp : v ≠ w ∧ E v w ↦ hE hp.2), mul_zero, add_zero]
    have hd : cd G v w ≤ r := le_of_not_gt fun h ↦ hE (Or.inl h)
    by_cases hc : cd R v w < r
    · calc
        _ ≤ r * cd R v w + r := Nat.add_le_add_left (hB.trans hc.le) _
        _ = r * (cd R v w + 1) := by ring
        _ ≤ r * r := Nat.mul_le_mul_left _ hc
        _ = r^2 := (sq _).symm
    have hcr : cd R v w = r := by omega
    have hdr : cd G v w = r := by omega
    have hsets : co R v w = co G v w := eq_of_subset_of_card_le hsub (by change cd G v w ≤ cd R v w; omega)
    have hrich : rich G U b 5 (co G v w) := by
      by_contra hn
      exact hE (Or.inr ⟨hdr, hn⟩)
    have hmem : co R v w ∈ invCliques G U b r := mem_invCliques.mpr ⟨hcr, hsets ▸ hrich⟩
    have hB0 : B v w = 0 := if_neg fun h ↦ h.2 hmem
    rw [hB0, add_zero, hcr, sq]
  have hF : (∑ v, ∑ w, F v w) = deficitOld G U b r := by
    have row (v : V) : (∑ w, F v w) = if v ∈ U then ∑ w ∈ U, f v w else 0 := by
      by_cases hv : v ∈ U <;> simp [F, hv]
    simp only [row, sum_ite_mem_eq, deficitOld, badMass, f, E]
    congr!
  calc
    _ = ∑ v, ∑ w, (r * (if v ≠ w then cd R v w else 0) + B v w) := by
      simp only [sum_add_distrib, ← mul_sum, deficitWedges, deficitBad, badMass, B]
      congr!
    _ ≤ ∑ v, ∑ w, (r^2 + (r+1) * F v w) := sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ pair v w
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_sum, hF]
      ring

/-- Reinserting the diagonal adds one directed edge count, not twice that count. -/
theorem deficit_wedges_add_mass (R : SimpleGraph V) :
    deficitWedges R + mass R = ∑ x, (nb R x).card^2 := by
  rw [trim_sum_degree_sq_eq]
  calc
    _ = ∑ v, ∑ w, ((if v ≠ w then cd R v w else 0) +
        (if w = v then (nb R v).card else 0)) := by
      simp [deficitWedges, mass, sum_add_distrib]
    _ = _ := by
      refine sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ ?_
      by_cases he : w = v
      · subst w; simp [cd, co]
      · simp [he, Ne.symm he]

/-- Finite transfer certificate. It works for every order and every `r`, with
no density, freeness, clique-disjointness, or nonemptiness hypotheses. -/
theorem deficit_finite_of_le (G R : SimpleGraph V) (U : Finset V) (b r : ℕ)
    (hR : R ≤ restrict G U) :
    let n := Fintype.card V
    r * (mass R)^2 + n * deficitBad G R U b r ≤
      r^2 * n^3 + n * ((r+1) * deficitOld G U b r + r * mass R) := by
  let n := Fintype.card V
  have hC : (mass R)^2 ≤ n * (deficitWedges R + mass R) := by
    rw [deficit_wedges_add_mass]; exact trim_cauchy R
  calc
    _ ≤ r * (n * (deficitWedges R + mass R)) + n * deficitBad G R U b r :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hC) _
    _ = n * (r * deficitWedges R + deficitBad G R U b r) + n * (r * mass R) := by ring
    _ ≤ n * (r^2 * n^2 + (r+1) * deficitOld G U b r) + n * (r * mass R) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (deficit_wedge_bound G R U b r hR)) _
    _ = _ := by ring

/-- The restriction case, in the notation of the inverse argument. -/
theorem deficit_finite (G : SimpleGraph V) (U : Finset V) (b r : ℕ) :
    let R := restrict G U
    let n := Fintype.card V
    r * (mass R)^2 + n * deficitBad G R U b r ≤
      r^2 * n^3 + n * ((r+1) * deficitOld G U b r + r * mass R) :=
  deficit_finite_of_le G _ U b r le_rfl

/-- Real normalized bound; the square of `invP n` is exactly `n³`. -/
theorem deficit_normalized_of_le (G R : SimpleGraph V) (U : Finset V) (b r : ℕ)
    (hR : R ≤ restrict G U) (hn : 0 < Fintype.card V) :
    let n := Fintype.card V
    let m : ℝ := mass R
    (deficitBad G R U b r : ℝ) / (n : ℝ)^2 ≤
      (r : ℝ)^2 - r * (m / invP n)^2 + ((r : ℝ)+1) * ((deficitOld G U b r : ℝ) / (n : ℝ)^2) +
        r * (m / (n : ℝ)^2) := by
  let n := Fintype.card V
  have hh : (r : ℝ) * (mass R : ℝ)^2 + (n : ℝ) * deficitBad G R U b r ≤
      (r : ℝ)^2 * (n : ℝ)^3 + n * (((r : ℝ)+1) * deficitOld G U b r + r * (mass R : ℝ)) := by
    exact_mod_cast deficit_finite_of_le G R U b r hR
  have hp : (invP n)^2 = (n : ℝ)^3 := by
    rw [invP, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  dsimp [n] at hh hp
  dsimp only
  rw [div_pow, hp]
  field_simp [(Nat.cast_pos.mpr hn : 0 < (Fintype.card V : ℝ)).ne']
  nlinarith only [hh]

section Limits
variable {ι : Type*} {l : Filter ι} {A : ι → Type*} [∀ i, Fintype (A i)]

/-- A further spanning deletion of the restricted graph is allowed, even if
containment holds only eventually. Threshold `b`, shores, graphs, and vertex
types may vary with the index. No positivity assumption on the fixed `r`. -/
theorem deficit_limit_of_le (G R : (i : ι) → SimpleGraph (A i)) (U : (i : ι) → Finset (A i))
    (b : ι → ℕ) (r : ℕ) (hR : ∀ᶠ i in l, R i ≤ restrict (G i) (U i))
    (hn : Tendsto (fun i ↦ Fintype.card (A i)) l atTop)
    (hF : Tendsto (fun i ↦ (deficitOld (G i) (U i) (b i) r : ℝ) / (Fintype.card (A i) : ℝ)^2) l (𝓝 0))
    (hm : Tendsto (fun i ↦ (mass (R i) : ℝ) / invP (Fintype.card (A i))) l (𝓝 (Real.sqrt r))) :
    Tendsto (fun i ↦ (deficitBad (G i) (R i) (U i) (b i) r : ℝ) / (Fintype.card (A i) : ℝ)^2) l (𝓝 0) := by
  let n (i : ι) := Fintype.card (A i)
  let m (i : ι) : ℝ := mass (R i)
  let d (i : ι) := m i / invP (n i)
  let f (i : ι) := (deficitOld (G i) (U i) (b i) r : ℝ) / (n i : ℝ)^2
  change Tendsto d l (𝓝 (Real.sqrt r)) at hm
  change Tendsto f l (𝓝 0) at hF
  have hn' : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hpow : Tendsto (fun i ↦ (n i : ℝ)^(-(1/2) : ℝ)) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp hn'
  have hm₂ : Tendsto (fun i ↦ m i / (n i : ℝ)^2) l (𝓝 0) := by
    have hmul := hm.mul hpow
    rw [mul_zero] at hmul
    apply hmul.congr'
    filter_upwards [hn'.eventually_gt_atTop 0] with i hi
    change (m i / (n i : ℝ)^(3/2 : ℝ)) * (n i : ℝ)^(-(1/2) : ℝ) = m i / (n i : ℝ)^2
    rw [show -(1/2 : ℝ) = 3/2-2 by norm_num, Real.rpow_sub hi, Real.rpow_two]
    field_simp
  have hlim : Tendsto (fun i ↦ (r : ℝ)^2 - r*(d i)^2 + ((r : ℝ)+1)*f i + r*(m i / (n i : ℝ)^2)) l (𝓝 0) := by
    convert (((tendsto_const_nhds (x := (r : ℝ)^2)).sub ((hm.pow 2).const_mul (r : ℝ))).add
      (hF.const_mul ((r : ℝ)+1))).add (hm₂.const_mul (r : ℝ)) using 2
    rw [Real.sq_sqrt (Nat.cast_nonneg r)]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun i ↦ by positivity) ?_
  filter_upwards [hR, hn.eventually_gt_atTop 0] with i hi hni
  exact deficit_normalized_of_le (G i) (R i) (U i) (b i) r hi hni

/-- At the limiting mass `√r n^(3/2)`, old exceptional mass `o(n²)` implies
new exceptional mass `o(n²)` for the spanning restriction. -/
theorem deficit_limit (G : (i : ι) → SimpleGraph (A i)) (U : (i : ι) → Finset (A i))
    (b : ι → ℕ) (r : ℕ) (hn : Tendsto (fun i ↦ Fintype.card (A i)) l atTop)
    (hF : Tendsto (fun i ↦ (deficitOld (G i) (U i) (b i) r : ℝ) / (Fintype.card (A i) : ℝ)^2) l (𝓝 0))
    (hm : Tendsto (fun i ↦ (mass (restrict (G i) (U i)) : ℝ) / invP (Fintype.card (A i))) l (𝓝 (Real.sqrt r))) :
    Tendsto (fun i ↦ (deficitBad (G i) (restrict (G i) (U i)) (U i) (b i) r : ℝ) /
      (Fintype.card (A i) : ℝ)^2) l (𝓝 0) :=
  deficit_limit_of_le G _ U b r (.of_forall fun _ ↦ le_rfl) hn hF hm

/-- Version on `Fin (n i)` with no cardinality rewrites in the interface. -/
theorem deficit_limit_fin (n : ι → ℕ) (G R : (i : ι) → SimpleGraph (Fin (n i)))
    (U : (i : ι) → Finset (Fin (n i))) (b : ι → ℕ) (r : ℕ)
    (hR : ∀ᶠ i in l, R i ≤ restrict (G i) (U i)) (hn : Tendsto n l atTop)
    (hF : Tendsto (fun i ↦ (deficitOld (G i) (U i) (b i) r : ℝ) / (n i : ℝ)^2) l (𝓝 0))
    (hm : Tendsto (fun i ↦ (mass (R i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r))) :
    Tendsto (fun i ↦ (deficitBad (G i) (R i) (U i) (b i) r : ℝ) / (n i : ℝ)^2) l (𝓝 0) := by
  simpa only [Fintype.card_fin] using deficit_limit_of_le G R U b r hR
    (by simpa only [Fintype.card_fin] using hn) (by simpa only [Fintype.card_fin] using hF)
    (by simpa only [Fintype.card_fin] using hm)

open Asymptotics in
/-- Little-o form of `deficit_limit_of_le`, with the same mass hypothesis. -/
theorem deficit_isLittleO_of_le (G R : (i : ι) → SimpleGraph (A i)) (U : (i : ι) → Finset (A i))
    (b : ι → ℕ) (r : ℕ) (hR : ∀ᶠ i in l, R i ≤ restrict (G i) (U i))
    (hn : Tendsto (fun i ↦ Fintype.card (A i)) l atTop)
    (hF : (fun i ↦ (deficitOld (G i) (U i) (b i) r : ℝ)) =o[l] (fun i ↦ (Fintype.card (A i) : ℝ)^2))
    (hm : Tendsto (fun i ↦ (mass (R i) : ℝ) / invP (Fintype.card (A i))) l (𝓝 (Real.sqrt r))) :
    (fun i ↦ (deficitBad (G i) (R i) (U i) (b i) r : ℝ)) =o[l] (fun i ↦ (Fintype.card (A i) : ℝ)^2) := by
  apply isLittleO_of_tendsto' ?_ (deficit_limit_of_le G R U b r hR hn hF.tendsto_div_nhds_zero hm)
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  have hp : 0 < (Fintype.card (A i) : ℝ)^2 := by positivity
  exact fun h ↦ (hp.ne' h).elim

end Limits
end
end Inv713
