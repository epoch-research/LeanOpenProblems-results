import Submission.Counterexample
import Submission.FlagMoments

/-!
# Blowup Edge-Frames, `(4 / 25)`-Core Peeling, Local Cut Optimality, and Fiber Omission

This module formalizes the geometric and inductive properties of edge-frames on the uniform
`M`-blowup `(blowupGraph G M, blowupWeight w M)` used by the 6-sector Flag Algebra certificate:
1. `liftCut M c`: lifting cuts `c : V → Bool` to `V × Fin M → Bool`, preserving `monoWeight`,
   `weightedDeg`, and `monoDeg` identically for every `M ≥ 1`.
2. `peelCore H bw R`: greedy `(4 / 25)`-core peeling on any finite loopless weighted graph `(H, bw)`
   and subset `R`, proving:
   - `peelCore_subset` (`R' ⊆ R`),
   - `peelCore_deg_ge` (`CoreDeg_Rp`: every `x ∈ R'` has `deg_{R'}(x) ≥ (4 / 25) bw(R')`),
   - `peelCore_edges_le` (`Peel_P`: peeled edges `≤ (2 / 25) bw(P)^2 + (4 / 25) bw(P) bw(R') + (2 / 25) ∑_{x ∈ P} bw(x)^2`),
   - `blowupWeight_sum_sq_le` (`∑_{p ∈ P} bw(p)^2 ≤ 1 / M` when `w ≥ 0`, `∑ w = 1`).
3. `subMono H bw S c`: induced subset minimum-monochromatic-weight cuts `(P_+, P_-)` and
   `(R'_+, R'_-)`, proving 1-vertex flip optimality (`subMono_flip1_nonneg`) and randomized
   sub-block `1 / 2`-flip optimality (`subMono_half_flip_subblock_nonneg`, i.e. `SubIH`).
4. Fiber-invariance of blowup edge-frames `(A, B, R)` and global KKT relative signs `s(p)`,
   guaranteeing that every Zero-Zone forbid mask omits at least one full fiber `{x₀} × Fin M`.
-/

open SimpleGraph BigOperators

namespace Erdos23

section LiftCut

/-- Lift a boolean cut `c : V → Bool` to the uniform `M`-blowup `V × Fin M`. -/
def liftCut {V : Type*} (M : ℕ) (c : V → Bool) : V × Fin M → Bool :=
  fun p => c p.1

lemma monoWeight_blowup_liftCut {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) {M : ℕ} (hM : 1 ≤ M) (c : V → Bool) :
    monoWeight (blowupGraph G M) (blowupWeight w M) (liftCut M c) = monoWeight G w c := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  unfold monoWeight blowupGraph blowupWeight liftCut
  congr 1
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h : G.Adj u v ∧ c u = c v
  · rw [if_pos h, if_pos h]; field_simp
  · rw [if_neg h, if_neg h]; ring

lemma weightedDeg_blowup {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) {M : ℕ} (hM : 1 ≤ M) (p : V × Fin M) :
    weightedDeg (blowupGraph G M) (blowupWeight w M) p = weightedDeg G w p.1 := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  unfold weightedDeg blowupGraph blowupWeight
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h : G.Adj p.1 y
  · rw [if_pos h, if_pos h]; field_simp
  · rw [if_neg h, if_neg h]; ring

lemma monoDeg_blowup_liftCut {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) {M : ℕ} (hM : 1 ≤ M) (c : V → Bool) (p : V × Fin M) :
    monoDeg (blowupGraph G M) (blowupWeight w M) (liftCut M c) p = monoDeg G w c p.1 := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  unfold monoDeg blowupGraph blowupWeight liftCut
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h : G.Adj p.1 y ∧ c p.1 = c y
  · rw [if_pos h, if_pos h]; field_simp
  · rw [if_neg h, if_neg h]; ring

lemma blowupWeight_sum_univ {V : Type*} [Fintype V] (w : V → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ p : V × Fin M, blowupWeight w M p) = ∑ x : V, w x := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  unfold blowupWeight
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma blowupWeight_sum_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : V, w x = 1)
    {M : ℕ} (hM : 1 ≤ M) (P : Finset (V × Fin M)) :
    (∑ p ∈ P, (blowupWeight w M p) ^ 2) ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hbw_nn : ∀ p : V × Fin M, 0 ≤ blowupWeight w M p := fun p =>
    div_nonneg (hw_nn p.1) hM_pos.le
  have hw_le_one : ∀ x : V, w x ≤ 1 := fun x => by
    have h := Finset.single_le_sum (fun y _ => hw_nn y) (Finset.mem_univ x)
    linarith
  have hbw_le : ∀ p : V × Fin M, blowupWeight w M p ≤ 1 / (M : ℝ) := fun p => by
    unfold blowupWeight
    exact div_le_div_of_nonneg_right (hw_le_one p.1) hM_pos.le
  calc (∑ p ∈ P, (blowupWeight w M p) ^ 2)
      = ∑ p ∈ P, blowupWeight w M p * blowupWeight w M p := by
        refine Finset.sum_congr rfl fun p _ => sq _
    _ ≤ ∑ p ∈ P, (1 / (M : ℝ)) * blowupWeight w M p := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact mul_le_mul_of_nonneg_right (hbw_le p) (hbw_nn p)
    _ = (1 / (M : ℝ)) * ∑ p ∈ P, blowupWeight w M p := by rw [← Finset.mul_sum]
    _ ≤ (1 / (M : ℝ)) * ∑ p : V × Fin M, blowupWeight w M p := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) (fun p _ _ => hbw_nn p)
    _ = 1 / (M : ℝ) := by rw [blowupWeight_sum_univ w hM, hw_sum, mul_one]

end LiftCut

section CorePeeling

open Classical in
/-- Weighted degree of `x` into a subset `S : Finset W`. -/
noncomputable def subDeg {W : Type*} (H : SimpleGraph W) (bw : W → ℝ)
    (S : Finset W) (x : W) : ℝ :=
  ∑ y ∈ S, if H.Adj x y then bw y else 0

/-- Total weight of a subset `S : Finset W`. -/
def subWeight {W : Type*} (bw : W → ℝ) (S : Finset W) : ℝ :=
  ∑ y ∈ S, bw y

open Classical in
/-- Greedy `(4 / 25)`-core peeling of `S`: repeatedly erases any vertex `x ∈ S` with
`subDeg H bw S x < (4 / 25) * subWeight bw S` until every remaining vertex has degree
at least `(4 / 25)` of the remaining weight. -/
noncomputable def peelCore {W : Type*} (H : SimpleGraph W) (bw : W → ℝ)
    (S : Finset W) : Finset W :=
  if h : ∃ x ∈ S, subDeg H bw S x < (4 / 25 : ℝ) * subWeight bw S then
    have : (S.erase (Classical.choose h)).card < S.card :=
      Finset.card_erase_lt_of_mem (Classical.choose_spec h).1
    peelCore H bw (S.erase (Classical.choose h))
  else
    S
termination_by S.card

open Classical in
lemma peelCore_subset {W : Type*} (H : SimpleGraph W) (bw : W → ℝ) (S : Finset W) :
    peelCore H bw S ⊆ S := by
  unfold peelCore
  split_ifs with h
  · have hmem : Classical.choose h ∈ S := (Classical.choose_spec h).1
    have hcard : (S.erase (Classical.choose h)).card < S.card :=
      Finset.card_erase_lt_of_mem hmem
    exact (peelCore_subset H bw (S.erase (Classical.choose h))).trans (Finset.erase_subset _ _)
  · exact Finset.Subset.refl S
termination_by S.card

open Classical in
/-- **`CoreDeg_Rp`**: Every vertex in `R' = peelCore H bw S` has internal weighted degree
at least `(4 / 25) * subWeight bw R'`. -/
lemma peelCore_deg_ge {W : Type*} (H : SimpleGraph W) (bw : W → ℝ) (S : Finset W) :
    ∀ x ∈ peelCore H bw S,
      (4 / 25 : ℝ) * subWeight bw (peelCore H bw S) ≤ subDeg H bw (peelCore H bw S) x := by
  unfold peelCore
  split_ifs with h
  · have hmem : Classical.choose h ∈ S := (Classical.choose_spec h).1
    have hcard : (S.erase (Classical.choose h)).card < S.card :=
      Finset.card_erase_lt_of_mem hmem
    exact peelCore_deg_ge H bw (S.erase (Classical.choose h))
  · push Not at h
    exact h
termination_by S.card

open Classical in
/-- **`Peel_P`**: For `R' = peelCore H bw S` and `P = S \ R'`, the total weight of edges inside `P`
plus edges between `P` and `R'` is bounded by
`(2 / 25) * bw(P)^2 + (4 / 25) * bw(P) * bw(R') + (2 / 25) * ∑_{x ∈ P} bw(x)^2`. -/
lemma peelCore_edges_le {W : Type*} (H : SimpleGraph W) (bw : W → ℝ)
    (S : Finset W) (hbw : ∀ x ∈ S, 0 ≤ bw x) :
    let R' := peelCore H bw S
    let P := S \ R'
    (∑ x ∈ S, ∑ y ∈ S,
      if ((x ∈ P ∧ (y ∈ P ∨ y ∈ R')) ∨ (x ∈ R' ∧ y ∈ P)) ∧ H.Adj x y then
        (1 / 2 : ℝ) * bw x * bw y
      else 0) ≤
    (2 / 25 : ℝ) * (subWeight bw P) ^ 2 +
      (4 / 25 : ℝ) * subWeight bw P * subWeight bw R' +
      (2 / 25 : ℝ) * (∑ x ∈ P, bw x ^ 2) := by
  classical
  revert hbw
  refine Finset.strongInductionOn (p := fun S =>
    (∀ x ∈ S, 0 ≤ bw x) →
    let R' := peelCore H bw S
    let P := S \ R'
    (∑ x ∈ S, ∑ y ∈ S,
      if ((x ∈ P ∧ (y ∈ P ∨ y ∈ R')) ∨ (x ∈ R' ∧ y ∈ P)) ∧ H.Adj x y then
        (1 / 2 : ℝ) * bw x * bw y
      else 0) ≤
    (2 / 25 : ℝ) * (subWeight bw P) ^ 2 +
      (4 / 25 : ℝ) * subWeight bw P * subWeight bw R' +
      (2 / 25 : ℝ) * (∑ x ∈ P, bw x ^ 2)) S ?_
  intro S ih hbw
  dsimp only
  by_cases h : ∃ x ∈ S, subDeg H bw S x < (4 / 25 : ℝ) * subWeight bw S
  · have hpeel : peelCore H bw S = peelCore H bw (S.erase (Classical.choose h)) := by
      rw [peelCore, dif_pos h]
    set x₀ := Classical.choose h
    have hx₀_mem : x₀ ∈ S := (Classical.choose_spec h).1
    have hx₀_deg : subDeg H bw S x₀ < (4 / 25 : ℝ) * subWeight bw S := (Classical.choose_spec h).2
    set S' := S.erase x₀
    have hS'_ssu : S' ⊂ S := Finset.erase_ssubset hx₀_mem
    have hbw' : ∀ x ∈ S', 0 ≤ bw x := fun x hx => hbw x (Finset.erase_subset x₀ S hx)
    have h_ih := ih S' hS'_ssu hbw'
    dsimp only at h_ih
    rw [hpeel]
    set R' := peelCore H bw S'
    have hR'_sub : R' ⊆ S' := peelCore_subset H bw S'
    have hx₀_not_S' : x₀ ∉ S' := by simp [S']
    have hx₀_not_R' : x₀ ∉ R' := fun hm => hx₀_not_S' (hR'_sub hm)
    set P' := S' \ R'
    set P := S \ R'
    have hx₀_not_P' : x₀ ∉ P' := fun hm => hx₀_not_S' (Finset.sdiff_subset hm)
    have hP_eq : P = insert x₀ P' := by
      ext z
      simp only [P, P', S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hzS, hzR⟩
        by_cases hzx : z = x₀
        · exact Or.inl hzx
        · exact Or.inr ⟨⟨hzx, hzS⟩, hzR⟩
      · rintro (rfl | ⟨⟨_, hzS⟩, hzR⟩)
        · exact ⟨hx₀_mem, hx₀_not_R'⟩
        · exact ⟨hzS, hzR⟩
    have hS_eq : S = insert x₀ S' := (Finset.insert_erase hx₀_mem).symm
    have h_pred_S' : ∀ z ∈ S', (z ∈ P' ∨ z ∈ R') := fun z hz => by
      by_cases hzR : z ∈ R'
      · exact Or.inr hzR
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hz, hzR⟩)
    have h_pred_P : ∀ z ∈ S', (z ∈ P ↔ z ∈ P') := fun z hz => by
      rw [hP_eq, Finset.mem_insert]
      exact ⟨fun h => h.resolve_left (fun hzx => hx₀_not_S' (hzx ▸ hz)), Or.inr⟩
    -- Decompose the double sum over S = insert x₀ S'
    let f : W → W → ℝ := fun x y =>
      if ((x ∈ P ∧ (y ∈ P ∨ y ∈ R')) ∨ (x ∈ R' ∧ y ∈ P)) ∧ H.Adj x y then
        (1 / 2 : ℝ) * bw x * bw y else 0
    let f' : W → W → ℝ := fun x y =>
      if ((x ∈ P' ∧ (y ∈ P' ∨ y ∈ R')) ∨ (x ∈ R' ∧ y ∈ P')) ∧ H.Adj x y then
        (1 / 2 : ℝ) * bw x * bw y else 0
    have hf_diag : f x₀ x₀ = 0 := by simp [f]
    have hx₀_in_P : x₀ ∈ P := by rw [hP_eq]; exact Finset.mem_insert_self x₀ P'
    have hf_row : ∀ y ∈ S', f x₀ y = if H.Adj x₀ y then (1 / 2 : ℝ) * bw x₀ * bw y else 0 := by
      intro y hy
      dsimp only [f]
      have hy_union : y ∈ P ∨ y ∈ R' := by
        rcases h_pred_S' y hy with hyP' | hyR'
        · exact Or.inl ((h_pred_P y hy).mpr hyP')
        · exact Or.inr hyR'
      have hcond : (x₀ ∈ P ∧ (y ∈ P ∨ y ∈ R')) ∨ (x₀ ∈ R' ∧ y ∈ P) :=
        Or.inl ⟨hx₀_in_P, hy_union⟩
      by_cases hadj : H.Adj x₀ y
      · rw [if_pos ⟨hcond, hadj⟩, if_pos hadj]
      · rw [if_neg (fun h => hadj h.2), if_neg hadj]
    have hf_col : ∀ x ∈ S', f x x₀ = if H.Adj x₀ x then (1 / 2 : ℝ) * bw x₀ * bw x else 0 := by
      intro x hx
      dsimp only [f]
      have hx_union : x ∈ P ∨ x ∈ R' := by
        rcases h_pred_S' x hx with hxP' | hxR'
        · exact Or.inl ((h_pred_P x hx).mpr hxP')
        · exact Or.inr hxR'
      have hcond : (x ∈ P ∧ (x₀ ∈ P ∨ x₀ ∈ R')) ∨ (x ∈ R' ∧ x₀ ∈ P) := by
        rcases hx_union with hxP | hxR
        · exact Or.inl ⟨hxP, Or.inl hx₀_in_P⟩
        · exact Or.inr ⟨hxR, hx₀_in_P⟩
      by_cases hadj : H.Adj x₀ x
      · rw [if_pos ⟨hcond, hadj.symm⟩, if_pos hadj]; ring
      · rw [if_neg (fun h => hadj h.2.symm), if_neg hadj]
    have hf_inner : ∀ x ∈ S', ∀ y ∈ S', f x y = f' x y := by
      intro x hx y hy
      dsimp only [f, f']
      simp only [h_pred_P x hx, h_pred_P y hy]
    have h_sum_split :
        (∑ x ∈ S, ∑ y ∈ S, f x y) =
        (∑ x ∈ S', ∑ y ∈ S', f' x y) + bw x₀ * subDeg H bw S' x₀ := by
      have h1 : (∑ y ∈ S, f x₀ y) = (1 / 2 : ℝ) * bw x₀ * subDeg H bw S' x₀ := by
        rw [hS_eq, Finset.sum_insert hx₀_not_S', hf_diag, zero_add]
        unfold subDeg
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [hf_row y hy]
        split_ifs <;> ring
      have h2 : (∑ x ∈ S', ∑ y ∈ S, f x y) =
          (1 / 2 : ℝ) * bw x₀ * subDeg H bw S' x₀ + ∑ x ∈ S', ∑ y ∈ S', f' x y := by
        have h_each : ∀ x ∈ S', (∑ y ∈ S, f x y) = f x x₀ + ∑ y ∈ S', f' x y := by
          intro x hx
          conv_lhs => rw [hS_eq]
          rw [Finset.sum_insert hx₀_not_S']
          congr 1
          exact Finset.sum_congr rfl fun y hy => hf_inner x hx y hy
        rw [Finset.sum_congr rfl h_each, Finset.sum_add_distrib]
        congr 1
        unfold subDeg
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hf_col x hx]
        split_ifs <;> ring
      conv_lhs => rw [hS_eq]
      rw [Finset.sum_insert hx₀_not_S', ← hS_eq, h1, h2]
      ring
    have h_deg_eq : subDeg H bw S' x₀ = subDeg H bw S x₀ := by
      unfold subDeg
      conv_rhs => rw [hS_eq]
      rw [Finset.sum_insert hx₀_not_S', if_neg (H.loopless.irrefl x₀), zero_add]
    have h_wP : subWeight bw P = bw x₀ + subWeight bw P' := by
      unfold subWeight
      rw [hP_eq, Finset.sum_insert hx₀_not_P']
    have h_wS' : subWeight bw P' + subWeight bw R' = subWeight bw S' := by
      unfold subWeight
      exact Finset.sum_sdiff hR'_sub
    have h_wS : subWeight bw S = bw x₀ + subWeight bw S' := by
      unfold subWeight
      rw [hS_eq, Finset.sum_insert hx₀_not_S']
    have h_sqP : (∑ x ∈ P, bw x ^ 2) = bw x₀ ^ 2 + ∑ x ∈ P', bw x ^ 2 := by
      rw [hP_eq, Finset.sum_insert hx₀_not_P']
    have hbw0 : 0 ≤ bw x₀ := hbw x₀ hx₀_mem
    have h_step : bw x₀ * subDeg H bw S' x₀ ≤ (4 / 25 : ℝ) * bw x₀ * subWeight bw S := by
      rw [h_deg_eq]
      linarith [mul_le_mul_of_nonneg_left hx₀_deg.le hbw0]
    change (∑ x ∈ S, ∑ y ∈ S, f x y) ≤ _
    change (∑ x ∈ S', ∑ y ∈ S', f' x y) ≤ _ at h_ih
    rw [h_sum_split, h_wP, h_sqP]
    rw [h_wS, ← h_wS'] at h_step
    nlinarith
  · have hpeel : peelCore H bw S = S := by rw [peelCore, dif_neg h]
    rw [hpeel, Finset.sdiff_self]
    have h0 : subWeight bw (∅ : Finset W) = 0 := by simp [subWeight]
    simp [h0]

end CorePeeling

section SubMonoOpt

open Classical in
/-- Monochromatic edge weight of boolean cut `c` restricted to subset `S : Finset W`. -/
noncomputable def subMono {W : Type*} (H : SimpleGraph W) (bw : W → ℝ)
    (S : Finset W) (c : W → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c x = c y then bw x * bw y else 0

open Classical in
/-- Existence of a boolean cut `c_S : W → Bool` minimizing `subMono H bw S` on any finite `S`. -/
lemma exists_min_subMono {W : Type*} (H : SimpleGraph W) (bw : W → ℝ) (S : Finset W) :
    ∃ c_S : W → Bool, ∀ c : W → Bool, subMono H bw S c_S ≤ subMono H bw S c := by
  classical
  let extendCut : (S → Bool) → (W → Bool) := fun f x => if hx : x ∈ S then f ⟨x, hx⟩ else false
  let restrictCut : (W → Bool) → (S → Bool) := fun c p => c p.1
  have h_eq : ∀ c : W → Bool, subMono H bw S (extendCut (restrictCut c)) = subMono H bw S c := by
    intro c
    unfold subMono
    congr 1
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    simp [extendCut, restrictCut, hx, hy]
  obtain ⟨f₀, _, hf₀⟩ := Finset.exists_mem_eq_inf'
    (⟨fun _ => false, Finset.mem_univ _⟩ : (Finset.univ : Finset (S → Bool)).Nonempty)
    (fun f => subMono H bw S (extendCut f))
  refine ⟨extendCut f₀, fun c => ?_⟩
  rw [← h_eq c, ← hf₀]
  exact Finset.inf'_le _ (Finset.mem_univ (restrictCut c))

open Classical in
/-- **`Flip1` on `S`**: If `c_S` minimizes `subMono H bw S` and `0 ≤ bw x₀` (`x₀ ∈ S`), wait: if `0 < bw x₀`,
then `∑_{y ∈ S, x₀ ~ y} (if c_S x₀ ≠ c_S y then bw y else -bw y) ≥ 0`. And multiplying by `bw x₀`
holds unconditionally without even `0 < bw x₀`! When `0 < bw x₀`, we can cancel `bw x₀`. -/
lemma subMono_flip1_nonneg {W : Type*} (H : SimpleGraph W) (bw : W → ℝ)
    (S : Finset W) (c_S : W → Bool)
    (hmin : ∀ c : W → Bool, subMono H bw S c_S ≤ subMono H bw S c)
    {x₀ : W} (hx₀ : x₀ ∈ S) (hbw0 : 0 < bw x₀) :
    0 ≤ ∑ y ∈ S, if H.Adj x₀ y then (if c_S x₀ ≠ c_S y then bw y else -bw y) else 0 := by
  classical
  let c' : W → Bool := fun z => if z = x₀ then !c_S x₀ else c_S z
  have hle := hmin c'
  let S' := S.erase x₀
  have hS : S = insert x₀ S' := (Finset.insert_erase hx₀).symm
  have hx₀_not : x₀ ∉ S' := by simp [S']
  have h_diff : subMono H bw S c' - subMono H bw S c_S =
      bw x₀ * ∑ y ∈ S, if H.Adj x₀ y then (if c_S x₀ ≠ c_S y then bw y else -bw y) else 0 := by
    unfold subMono
    rw [← mul_sub]
    have h_inner_eq : ∀ x ∈ S', ∀ y ∈ S',
        (if H.Adj x y ∧ c' x = c' y then bw x * bw y else 0) =
        (if H.Adj x y ∧ c_S x = c_S y then bw x * bw y else 0) := by
      intro x hx y hy
      have hx_ne : x ≠ x₀ := Finset.ne_of_mem_erase hx
      have hy_ne : y ≠ x₀ := Finset.ne_of_mem_erase hy
      simp [c', hx_ne, hy_ne]
    have h_split : ∀ c : W → Bool,
        (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c x = c y then bw x * bw y else 0) =
        2 * (∑ y ∈ S', if H.Adj x₀ y ∧ c x₀ = c y then bw x₀ * bw y else 0) +
        ∑ x ∈ S', ∑ y ∈ S', if H.Adj x y ∧ c x = c y then bw x * bw y else 0 := by
      intro c
      conv_lhs => rw [hS]
      rw [Finset.sum_insert hx₀_not]
      have h_row0 : (∑ y ∈ S, if H.Adj x₀ y ∧ c x₀ = c y then bw x₀ * bw y else 0) =
          ∑ y ∈ S', if H.Adj x₀ y ∧ c x₀ = c y then bw x₀ * bw y else 0 := by
        conv_lhs => rw [hS]
        rw [Finset.sum_insert hx₀_not, if_neg (fun h => H.loopless.irrefl x₀ h.1), zero_add]
      have h_rows : (∑ x ∈ S', ∑ y ∈ S, if H.Adj x y ∧ c x = c y then bw x * bw y else 0) =
          (∑ x ∈ S', if H.Adj x₀ x ∧ c x₀ = c x then bw x₀ * bw x else 0) +
          ∑ x ∈ S', ∑ y ∈ S', if H.Adj x y ∧ c x = c y then bw x * bw y else 0 := by
        have heach : ∀ x ∈ S',
            (∑ y ∈ S, if H.Adj x y ∧ c x = c y then bw x * bw y else 0) =
            (if H.Adj x₀ x ∧ c x₀ = c x then bw x₀ * bw x else 0) +
            ∑ y ∈ S', if H.Adj x y ∧ c x = c y then bw x * bw y else 0 := by
          intro x _
          conv_lhs => rw [hS]
          rw [Finset.sum_insert hx₀_not]
          congr 1
          by_cases hp : H.Adj x₀ x ∧ c x₀ = c x
          · rw [if_pos ⟨hp.1.symm, hp.2.symm⟩, if_pos hp]; ring
          · rw [if_neg (fun h => hp ⟨h.1.symm, h.2.symm⟩), if_neg hp]
        rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib]
      rw [← hS, h_row0, h_rows]
      ring
    rw [h_split c', h_split c_S]
    have h_canc :
        (∑ x ∈ S', ∑ y ∈ S', if H.Adj x y ∧ c' x = c' y then bw x * bw y else 0) =
        (∑ x ∈ S', ∑ y ∈ S', if H.Adj x y ∧ c_S x = c_S y then bw x * bw y else 0) :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => h_inner_eq x hx y hy
    rw [h_canc]
    have h_rhs_S' :
        (∑ y ∈ S, if H.Adj x₀ y then (if c_S x₀ ≠ c_S y then bw y else -bw y) else 0) =
        ∑ y ∈ S', if H.Adj x₀ y then (if c_S x₀ ≠ c_S y then bw y else -bw y) else 0 := by
      conv_lhs => rw [hS]
      rw [Finset.sum_insert hx₀_not, if_neg (H.loopless.irrefl x₀), zero_add]
    rw [h_rhs_S']
    have h_sub_sum :
        (2 * (∑ y ∈ S', if H.Adj x₀ y ∧ c' x₀ = c' y then bw x₀ * bw y else 0) +
          ∑ x ∈ S', ∑ y ∈ S', if H.Adj x y ∧ c_S x = c_S y then bw x * bw y else 0) -
        (2 * (∑ y ∈ S', if H.Adj x₀ y ∧ c_S x₀ = c_S y then bw x₀ * bw y else 0) +
          ∑ x ∈ S', ∑ y ∈ S', if H.Adj x y ∧ c_S x = c_S y then bw x * bw y else 0) =
        2 * ∑ y ∈ S', ((if H.Adj x₀ y ∧ c' x₀ = c' y then bw x₀ * bw y else 0) -
          (if H.Adj x₀ y ∧ c_S x₀ = c_S y then bw x₀ * bw y else 0)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [h_sub_sum]
    have h_term : ∀ y ∈ S',
        (if H.Adj x₀ y ∧ c' x₀ = c' y then bw x₀ * bw y else 0) -
        (if H.Adj x₀ y ∧ c_S x₀ = c_S y then bw x₀ * bw y else 0) =
        bw x₀ * (if H.Adj x₀ y then (if c_S x₀ ≠ c_S y then bw y else -bw y) else 0) := by
      intro y hy
      have hy_ne : y ≠ x₀ := Finset.ne_of_mem_erase hy
      by_cases hadj : H.Adj x₀ y
      · rcases Bool.dichotomy (c_S x₀) with hc0 | hc0 <;>
          rcases Bool.dichotomy (c_S y) with hcy | hcy <;>
          simp [c', hy_ne, hadj, hc0, hcy]
      · simp [hadj]
    rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum]
    ring
  have hdiff_nn : 0 ≤ subMono H bw S c' - subMono H bw S c_S := sub_nonneg.mpr hle
  rw [h_diff] at hdiff_nn
  exact nonneg_of_mul_nonneg_right hdiff_nn hbw0

open Classical in
/-- **`SubIH` on `S`**: If `c_S` minimizes `subMono H bw S`, `b : Bool`, and the side
`S_b = S.filter (fun x => c_S x = b)` admits a boolean cut `c_sub` with `subMono H bw S_b c_sub ≤ M_b`,
then averaging `c_sub` and `!c_sub` on `S_b` (keeping `S \ S_b` fixed at `!b`) yields:
`0 ≤ M_b - (1 / 2) * (∑_{x, y ∈ S_b, x ~ y} bw x * bw y) + (1 / 4) * (∑_{x, y ∈ S, c_S x ≠ c_S y, x ~ y} bw x * bw y)`. -/
lemma subMono_half_flip_subblock_nonneg {W : Type*} (H : SimpleGraph W) (bw : W → ℝ)
    (S : Finset W) (c_S : W → Bool)
    (hmin : ∀ c : W → Bool, subMono H bw S c_S ≤ subMono H bw S c)
    (b : Bool) (c_sub : W → Bool) (M_b : ℝ)
    (hc_sub : subMono H bw (S.filter (fun x => c_S x = b)) c_sub ≤ M_b) :
    0 ≤ M_b -
      (1 / 2 : ℝ) * (∑ x ∈ S, ∑ y ∈ S,
        if c_S x = b ∧ c_S y = b ∧ H.Adj x y then bw x * bw y else 0) +
      (1 / 4 : ℝ) * (∑ x ∈ S, ∑ y ∈ S,
        if c_S x ≠ c_S y ∧ H.Adj x y then bw x * bw y else 0) := by
  classical
  let c₁ : W → Bool := fun x => if c_S x = b then c_sub x else !b
  let c₂ : W → Bool := fun x => if c_S x = b then !c_sub x else !b
  have h1 := hmin c₁
  have h2 := hmin c₂
  set Sb := S.filter (fun x => c_S x = b)
  have h_sb : subMono H bw Sb c_sub =
      (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S,
        if c_S x = b ∧ c_S y = b ∧ H.Adj x y ∧ c_sub x = c_sub y then bw x * bw y else 0 := by
    unfold subMono
    congr 1
    have ha : ∀ x : W,
        (∑ y ∈ Sb, if H.Adj x y ∧ c_sub x = c_sub y then bw x * bw y else 0) =
        ∑ y ∈ S, if c_S y = b then (if H.Adj x y ∧ c_sub x = c_sub y then bw x * bw y else 0) else 0 := by
      intro x; rw [Finset.sum_filter]
    simp_rw [ha]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxb : c_S x = b
    · rw [if_pos hxb]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hyb : c_S y = b <;> simp [hxb, hyb]
    · rw [if_neg hxb]
      exact (Finset.sum_eq_zero fun y _ => by simp [hxb]).symm
  have h_avg : subMono H bw S c₁ + subMono H bw S c₂ =
      2 * subMono H bw Sb c_sub +
      (∑ x ∈ S, ∑ y ∈ S,
        if c_S x ≠ b ∧ c_S y ≠ b ∧ H.Adj x y then bw x * bw y else 0) +
      (1 / 2 : ℝ) * (∑ x ∈ S, ∑ y ∈ S,
        if c_S x ≠ c_S y ∧ H.Adj x y then bw x * bw y else 0) := by
    rw [h_sb]
    unfold subMono
    have h_pair : ∀ x ∈ S, ∀ y ∈ S,
        (if H.Adj x y ∧ c₁ x = c₁ y then bw x * bw y else 0) +
        (if H.Adj x y ∧ c₂ x = c₂ y then bw x * bw y else 0) =
        2 * (if c_S x = b ∧ c_S y = b ∧ H.Adj x y ∧ c_sub x = c_sub y then bw x * bw y else 0) +
        2 * (if c_S x ≠ b ∧ c_S y ≠ b ∧ H.Adj x y then bw x * bw y else 0) +
        (if c_S x ≠ c_S y ∧ H.Adj x y then bw x * bw y else 0) := by
      intro x _ y _
      by_cases hadj : H.Adj x y
      · rcases Bool.dichotomy (c_S x) with hcx | hcx <;>
          rcases Bool.dichotomy (c_S y) with hcy | hcy <;>
          rcases Bool.dichotomy b with hb | hb <;>
          rcases Bool.dichotomy (c_sub x) with hsx | hsx <;>
          rcases Bool.dichotomy (c_sub y) with hsy | hsy <;>
          simp [c₁, c₂, hadj, hcx, hcy, hb, hsx, hsy] <;> ring
      · simp [hadj]
    have h_sum12 :
        (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c₁ x = c₁ y then bw x * bw y else 0) +
        (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c₂ x = c₂ y then bw x * bw y else 0) =
        ∑ x ∈ S, ∑ y ∈ S,
          ((if H.Adj x y ∧ c₁ x = c₁ y then bw x * bw y else 0) +
           (if H.Adj x y ∧ c₂ x = c₂ y then bw x * bw y else 0)) := by
      simp_rw [← Finset.sum_add_distrib]
    have h_lhs :
        (1 / 2 : ℝ) * (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c₁ x = c₁ y then bw x * bw y else 0) +
        (1 / 2 : ℝ) * (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c₂ x = c₂ y then bw x * bw y else 0) =
        (1 / 2 : ℝ) * ((∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c₁ x = c₁ y then bw x * bw y else 0) +
          (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c₂ x = c₂ y then bw x * bw y else 0)) := by ring
    rw [h_lhs, h_sum12]
    have h_congr :
        (∑ x ∈ S, ∑ y ∈ S,
          ((if H.Adj x y ∧ c₁ x = c₁ y then bw x * bw y else 0) +
           (if H.Adj x y ∧ c₂ x = c₂ y then bw x * bw y else 0))) =
        2 * (∑ x ∈ S, ∑ y ∈ S,
          if c_S x = b ∧ c_S y = b ∧ H.Adj x y ∧ c_sub x = c_sub y then bw x * bw y else 0) +
        2 * (∑ x ∈ S, ∑ y ∈ S, if c_S x ≠ b ∧ c_S y ≠ b ∧ H.Adj x y then bw x * bw y else 0) +
        (∑ x ∈ S, ∑ y ∈ S, if c_S x ≠ c_S y ∧ H.Adj x y then bw x * bw y else 0) := by
      calc _ = ∑ x ∈ S, ∑ y ∈ S,
            (2 * (if c_S x = b ∧ c_S y = b ∧ H.Adj x y ∧ c_sub x = c_sub y then bw x * bw y else 0) +
             2 * (if c_S x ≠ b ∧ c_S y ≠ b ∧ H.Adj x y then bw x * bw y else 0) +
             (if c_S x ≠ c_S y ∧ H.Adj x y then bw x * bw y else 0)) :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => h_pair x hx y hy
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h_congr]
    ring
  have h_orig : 2 * subMono H bw S c_S =
      (∑ x ∈ S, ∑ y ∈ S, if c_S x = b ∧ c_S y = b ∧ H.Adj x y then bw x * bw y else 0) +
      (∑ x ∈ S, ∑ y ∈ S, if c_S x ≠ b ∧ c_S y ≠ b ∧ H.Adj x y then bw x * bw y else 0) := by
    unfold subMono
    have h_each : ∀ x ∈ S, ∀ y ∈ S,
        (if H.Adj x y ∧ c_S x = c_S y then bw x * bw y else 0) =
        (if c_S x = b ∧ c_S y = b ∧ H.Adj x y then bw x * bw y else 0) +
        (if c_S x ≠ b ∧ c_S y ≠ b ∧ H.Adj x y then bw x * bw y else 0) := by
      intro x _ y _
      by_cases hadj : H.Adj x y
      · cases c_S x <;> cases c_S y <;> cases b <;> simp [hadj]
      · simp [hadj]
    calc 2 * ((1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c_S x = c_S y then bw x * bw y else 0)
        = ∑ x ∈ S, ∑ y ∈ S, if H.Adj x y ∧ c_S x = c_S y then bw x * bw y else 0 := by ring
      _ = ∑ x ∈ S, ∑ y ∈ S,
            ((if c_S x = b ∧ c_S y = b ∧ H.Adj x y then bw x * bw y else 0) +
             (if c_S x ≠ b ∧ c_S y ≠ b ∧ H.Adj x y then bw x * bw y else 0)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => h_each x hx y hy
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  linarith

end SubMonoOpt

end Erdos23
