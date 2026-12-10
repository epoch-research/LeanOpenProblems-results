import FormalConjecturesUtil

/-! # Mass of an ambient mark close to the initial endpoint of a cell run -/

namespace E713.InitialCell
open Finset Matrix
open scoped Classical

variable {V Z : Type*} [Fintype V]

/-- Number of pins on the pair `(x,u)` whose neighbourhood contains the start `a`. -/
noncomputable def markCount (pin : V → V → Finset Z) (near : Z → Finset V) (a x u : V) : ℝ :=
  ∑ w ∈ pin x u, if a ∈ near w then (1 : ℝ) else 0

omit [Fintype V] in
theorem markCount_nonneg (pin : V → V → Finset Z) (near : Z → Finset V) (a x u : V) :
    0 ≤ markCount pin near a x u := by
  unfold markCount
  positivity

omit [Fintype V] in
/-- A particular close pin gives unit weight in the pair count. -/
theorem one_le_markCount {pin : V → V → Finset Z} {near : Z → Finset V} {a x u : V} {w : Z}
    (hw : w ∈ pin x u) (ha : a ∈ near w) : 1 ≤ markCount pin near a x u := by
  unfold markCount
  calc
    (1 : ℝ) = (if a ∈ near w then (1 : ℝ) else 0) := by simp [ha]
    _ ≤ _ := Finset.single_le_sum (f := fun z => if a ∈ near z then (1:ℝ) else 0) (fun z hz => by split <;> norm_num) hw

/-- Total close-start count for one pin pair is bounded just by its number of pins and the
maximal near-set size. -/
theorem sum_markCount {pin : V → V → Finset Z} {near : Z → Finset V} {m d : ℝ}
    (hpin : ∀ x u, ((pin x u).card : ℝ) ≤ m) (hnear : ∀ w, ((near w).card : ℝ) ≤ d)
    (hd : 0 ≤ d) (x u : V) : (∑ a, markCount pin near a x u) ≤ m * d := by
  simp only [markCount]
  rw [Finset.sum_comm]
  calc
    _ = ∑ w ∈ pin x u, ((near w).card : ℝ) := by simp
    _ ≤ (pin x u).card * d := by simpa using Finset.sum_le_card_nsmul (pin x u) (fun w => ((near w).card : ℝ)) d (fun w _ => hnear w)
    _ ≤ _ := by gcongr; exact hpin _ _

/-- Absorb a substochastic suffix into a bound on the row marginals of one local matrix. -/
theorem prefix_suffix {P R : Matrix V V ℝ} (M : V → Matrix V V ℝ)
    (hP : ∀ a s, 0 ≤ P a s) (hM : ∀ a s b, 0 ≤ M a s b) (hR : ∀ b, ∑ c, R b c ≤ 1) :
    (∑ a, ∑ c, (P * M a * R) a c) ≤ ∑ a, ∑ s, P a s * ∑ b, M a s b := by
  apply Finset.sum_le_sum
  intro a _
  rw [Matrix.mul_assoc]
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hP a s)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  rw [← Finset.mul_sum]
  simpa using mul_le_mul_of_nonneg_left (hR b) (hM a s b)

open scoped BigOperators

/-- Marked kernel in the `(u,v,x)` port convention. -/
noncomputable def markedMatrix (C : V → V → (V × V × V) → ℝ) (mr : (V × V × V) → Finset Z)
    (near : Z → Finset V) (a : V) : Matrix V V ℝ := fun s b =>
  ∑ r, if ∃ w ∈ mr r, a ∈ near w then C s b r else 0

private theorem split_one_pin (C : V → V → V → V → ℝ) (g : V → V → ℝ) :
    (∑ b, ∑ u, ∑ v, ∑ x, C b u v x * g u x) = ∑ u, ∑ x, (∑ b, ∑ v, C b u v x) * g u x := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x b => ∑ v, C b u v x * g u x)]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_comm

private theorem split_other_pin (C : V → V → V → V → ℝ) (g : V → V → ℝ) :
    (∑ b, ∑ u, ∑ v, ∑ x, C b u v x * g v x) = ∑ v, ∑ x, (∑ b, ∑ u, C b u v x) * g v x := by
  calc
    _ = ∑ b, ∑ v, ∑ u, ∑ x, C b u v x * g v x := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := split_one_pin (fun b v u x => C b u v x) g

/-- Use both pin marginals to integrate out the other wing and outgoing vertex. -/
theorem local_marked_row (C : V → V → (V × V × V) → ℝ) (S : Matrix V V ℝ) {K : ℝ}
    (mr : (V × V × V) → Finset Z) (pin : V → V → Finset Z) (near : Z → Finset V)
    (hC : ∀ s b r, 0 ≤ C s b r)
    (hmr : ∀ u v x w, w ∈ mr (u,v,x) → w ∈ pin x u ∨ w ∈ pin x v)
    (hpin₁ : ∀ s u x, (∑ b, ∑ v, C s b (u,v,x)) ≤ K * S s u * S u x)
    (hpin₂ : ∀ s v x, (∑ b, ∑ u, C s b (u,v,x)) ≤ K * S s v * S v x)
    (a s : V) : ∑ b, markedMatrix C mr near a s b ≤
      2 * ∑ u, ∑ x, K * S s u * S u x * markCount pin near a x u := by
  let g (u x : V) := markCount pin near a x u
  have hg : ∀ u x, 0 ≤ g u x := fun u x => markCount_nonneg ..
  have hbound : (∑ b, markedMatrix C mr near a s b) ≤ ∑ b, ∑ u, ∑ v, ∑ x,
      C s b (u,v,x) * (g u x + g v x) := by
    apply Finset.sum_le_sum
    intro b _
    simp only [markedMatrix, Fintype.sum_prod_type]
    gcongr with u _ v _ x _
    by_cases h : ∃ w ∈ mr (u,v,x), a ∈ near w
    · rw [if_pos h]
      obtain ⟨w,hw,ha⟩ := h
      apply le_mul_of_one_le_right (hC ..)
      cases hmr u v x w hw with
      | inl hwu => exact (one_le_markCount (a := a) (x := x) (u := u) hwu ha).trans (le_add_of_nonneg_right (hg v x))
      | inr hwv => exact (one_le_markCount (a := a) (x := x) (u := v) hwv ha).trans (le_add_of_nonneg_left (hg u x))
    · rw [if_neg h]
      exact mul_nonneg (hC ..) (add_nonneg (hg ..) (hg ..))
  refine hbound.trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [split_one_pin (fun b u v x => C s b (u,v,x)) g,
    split_other_pin (fun b u v x => C s b (u,v,x)) g, two_mul]
  apply add_le_add
  · exact sum_le_sum (fun u _ => sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hpin₁ s u x) (hg u x)))
  · exact sum_le_sum (fun v _ => sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hpin₂ s v x) (hg v x)))

private theorem rotate_sum (f : V → V → V → ℝ) :
    (∑ s, ∑ u, ∑ x, f s u x) = ∑ u, ∑ x, ∑ s, f s u x := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- The extra step in each pin marginal joins onto the prefix to form `P*S`,
which has entries at most the cap on `S` if the rows of `P` have sum at most one. -/
private theorem gather_prefix (P S : Matrix V V ℝ) (a : V) (g : V → V → ℝ) (K : ℝ) :
    (∑ s, P a s * (2 * ∑ u, ∑ x, K * S s u * S u x * g u x)) =
      2 * K * ∑ u, ∑ x, (P*S) a u * S u x * g u x := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [rotate_sum]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun x _ => sum_congr rfl (fun s _ => ?_)))
  ring

private theorem gather_starts {pin : V → V → Finset Z} {near : Z → Finset V}
    {S : Matrix V V ℝ} {m d : ℝ} (hpin : ∀ x u, ((pin x u).card : ℝ) ≤ m)
    (hnear : ∀ w, ((near w).card : ℝ) ≤ d) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hS : ∀ u x, 0 ≤ S u x) (hrows : ∀ u, ∑ x, S u x ≤ 1) :
    (∑ a, ∑ u, ∑ x, S u x * markCount pin near a x u) ≤ Fintype.card V * (m * d) := by
  rw [rotate_sum]
  calc
    _ ≤ ∑ u, ∑ x, S u x * (m * d) := by
      gcongr with u _ x _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_markCount hpin hnear hd x u) (hS u x)
    _ ≤ ∑ u : V, (m * d) := by
      apply sum_le_sum
      intro u _
      rw [← Finset.sum_mul]
      simpa using mul_le_mul_of_nonneg_right (hrows u) (mul_nonneg hm hd)
    _ = _ := by simp

/-- The total light-mark cost when the initial vertex is the tested endpoint.
`P` is the entire substochastic prefix, `R` the entire substochastic suffix. -/
theorem initial_mark_mass (P S R : Matrix V V ℝ) (C : V → V → (V × V × V) → ℝ)
    (mr : (V × V × V) → Finset Z) (pin : V → V → Finset Z) (near : Z → Finset V)
    {K m d σ : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (hd : 0 ≤ d) (hσ : 0 ≤ σ)
    (hP : ∀ a s, 0 ≤ P a s) (hProws : ∀ a, ∑ s, P a s ≤ 1)
    (hS : ∀ u x, 0 ≤ S u x) (hSrows : ∀ u, ∑ x, S u x ≤ 1) (hcap : ∀ s u, S s u ≤ σ)
    (hRrows : ∀ b, ∑ c, R b c ≤ 1)
    (hC : ∀ s b r, 0 ≤ C s b r)
    (hmr : ∀ u v x w, w ∈ mr (u,v,x) → w ∈ pin x u ∨ w ∈ pin x v)
    (hpin₁ : ∀ s u x, (∑ b, ∑ v, C s b (u,v,x)) ≤ K * S s u * S u x)
    (hpin₂ : ∀ s v x, (∑ b, ∑ u, C s b (u,v,x)) ≤ K * S s v * S v x)
    (hpin : ∀ x u, ((pin x u).card : ℝ) ≤ m) (hnear : ∀ w, ((near w).card : ℝ) ≤ d) :
    (∑ a, ∑ c, (P * markedMatrix C mr near a * R) a c) ≤ Fintype.card V * (2 * K * m * d * σ) := by
  have hpc (a u : V) : (P*S) a u ≤ σ := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ s, P a s * σ := sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hcap s u) (hP a s))
      _ = (∑ s, P a s) * σ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (hProws a) hσ
  have hM (a s b : V) : 0 ≤ markedMatrix C mr near a s b := by
    apply sum_nonneg
    intro _ _
    split <;> first | exact hC .. | rfl
  refine (prefix_suffix _ hP hM hRrows).trans ?_
  calc
    _ ≤ ∑ a, ∑ s, P a s * (2 * ∑ u, ∑ x, K * S s u * S u x * markCount pin near a x u) := by
      exact sum_le_sum (fun a _ => sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        (local_marked_row C S mr pin near hC hmr hpin₁ hpin₂ a s) (hP a s)))
    _ = ∑ a, 2 * K * ∑ u, ∑ x, (P*S) a u * S u x * markCount pin near a x u :=
      sum_congr rfl (fun a _ => gather_prefix P S a (fun u x => markCount pin near a x u) K)
    _ ≤ ∑ a, 2 * K * ∑ u, ∑ x, σ * S u x * markCount pin near a x u := by
      gcongr with a _ u _ x _
      · exact markCount_nonneg ..
      · exact hS ..
      · exact hpc ..
    _ = (2 * K * σ) * ∑ a, ∑ u, ∑ x, S u x * markCount pin near a x u := by
      simp_rw [mul_assoc σ, ← Finset.mul_sum, ← mul_assoc]
    _ ≤ (2 * K * σ) * (Fintype.card V * (m * d)) :=
      mul_le_mul_of_nonneg_left (gather_starts hpin hnear hm hd hS hSrows) (by positivity)
    _ = _ := by ring

private theorem rows_mul (A B : Matrix V V ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (ha : ∀ i, ∑ j, A i j ≤ 1) (hb : ∀ i, ∑ j, B i j ≤ 1) (i : V) :
    ∑ k, (A*B) i k ≤ 1 := by
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact (sum_le_sum (fun j _ => by simpa using mul_le_mul_of_nonneg_left (hb j) (hA i j))).trans (ha i)

private theorem pow_rows (T : Matrix V V ℝ) (hnn : ∀ i j, 0 ≤ T i j) (hr : ∀ i, ∑ j, T i j ≤ 1) (n : ℕ) :
    (∀ i j, 0 ≤ (T^n) i j) ∧ (∀ i, ∑ j, (T^n) i j ≤ 1) := by
  induction n with
  | zero =>
    constructor
    · intro i j
      simp [Matrix.one_apply]; split <;> norm_num
    · intro i
      simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    exact ⟨fun i j => Finset.sum_nonneg (fun k _ => mul_nonneg (ih.1 i k) (hnn k j)),rows_mul _ _ ih.1 ih.2 hr⟩

/-- Marked-cell bound for powers of a run kernel `T` and a final edge kernel `S`. -/
theorem initial_cell_cost (T S : Matrix V V ℝ) (C : V → V → (V × V × V) → ℝ)
    (mr : (V × V × V) → Finset Z) (pin : V → V → Finset Z) (near : Z → Finset V)
    {K m d σ : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (hd : 0 ≤ d) (hσ : 0 ≤ σ)
    (hT : ∀ a s, 0 ≤ T a s) (hTrows : ∀ a, ∑ s, T a s ≤ 1)
    (hS : ∀ u x, 0 ≤ S u x) (hSrows : ∀ u, ∑ x, S u x ≤ 1) (hcap : ∀ s u, S s u ≤ σ)
    (hC : ∀ s b r, 0 ≤ C s b r)
    (hmr : ∀ u v x w, w ∈ mr (u,v,x) → w ∈ pin x u ∨ w ∈ pin x v)
    (hpin₁ : ∀ s u x, (∑ b, ∑ v, C s b (u,v,x)) ≤ K * S s u * S u x)
    (hpin₂ : ∀ s v x, (∑ b, ∑ u, C s b (u,v,x)) ≤ K * S s v * S v x)
    (hpin : ∀ x u, ((pin x u).card : ℝ) ≤ m) (hnear : ∀ w, ((near w).card : ℝ) ≤ d) (j l : ℕ) :
    (∑ a, ∑ c, (T^j * markedMatrix C mr near a * T^l * S) a c) ≤ Fintype.card V * (2 * K * m * d * σ) := by
  obtain ⟨hP,hPr⟩ := pow_rows T hT hTrows j
  obtain ⟨hR,hRr⟩ := pow_rows T hT hTrows l
  simpa [Matrix.mul_assoc] using initial_mark_mass (T^j) S (T^l*S) C mr pin near hK hm hd hσ hP hPr hS hSrows hcap
    (rows_mul _ _ hR hRr hSrows) hC hmr hpin₁ hpin₂ hpin hnear

end E713.InitialCell
