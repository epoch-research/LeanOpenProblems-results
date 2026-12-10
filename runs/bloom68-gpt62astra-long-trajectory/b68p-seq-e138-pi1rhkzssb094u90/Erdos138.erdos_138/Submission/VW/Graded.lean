import Submission.VW.Interface

/-!
# A graded set of cuts on the unit interval

Around each `i/R`, use a uniform grid at each dyadic radius `r`, with step
`r/(4*k)`. The grid extends to distance `2*r` on both sides, so a point
at distance at most `r` is bracketed even when it lies on a grid boundary.
We take the union of these grids and discard points outside `[0,1]`.
-/

namespace VW

private noncomputable def clipped (S : Finset ℝ) : Finset ℝ :=
  S.filter (fun b ↦ 0 ≤ b ∧ b ≤ 1)

/-- Discarded comparisons are constant on `[0,1)`. For the retained points,
`cut` records the non-strict comparison, also at a boundary hit. -/
private lemma compare_of_cut_eq {S : Finset ℝ} {x y : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hc : cut (clipped S) x = cut (clipped S) y) {b : ℝ} (hb : b ∈ S) :
    b ≤ x ↔ b ≤ y := by
  by_cases hb₀ : 0 ≤ b
  · by_cases hb₁ : b ≤ 1
    · have hb' : b ∈ clipped S := Finset.mem_filter.mpr ⟨hb, hb₀, hb₁⟩
      simpa only [cut, Finset.mem_filter, hb', true_and,
        Int.fract_eq_self.mpr ⟨hx₀, hx₁⟩, Int.fract_eq_self.mpr ⟨hy₀, hy₁⟩]
        using Finset.ext_iff.mp hc b
    · exact iff_of_false (by linarith) (by linarith)
  · exact iff_of_true (by linarith) (by linarith)

/-- Points with the same comparisons to the grid share the half-open interval
between two successive grid points. The last index `q` is included. -/
private lemma width_of_grid {a s x y : ℝ} {q : ℕ} (hs : 0 < s)
    (hmin : a ≤ x) (hmax : x < a + (q : ℝ)*s)
    (same : ∀ j : ℕ, j ≤ q → (a + (j : ℝ)*s ≤ x ↔ a + (j : ℝ)*s ≤ y)) :
    |x-y| ≤ s := by
  let j := ⌊(x-a)/s⌋₊
  have ht : 0 ≤ (x-a)/s := div_nonneg (sub_nonneg.mpr hmin) hs.le
  have hj : j < q := (Nat.floor_lt ht).mpr ((div_lt_iff₀ hs).mpr (by linarith))
  have hlow : a + (j : ℝ)*s ≤ x := by
    have := (le_div_iff₀ hs).mp (Nat.floor_le ht)
    dsimp [j]
    linarith
  have hupp : x < a + ((j+1 : ℕ) : ℝ)*s := by
    have := (div_lt_iff₀ hs).mp (Nat.lt_succ_floor ((x-a)/s))
    dsimp [j]
    linarith
  have hlow' := (same j hj.le).mp hlow
  have hupp' := lt_of_not_ge (fun h ↦ hupp.not_ge ((same (j+1) hj).mpr h))
  push_cast at hupp hupp'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma width_at_radius {c r x y : ℝ} {k : ℕ} (hk : 0 < k)
    (hr : 0 < r) (hx : |x-c| ≤ r)
    (same : ∀ j : ℕ, j ≤ 16*k →
      (c - 2*r + (j : ℝ)*(r/(4*(k : ℝ))) ≤ x ↔
       c - 2*r + (j : ℝ)*(r/(4*(k : ℝ))) ≤ y)) :
    |x-y| ≤ r/(4*(k : ℝ)) := by
  have h4k : 0 < 4*(k : ℝ) := by positivity
  have hstep := div_mul_cancel₀ r h4k.ne'
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  apply width_of_grid (div_pos hr h4k) _ _ same
  · linarith
  · push_cast
    linarith

/-- Smallest radius first. Its only role is the absolute width bound. -/
private noncomputable def radius (N l : ℕ) : ℝ := (2 : ℝ)^l / (2*(N : ℝ))

private lemma last_radius {N : ℕ} (hN : 0 < N) :
    1 ≤ radius N (Nat.log 2 N + 2) := by
  have h : (N : ℝ) ≤ (2 : ℝ)^(Nat.log 2 N + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) N).le
  unfold radius
  rw [show Nat.log 2 N + 2 = (Nat.log 2 N + 1) + 1 by omega, pow_succ]
  apply (le_div_iff₀ (by positivity : 0 < 2*(N : ℝ))).mpr
  linarith

/-- At the first radius that covers the point, either we are at the finest
scale or the radius is at most twice the distance. -/
private lemma covering_radius (N L : ℕ) {d : ℝ} (h : d ≤ radius N L) :
    ∃ l ≤ L, d ≤ radius N l ∧ (l = 0 ∨ radius N l ≤ 2*d) := by
  induction L with
  | zero => exact ⟨0, le_rfl, h, Or.inl rfl⟩
  | succ L ih =>
    by_cases h' : d ≤ radius N L
    · obtain ⟨l, hl, hd, hf⟩ := ih h'
      exact ⟨l, Nat.le_succ_of_le hl, hd, hf⟩
    · refine ⟨L+1, le_rfl, h, Or.inr ?_⟩
      have hstep : radius N (L+1) = 2 * radius N L := by
        simp only [radius, pow_succ]
        ring
      rw [hstep]
      linarith

/-- It suffices to compare to the finite list of centers `i/R` in `[0,1]`:
outside this list, the nearer endpoint does at least as well. -/
private lemma exists_center {R : ℕ} (hR : 0 < R) {x : ℝ} (hx₀ : 0 ≤ x)
    (hx₁ : x < 1) (m : ℤ) :
    ∃ i ≤ R, |x - (i : ℝ)/R| ≤ |x - (m : ℝ)/R| := by
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  by_cases h₀ : m < 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hm : (m : ℝ)/R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h₀.le) hR'.le
    simp only [Nat.cast_zero, zero_div, sub_zero, abs_of_nonneg hx₀]
    exact le_trans (by linarith : x ≤ x - (m : ℝ)/R) (le_abs_self _)
  by_cases h₁ : (R : ℤ) < m
  · refine ⟨R, le_rfl, ?_⟩
    have hm : 1 ≤ (m : ℝ)/R := (le_div_iff₀ hR').mpr (by simpa using (show (R : ℝ) ≤ m by exact_mod_cast h₁.le))
    rw [div_self hR'.ne', abs_of_nonpos (sub_nonpos.mpr hx₁.le)]
    exact le_trans (by linarith : -(x-1) ≤ -(x - (m : ℝ)/R)) (neg_le_abs _)
  · refine ⟨m.toNat, by omega, ?_⟩
    have hm : (m.toNat : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
    rw [hm]

private def indices (k N R : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (R+1) ×ˢ (Finset.range (Nat.log 2 N + 3) ×ˢ Finset.range (16*k+1))

private noncomputable def gridPoint (k N R : ℕ) (t : ℕ × ℕ × ℕ) : ℝ :=
  (t.1 : ℝ)/R - 2*radius N t.2.1 + (t.2.2 : ℝ)*(radius N t.2.1 / (4*(k : ℝ)))

private noncomputable def grid (k N R : ℕ) : Finset ℝ :=
  (indices k N R).image (gridPoint k N R)

private lemma gridPoint_mem {k N R i l j : ℕ} (hi : i ≤ R) (hl : l ≤ Nat.log 2 N + 2)
    (hj : j ≤ 16*k) : gridPoint k N R (i, l, j) ∈ grid k N R := by
  apply Finset.mem_image_of_mem
  simp only [indices, Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega, by omega⟩

private lemma grid_graded (k N R : ℕ) (hk : 0 < k) (hN : 0 < N) (hR : 0 < R) :
    Graded (clipped (grid k N R)) k N R := by
  intro x y hx₀ hx₁ hy₀ hy₁ heq m
  obtain ⟨i, hi, him⟩ := exists_center hR hx₀ hx₁ m
  let c : ℝ := (i : ℝ)/R
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := (div_le_one (by exact_mod_cast hR : 0 < (R : ℝ))).mpr (by exact_mod_cast hi)
  have hd : |x-c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨l, hl, hxl, hr⟩ := covering_radius N (Nat.log 2 N + 2) (hd.trans (last_radius hN))
  have hp : 0 < radius N l := by unfold radius; positivity
  have hw : |x-y| ≤ radius N l / (4*(k : ℝ)) :=
    width_at_radius hk hp hxl (fun j hj ↦ compare_of_cut_eq hx₀ hx₁ hy₀ hy₁ heq (gridPoint_mem hi hl hj))
  apply hw.trans
  rcases hr with rfl | hr
  · apply le_max_of_le_left
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
    calc
      radius N 0 / (4*(k : ℝ)) ≤ radius N 0 := div_le_self hp.le (by linarith)
      _ = _ := by simp [radius]
  · apply le_max_of_le_right
    apply (le_div_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
    have hstep := div_mul_cancel₀ (radius N l) (by positivity : 4*(k : ℝ) ≠ 0)
    change |x-c| ≤ |x - (m : ℝ)/R| at him
    linarith

private lemma grid_card (k N R : ℕ) : (clipped (grid k N R)).card ≤
    100 * (R + 1) * (k + 1) * (Nat.log 2 N + 3) := by
  calc
    (clipped (grid k N R)).card ≤ (grid k N R).card := Finset.card_filter_le _ _
    _ ≤ (indices k N R).card := Finset.card_image_le
    _ = (R+1) * ((Nat.log 2 N + 3) * (16*k+1)) := by simp [indices]
    _ ≤ (R+1) * ((Nat.log 2 N + 3) * (100*(k+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

/-- A polynomial-size graded cut set for the scaled readout. -/
theorem exists_graded (k N R : ℕ) (hk : 0 < k) (hN : 0 < N) (hR : 0 < R) :
    ∃ B : Finset ℝ, Graded B k N R ∧ (∀ x ∈ B, 0 ≤ x ∧ x ≤ 1) ∧
      B.card ≤ 100 * (R + 1) * (k + 1) * (Nat.log 2 N + 3) := by
  refine ⟨clipped (grid k N R), grid_graded k N R hk hN hR, ?_, grid_card k N R⟩
  intro x hx
  exact (Finset.mem_filter.mp hx).2

end VW
