import Submission.Density

/-! # The two possible asymptotics of the maximal orbit

The orbit starts at `24`. It eventually becomes identically zero if
there is a witness, stopping precisely after visiting the predecessor
of the first one. Otherwise its `i`th term is asymptotic to `i`.
-/

namespace Erdos647.Nearest
open Finset Filter ArithmeticFunction.sigma
open scoped Topology

variable {m n i : ℕ}

theorem jump_cases (m : ℕ) : jump m = 0 ∨ Close m (jump m) := by
  by_cases h : (children m).Nonempty
  · obtain ⟨a,ha,he⟩ := exists_mem_eq_sup _ h id
    unfold jump
    rw [he]
    exact .inr (child_iff.mp ha)
  · simp [jump,not_nonempty_iff_eq_empty.mp h]

theorem jump_zero : jump m = 0 ↔ m.divisors.card ≤ 3 := by
  constructor
  · intro h
    by_contra! ht
    have hp : 0 < m := by
      by_contra! he
      rw [show m = 0 by omega] at ht; simp at ht
    have hc : Close m (m+1) := ⟨⟨hp,by omega,by omega⟩,fun j h₁ h₂ ↦ by omega⟩
    exact (show 0 < m+1 by omega).not_ge ((le_jump hc).trans h.le)
  · intro ht
    exact (jump_cases m).resolve_right fun hc ↦ by
      obtain ⟨_,hl,hh⟩ := hc.1; omega

/-- A skipped successor would force a still larger eligible successor. -/
theorem jump_not_skipped (h : ¬Skipped m) : ¬Skipped (jump m) := by
  rintro ⟨a,b,hc,ha,hb⟩
  rcases jump_cases m with he|he
  · omega
  rcases lt_trichotomy a m with hlt|heq|hgt
  · exact h ⟨a,b,hc,hlt,he.1.2.1.trans hb⟩
  · subst a; exact hb.not_ge (le_jump hc)
  · exact he.2 a hgt ha ⟨hc.1.1,ha, by have := hc.1.2.2; omega⟩

theorem orbit_not_skipped (i : ℕ) : ¬Skipped (orbit i) := by
  induction i with
  | zero =>
    rintro ⟨a,b,hc,ha,hb⟩
    change a < 24 at ha
    exact not_fits_iff_crossing.mpr ⟨a,hc.1.1,ha,by have := hc.1.2.2; change 24 < b at hb; omega⟩
      fits_24
  | succ i ih => exact jump_not_skipped ih

theorem stops_iff (i : ℕ) : orbit (i+1) = 0 ↔ Fits (orbit i + 1) := by
  rw [orbit, jump_zero, fits_succ_iff, and_iff_right (orbit_not_skipped i)]

theorem below_cut (hn : 24 < n) (hf : Fits n) (i : ℕ) : orbit i < n := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [orbit]
    rcases jump_cases (orbit i) with he|he
    · omega
    by_contra! hle
    exact not_fits_iff_crossing.mpr ⟨_,he.1.1,ih,by have := he.1.2.2; omega⟩ hf

theorem lower_or_zero (i : ℕ) : 24+i ≤ orbit i ∨ orbit i = 0 := by
  induction i with
  | zero => exact .inl le_rfl
  | succ i ih =>
    rw [orbit]
    rcases jump_cases (orbit i) with he|he
    · exact .inr he
    obtain ⟨hp,hl,_⟩ := he.1
    omega

theorem halt (hn : 24 < n) (hf : Fits n) (hi : n ≤ i+24) : orbit i = 0 := by
  have := below_cut hn hf i
  rcases lower_or_zero i with h|h
  · omega
  · exact h

/-- All unskipped vertices through the current vertex have been visited. -/
theorem visited (hn : 24 ≤ n) (h : ¬Skipped n) (hle : n ≤ orbit i) :
    ∃ j ≤ i, orbit j = n := by
  induction i with
  | zero => exact ⟨0,le_rfl,le_antisymm hn hle⟩
  | succ i ih =>
    rcases hle.eq_or_lt with he|he
    · exact ⟨i+1,le_rfl,he.symm⟩
    rw [orbit] at he
    rcases jump_cases (orbit i) with hc|hc
    · omega
    obtain ⟨j,hj,heq⟩ := ih (le_of_not_gt fun hg ↦ h ⟨_,_,hc,hg,he⟩)
    exact ⟨j,by omega,heq⟩

/-- Uniform prefix estimate, not conditional on the existence of an infinite path. -/
theorem prefix_bound (i : ℕ) : orbit i ≤ i + 24 + (Interior.gaps (orbit i)).card := by
  classical
  have hsub : Icc 1 (orbit i) ⊆ (Icc 1 23 ∪ (range (i+1)).image orbit) ∪
      Interior.gaps (orbit i) := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn
    by_cases hs : Skipped n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hs⟩)
    apply mem_union_left
    by_cases he : 24 ≤ n
    · obtain ⟨j,hj,hx⟩ := visited he hs hb
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),hx⟩)
    exact mem_union_left _ (mem_Icc.mpr ⟨ha,by omega⟩)
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
  simp only [Nat.card_Icc, card_range] at hc
  omega

theorem limit_one (h : Active 24) :
    Tendsto (fun i : ℕ ↦ (orbit i:ℝ) / i) atTop (𝓝 1) := by
  have hm := (path h).mono
  have ht := hm.tendsto_atTop
  have ht' : Tendsto (fun i ↦ (orbit i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have ha := (tendsto_const_nhds (x := (24:ℝ))).div_atTop ht'
  have hb := Interior.density.comp ht
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub (ha.add hb)
  rw [zero_add,sub_zero] at hc
  have hp (i : ℕ) : 0 < (orbit i:ℝ) := by
    have hl : 24 ≤ orbit i := hm.monotone (Nat.zero_le i)
    exact_mod_cast (by omega : 0 < orbit i)
  have hlim : Tendsto (fun i : ℕ ↦ (i:ℝ) / orbit i) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds
      (Eventually.of_forall fun i ↦ ?_) (Eventually.of_forall fun i ↦ ?_)
    · change 1 - (24 / (orbit i:ℝ) + (Interior.gaps (orbit i)).card / (orbit i:ℝ)) ≤
        (i:ℝ) / orbit i
      rw [← add_div,sub_le_iff_le_add,← add_div,le_div_iff₀ (hp i),one_mul,← add_assoc]
      exact_mod_cast prefix_bound i
    · exact (div_le_one (hp i)).mpr (by exact_mod_cast hm.id_le i)
  simpa only [inv_div, inv_one] using hlim.inv₀ (by norm_num)

theorem limit_zero (hn : 24 < n) (hf : Fits n) :
    Tendsto (fun i : ℕ ↦ (orbit i:ℝ) / i) atTop (𝓝 0) := by
  apply EventuallyEq.tendsto
  filter_upwards [eventually_ge_atTop n] with i hi
  simp [halt hn hf (by omega : n ≤ i+24)]

/-- Existence of the integer in Erdős 647 is equivalent to zero speed
of the deterministic maximal orbit. -/
theorem zero_iff :
    Tendsto (fun i : ℕ ↦ (orbit i:ℝ) / i) atTop (𝓝 0) ↔
      ∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2 := by
  constructor
  · intro ht
    by_contra hn
    have h : Active 24 := active_24_iff.mpr (fun _ hgt ↦ (characterization.mp hn).no_fit hgt)
    exact zero_ne_one (tendsto_nhds_unique ht (limit_one h))
  · rintro ⟨n,hn,h⟩
    exact limit_zero hn ((fits_iff (by omega)).mpr h)

theorem one_iff :
    Tendsto (fun i : ℕ ↦ (orbit i:ℝ) / i) atTop (𝓝 1) ↔
      ¬∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2 := by
  constructor
  · exact fun ht he ↦ zero_ne_one (tendsto_nhds_unique (zero_iff.mpr he) ht)
  · intro hn
    exact limit_one (active_24_iff.mpr (fun _ hgt ↦ (characterization.mp hn).no_fit hgt))

end Erdos647.Nearest
