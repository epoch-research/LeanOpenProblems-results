import Submission.Interfaces

/-! Rounding simultaneous nonnegative loads with additive loss only in the number
of vertices. Work over the rationals, preserving the moments exactly until the
last (downward) rounding. -/
namespace EG184.PoolProof
open Finset

private def fractional {α : Type*} (T : Finset α) (x : α → ℚ) : Finset α :=
  T.filter (fun v => 0 < x v ∧ x v < 1)

/-- Time to the boundary when starting at `x` and moving with nonzero velocity `d`. -/
private def boundaryTime (x d : ℚ) := if 0 < d then (1-x)/d else x/(-d)

private lemma boundary_pos {x d : ℚ} (hx : 0 < x ∧ x < 1) (hd : d ≠ 0) :
    0 < boundaryTime x d := by
  unfold boundaryTime
  by_cases hp : 0 < d
  · rw [if_pos hp]; exact div_pos (sub_pos.mpr hx.2) hp
  · rw [if_neg hp]; exact div_pos hx.1 (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hd))

private lemma before_boundary {x d t : ℚ} (hx : 0 < x ∧ x < 1) (hd : d ≠ 0)
    (ht : 0 ≤ t) (hle : t ≤ boundaryTime x d) : 0 ≤ x + t*d ∧ x + t*d ≤ 1 := by
  unfold boundaryTime at hle
  split at hle
  · rename_i hp
    have h := (le_div_iff₀ hp).mp hle
    have := mul_nonneg ht hp.le
    constructor <;> linarith
  · rename_i hn
    have hp : 0 < -d := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hn) hd)
    have h := (le_div_iff₀ hp).mp hle
    have := mul_nonneg ht hp.le
    constructor <;> linarith

private lemma at_boundary {x d : ℚ} (hd : d ≠ 0) :
    x + boundaryTime x d * d = 0 ∨ x + boundaryTime x d * d = 1 := by
  unfold boundaryTime
  split
  · right; field_simp; ring
  · left; field_simp; ring

/-- In an affine slice of the unit box there is a point with at most as many
fractional coordinates as there are prescribed moments. -/
private lemma sparse_box {α ι : Type*} [Fintype ι] (T : Finset α) (w : α → ι → ℚ)
    (a : α → ℚ) (ha : ∀ v ∈ T, 0 ≤ a v ∧ a v ≤ 1) :
    ∃ x : α → ℚ, (∀ v ∈ T, 0 ≤ x v ∧ x v ≤ 1) ∧
      ∑ v ∈ T, x v • w v = ∑ v ∈ T, a v • w v ∧
      (fractional T x).card ≤ Fintype.card ι := by
  classical
  let feasible (x : α → ℚ) := (∀ v ∈ T, 0 ≤ x v ∧ x v ≤ 1) ∧
    ∑ v ∈ T, x v • w v = ∑ v ∈ T, a v • w v
  let p (n : ℕ) := ∃ x, feasible x ∧ (fractional T x).card = n
  have hp : ∃ n, p n := ⟨_, a, ⟨ha, rfl⟩, rfl⟩
  obtain ⟨x, hx, hmin⟩ := Nat.find_spec hp
  let D := fractional T x
  refine ⟨x, hx.1, hx.2, ?_⟩
  by_contra! hbig
  have hdep : ¬LinearIndepOn ℚ w (D : Set α) := by
    intro h
    have hh := h.fintype_card_le_finrank
    change Fintype.card ↥D ≤ Module.finrank ℚ (ι → ℚ) at hh
    rw [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at hh
    exact (not_le_of_gt hbig) hh
  obtain ⟨g, hsum, r₀, hr₀, hg₀⟩ := not_linearIndepOn_finset_iff.mp hdep
  let B := D.filter fun v => g v ≠ 0
  let time (v : α) := boundaryTime (x v) (g v)
  obtain ⟨r, hr, hfirst⟩ := exists_min_image B time ⟨r₀, mem_filter.mpr ⟨hr₀, hg₀⟩⟩
  obtain ⟨hrD, hgr⟩ := mem_filter.mp hr
  have hfrac {v} (hv : v ∈ D) : 0 < x v ∧ x v < 1 := (mem_filter.mp hv).2
  have hpos : 0 < time r := boundary_pos (hfrac hrD) hgr
  let d (v : α) := if v ∈ D then g v else 0
  let y (v : α) := x v + time r * d v
  have unchanged {v} (hv : v ∉ D) : y v = x v := by simp [y,d,hv]
  have hbox (v) (hv : v ∈ T) : 0 ≤ y v ∧ y v ≤ 1 := by
    by_cases hD : v ∈ D
    · by_cases hg : g v = 0
      · simpa [y,d,hD,hg] using hx.1 v hv
      · have hh := before_boundary (hfrac hD) hg hpos.le (hfirst _ (mem_filter.mpr ⟨hD,hg⟩))
        simpa [y,d,hD] using hh
    · rw [unchanged hD]; exact hx.1 v hv
  have hzero : ∑ v ∈ T, d v • w v = 0 := calc
    _ = ∑ v ∈ D, d v • w v := (sum_subset (show D ⊆ T from filter_subset _ _) fun v _ hv => by simp [d,hv]).symm
    _ = ∑ v ∈ D, g v • w v := sum_congr rfl fun v hv => by simp [d,hv]
    _ = _ := hsum
  have hy : feasible y := by
    refine ⟨hbox, ?_⟩
    simp only [y, add_smul, mul_smul, sum_add_distrib, ← smul_sum, hzero, smul_zero, add_zero, hx.2]
  have hrend : y r = 0 ∨ y r = 1 := by simpa [y,d,hrD,time] using at_boundary (x := x r) hgr
  have hsmaller : fractional T y ⊆ D.erase r := by
    intro v hv
    obtain ⟨hvT, hv0, hv1⟩ := mem_filter.mp hv
    refine mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl; rcases hrend with he|he <;> linarith
    · by_contra hnot
      rw [unchanged hnot] at hv0 hv1
      exact hnot (mem_filter.mpr ⟨hvT,hv0,hv1⟩)
  have hlt := (card_le_card hsmaller).trans_lt (card_erase_lt_of_mem hrD)
  have hbest := Nat.find_min' hp (show p (fractional T y).card from ⟨y,hy,rfl⟩)
  exact (not_lt_of_ge (hmin.symm ▸ hbest)) hlt

/-- Select roughly one eighth of the vertices, rounding down in all the load
coordinates. The extra moment is the constant-one (size) coordinate. -/
theorem select_loads {α ι : Type*} [Fintype ι] (T : Finset α) (w : α → ι → ℕ) :
    ∃ I ⊆ T, T.card ≤ 8 * (I.card + (Fintype.card ι + 1)) ∧
      ∀ i, 8 * (∑ v ∈ I, w v i) ≤ ∑ v ∈ T, w v i := by
  classical
  let W (v : α) : Option ι → ℚ
    | none => 1
    | some i => w v i
  obtain ⟨x, hx, hm, hD⟩ := sparse_box T W (fun _ => 1/8) (fun _ _ => by norm_num)
  rw [Fintype.card_option] at hD
  let I := T.filter fun v => x v = 1
  have hIT : I ⊆ T := filter_subset _ _
  have moments (j : Option ι) : ∑ v ∈ T, x v * W v j = 1/8 * (∑ v ∈ T, W v j) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum] using congrFun hm j
  refine ⟨I, hIT, ?_, ?_⟩
  · have hs : ∑ v ∈ T, x v = 1/8 * T.card := by simpa [W] using moments none
    have hround : ∑ v ∈ T, x v ≤ (I.card : ℚ) + (fractional T x).card := calc
      (∑ v ∈ T, x v) ≤ ∑ v ∈ T, ((if x v = 1 then (1 : ℚ) else 0) + (if 0 < x v ∧ x v < 1 then 1 else 0)) := by
        apply sum_le_sum
        intro v hv
        have hb := hx v hv
        by_cases h₁ : x v = 1
        · simp [h₁]
        by_cases h₀ : x v = 0
        · simp [h₀]
        have hf := And.intro (lt_of_le_of_ne hb.1 (Ne.symm h₀)) (lt_of_le_of_ne hb.2 h₁)
        simpa [h₁,hf] using hb.2
      _ = _ := by simp only [sum_add_distrib, sum_boole, I, fractional]
    have hnat : T.card ≤ 8 * (I.card + (fractional T x).card) := by
      rw [hs] at hround
      exact_mod_cast (show (T.card : ℚ) ≤ 8 * ((I.card : ℚ) + (fractional T x).card) by linarith)
    omega
  · intro i
    have hb : ∑ v ∈ I, (w v i : ℚ) ≤ 1/8 * ∑ v ∈ T, (w v i : ℚ) := calc
      _ = ∑ v ∈ I, x v * (w v i : ℚ) := by
        apply sum_congr rfl; intro v hv; rw [(mem_filter.mp hv).2, one_mul]
      _ ≤ ∑ v ∈ T, x v * (w v i : ℚ) := sum_le_sum_of_subset_of_nonneg hIT
        (fun v hv _ => mul_nonneg (hx v hv).1 (Nat.cast_nonneg _))
      _ = _ := moments (some i)
    exact_mod_cast (show 8 * (∑ v ∈ I, (w v i : ℚ)) ≤ ∑ v ∈ T, (w v i : ℚ) by linarith)

end EG184.PoolProof
