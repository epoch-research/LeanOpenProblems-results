import Submission.EG.SpacingGrid

/-! # A single anchor, uniformly over all heights

At test distance `s` a sufficient test block has `s/2+1` slots. The ordinary
block in a given direction is charged only once, regardless of the number of
heights. A wrapping block is charged only when the anchor lies at that boundary.
The chance of fewer than four hits is controlled by the product moment `2⁻ʰⁱᵗˢ`.
-/
namespace EG184.Spacing
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {K : ℕ}

abbrev pos (x : V → Slot K) (i : V) : ℕ := (x i).val

def bad (x : V → Slot K) (S : Finset V) (b r : ℕ) :=
  flag ((S.filter fun i => InBlock b r (pos x i)).card < 4)

def heights (K s : ℕ) := (range K).filter fun l => s < 2^l

def cover (x : V → Slot K) (a : Slot K) (S : Finset V) (back : Bool) (s : ℕ) :=
  bad x S (normalBase (2^K) a (width s) back) (width s) +
    ∑ l ∈ heights K s, flag (wraps (2^l) a (width s) back) *
      bad x S (edgeBase (2^l) a (width s) back) (width s)

/-- Unnormalized common upper bound on both radii at all heights. -/
def mark (x : V → Slot K) (a : Slot K) (S : Finset V) : ℝ :=
  ∑ b : Bool, ∑ s ∈ range (2^K), cover x a S b s

lemma bad_nn (x : V → Slot K) (S : Finset V) (b r : ℕ) : 0 ≤ bad x S b r := flag_nn _
lemma cover_nn (x : V → Slot K) (a : Slot K) (S : Finset V) (b : Bool) (s : ℕ) :
    0 ≤ cover x a S b s := add_nonneg (bad_nn ..) (sum_nonneg fun _ _ =>
      mul_nonneg (flag_nn _) (bad_nn ..))
lemma mark_nn (x : V → Slot K) (a : Slot K) (S : Finset V) : 0 ≤ mark x a S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => cover_nn ..

lemma mark_congr {x y : V → Slot K} {a : Slot K} {S : Finset V}
    (h : ∀ i ∈ S, x i = y i) : mark x a S = mark y a S := by
  have hh (b r : ℕ) : bad x S b r = bad y S b r := by
    unfold bad; congr 3; apply filter_congr; intro i hi; rw [pos, h i hi]
  simp only [mark, cover, hh]

lemma radius_le_mark [Fintype V] (x : V → Slot K) (v : V) {C D : Finset V}
    (hsub : C ⊆ D) {l : ℕ} (hl : l < K) (b : Bool) :
    (radius (pos x) l v D b : ℝ) ≤ mark x (x v) C := by
  let deficient (s : ℕ) := (D.filter fun w => cell (pos x) l w = cell (pos x) l v ∧
    (if b then circ (pos x) l w v else circ (pos x) l v w) ≤ s).card < 4
  have h (s : ℕ) (hs : s ∈ range (2^l)) : flag (deficient s) ≤ cover x (x v) C b s := by
    have hs' := mem_range.mp hs
    let p := 2^l
    let r := width s
    let a := pos x v
    let B := if wraps p a r b then edgeBase p a r b else normalBase (2^K) a r b
    have h₁ : flag (deficient s) ≤ bad x C B r := by
      apply flag_mono; intro hd
      apply lt_of_le_of_lt (card_le_card _) hd
      intro w hw; obtain ⟨hw₁,hw₂⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hsub hw₁, testBlock_good (x v).isLt (Nat.pow_dvd_pow 2 hl.le) hs' b hw₂⟩
    apply h₁.trans
    by_cases hwrap : wraps p a r b
    · have hmem : l ∈ heights K s := mem_filter.mpr ⟨mem_range.mpr hl, hs'⟩
      have hsingle := single_le_sum (s := heights K s) (f := fun j => flag (wraps (2^j) a r b) *
        bad x C (edgeBase (2^j) a r b) r) (fun _ _ => mul_nonneg (flag_nn _) (bad_nn ..)) hmem
      change bad x C B r ≤ bad x C _ r + _
      rw [show B = edgeBase p a r b by simp [B,hwrap]]
      apply le_add_of_nonneg_of_le (bad_nn ..)
      simpa only [show wraps (2^l) a r b from hwrap, flag, if_true, one_mul] using hsingle
    · simp only [B, if_neg hwrap, cover]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
        mul_nonneg (flag_nn _) (bad_nn ..))
  calc
    (radius (pos x) l v D b : ℝ) = ∑ s ∈ range (2^l), flag (deficient s) := by
      rw [sum_flag]; unfold radius deficient; congr!
    _ ≤ ∑ s ∈ range (2^l), cover x (x v) C b s := sum_le_sum h
    _ ≤ ∑ s ∈ range (2^K), cover x (x v) C b s := sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.pow_le_pow_right (by norm_num) hl.le)) (fun _ _ _ => cover_nn ..)
    _ ≤ _ := single_le_sum (f := fun b => ∑ s ∈ range (2^K), cover x (x v) C b s)
      (fun _ _ => sum_nonneg fun _ _ => cover_nn ..) (mem_univ b)

variable [Fintype V]

def factor (K h s : ℕ) : ℝ := 8*(1-((s:ℝ)+1)/(4*(2:ℝ)^K))^h
lemma factor_nn (h : ℕ) {s : ℕ} (hs : s < 2^K) : 0 ≤ factor K h s := by
  have hh : (s:ℝ)+1 ≤ (2:ℝ)^K := by exact_mod_cast hs
  apply mul_nonneg (by norm_num); apply pow_nonneg; rw [sub_nonneg, div_le_one (by positivity)]
  linarith [show 0 < (2:ℝ)^K by positivity]

lemma avg_bad (S : Finset V) (b s : ℕ) (hf : b + width s ≤ 2^K) (hs : s < 2^K) :
    avg (fun x : V → Slot K => bad x S b (width s)) ≤ factor K S.card s := by
  let r := width s
  let f (z : Slot K) : ℝ := if InBlock b r z.val then 1/2 else 1
  have hmean : avg f = 1 - (r:ℝ)/(2*(2:ℝ)^K) := by
    have h (z : Slot K) : f z = 1 - (1/2) * flag (InBlock b r z.val) := by
      by_cases hh : InBlock b r z.val <;> norm_num [f,flag,hh]
    rw [avg_congr h, avg_sub, avg_scale, avg_const, avg_block hf]; push_cast; ring
  have hp (x : V → Slot K) : bad x S b r ≤ 8*∏ i ∈ S, f (x i) := by
    let count := (S.filter fun i => InBlock b r (pos x i)).card
    have he : (∏ i ∈ S, f (x i)) = (1/2:ℝ)^count := by
      simp only [f, prod_ite, prod_const, one_pow, mul_one, count, pos]
    rw [he]; change flag (count < 4) ≤ _
    by_cases h : count < 4
    · simp only [flag,if_pos h]
      have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1)
        (show count ≤ 3 by omega)
      norm_num at this; linarith
    · simp only [flag,if_neg h]; positivity
  apply (avg_mono hp).trans
  rw [avg_scale, avg_iid_prod S (fun _ => f), prod_const,hmean]
  have hr : r ≤ 2^K := by omega
  have hr' : (r:ℝ) ≤ (2:ℝ)^K := by exact_mod_cast hr
  have h₂ : (s:ℝ)+1 ≤ 2*r := by exact_mod_cast (show s+1 ≤ 2*r by dsimp [r,width]; omega)
  unfold factor
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀
  · rw [sub_nonneg, div_le_one (by positivity)]; linarith [show (0:ℝ) < 2^K by positivity]
  · apply sub_le_sub_left; apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*(2:ℝ)^K by positivity)]

private lemma heights_sum (K s : ℕ) :
    (∑ l ∈ heights K s, (width s : ℝ)/(2:ℝ)^l) ≤ 2 := by
  apply le_trans _ (dyadic_tail K (width s) (by positivity))
  rw [heights, sum_filter]; apply sum_le_sum; intro l _
  by_cases h : s < 2^l
  · have hh : (width s : ℝ) ≤ (2:ℝ)^l := by exact_mod_cast (show width s ≤ 2^l by unfold width; omega)
    simp [h,hh]
  · simp only [if_neg h]; split <;> positivity

private lemma avg_cover (S : Finset V) (b : Bool) {s : ℕ} (hs : s < 2^K) :
    avg (fun a : Slot K => avg (fun x : V → Slot K => cover x a S b s)) ≤ 3*factor K S.card s := by
  let r := width s
  let T := factor K S.card s
  have hT : 0 ≤ T := factor_nn _ hs
  have hr : r ≤ 2^K := by dsimp [r,width]; omega
  have h₁ (a : Slot K) : avg (fun x : V → Slot K => cover x a S b s) ≤
      (1 + ∑ l ∈ heights K s, flag (wraps (2^l) a r b))*T := by
    simp only [cover, avg_add, avg_sum, avg_scale, add_mul, one_mul, sum_mul]
    apply add_le_add (avg_bad _ _ _ (normal_fits a.isLt hr b) hs)
    apply sum_le_sum; intro l hl
    obtain ⟨hl,hs'⟩ := mem_filter.mp hl
    have hrl : r ≤ 2^l := by dsimp [r,width]; omega
    apply mul_le_mul_of_nonneg_left _ (flag_nn _)
    exact avg_bad S _ _ (edge_fits a.isLt (by positivity) (Nat.pow_dvd_pow 2 (mem_range.mp hl).le) hrl b) hs
  apply (avg_mono h₁).trans
  rw [avg_mul_const, avg_add, avg_const, avg_sum]
  apply mul_le_mul_of_nonneg_right _ hT
  have hh := sum_le_sum (s := heights K s) (f := fun l => avg fun a : Slot K => flag (wraps (2^l) a r b))
    (g := fun l => (r:ℝ)/(2:ℝ)^l) (fun l hl => by
      obtain ⟨hl,hs'⟩ := mem_filter.mp hl
      have hrl : r ≤ 2^l := by dsimp [r,width]; omega
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using avg_wraps (M := 2^K) (by positivity) (by positivity)
        (Nat.pow_dvd_pow 2 (mem_range.mp hl).le) hrl b)
  linarith [hh.trans (heights_sum K s)]

/-- One-anchor estimate on the finite grid; comparisons need not occupy distinct slots. -/
lemma avg_mark (S : Finset V) {v : V} (hv : v ∉ S) :
    avg (fun x : V → Slot K => mark x (x v) S) ≤ 192*(2:ℝ)^K/(S.card+1 : ℝ) := by
  rw [avg_update v]
  have he (a : Slot K) (x : V → Slot K) : mark (Function.update x v a) ((Function.update x v a) v) S =
      mark x a S := by
    rw [Function.update_self]; exact mark_congr fun i hi => Function.update_of_ne (by rintro rfl; exact hv hi) _ _
  simp_rw [he, mark, avg_sum]
  have hh : (∑ b : Bool, ∑ s ∈ range (2^K), avg (fun a : Slot K => avg (fun x : V → Slot K => cover x a S b s))) ≤
      ∑ _ : Bool, ∑ s ∈ range (2^K), 3*factor K S.card s :=
    sum_le_sum fun b _ => sum_le_sum fun s hs => avg_cover S b (mem_range.mp hs)
  apply hh.trans
  simp only [Fintype.sum_bool, factor, ← mul_sum]
  have hx := power_sum_le (2^K) S.card (by positivity)
  push_cast at hx
  convert mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 48) using 1 <;> ring

end
end EG184.Spacing
