import Submission.Graph.FoldData
import Submission.Graph.SparseInduct

/-!
# Numerical budgets for the dense fold

At the scale `h` supplied by `Cluster.dense_cluster_sharp`, round the stripping
length down and the separator width and visit cap up. Both routing passes use
the same visit cap and path length. In particular their degree costs can be
added, not just bounded separately against the whole reserve.
-/

namespace CyclePartition.DenseScales

/-- The unrounded scale of order `j`. -/
noncomputable def unit (n : ℕ) (h : ℝ) (j : ℕ) : ℝ := n / h ^ j

noncomputable def time (n : ℕ) (h : ℝ) : ℕ := ⌊unit n h 80⌋₊
noncomputable def width (n : ℕ) (h : ℝ) : ℕ := ⌈unit n h 40⌉₊
noncomputable def visitCap (n : ℕ) (h : ℝ) : ℕ := ⌈unit n h 16⌉₊
noncomputable def pathLength (h : ℝ) : ℕ := 2 * ⌈2*h⌉₊ + 2

/-- Precisely the separator bound in `FoldCert.Z_le` (natural division). -/
def zmax (n t b : ℕ) : ℕ := (t+1) * (n/b)

/-- The budgets which depend on the actual separator order `z`. -/
structure Load (n : ℕ) (Q : Vertices) (A : Edges) (h : ℝ) (b z T L : ℕ) : Prop where
  save : 2*(z+2*b) ≤ Q.card
  exceptional : SpliceRoom Q (n/h) (2*(Q.card+z)) (2*z+2) z T L
  lift : SpliceRoom Q (n/(2*h)) A.card (z+2*b) (2*b) T L
  degree : ((4*T + z + 2*b : ℕ) : ℝ) ≤ n/(2*h)

/-- Uniform in `z`, so the parameters can be fixed *before* constructing the fold. -/
structure Budget (n : ℕ) (Q : Vertices) (A : Edges) (h : ℝ) (t b T L : ℕ) : Prop where
  width_pos : 0 < b
  card_pos : 0 < Q.card
  strip : A.card / (t+1) ≤ Q.card
  final_scale : (n : ℝ) ^ (0.995 : ℝ) ≤ n/(2*h^120)
  for_z : ∀ {z : ℕ}, z ≤ zmax n t b → Load n Q A h b z T L

/- All the scale arithmetic below uses `uⱼ = n/hʲ`. For `j ≤ 120` it is at
least one, so floor/ceiling errors cost at most a factor of two. -/

private structure Setup (n : ℕ) (h : ℝ) : Prop where
  n_one : 1 ≤ (n : ℝ)
  large : 16384 ≤ h
  fits : h^120 ≤ (n : ℝ)
  logarithm : Real.logb 2 n ≤ h^39

private theorem setup_of_log {n : ℕ} {h : ℝ} (hn : 1 ≤ n) (hl : 2 ≤ Real.log n)
    (hlo : Real.log n ^ 28 ≤ h) (hhi : h^120 ≤ (n : ℝ)^(1/1000 : ℝ)) : Setup n h := by
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlarge : 16384 ≤ h := calc
    (16384 : ℝ) ≤ 2^28 := by norm_num
    _ ≤ Real.log n ^ 28 := pow_le_pow_left₀ (by norm_num) hl _
    _ ≤ _ := hlo
  have h₁ : 1 ≤ h := by linarith only [hlarge]
  have hl' : Real.log n ≤ h := calc
    Real.log n ≤ Real.log n ^ 28 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hl] : 1 ≤ Real.log n)
        (show 1 ≤ 28 by decide)
    _ ≤ h := hlo
  refine ⟨hn', hlarge, hhi.trans ?_, ?_⟩
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn'
      (by norm_num : (1/1000 : ℝ) ≤ 1)
  · calc Real.logb 2 n ≤ 2*h := by
           rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
           nlinarith only [hl', mul_nonneg (by linarith only [h₁] : 0 ≤ h)
             (by linarith only [Real.log_two_gt_d9] : 0 ≤ 2*Real.log 2 - 1)]
         _ ≤ h^2 := by
           rw [pow_two]
           exact mul_le_mul_of_nonneg_right (by linarith only [hlarge]) (zero_le_one.trans h₁)
         _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

namespace Setup

variable {n : ℕ} {h : ℝ} (e : Setup n h)
include e

private theorem n_pos : 0 < (n : ℝ) := zero_lt_one.trans_le e.n_one
private theorem h_one : 1 ≤ h := by linarith only [e.large]
private theorem h_pos : 0 < h := zero_lt_one.trans_le e.h_one
private theorem unit_pos (j : ℕ) : 0 < unit n h j := div_pos e.n_pos (pow_pos e.h_pos _)

private theorem anti : Antitone (unit n h) := fun _ _ hij =>
  div_le_div_of_nonneg_left e.n_pos.le (pow_pos e.h_pos _) (pow_le_pow_right₀ e.h_one hij)

private theorem one_le_unit {j : ℕ} (hj : j ≤ 120) : 1 ≤ unit n h j :=
  (one_le_div (pow_pos e.h_pos j)).2 ((pow_le_pow_right₀ e.h_one hj).trans e.fits)

private theorem shift (i j : ℕ) : unit n h (i+j) * h^j = unit n h i := by
  simp only [unit, pow_add]; field_simp [e.h_pos.ne']

private theorem shift_one (j : ℕ) : unit n h (j+1) * h = unit n h j := by
  simpa only [pow_one] using e.shift j 1

omit e in
private theorem product (i j : ℕ) : unit n h i * unit n h j = n * unit n h (i+j) := by
  simp only [unit, pow_add, div_eq_mul_inv, mul_inv_rev]; ring

omit e in
private theorem half_eq : (n : ℝ) / (2*h) = unit n h 1 / 2 := by
  simp only [unit, pow_one, div_eq_mul_inv, mul_inv_rev, mul_assoc]

/-- A single factor of `h` already absorbs all constants in the room and degree bounds. -/
private theorem reserve : 16384 * unit n h 16 ≤ unit n h 1 := calc
  _ ≤ h * unit n h 16 := mul_le_mul_of_nonneg_right e.large (e.unit_pos _).le
  _ = unit n h 15 := (mul_comm ..).trans (e.shift_one 15)
  _ ≤ _ := e.anti (by decide)

private theorem ceil_upper {j : ℕ} (hj : j ≤ 120) :
    (⌈unit n h j⌉₊ : ℝ) ≤ 2*unit n h j := by
  linarith only [Nat.ceil_lt_add_one (e.unit_pos j).le, e.one_le_unit hj]

omit e in
private theorem time_lower : unit n h 80 ≤ ((time n h + 1 : ℕ) : ℝ) := by
  simpa only [time, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (unit n h 80)).le

private theorem separator : (zmax n (time n h) (width n h) : ℝ) ≤ 2 * unit n h 40 := by
  have ht : ((time n h + 1 : ℕ) : ℝ) ≤ 2*unit n h 80 := by
    simp only [time, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (e.unit_pos 80).le, e.one_le_unit (show 80 ≤ 120 by decide)]
  have hr : (↑(n / width n h) : ℝ) ≤ h^40 := calc
    _ ≤ (n : ℝ) / (width n h : ℝ) := Nat.cast_div_le
    _ ≤ (n : ℝ) / unit n h 40 := div_le_div_of_nonneg_left e.n_pos.le (e.unit_pos _) (Nat.le_ceil _)
    _ = _ := by unfold unit; field_simp [e.n_pos.ne', e.h_pos.ne']
  calc (zmax n (time n h) (width n h) : ℝ)
      = ((time n h + 1 : ℕ) : ℝ) * (↑(n / width n h) : ℝ) := Nat.cast_mul ..
    _ ≤ (2*unit n h 80) * h^40 := mul_le_mul ht hr (Nat.cast_nonneg _) (by linarith only [e.unit_pos 80])
    _ = _ := by rw [mul_assoc, e.shift 40 40]

private theorem length_upper : (pathLength h : ℝ) + 5 ≤ 13*h := by
  simp only [pathLength, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [Nat.ceil_lt_add_one (by linarith only [e.h_pos] : 0 ≤ 2*h), e.h_one]

private theorem boundary {A : Edges} (ha : (A.card : ℝ) ≤ (n:ℝ)^2 * Real.logb 2 n / h^120) :
    (A.card : ℝ) ≤ unit n h 1 * unit n h 80 := calc
  _ ≤ _ := ha
  _ ≤ (n:ℝ)^2 * h^39 / h^120 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left e.logarithm (sq_nonneg _)) (pow_pos e.h_pos _).le
  _ = _ := by unfold unit; field_simp [e.h_pos.ne']

private theorem final_bound (hi : h^120 ≤ (n:ℝ)^(1/1000 : ℝ)) :
    (n:ℝ)^(0.995 : ℝ) ≤ n/(2*h^120) := by
  have htwo : 2 ≤ (n:ℝ)^(0.004 : ℝ) := calc
    (2:ℝ) ≤ h := by linarith only [e.large]
    _ ≤ h^120 := by simpa only [pow_one] using pow_le_pow_right₀ e.h_one (show 1 ≤ 120 by decide)
    _ ≤ _ := hi
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le e.n_one (by norm_num : (1/1000:ℝ) ≤ 0.004)
  apply (le_div_iff₀ (mul_pos (by norm_num) (pow_pos e.h_pos _))).2
  calc (n:ℝ)^(0.995:ℝ) * (2*h^120)
      ≤ (n:ℝ)^(0.995:ℝ) * ((n:ℝ)^(0.004:ℝ)*(n:ℝ)^(1/1000:ℝ)) := by gcongr
    _ = _ := by rw [← Real.rpow_add e.n_pos, ← Real.rpow_add e.n_pos]; norm_num

/-- Both calls to the router fit the following common envelope, even at the
smaller expansion `n/(2*h)`. The quotient is bounded from above after casting;
its denominator is bounded from below by the **unrounded** visit cap. -/
private theorem room {Q : Vertices} {s : ℝ} {M p d : ℕ} (hk : Q.card ≤ n)
    (hs : (n : ℝ)/(2*h) ≤ s) (hM : (M : ℝ) ≤ 4*((n:ℝ)*unit n h 40))
    (hp : (p : ℝ) ≤ 6*unit n h 40) (hd : (d : ℝ) ≤ 4*unit n h 40) :
    SpliceRoom Q s M p d (visitCap n h) (pathLength h) := by
  let T := visitCap n h
  let L := pathLength h
  have ht : 0 < T := Nat.ceil_pos.mpr (e.unit_pos _)
  have hs₀ : 0 < (n:ℝ)/(2*h) := div_pos e.n_pos (mul_pos (by norm_num) e.h_pos)
  have hratio : (Q.card:ℝ) / s ≤ 2*h := calc
    _ ≤ (n:ℝ) / ((n:ℝ)/(2*h)) := div_le_div₀ e.n_pos.le (Nat.cast_le.mpr hk) hs₀ hs
    _ = _ := by field_simp [e.n_pos.ne', e.h_pos.ne']
  refine ⟨ht, (Nat.mul_le_mul_left 2 (Nat.ceil_mono hratio)).trans (Nat.le_add_right ..), ?_⟩
  have h₄₀ := e.one_le_unit (show 40 ≤ 120 by decide)
  have h₁₆ := e.one_le_unit (show 16 ≤ 120 by decide)
  have hL : (L : ℝ) + 5 ≤ 13*h := e.length_upper
  have hport : ((p:ℝ)+1)*((L:ℝ)+5) ≤ 91 * unit n h 16 := calc
    _ ≤ (7*unit n h 40)*(13*h) := mul_le_mul (by linarith only [hp, h₄₀]) hL
      (by positivity) (by linarith only [h₄₀])
    _ = 91*(unit n h 40*h) := by ring
    _ ≤ _ := by rw [e.shift_one 39]; exact mul_le_mul_of_nonneg_left (e.anti (by decide)) (by norm_num)
  have hunit : 1 ≤ (n:ℝ)*unit n h 40 := one_le_mul_of_one_le_of_one_le e.n_one h₄₀
  have hnum : (↑((2*M+1)*(L+1)) : ℝ) ≤ (117*unit n h 16)*unit n h 16 := calc
    _ = (2*(M:ℝ)+1)*((L:ℝ)+1) := by push_cast; rfl
    _ ≤ (9*((n:ℝ)*unit n h 40))*(13*h) := mul_le_mul (by linarith only [hM, hunit])
      (by linarith only [hL]) (by positivity) (by linarith only [hunit])
    _ = 117*((n:ℝ)*(unit n h 40*h)) := by ring
    _ ≤ 117*((n:ℝ)*unit n h 32) := by rw [e.shift_one 39]; gcongr; exact e.anti (by decide)
    _ = _ := by rw [mul_assoc, product 16 16]
  have hquot : (↑(((2*M+1)*(L+1))/T) : ℝ) ≤ 117 * unit n h 16 := calc
    _ ≤ (↑((2*M+1)*(L+1)) : ℝ) / (T:ℝ) := Nat.cast_div_le
    _ ≤ _ := (div_le_iff₀ (Nat.cast_pos.mpr ht)).2 (hnum.trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by linarith only [h₁₆])))
  have hcost : (↑(16*(T + d + (p+1)*(L+5) + ((2*M+1)*(L+1))/T + 1)) : ℝ) ≤
      3440*unit n h 16 := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hT : (T : ℝ) ≤ 2*unit n h 16 := e.ceil_upper (by decide)
    linarith only [hT, hd, e.anti (show 16 ≤ 40 by decide), hport, hquot, h₁₆]
  apply lt_of_le_of_lt hcost
  rw [half_eq] at hs
  linarith only [hs, e.reserve, e.unit_pos 16]

private theorem load {Q : Vertices} {A : Edges} {z : ℕ} (hk : Q.card ≤ n)
    (hq : unit n h 1 ≤ Q.card) (hA : (A.card:ℝ) ≤ unit n h 1 * unit n h 80)
    (hz : z ≤ zmax n (time n h) (width n h)) :
    Load n Q A h (width n h) z (visitCap n h) (pathLength h) := by
  have hz' : (z : ℝ) ≤ 2*unit n h 40 := (Nat.cast_le.mpr hz).trans e.separator
  have hb : (width n h : ℝ) ≤ 2*unit n h 40 := e.ceil_upper (by decide)
  have hT : (visitCap n h : ℝ) ≤ 2*unit n h 16 := e.ceil_upper (by decide)
  have h₄₀ := e.one_le_unit (show 40 ≤ 120 by decide)
  have htot : (↑(4*visitCap n h + z + 2*width n h) : ℝ) ≤ unit n h 1 / 2 := by
    push_cast
    linarith only [hT, hz', hb, e.anti (show 16 ≤ 40 by decide), e.reserve, e.unit_pos 16]
  have hsave : 2*(z+2*width n h) ≤ Q.card := by
    have hle : (2:ℝ)*((z:ℝ)+2*width n h) ≤ Q.card := by
      push_cast at htot
      linarith only [htot, Nat.cast_nonneg (α := ℝ) (visitCap n h), hq]
    exact_mod_cast hle
  have hs : (n:ℝ)/(2*h) ≤ n/h := by
    rw [half_eq]; simpa only [unit, pow_one] using
      (show unit n h 1 / 2 ≤ unit n h 1 by linarith only [e.unit_pos 1])
  have hM : (A.card:ℝ) ≤ 4*((n:ℝ)*unit n h 40) := calc
    _ ≤ _ := hA
    _ ≤ (n:ℝ)*unit n h 40 := mul_le_mul ((e.anti (show 0 ≤ 1 by decide)).trans_eq (by simp [unit]))
      (e.anti (by decide)) (e.unit_pos _).le e.n_pos.le
    _ ≤ _ := by linarith only [mul_nonneg e.n_pos.le (e.unit_pos 40).le]
  refine ⟨hsave, e.room hk hs ?_ ?_ ?_, e.room hk le_rfl hM ?_ ?_, half_eq ▸ htot⟩
  · push_cast
    have hzn : z ≤ n := (by omega : z ≤ Q.card).trans hk
    linarith only [(Nat.cast_le (α := ℝ)).mpr hk, (Nat.cast_le (α := ℝ)).mpr hzn,
      le_mul_of_one_le_right e.n_pos.le h₄₀]
  · push_cast; linarith only [hz', h₄₀]
  · linarith only [hz', h₄₀]
  · push_cast; linarith only [hz', hb]
  · push_cast; linarith only [hb]

end Setup

/-- One logarithmic size test suffices; the other hypotheses are the ones on
`Q`, `h`, and the arms from the sharp cluster bound. -/
theorem budget_of_log {n : ℕ} {Q : Vertices} {A : Edges} {h : ℝ}
    (hn : 1 ≤ n) (hl : 2 ≤ Real.log n) (hk : Q.card ≤ n)
    (hlo : Real.log n ^ 28 ≤ h) (hhi : h^120 ≤ (n:ℝ)^(1/1000 : ℝ))
    (hq : (n:ℝ)/h ≤ Q.card) (ha : (A.card:ℝ) ≤ (n:ℝ)^2 * Real.logb 2 n / h^120) :
    Budget n Q A h (time n h) (width n h) (visitCap n h) (pathLength h) := by
  have e := setup_of_log hn hl hlo hhi
  have hq' : unit n h 1 ≤ Q.card := by simpa only [unit, pow_one] using hq
  have hA := e.boundary ha
  refine ⟨Nat.ceil_pos.mpr (e.unit_pos 40), Nat.cast_pos.mp ((e.unit_pos 1).trans_le hq'),
    ?_, e.final_bound hhi, fun hz => e.load hk hq' hA hz⟩
  apply (Nat.cast_le (α := ℝ)).mp
  calc (↑(A.card / (time n h + 1)) : ℝ) ≤ (A.card:ℝ) / (↑(time n h + 1) : ℝ) := Nat.cast_div_le
    _ ≤ unit n h 1 := (div_le_iff₀ (by positivity)).2 (hA.trans
      (mul_le_mul_of_nonneg_left Setup.time_lower (e.unit_pos _).le))
    _ ≤ _ := hq'

open Filter in
/-- Sufficiently large host orders provide the explicit budgets on the actual
part `Q` and boundary set `A`. No lower cutoff on `Q.card` is required. -/
theorem exists_threshold : ∃ N : ℕ, ∀ {S Q : Vertices} {A : Edges} {h : ℝ},
    N ≤ S.card → Q.card ≤ S.card →
    let n : ℝ := S.card
    Real.log n ^ 28 ≤ h → h^120 ≤ n^(1/1000 : ℝ) → n/h ≤ Q.card →
    (A.card:ℝ) ≤ n^2 * Real.logb 2 n / h^120 →
    Budget S.card Q A h (time S.card h) (width S.card h) (visitCap S.card h) (pathLength h) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 2)
  refine ⟨max N 1, ?_⟩
  intro S Q A h hsize hk
  dsimp only
  intro hlo hhi hq ha
  exact budget_of_log ((le_max_right ..).trans hsize) (hN _ ((le_max_left ..).trans hsize)) hk hlo hhi hq ha


open Finset

/-- Removing edges of degree at most half the expansion retains half of the
*actual* edges of every cut, not just half the expansion lower bound. -/
theorem cuts_retain_half {Q : Vertices} {E U : Edges} {s : ℝ} {D : ℕ}
    (hex : Expands Q E s) (hU : Routes.DegreeLE Q U D) (hD : (D : ℝ) ≤ s/2)
    (B : Vertices) (hB : B ⊆ Q) :
    ((cross B (Q \ B) E).card : ℝ)/2 ≤ ((cross B (Q \ B) (E \ U)).card : ℝ) := by
  classical
  have shore {X Y : Vertices} (hx : X ⊆ Q) (hy : Y ⊆ Q) (hxy : Disjoint X Y) :
      (cross X Y U).card ≤ X.card * D := by
    apply (Routes.card_cross_le_sum hxy U).trans (X.sum_le_card_nsmul _ _ ?_)
    intro x h
    apply le_trans _ (hU x (hx h))
    exact card_le_card fun y h => Routes.mem_neighbors.mpr
      ⟨hy (Routes.mem_neighbors.mp h).1, (Routes.mem_neighbors.mp h).2⟩
  let m := min (B.card:ℝ) ((Q \ B).card:ℝ)
  have lost : ((cross B (Q \ B) U).card : ℝ) ≤ D * m := by
    dsimp only [m]
    rcases le_total (B.card:ℝ) ((Q \ B).card:ℝ) with hb | hb
    · rw [min_eq_left hb, mul_comm]; exact_mod_cast shore hB sdiff_subset disjoint_sdiff
    · rw [min_eq_right hb, mul_comm, Routes.cross_swap]
      exact_mod_cast shore sdiff_subset hB disjoint_sdiff.symm
  have sub : cross B (Q \ B) E ⊆ cross B (Q \ B) (E \ U) ∪ cross B (Q \ B) U := by
    intro a ha
    obtain ⟨haE, haB⟩ := mem_filter.mp ha
    by_cases haU : a ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨haU, haB⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨haE, haU⟩, haB⟩)
  have count : ((cross B (Q \ B) E).card : ℝ) ≤
      (cross B (Q \ B) (E \ U)).card + ((cross B (Q \ B) U).card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le ..)
  have he : s*m ≤ (cross B (Q \ B) E).card := hex B hB
  have hm : 0 ≤ m := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith only [count, he, lost, mul_le_mul_of_nonneg_right hD hm]

/-- The exceptional pass leaves the precise expansion needed by `Load.lift`. -/
theorem Load.after_exceptional {n Q A h b z T L} (bud : Load n Q A h b z T L) {E U : Edges}
    (hex : Expands Q E (n/h)) (he : ∀ x, (Routes.incident U x).card ≤ 2*T+z) :
    Expands Q (E \ U) (n/(2*h)) := by
  have hd : Routes.DegreeLE Q U (4*T+z+2*b) := Routes.degreeLE_of_incident fun x _ =>
    (he x).trans (by omega)
  intro X hX
  have half := cuts_retain_half hex hd (by simpa only [Setup.half_eq, unit, pow_one] using bud.degree) X hX
  rw [Setup.half_eq, unit, pow_one]
  linarith only [half, hex X hX]

/-- Use the incident-edge guarantees returned by `exceptional_boundary_exact`
and `fold_lift` directly. The cuts retain half relative to the graph *before*
either pass, rather than losing a factor two at each pass. -/
theorem Load.retain_half {n Q A h b z T L} (bud : Load n Q A h b z T L) {E U V : Edges}
    (hex : Expands Q E (n/h)) (he : ∀ x, (Routes.incident U x).card ≤ 2*T+z)
    (hl : ∀ x, (Routes.incident V x).card ≤ 2*T+2*b) (X : Vertices) (hX : X ⊆ Q) :
    ((cross X (Q \ X) E).card : ℝ)/2 ≤ ((cross X (Q \ X) (E \ (U ∪ V))).card : ℝ) := by
  apply cuts_retain_half hex (D := 4*T+z+2*b) _ _ X hX
  · apply Routes.degreeLE_of_incident
    intro x _
    rw [filter_union]
    exact (card_union_le ..).trans ((Nat.add_le_add (he x) (hl x)).trans (by omega))
  · simpa only [Setup.half_eq, unit, pow_one] using bud.degree

/-- A decrease in host order pays at least `3/4` per discarded vertex, even
when the smaller host is below the large-order cutoff. -/
theorem sparseF_gap {N n : ℕ} (hN : N ≤ n) :
    3/4*((n:ℝ)-N) ≤ sparseF n - sparseF N := by
  have hl : 4 ≤ sparseL N := by
    unfold sparseL
    have := Real.log_nonneg (show 1 ≤ (N:ℝ)+1 by linarith only [Nat.cast_nonneg (α := ℝ) N])
    linarith
  have hmono : sparseL N ≤ sparseL n := by
    unfold sparseL
    gcongr
  have hr : 3/4 ≤ 1 - 1/sparseL N := by
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) hl]
  have hr' : 1 - 1/sparseL N ≤ 1 - 1/sparseL n := sub_le_sub_left
    (one_div_le_one_div_of_le (by linarith only [hl]) hmono) _
  calc 3/4*((n:ℝ)-N) ≤ (1 - 1/sparseL N)*((n:ℝ)-N) :=
         mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (Nat.cast_le.mpr hN))
       _ = n*(1 - 1/sparseL N) - sparseF N := by unfold sparseF; ring
       _ ≤ sparseF n - sparseF N := sub_le_sub_right (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg n)) _

end CyclePartition.DenseScales
