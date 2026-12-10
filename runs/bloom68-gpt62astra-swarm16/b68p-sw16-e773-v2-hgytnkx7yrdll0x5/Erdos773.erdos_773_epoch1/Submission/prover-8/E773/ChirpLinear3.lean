import Submission.E773.Dirichlet14

/-!
# The linear coefficient of an interval quadratic chirp

The normalization in the hypotheses is by `U`, not by the interval length.
The argument cuts the `q` residue classes into short contiguous blocks. On each
block the rational quadratic is constant and the residual quadratic can be
frozen at the first point. The only cancellation estimate used is the ordinary
geometric sum (`Dirichlet.norm_avg_mul_le_one`). For `C,E,M ≥ 1`, use blocks
of length `⌊U/(128*C^2*M*E*q)⌋₊` (a nearest integer suffices when this is
zero). The sum of the freezing errors is at most `U/(2*E)`. In particular no
lower bound on `U` relative to the other parameters is needed.

* `inverse_linear_Ico` / `inverse_linear_Icc`: the original `q` works for `β`.
* `inverse_slice_Ico` / `inverse_slice_Icc`: on a fixed mixed slice use `q*s`.
* `major_linear_Ico` / `major_slice_Ico` and the `Icc` versions package the witnesses.
* `inverse_rectangle_Icc`: a direct theorem for a product of signed intervals.
* `inverse_parity_Ico`: one parity subinterval costs just a factor two in denominator.
-/

namespace Erdos773.ChirpLinear3

open Finset Dirichlet
open scoped BigOperators
noncomputable section

private lemma geom_le {t : ℝ} (hd : 0 < distToInt t) (J : ℕ) :
    ‖∑ j ∈ range J, e t ^ j‖ ≤ 1 / (2*distToInt t) := by
  have hid : (J : ℂ) * avg 0 (J : ℤ) t = ∑ j ∈ range J, e t ^ j := by
    simpa only [sum_Ico_eq_geom, Int.toNat_natCast, Int.cast_zero, mul_zero, e_zero, one_mul]
      using toNat_mul_avg 0 (J : ℤ) t
  have h := norm_avg_mul_le_one 0 (J : ℤ) t (Int.natCast_nonneg _)
  simp only [Int.cast_natCast] at h
  rw [← hid, norm_mul, Complex.norm_natCast, le_div_iff₀ (by positivity)]
  nlinarith only [h]

private lemma norm_e_sub_one (t : ℝ) : ‖e t - 1‖ ≤ 8 * |t| := by
  rw [norm_sub_rev, norm_one_sub_e_eq]
  have h := Real.abs_sin_le_abs (x := Real.pi*t)
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith only [h, mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg t)]

private lemma ap_phase {q : ℕ} (hq : 1 ≤ q) (k x : ℤ) (j : ℕ) (α β : ℝ) :
    e (α*((x:ℝ)+q*j)^2 + β*((x:ℝ)+q*j)) =
    e (α*(x:ℝ)^2+β*x) * e ((q:ℝ)*β)^j *
      e ((α-(k:ℝ)/q) * (((x:ℝ)+q*j)^2-(x:ℝ)^2)) := by
  have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h : α*((x:ℝ)+q*j)^2+β*((x:ℝ)+q*j) =
      (((α*(x:ℝ)^2+β*x)+((q:ℝ)*β)*j) + (α-(k:ℝ)/q)*(((x:ℝ)+q*j)^2-(x:ℝ)^2)) +
        ((k*(2*x*(j:ℤ)+(q:ℤ)*(j:ℤ)^2):ℤ):ℝ) := by
    push_cast; field_simp; ring
  rw [h, e_add_intCast, e_add, e_add, e_mul_natCast]

/-- Freeze the residual quadratic on one short, possibly clipped `q`-step block. -/
private lemma ap_block {q B J : ℕ} {k x : ℤ} {α β C U M : ℝ}
    (hq : 1 ≤ q) (hJ : J ≤ B) (hU : 0 < U) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hd : 0 < distToInt ((q:ℝ)*β))
    (hx : ∀ j < J, |(x:ℝ)+(q:ℝ)*j| ≤ C*U) :
    ‖∑ j ∈ range J, e (α*((x:ℝ)+q*j)^2+β*((x:ℝ)+q*j))‖ ≤
      1/(2*distToInt ((q:ℝ)*β)) + (B:ℝ)*(16*C*M*((q:ℝ)*B)/U) := by
  let f (j : ℕ) := e (α*((x:ℝ)+q*j)^2+β*((x:ℝ)+q*j))
  let g (j : ℕ) := e (α*(x:ℝ)^2+β*x) * e ((q:ℝ)*β)^j
  have hgeom : ‖∑ j ∈ range J, g j‖ ≤ 1/(2*distToInt ((q:ℝ)*β)) := by
    simp only [g, ← mul_sum, norm_mul, norm_e, one_mul]; exact geom_le hd J
  let w := 16*C*M*((q:ℝ)*B)/U
  have herr (j : ℕ) (hj : j ∈ range J) : ‖f j - g j‖ ≤ w := by
    have hjJ := mem_range.mp hj
    have hx₀ : |(x:ℝ)| ≤ C*U := by simpa using hx 0 (by omega)
    have hsum : |((x:ℝ)+(q:ℝ)*j)+(x:ℝ)| ≤ 2*(C*U) :=
      (abs_add_le _ _).trans (by linarith only [hx j hjJ, hx₀])
    have hjB : (j:ℝ) ≤ B := by exact_mod_cast (show j ≤ B by omega)
    have hsq : ((x:ℝ)+(q:ℝ)*j)^2-(x:ℝ)^2 = ((q:ℝ)*j)*(((x:ℝ)+(q:ℝ)*j)+x) := by ring
    dsimp only [f, g]
    rw [ap_phase hq k x j, ← mul_sub_one, norm_mul, norm_mul, norm_e, norm_pow, norm_e,
      one_pow, one_mul, one_mul]
    refine (norm_e_sub_one _).trans ?_
    rw [hsq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)*j)]
    calc
      _ ≤ 8 * ((M/U^2) * (((q:ℝ)*B)*(2*(C*U)))) := by gcongr
      _ = w := by dsimp [w]; field_simp; ring
  have hdiff := (norm_sum_le (range J) (fun j ↦ f j - g j)).trans (sum_le_sum herr)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hdiff
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hgeom
    (hdiff.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by dsimp [w]; positivity))))

private lemma sum_blocks {A : Type*} [AddCommMonoid A] (T B : ℕ) (f : ℕ → A) :
    ∑ n ∈ range (T*B), f n = ∑ t ∈ range T, ∑ j ∈ range B, f (t*B+j) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- Cover `range N` by `T*q` AP blocks, padding the last rectangular cell by zero. -/
private lemma covering {T B q N : ℕ} (hc : N ≤ T*B*q) (f : ℕ → ℂ) :
    ∑ i ∈ range N, f i = ∑ t ∈ range T, ∑ r ∈ range q, ∑ j ∈ range B,
      if t*B*q+r+q*j < N then f (t*B*q+r+q*j) else 0 := by
  let F (i : ℕ) := if i < N then f i else 0
  calc
    _ = ∑ i ∈ range N, F i := sum_congr rfl fun i hi ↦ (if_pos (mem_range.mp hi)).symm
    _ = ∑ i ∈ range (T*B*q), F i := sum_subset (range_mono hc)
      fun i _ hi ↦ if_neg (fun h ↦ hi (mem_range.mpr h))
    _ = ∑ t ∈ range T, ∑ j ∈ range B, ∑ r ∈ range q, F ((t*B+j)*q+r) := by
      rw [sum_blocks (T*B) q, sum_blocks T B]
    _ = _ := by
      apply sum_congr rfl; intro t ht
      rw [sum_comm]
      simp only [F, show ∀ j r, (t*B+j)*q+r = t*B*q+r+q*j by intro j r; ring]

private lemma clipped_prefix (x q N B : ℕ) : ∃ J ≤ B,
    (range B).filter (fun j ↦ x+q*j < N) = range J := by
  induction B with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ B ih =>
    by_cases h : x+q*B < N
    · refine ⟨B+1, le_rfl, filter_eq_self.mpr fun j hj ↦ ?_⟩
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q (by have := mem_range.mp hj; omega)) x) h
    · obtain ⟨J,hJ,hf⟩ := ih
      exact ⟨J, by omega, by rw [range_add_one, filter_insert, if_neg h, hf]⟩

private lemma blocked_sum {a : ℤ} {N q B T : ℕ} {k : ℤ} {α β C U M : ℝ}
    (hq : 1 ≤ q) (hcov : N ≤ T*B*q) (hU : 0 < U) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hd : 0 < distToInt ((q:ℝ)*β))
    (hbox : ∀ i < N, |(a:ℝ)+(i:ℝ)| ≤ C*U) :
    ‖∑ i ∈ range N, e (α*((a:ℝ)+i)^2+β*((a:ℝ)+i))‖ ≤
      (T:ℝ)*q * (1/(2*distToInt ((q:ℝ)*β)) + (B:ℝ)*(16*C*M*((q:ℝ)*B)/U)) := by
  let f (i : ℕ) := e (α*((a:ℝ)+i)^2+β*((a:ℝ)+i))
  let A (t r : ℕ) := ∑ j ∈ range B,
    if t*B*q+r+q*j < N then f (t*B*q+r+q*j) else 0
  let H := 1/(2*distToInt ((q:ℝ)*β)) + (B:ℝ)*(16*C*M*((q:ℝ)*B)/U)
  have hA (t r : ℕ) : ‖A t r‖ ≤ H := by
    let x := t*B*q+r
    obtain ⟨J,hJ,hpre⟩ := clipped_prefix x q N B
    change ‖∑ j ∈ range B, if x+q*j < N then f (x+q*j) else 0‖ ≤ _
    rw [← sum_filter, hpre]
    have hcast (j : ℕ) : (a:ℝ) + ((x+q*j:ℕ):ℝ) = ((a+(x:ℤ):ℤ):ℝ)+(q:ℝ)*j := by
      push_cast; ring
    have hxj (j : ℕ) (hj : j < J) : |((a+(x:ℤ):ℤ):ℝ)+(q:ℝ)*j| ≤ C*U := by
      rw [← hcast]
      have hmem := mem_range.mpr hj
      rw [← hpre] at hmem
      exact hbox _ (mem_filter.mp hmem).2
    simp only [f, hcast]
    exact ap_block hq hJ hU hC hM hα hd hxj
  change ‖∑ i ∈ range N, f i‖ ≤ (T:ℝ)*q*H
  rw [covering hcov f]
  change ‖∑ t ∈ range T, ∑ r ∈ range q, A t r‖ ≤ _
  calc
    _ ≤ ∑ t ∈ range T, ‖∑ r ∈ range q, A t r‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ range T, ∑ _r ∈ range q, H := sum_le_sum fun t _ ↦
      (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ hA t r)
    _ = _ := by simp [mul_assoc]

private lemma range_length_le {a : ℤ} {N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i < N, |(a:ℝ)+(i:ℝ)| ≤ R) : (N:ℝ) ≤ 2*R+1 := by
  cases N with
  | zero => simpa using (show (0:ℝ) ≤ 2*R+1 by linarith)
  | succ n =>
    have hl := (abs_le.mp (hx 0 (by omega))).1
    have hr := (abs_le.mp (hx n (by omega))).2
    simp only [Nat.cast_zero, add_zero] at hl
    push_cast
    linarith only [hl, hr]

/-- Optimize the block length, including scales so small that a single
nearest-integer estimate already suffices. -/
private lemma choose_blocks {q N : ℕ} {C U M E d : ℝ} (hq : 1 ≤ q)
    (hU : 0 < U) (hC : 1 ≤ C) (hM : 1 ≤ M) (hE : 1 ≤ E)
    (hd : 0 < d) (hhalf : d ≤ 1/2) (hN : (N:ℝ) ≤ 2*(C*U)+1)
    (hs : ∀ B T : ℕ, N ≤ T*B*q →
      U/E ≤ (T:ℝ)*q * (1/(2*d) + (B:ℝ)*(16*C*M*((q:ℝ)*B)/U))) :
    d*U ≤ (q:ℝ)*(1024*C^3*M*E^2) := by
  let P := 128*C^2*M*E
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 128) (one_le_pow₀ hC)) hM) hE
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := zero_lt_one.trans_le hqr
  have hCpos := zero_lt_one.trans_le hC
  have hMpos := zero_lt_one.trans_le hM
  have hEpos := zero_lt_one.trans_le hE
  have hPq : 0 < P*(q:ℝ) := by positivity
  by_cases hlarge : P*q ≤ U
  · let B := ⌊U/(P*q)⌋₊
    have hB1 : 1 ≤ B := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ hPq).mpr (by simpa using hlarge))
    have hBr1 : (1:ℝ) ≤ B := by exact_mod_cast hB1
    have hBr : (0:ℝ) < B := zero_lt_one.trans_le hBr1
    have hBlo : (B:ℝ)*(P*q) ≤ U := (le_div_iff₀ hPq).mp (Nat.floor_le (by positivity))
    have hBhi : U ≤ (2*(B:ℝ))*(P*q) := by
      have hh : U < ((B:ℝ)+1)*(P*q) := (div_lt_iff₀ hPq).mp (Nat.lt_floor_add_one _)
      exact hh.le.trans (mul_le_mul_of_nonneg_right (by linarith only [hBr1]) hPq.le)
    let T := N/(B*q)+1
    have hT : T*B*q = N/(B*q)*(B*q)+B*q := by dsimp only [T]; ring
    have hcov : N ≤ T*B*q := by
      rw [hT]; exact (Nat.lt_div_mul_add (by exact Nat.mul_pos (by omega) (by omega))).le
    have hgrid : T*B*q ≤ N+B*q := by
      rw [hT]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have hwidth : (B:ℝ)*q ≤ U := by
      nlinarith only [hBlo, mul_le_mul_of_nonneg_right hP (mul_nonneg hBr.le hqpos.le)]
    have hU1 : 1 ≤ U := (one_le_mul_of_one_le_of_one_le hP hqr).trans hlarge
    have hCU : U ≤ C*U := by simpa using mul_le_mul_of_nonneg_right hC hU.le
    have hspace : (T:ℝ)*q*B ≤ 4*C*U := by
      have hg : (T:ℝ)*B*q ≤ (N:ℝ)+B*q := by exact_mod_cast hgrid
      nlinarith only [hg, hwidth, hN, hU1, hCU]
    have hcount : (T:ℝ)*q ≤ 8*C*P*q := le_of_mul_le_mul_right (calc
      _ ≤ 4*C*U := hspace
      _ ≤ 4*C*(2*(B:ℝ)*(P*q)) := by gcongr
      _ = (8*C*P*q)*(B:ℝ) := by ring) hBr
    have hcost : (T:ℝ)*q*((B:ℝ)*(16*C*M*((q:ℝ)*B)/U)) ≤ U/(2*E) := calc
      _ = ((T:ℝ)*q*B)*(16*C*M*((q:ℝ)*B)/U) := by ring
      _ ≤ (4*C*U)*(16*C*M*((q:ℝ)*B)/U) := mul_le_mul_of_nonneg_right hspace (by positivity)
      _ = (B:ℝ)*(P*q)/(2*E) := by dsimp only [P]; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right hBlo (by positivity)
    have hh := hs B T hcov
    rw [mul_add] at hh
    have halves : U/E = U/(2*E)+U/(2*E) := by ring
    rw [halves, show (T:ℝ)*q*(1/(2*d)) = (T:ℝ)*q/(2*d) by ring] at hh
    have hgeo : U/(2*E) ≤ (T:ℝ)*q/(2*d) := by linarith only [hh, hcost]
    have hh' := (div_le_div_iff₀ (by positivity) (by positivity)).mp hgeo
    have hfinal := mul_le_mul_of_nonneg_right hcount hEpos.le
    dsimp only [P] at hfinal
    nlinarith only [hh', hfinal]
  · have h8 : 1 ≤ 8*C*E := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hC) hE
    calc
      _ ≤ 1*U := mul_le_mul_of_nonneg_right (by linarith only [hhalf]) hU.le
      _ ≤ P*q := by simpa using (le_of_not_ge hlarge)
      _ ≤ (8*C*E)*(P*q) := by simpa using mul_le_mul_of_nonneg_right h8 hPq.le
      _ = _ := by dsimp only [P]; ring

/-- The same short denominator `q` that works for the curvature works for the
linear frequency. The distance estimate has no exception at resonance. -/
theorem inverse_linear_Ico_dist {a b k : ℤ} {q : ℕ} {α β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hM : 1 ≤ M) (hU : 0 < U) (hq : 1 ≤ q)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hbox : ∀ n ∈ Ico a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a b, e (α*(n:ℝ)^2+β*n)‖) :
    distToInt ((q:ℝ)*β) ≤ (q:ℝ)*(1024*C^3*M*E^2)/U := by
  by_cases hz : distToInt ((q:ℝ)*β) = 0
  · rw [hz]; positivity
  have hd := lt_of_le_of_ne (distToInt_nonneg _) (Ne.symm hz)
  let N := (b-a).toNat
  have hb (i : ℕ) (hi : i < N) : |(a:ℝ)+(i:ℝ)| ≤ C*U := by
    have hm : a+(i:ℤ) ∈ Ico a b := by rw [mem_Ico]; dsimp [N] at hi; omega
    simpa only [Int.cast_add, Int.cast_natCast] using hbox _ hm
  simp only [Int.Ico_eq_finset_map, sum_map, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast] at hbig
  apply (le_div_iff₀ hU).mpr
  exact choose_blocks hq hU hC hM hE hd (distToInt_le_half _)
    (range_length_le (mul_nonneg (zero_le_one.trans hC) hU.le) hb)
    fun _B _T hcov ↦ hbig.trans (blocked_sum hq hcov hU (zero_le_one.trans hC)
      (zero_le_one.trans hM) hα hd hb)

private lemma round_error (β : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    |β-(round ((q:ℝ)*β):ℝ)/q| = distToInt ((q:ℝ)*β)/(q:ℝ) := by
  have hqr : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [show β-(round ((q:ℝ)*β):ℝ)/q = ((q:ℝ)*β-(round ((q:ℝ)*β):ℝ))/q by field_simp,
    abs_div, abs_of_pos hqr, distToInt]

/-- Rational-witness form of `inverse_linear_Ico_dist` on a signed half-open interval. -/
theorem inverse_linear_Ico {a b k : ℤ} {q : ℕ} {α β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hM : 1 ≤ M) (hU : 0 < U) (hq : 1 ≤ q)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hbox : ∀ n ∈ Ico a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a b, e (α*(n:ℝ)^2+β*n)‖) :
    ∃ z : ℤ, |β-(z:ℝ)/q| ≤ 1024*C^3*M*E^2/U := by
  refine ⟨round ((q:ℝ)*β), ?_⟩
  rw [round_error β hq, div_le_iff₀ (by exact_mod_cast (show 0 < q by omega) : 0 < (q:ℝ))]
  exact (inverse_linear_Ico_dist hC hE hM hU hq hα hbox hbig).trans_eq (by ring)

private lemma remove_mixed {q s : ℕ} {m z l : ℤ} {δ β M C U R : ℝ}
    (hq : 1 ≤ q) (hs : 1 ≤ s) (hU : 0 < U) (hM : 0 ≤ M)
    (hg : |δ*(m:ℝ)+β-(z:ℝ)/q| ≤ R/U)
    (hδ : |δ-(l:ℝ)/s| ≤ M/U^2) (hm : |(m:ℝ)| ≤ C*U) :
    |β-(((z*(s:ℤ)-l*m*(q:ℤ)):ℤ):ℝ)/(q*s:ℕ)| ≤ (R+C*M)/U := by
  have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hsr : (s:ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hid : β-(((z*(s:ℤ)-l*m*(q:ℤ)):ℤ):ℝ)/(q*s:ℕ) =
      (δ*(m:ℝ)+β-(z:ℝ)/q) - (δ-(l:ℝ)/s)*(m:ℝ) := by
    push_cast; field_simp; ring
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ R/U+(M/U^2)*(C*U) := add_le_add hg (mul_le_mul hδ hm (abs_nonneg _) (by positivity))
    _ = _ := by field_simp

private lemma slice_loss {C M E : ℝ} (hC : 1 ≤ C) (hM : 0 ≤ M) (hE : 1 ≤ E) :
    1024*C^3*M*E^2+C*M ≤ 2048*C^3*M*E^2 := by
  have hCpos : 0 ≤ C := zero_le_one.trans hC
  have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC (n := 2)) (one_le_pow₀ hE (n := 2))
  nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hCpos hM),
    mul_nonneg (mul_nonneg (pow_nonneg hCpos 3) hM) (sq_nonneg E)]

/-- Closed-interval version; both endpoints are included. -/
theorem inverse_linear_Icc {a b k : ℤ} {q : ℕ} {α β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hM : 1 ≤ M) (hU : 0 < U) (hq : 1 ≤ q)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hbox : ∀ n ∈ Icc a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Icc a b, e (α*(n:ℝ)^2+β*n)‖) :
    ∃ z : ℤ, |β-(z:ℝ)/q| ≤ 1024*C^3*M*E^2/U := by
  rw [← Ico_add_one_right_eq_Icc] at hbox hbig
  exact inverse_linear_Ico hC hE hM hU hq hα hbox hbig

/-- Fixed `m` slice of a two-variable quadratic. Clear just the two specified
denominators; no coprimality or uniformity of the numerator in `m` is needed. -/
theorem inverse_slice_Ico {a b k l m : ℤ} {q s : ℕ} {α δ β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hM : 1 ≤ M) (hU : 0 < U) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hδ : |δ-(l:ℝ)/s| ≤ M/U^2)
    (hm : |(m:ℝ)| ≤ C*U) (hbox : ∀ n ∈ Ico a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a b, e (α*(n:ℝ)^2+δ*m*n+β*n)‖) :
    ∃ z : ℤ, |β-(z:ℝ)/(q*s:ℕ)| ≤ 2048*C^3*M*E^2/U := by
  obtain ⟨z,hz⟩ := inverse_linear_Ico (β := δ*m+β) hC hE hM hU hq hα hbox
    (by simpa only [add_mul, add_assoc] using hbig)
  exact ⟨z*(s:ℤ)-l*m*(q:ℤ), (remove_mixed hq hs hU (zero_le_one.trans hM) hz hδ hm).trans
    (div_le_div_of_nonneg_right (slice_loss hC (zero_le_one.trans hM) hE) hU.le)⟩

/-- Closed-interval version of `inverse_slice_Ico`. -/
theorem inverse_slice_Icc {a b k l m : ℤ} {q s : ℕ} {α δ β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hM : 1 ≤ M) (hU : 0 < U) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hδ : |δ-(l:ℝ)/s| ≤ M/U^2)
    (hm : |(m:ℝ)| ≤ C*U) (hbox : ∀ n ∈ Icc a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Icc a b, e (α*(n:ℝ)^2+δ*m*n+β*n)‖) :
    ∃ z : ℤ, |β-(z:ℝ)/(q*s:ℕ)| ≤ 2048*C^3*M*E^2/U := by
  rw [← Ico_add_one_right_eq_Icc] at hbox hbig
  exact inverse_slice_Ico hC hE hM hU hq hs hα hδ hm hbox hbig

/-- A real representative has a rational approximation of degree `d`, scale
`U`, and height `H`. Adding any integer to the representative changes only `k`. -/
def Major (d : ℕ) (U H ξ : ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ H ∧ ∃ k : ℤ, |ξ-(k:ℝ)/q| ≤ H/U^d

private lemma budget_ge {C E K X : ℝ} (hC : 1 ≤ C) (hE : 1 ≤ E) (hK : 1 ≤ K)
    (hX : 0 ≤ X) : X ≤ K*C^3*X*E^2 := by
  have h := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK
    (one_le_pow₀ hC (n := 3))) (one_le_pow₀ hE (n := 2))
  nlinarith only [mul_le_mul_of_nonneg_right h hX]

/-- `(2,M)`-major curvature implies `(1,1024 C³ M E²)`-major linear coefficient. -/
theorem major_linear_Ico {a b : ℤ} {α β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hU : 0 < U) (hα : Major 2 U M α)
    (hbox : ∀ n ∈ Ico a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a b, e (α*(n:ℝ)^2+β*n)‖) :
    Major 1 U (1024*C^3*M*E^2) β := by
  obtain ⟨q,hq,hqM,k,hk⟩ := hα
  have hM : 1 ≤ M := (show (1:ℝ) ≤ q by exact_mod_cast hq).trans hqM
  obtain ⟨z,hz⟩ := inverse_linear_Ico hC hE hM hU hq hk hbox hbig
  exact ⟨q, hq, hqM.trans (budget_ge hC hE (by norm_num) (zero_le_one.trans hM)), z, by simpa using hz⟩

/-- `(2,M)`-major pure and mixed coefficients imply `(1,2048 C³ M² E²)`-major
`β`; the extra factor of `M` in the common height covers the product denominator. -/
theorem major_slice_Ico {a b m : ℤ} {α δ β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hU : 0 < U) (hα : Major 2 U M α) (hδ : Major 2 U M δ)
    (hm : |(m:ℝ)| ≤ C*U) (hbox : ∀ n ∈ Ico a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a b, e (α*(n:ℝ)^2+δ*m*n+β*n)‖) :
    Major 1 U (2048*C^3*M^2*E^2) β := by
  obtain ⟨q,hq,hqM,k,hk⟩ := hα
  obtain ⟨s,hs,hsM,l,hl⟩ := hδ
  have hM : 1 ≤ M := (show (1:ℝ) ≤ q by exact_mod_cast hq).trans hqM
  have hM0 := zero_le_one.trans hM
  obtain ⟨z,hz⟩ := inverse_slice_Ico hC hE hM hU hq hs hk hl hm hbox hbig
  have hqs : ((q*s:ℕ):ℝ) ≤ M^2 := by rw [Nat.cast_mul, sq]; exact mul_le_mul hqM hsM (by positivity) hM0
  refine ⟨q*s, one_le_mul_of_one_le_of_one_le hq hs, hqs.trans (budget_ge hC hE (by norm_num) (sq_nonneg _)), z, ?_⟩
  rw [pow_one]; refine hz.trans ?_; gcongr; nlinarith only [mul_le_mul_of_nonneg_right hM hM0]

/-- Closed-interval existential major-arc statement. -/
theorem major_linear_Icc {a b : ℤ} {α β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hU : 0 < U) (hα : Major 2 U M α)
    (hbox : ∀ n ∈ Icc a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Icc a b, e (α*(n:ℝ)^2+β*n)‖) :
    Major 1 U (1024*C^3*M*E^2) β := by
  rw [← Ico_add_one_right_eq_Icc] at hbox hbig
  exact major_linear_Ico hC hE hU hα hbox hbig

/-- Closed-interval existential version for a mixed slice. -/
theorem major_slice_Icc {a b m : ℤ} {α δ β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hU : 0 < U) (hα : Major 2 U M α) (hδ : Major 2 U M δ)
    (hm : |(m:ℝ)| ≤ C*U) (hbox : ∀ n ∈ Icc a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Icc a b, e (α*(n:ℝ)^2+δ*m*n+β*n)‖) :
    Major 1 U (2048*C^3*M^2*E^2) β := by
  rw [← Ico_add_one_right_eq_Icc] at hbox hbig
  exact major_slice_Ico hC hE hU hα hδ hm hbox hbig

/-- An indicator clipped to an arbitrary half-open signed interval. No
endpoint relations are needed, even for a disjoint clip. -/
theorem sum_Ico_clip {A : Type*} [AddCommMonoid A] (a b c d : ℤ) (f : ℤ → A) :
    (∑ n ∈ Ico a b, if n ∈ Ico c d then f n else 0) = ∑ n ∈ Ico (max a c) (min b d), f n := by
  rw [← sum_filter, filter_mem_eq_inter, Ico_inter_Ico]

/-- Splitting at any interior cut gives a side with at least half the magnitude threshold. -/
theorem large_Ico_split {a b c : ℤ} {η : ℝ} {f : ℤ → ℂ} (hac : a ≤ c) (hcb : c ≤ b)
    (h : η ≤ ‖∑ n ∈ Ico a b, f n‖) :
    η/2 ≤ ‖∑ n ∈ Ico a c, f n‖ ∨ η/2 ≤ ‖∑ n ∈ Ico c b, f n‖ := by
  rw [← Ico_union_Ico_eq_Ico hac hcb, sum_union (Ico_disjoint_Ico_consecutive a c b)] at h
  have ht := h.trans (norm_add_le _ _)
  by_contra! hn
  linarith only [ht, hn.1, hn.2]

/-- From a large rectangle extract one actual row. Row phases or weights of
norm at most one are harmless. `D*U` bounds the number of rows. -/
private lemma extract_row {S : Finset ℤ} {F w : ℤ → ℂ} {D U E : ℝ}
    (hU : 0 < U) (hE : 0 < E) (hD : 0 < D) (hS : (S.card:ℝ) ≤ D*U)
    (hw : ∀ m ∈ S, ‖w m‖ ≤ 1) (hbig : U^2/E ≤ ‖∑ m ∈ S, w m * F m‖) :
    ∃ m ∈ S, U/(D*E) ≤ ‖F m‖ := by
  obtain h | hn := S.eq_empty_or_nonempty
  · simp only [h, sum_empty, norm_zero] at hbig
    exact (not_le_of_gt (div_pos (sq_pos_of_pos hU) hE) hbig).elim
  apply exists_le_of_sum_le hn
  calc
    _ = (S.card:ℝ)*(U/(D*E)) := by simp
    _ ≤ (D*U)*(U/(D*E)) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = U^2/E := by field_simp
    _ ≤ ‖∑ m ∈ S, w m * F m‖ := hbig
    _ ≤ ∑ m ∈ S, ‖w m * F m‖ := norm_sum_le _ _
    _ ≤ _ := sum_le_sum fun m hm ↦ by
      rw [norm_mul]; simpa using mul_le_mul_of_nonneg_right (hw m hm) (norm_nonneg (F m))

/-- Explicit indicator-clip API. Only points surviving both cutoffs have to
lie in the spatial box. Apply `Ico_add_one_right_eq_Icc` for a closed cutoff. -/
theorem inverse_slice_Ico_clip {a b c d k l m : ℤ} {q s : ℕ} {α δ β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hM : 1 ≤ M) (hU : 0 < U) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hδ : |δ-(l:ℝ)/s| ≤ M/U^2) (hm : |(m:ℝ)| ≤ C*U)
    (hbox : ∀ n ∈ Ico a b, n ∈ Ico c d → |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a b, if n ∈ Ico c d then e (α*(n:ℝ)^2+δ*m*n+β*n) else 0‖) :
    ∃ z : ℤ, |β-(z:ℝ)/(q*s:ℕ)| ≤ 2048*C^3*M*E^2/U := by
  rw [sum_Ico_clip] at hbig
  refine inverse_slice_Ico hC hE hM hU hq hs hα hδ hm (fun n hn ↦ ?_) hbig
  rw [← Ico_inter_Ico] at hn
  exact hbox n (mem_inter.mp hn).1 (mem_inter.mp hn).2

/-- Indicator rectangle version with unnormalized threshold `U²/E`. The
endpoints may actually depend on the row and `w` can absorb a row-only phase.
Taking `S = Ico c d`, constant endpoints, and `w = 1` gives a pure rectangle. -/
theorem inverse_rectangle_Ico {S : Finset ℤ} {a b : ℤ → ℤ} {w : ℤ → ℂ} {k l : ℤ} {q s : ℕ}
    {α δ β C D U E M : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hE : 1 ≤ E) (hM : 1 ≤ M)
    (hU : 0 < U) (hq : 1 ≤ q) (hs : 1 ≤ s) (hα : |α-(k:ℝ)/q| ≤ M/U^2)
    (hδ : |δ-(l:ℝ)/s| ≤ M/U^2) (hS : (S.card:ℝ) ≤ D*U) (hw : ∀ m ∈ S, ‖w m‖ ≤ 1)
    (hm : ∀ m ∈ S, |(m:ℝ)| ≤ C*U) (hbox : ∀ m ∈ S, ∀ n ∈ Ico (a m) (b m), |(n:ℝ)| ≤ C*U)
    (hbig : U^2/E ≤ ‖∑ m ∈ S, w m * ∑ n ∈ Ico (a m) (b m), e (α*(n:ℝ)^2+δ*m*n+β*n)‖) :
    ∃ z : ℤ, |β-(z:ℝ)/(q*s:ℕ)| ≤ 2048*C^3*M*(D*E)^2/U := by
  obtain ⟨m,hmS,hg⟩ := extract_row hU (zero_lt_one.trans_le hE) (zero_lt_one.trans_le hD) hS hw hbig
  exact inverse_slice_Ico hC (one_le_mul_of_one_le_of_one_le hD hE) hM hU hq hs hα hδ
    (hm m hmS) (hbox m hmS) hg

/-- Plain product of two closed integer intervals, with no separate row-count
hypothesis. This is the indicator rectangle with normalization by `U²`. -/
theorem inverse_rectangle_Icc {a b c d k l : ℤ} {q s : ℕ} {α δ β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hM : 1 ≤ M) (hU : 0 < U) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hδ : |δ-(l:ℝ)/s| ≤ M/U^2)
    (hm : ∀ m ∈ Icc c d, |(m:ℝ)| ≤ C*U) (hn : ∀ n ∈ Icc a b, |(n:ℝ)| ≤ C*U)
    (hbig : U^2/E ≤ ‖∑ p ∈ Icc c d ×ˢ Icc a b, e (α*(p.2:ℝ)^2+δ*p.1*p.2+β*p.2)‖) :
    ∃ z : ℤ, |β-(z:ℝ)/(q*s:ℕ)| ≤ 18432*C^5*M*E^2/U := by
  have hC0 := zero_le_one.trans hC
  have hE0 := zero_le_one.trans hE
  have hM0 := zero_le_one.trans hM
  by_cases hU1 : 1 ≤ U
  · have hcard : ((Icc c d).card:ℝ) ≤ (3*C)*U := by
      rw [← Ico_add_one_right_eq_Icc, Int.card_Ico]
      have hl := range_length_le (a := c) (N := (d+1-c).toNat) (mul_nonneg hC0 hU.le)
        (fun i hi ↦ by
          have hmem : c+(i:ℤ) ∈ Icc c d := by rw [mem_Icc]; omega
          simpa only [Int.cast_add, Int.cast_natCast] using hm _ hmem)
      nlinarith only [hl, one_le_mul_of_one_le_of_one_le hC hU1]
    have hr := inverse_rectangle_Ico (S := Icc c d) (a := fun _ ↦ a) (b := fun _ ↦ b+1)
      (w := fun _ ↦ 1) hC (show 1 ≤ 3*C by linarith only [hC]) hE hM hU hq hs hα hδ hcard
      (by simp) hm (fun _ _ ↦ by simpa only [Ico_add_one_right_eq_Icc] using hn)
      (by simpa only [Ico_add_one_right_eq_Icc, one_mul, sum_product] using hbig)
    convert hr using 4; ring
  · have hqs : 1 ≤ q*s := one_le_mul_of_one_le_of_one_le hq hs
    have hqsr : (1:ℝ) ≤ (q*s:ℕ) := by exact_mod_cast hqs
    have hbud : 1 ≤ 18432*C^5*M*E^2 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC)) hM)
      (one_le_pow₀ hE)
    refine ⟨round (((q*s:ℕ):ℝ)*β), ?_⟩
    rw [round_error β hqs]
    exact ((div_le_self (distToInt_nonneg _) hqsr).trans (distToInt_le_half _)).trans
      ((by norm_num : (1:ℝ)/2 ≤ 1).trans ((le_div_iff₀ hU).mpr (by linarith only [hbud, hU1])))

/-- From a distance-to-integers certificate, package an ordinary real
rational approximation. This converts the usual leading-coefficient inverse
without choosing a simultaneous rational representative. -/
theorem Major.of_distToInt {d q : ℕ} {U M ξ : ℝ} (hq : 1 ≤ q) (hqM : (q:ℝ) ≤ M)
    (hh : distToInt ((q:ℝ)*ξ) ≤ M/U^d) : Major d U M ξ := by
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨q, hq, hqM, round ((q:ℝ)*ξ), ?_⟩
  rw [round_error ξ hq]
  exact (div_le_self (distToInt_nonneg _) hqr).trans hh

/-- Distance output for shared-denominator row extraction. -/
theorem inverse_slice_Ico_dist {a b k l m : ℤ} {q s : ℕ} {α δ β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hM : 1 ≤ M) (hU : 0 < U) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hδ : |δ-(l:ℝ)/s| ≤ M/U^2)
    (hm : |(m:ℝ)| ≤ C*U) (hbox : ∀ n ∈ Ico a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a b, e (α*(n:ℝ)^2+δ*m*n+β*n)‖) :
    distToInt (((q*s:ℕ):ℝ)*β) ≤ ((q*s:ℕ):ℝ)*(2048*C^3*M*E^2)/U := by
  obtain ⟨z,hz⟩ := inverse_slice_Ico hC hE hM hU hq hs hα hδ hm hbox hbig
  have hqs : 0 < ((q*s:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (show 0 < q by omega) (show 0 < s by omega)
  refine (distToInt_le_abs _ z).trans ?_
  rw [show ((q*s:ℕ):ℝ)*β-(z:ℝ) = ((q*s:ℕ):ℝ)*(β-(z:ℝ)/(q*s:ℕ)) by field_simp,
    abs_mul, abs_of_pos hqs]
  exact (mul_le_mul_of_nonneg_left hz hqs.le).trans_eq (by ring)

private lemma e_half_int (n : ℤ) : e ((1/2:ℝ)*n) = if n%2=0 then 1 else -1 := by
  have hh : e (1/2:ℝ) = -1 := by
    rw [e_eq_exp_I_mul, show 2*Real.pi*(1/2:ℝ) = Real.pi by ring, mul_comm]
    exact Complex.exp_pi_mul_I
  simp only [e_mul_intCast, hh, neg_one_zpow_eq_ite, Int.even_iff]

/-- Unsigned magnitude of a parity-class response is bounded by the larger of
its two full-interval tests (linear twists `0` and `1/2`). -/
private lemma parity_twist {S : Finset ℤ} (r : ℤ) (F : ℤ → ℂ) :
    ‖∑ n ∈ S, if n%2=r%2 then F n else 0‖ ≤
      max ‖∑ n ∈ S, F n‖ ‖∑ n ∈ S, F n * e ((1/2:ℝ)*n)‖ := by
  let c : ℂ := if r%2=0 then 1 else -1
  have hc : ‖c‖ = 1 := by dsimp [c]; split <;> simp
  have hid (n : ℤ) : (2:ℂ)*(if n%2=r%2 then F n else 0) = F n + c*(F n * e ((1/2:ℝ)*n)) := by
    rw [e_half_int]; dsimp only [c]; split_ifs <;> first | omega | ring
  have hsum : (2:ℂ)*(∑ n ∈ S, if n%2=r%2 then F n else 0) =
      (∑ n ∈ S, F n)+c*(∑ n ∈ S, F n * e ((1/2:ℝ)*n)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ hid n
  have hn := (congrArg norm hsum).le.trans (norm_add_le _ _)
  simp only [norm_mul, Complex.norm_ofNat, hc, one_mul] at hn
  exact le_max_iff.mpr (by by_contra! hh; linarith only [hn, hh.1, hh.2])

/-- The parity-line test used in §4: a large sum on **one** parity class
recovers the linear frequency at denominator `2*q` with the same error. -/
theorem inverse_parity_Ico {a b k : ℤ} (r : ℤ) {q : ℕ} {α β C U E M : ℝ}
    (hC : 1 ≤ C) (hE : 1 ≤ E) (hM : 1 ≤ M) (hU : 0 < U) (hq : 1 ≤ q)
    (hα : |α-(k:ℝ)/q| ≤ M/U^2) (hbox : ∀ n ∈ Ico a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a b, if n%2=r%2 then e (α*(n:ℝ)^2+β*n) else 0‖) :
    ∃ z : ℤ, |β-(z:ℝ)/(2*q:ℕ)| ≤ 1024*C^3*M*E^2/U := by
  have h := hbig.trans (parity_twist r _)
  have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rcases le_max_iff.mp h with hg | hg
  · obtain ⟨z,hz⟩ := inverse_linear_Ico hC hE hM hU hq hα hbox hg
    refine ⟨2*z, ?_⟩
    rw [show ((2*z:ℤ):ℝ)/(2*q:ℕ) = (z:ℝ)/q by push_cast; field_simp]
    exact hz
  · have ht : U/E ≤ ‖∑ n ∈ Ico a b, e (α*(n:ℝ)^2+(β+1/2)*n)‖ := by
      simpa only [← e_add, add_mul, add_assoc] using hg
    obtain ⟨z,hz⟩ := inverse_linear_Ico hC hE hM hU hq hα hbox ht
    refine ⟨2*z-(q:ℤ), ?_⟩
    rw [show β-((2*z-(q:ℤ):ℤ):ℝ)/(2*q:ℕ) = β+1/2-(z:ℝ)/q by push_cast; field_simp; ring]
    exact hz

/-- Positive-threshold variant: there is no substantive `E ≥ 1` or `C ≥ 1`
restriction. Padding the constants gives a polynomial valid also for `E < 1`. -/
theorem major_linear_Ico_pos {a b : ℤ} {α β C U E M : ℝ}
    (hC : 0 ≤ C) (hE : 0 < E) (hU : 0 < U) (hα : Major 2 U M α)
    (hbox : ∀ n ∈ Ico a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a b, e (α*(n:ℝ)^2+β*n)‖) :
    Major 1 U (1024*(1+C)^3*M*(1+E)^2) β := by
  exact major_linear_Ico (C := 1+C) (E := 1+E) (by linarith only [hC])
    (by linarith only [hE]) hU hα (fun n hn ↦ (hbox n hn).trans (by gcongr; linarith))
    ((div_le_div_of_nonneg_left hU.le hE (by linarith : E ≤ 1+E)).trans hbig)

/-- Positive-threshold version for the slice; the mixed coefficient and the
linear coefficient are allowed arbitrary signs. -/
theorem major_slice_Ico_pos {a b m : ℤ} {α δ β C U E M : ℝ}
    (hC : 0 ≤ C) (hE : 0 < E) (hU : 0 < U) (hα : Major 2 U M α) (hδ : Major 2 U M δ)
    (hm : |(m:ℝ)| ≤ C*U) (hbox : ∀ n ∈ Ico a b, |(n:ℝ)| ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a b, e (α*(n:ℝ)^2+δ*m*n+β*n)‖) :
    Major 1 U (2048*(1+C)^3*M^2*(1+E)^2) β := by
  have hpad : C*U ≤ (1+C)*U := by gcongr; linarith
  exact major_slice_Ico (C := 1+C) (E := 1+E) (by linarith only [hC]) (by linarith only [hE])
    hU hα hδ (hm.trans hpad) (fun n hn ↦ (hbox n hn).trans hpad)
    ((div_le_div_of_nonneg_left hU.le hE (by linarith : E ≤ 1+E)).trans hbig)

end
end Erdos773.ChirpLinear3

#print axioms Erdos773.ChirpLinear3.inverse_linear_Ico_dist
#print axioms Erdos773.ChirpLinear3.inverse_linear_Ico
#print axioms Erdos773.ChirpLinear3.inverse_linear_Icc
#print axioms Erdos773.ChirpLinear3.inverse_slice_Ico
#print axioms Erdos773.ChirpLinear3.inverse_slice_Icc
#print axioms Erdos773.ChirpLinear3.major_linear_Ico
#print axioms Erdos773.ChirpLinear3.major_slice_Ico
#print axioms Erdos773.ChirpLinear3.major_linear_Icc
#print axioms Erdos773.ChirpLinear3.major_slice_Icc
#print axioms Erdos773.ChirpLinear3.sum_Ico_clip
#print axioms Erdos773.ChirpLinear3.large_Ico_split
#print axioms Erdos773.ChirpLinear3.inverse_slice_Ico_clip
#print axioms Erdos773.ChirpLinear3.inverse_rectangle_Ico
#print axioms Erdos773.ChirpLinear3.inverse_rectangle_Icc
#print axioms Erdos773.ChirpLinear3.Major.of_distToInt
#print axioms Erdos773.ChirpLinear3.inverse_slice_Ico_dist
#print axioms Erdos773.ChirpLinear3.inverse_parity_Ico
#print axioms Erdos773.ChirpLinear3.major_linear_Ico_pos
#print axioms Erdos773.ChirpLinear3.major_slice_Ico_pos
