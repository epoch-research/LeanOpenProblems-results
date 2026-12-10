import Submission.E773.Dirichlet14

/-!
# An inverse quadratic Weyl estimate on integer intervals

`inverse_quadratic` gives an explicit denominator and precision for the leading
coefficient of an incomplete quadratic exponential sum with arbitrary real
linear twist. The sum is not normalized. Neither the linear twist nor the
location of the interval enters the bounds.

We expand the square over a triangle, regrouping along diagonals. A large sum
forces a dense set of shifts on which the linear geometric sum is large. Among
these good shifts we find a short gap and a second gap at scale `L / (64*K²)`.
The integer determinant of the two rational approximations has absolute value
strictly less than one and hence vanishes. No logarithmic bound is used.
-/

namespace Erdos773.WeylInv

open Finset Dirichlet
open scoped BigOperators ComplexConjugate
noncomputable section

/-- Unnormalized geometric sum. The multiplicative estimate is valid at integer frequencies too. -/
private def geom (M : ℕ) (t : ℝ) : ℂ := ∑ n ∈ range M, e t ^ n

private lemma norm_geom_le (M : ℕ) (t : ℝ) : ‖geom M t‖ ≤ M := by
  simpa [geom] using (norm_sum_le (range M) (fun n : ℕ ↦ e t ^ n))

private lemma geom_dist (M : ℕ) (t : ℝ) : ‖geom M t‖ * distToInt t ≤ 1 := by
  have hid : (M : ℂ) * avg 0 M t = geom M t := by
    simpa only [sum_Ico_eq_geom, Int.toNat_natCast, Int.cast_zero, mul_zero, e_zero, one_mul,
      geom] using toNat_mul_avg 0 (M : ℤ) t
  have hn := norm_avg_mul_le_one 0 (M : ℤ) t (Int.natCast_nonneg _)
  simp only [Int.cast_natCast] at hn
  rw [← hid, norm_mul, Complex.norm_natCast]
  nlinarith only [hn]

private def phase (a α β : ℝ) (n : ℕ) : ℂ := e (α*(a+n)^2 + β*(a+n))

/-- Summing a quadratic difference costs only a constant unit phase. -/
private lemma norm_difference (a α β : ℝ) (h M : ℕ) :
    ‖∑ n ∈ range M, phase a α β (n+h) * conj (phase a α β n)‖ =
      ‖geom M ((h:ℝ)*(2*α))‖ := by
  have hf (n : ℕ) : phase a α β (n+h) * conj (phase a α β n) =
      e (α*(2*a*h+h^2) + β*h) * e ((h:ℝ)*(2*α))^n := by
    rw [phase, phase, ← e_sub, ← e_mul_natCast, ← e_add]
    congr 1
    push_cast
    ring
  simp only [hf, ← Finset.mul_sum, norm_mul, norm_e, one_mul, geom]

private lemma triangle_bound (L : ℕ) (f : ℕ → ℂ) : ‖∑ n ∈ range L, f n‖ ^ 2 ≤
    2 * ∑ i ∈ range L, ∑ j ∈ range (i+1), (f i * conj (f j)).re := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ f, add_comm (∑ n ∈ range L, f n) _, Complex.sq_norm, Complex.normSq_add,
      sum_range_succ (fun i ↦ ∑ j ∈ range (i+1), (f i * conj (f j)).re),
      sum_range_succ (fun j ↦ (f L * conj (f j)).re), Complex.mul_conj, Complex.ofReal_re,
      map_sum (starRingEnd ℂ), Finset.mul_sum, Complex.re_sum]
    rw [Complex.sq_norm] at ih
    linarith only [ih, Complex.normSq_nonneg (f L)]

private lemma triangle_reindex {A : Type*} [AddCommMonoid A] (L : ℕ) (F : ℕ → ℕ → A) :
    (∑ i ∈ range L, ∑ j ∈ range (i+1), F i j) =
      ∑ h ∈ range L, ∑ j ∈ range (L-h), F (j+h) j := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p ↦ ⟨p.1-p.2, p.2⟩) (fun p ↦ ⟨p.2+p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij; simp only [mem_sigma, mem_range] at *; omega
  · rintro ⟨h,j⟩ hhj; simp only [mem_sigma, mem_range] at *; omega
  · rintro ⟨i,j⟩ hij; simp only [mem_sigma, mem_range] at hij
    change (⟨j+(i-j), j⟩ : Σ _ : ℕ, ℕ) = ⟨i,j⟩
    rw [show j+(i-j) = i by omega]
  · rintro ⟨h,j⟩ _; simp
  · rintro ⟨i,j⟩ hij; simp only [mem_sigma, mem_range] at hij
    change F i j = F (j+(i-j)) j
    rw [show j+(i-j) = i by omega]

private lemma differencing (a α β : ℝ) (L : ℕ) :
    ‖∑ n ∈ range L, phase a α β n‖^2 ≤
      2 * ∑ h ∈ range L, ‖geom (L-h) ((h:ℝ)*(2*α))‖ := by
  have h := triangle_bound L (phase a α β)
  rw [triangle_reindex] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ ↦ ?_)) (by norm_num))
  rw [← Complex.re_sum, ← norm_difference a α β]
  apply Complex.re_le_norm

/-- Full differencing gives a `1/K`-dense set of shifts resonant to `K/L`. -/
private lemma dense_shifts (a α β : ℝ) {L K : ℕ} (hL : 0 < L) (hK : 0 < K)
    (hbig : 4*(L:ℝ)^2 ≤ (K:ℝ)*‖∑ n ∈ range L, phase a α β n‖^2) :
    ∃ s : Finset ℕ, s ⊆ range L ∧ L ≤ K*s.card ∧
      ∀ j ∈ s, distToInt ((j:ℝ)*(2*α)) * L ≤ K := by
  classical
  let v (j : ℕ) := ‖geom (L-j) ((j:ℝ)*(2*α))‖
  let P (j : ℕ) := (L:ℝ) ≤ K*v j
  let s := (range L).filter P
  have hKr : (0:ℝ) ≤ K := by positivity
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hs (j : ℕ) : (K:ℝ)*v j ≤ L + (if P j then (K:ℝ)*L else 0) := by
    by_cases hj : P j
    · rw [if_pos hj]
      have h₁ : v j ≤ L := (norm_geom_le _ _).trans (by exact_mod_cast Nat.sub_le L j)
      linarith only [mul_le_mul_of_nonneg_left h₁ hKr, hLr]
    · simpa only [if_neg hj, add_zero] using (le_of_lt (lt_of_not_ge hj))
  have hsum : (K:ℝ)*(∑ j ∈ range L, v j) ≤ (L:ℝ)^2 + s.card*((K:ℝ)*L) := by
    rw [Finset.mul_sum]
    refine (sum_le_sum fun j _ ↦ hs j).trans_eq ?_
    rw [sum_add_distrib, ← sum_filter P]
    simp [s, sq]
  have hd := mul_le_mul_of_nonneg_left (differencing a α β L) hKr
  change (K:ℝ)*_ ≤ (K:ℝ)*(2*∑ j ∈ range L, v j) at hd
  refine ⟨s, filter_subset _ _, ?_, ?_⟩
  · have hmul : (L:ℝ) * L ≤ ((K:ℝ) * s.card) * L := by nlinarith only [hbig, hd, hsum]
    exact_mod_cast (le_of_mul_le_mul_right hmul hLr)
  · intro j hj
    have hj' := (mem_filter.mp hj).2
    change (L:ℝ) ≤ K*v j at hj'
    have hg := geom_dist (L-j) ((j:ℝ)*(2*α))
    change v j * distToInt _ ≤ 1 at hg
    nlinarith only [mul_le_mul_of_nonneg_right hj' (distToInt_nonneg ((j:ℝ)*(2*α))),
      mul_le_mul_of_nonneg_left hg hKr]

/-- In a set of density `≥ 1/K` there is a gap between `d` and `4*K*d`,
provided this scale fits inside the interval. -/
private lemma dense_gap {s : Finset ℕ} {L K d : ℕ} (hs : s ⊆ range L)
    (hden : L ≤ K * s.card) (hK : 0 < K) (hd : 0 < d) (hfit : 4*K*d ≤ L) :
    ∃ i ∈ s, ∃ j ∈ s, i ≤ j ∧ d ≤ j-i ∧ j-i ≤ 4*K*d := by
  classical
  let B := 4*K*d
  have hB : 0 < B := by dsimp [B]; positivity
  have hpos : 0 < L := hB.trans_le hfit
  have hbin : (range (L/B+1)).card * d < s.card := by
    rw [card_range]
    by_contra! hn
    have h₁ := Nat.mul_le_mul_left K hn
    have h₂ := Nat.div_mul_le_self L B
    have h₃ : (L / B + 1) * B ≤ 2 * L := by nlinarith only [h₂, (show B ≤ L from hfit)]
    dsimp [B] at h₃
    change K * s.card ≤ K * ((L / B + 1) * d) at h₁
    dsimp [B] at h₁
    nlinarith only [h₁, h₃, hden, hpos]
  obtain ⟨b, _, hf⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun i : ℕ ↦ i/B) (s := s) (t := range (L/B+1))
    (fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp (hs hi)))))) hbin
  let F := s.filter fun i ↦ i / B = b
  have hF : F.Nonempty := card_pos.mp (by change 0 < (s.filter _).card; omega)
  let i := F.min' hF
  let j := F.max' hF
  have hi := mem_filter.mp (show i ∈ F from F.min'_mem hF)
  have hj := mem_filter.mp (show j ∈ F from F.max'_mem hF)
  have hij : i ≤ j := F.min'_le j (F.max'_mem hF)
  have hspan : F.card ≤ (Icc i j).card := card_le_card fun x hx ↦
    mem_Icc.mpr ⟨F.min'_le x hx, F.le_max' x hx⟩
  rw [Nat.card_Icc] at hspan
  have hlo := Nat.div_mul_le_self i B
  have hhi := Nat.lt_div_mul_add (a := j) hB
  rw [hi.2] at hlo
  rw [hj.2] at hhi
  change d < F.card at hf
  refine ⟨i, hi.1, j, hj.1, hij, by omega, ?_⟩
  change j - i ≤ B
  omega

/-- Subtract two good shifts in the same block. We keep an actual integer
numerator so the next two approximations can be compared by a determinant. -/
private lemma approx_gap {s : Finset ℕ} {L K d : ℕ} {x : ℝ} (hs : s ⊆ range L)
    (hden : L ≤ K*s.card) (hx : ∀ i ∈ s, distToInt ((i:ℝ)*x) * L ≤ K)
    (hK : 0 < K) (hd : 0 < d) (hfit : 4*K*d ≤ L) :
    ∃ g : ℕ, ∃ p : ℤ, d ≤ g ∧ g ≤ 4*K*d ∧ |(g:ℝ)*x - p| * L ≤ 2*K := by
  obtain ⟨i,hi,j,hj,hij,hdif,hbound⟩ := dense_gap hs hden hK hd hfit
  refine ⟨j-i, round ((j:ℝ)*x) - round ((i:ℝ)*x), hdif, hbound, ?_⟩
  have heq : ((j-i : ℕ):ℝ)*x - ((round ((j:ℝ)*x) - round ((i:ℝ)*x) : ℤ):ℝ) =
      ((j:ℝ)*x - round ((j:ℝ)*x)) - ((i:ℝ)*x - round ((i:ℝ)*x)) := by
    rw [Nat.cast_sub hij, Int.cast_sub]; ring
  rw [heq]
  have h := mul_le_mul_of_nonneg_right (abs_sub ((j:ℝ)*x-round ((j:ℝ)*x))
    ((i:ℝ)*x-round ((i:ℝ)*x))) (show (0:ℝ) ≤ L by positivity)
  dsimp [distToInt] at hx
  nlinarith only [h, hx i hi, hx j hj]

/-- Two-scale inverse for a dense subset of an interval in a Bohr set. All
estimates are written without division, including the final precision. -/
private lemma dense_inverse {s : Finset ℕ} {L K : ℕ} {x : ℝ} (hs : s ⊆ range L)
    (hden : L ≤ K*s.card) (hx : ∀ i ∈ s, distToInt ((i:ℝ)*x) * L ≤ K) (hK : 0 < K) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 4*K ∧ distToInt ((q:ℝ)*x) * (L:ℝ)^2 ≤ 8192*(K:ℝ)^4 := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  by_cases hlarge : 128*K^2 ≤ L
  · let B := 64*K^2
    let d := L / B
    have hB : 0 < B := by dsimp [B]; positivity
    have hBL : B ≤ L := by dsimp [B]; omega
    have hd : 0 < d := Nat.div_pos hBL hB
    have hq := Nat.div_mul_le_self L B
    change d*B ≤ L at hq
    have hr := Nat.lt_div_mul_add (a := L) hB
    change L < d*B+B at hr
    have hlow : L ≤ 128*K^2*d := by dsimp [B] at hr; nlinarith only [hr, Nat.mul_le_mul_right (64*K^2) (show 1 ≤ d from hd)]
    have hshort : 4*K*1 ≤ L := by nlinarith only [hlarge, hK, Nat.mul_le_mul_left K (show 1 ≤ K from hK)]
    have hfit : 4*K*d ≤ L := by
      dsimp [B] at hq
      nlinarith only [hq, Nat.mul_le_mul_right d (Nat.mul_le_mul_left K (show 1 ≤ K from hK))]
    obtain ⟨q,p,hq1,hq4,hp⟩ := approx_gap hs hden hx hK (d := 1) (by decide) hshort
    obtain ⟨g,r,hgd,hg4,hr'⟩ := approx_gap hs hden hx hK hd hfit
    rw [Nat.mul_one] at hq4
    have hmag : 2*K*(g+q) < L := by
      dsimp [B] at hq
      have h1 := Nat.mul_le_mul_left K hg4
      have h2 := Nat.mul_le_mul_left K hq4
      nlinarith only [hlarge, hq, h1, h2, hK, Nat.zero_lt_of_lt hB]
    have hLr : (0:ℝ) < L := by exact_mod_cast hB.trans_le hBL
    let D : ℤ := (q:ℤ)*r - (g:ℤ)*p
    have heq : (D:ℝ) = (g:ℝ)*((q:ℝ)*x-p) - (q:ℝ)*((g:ℝ)*x-r) := by
      dsimp [D]; push_cast; ring
    have hDmag : |(D:ℝ)| *(L:ℝ) ≤ 2*K*(g+q) := by
      rw [heq]
      have h₀ := abs_sub ((g:ℝ)*((q:ℝ)*x-p)) ((q:ℝ)*((g:ℝ)*x-r))
      simp only [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ g by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ q by positivity)] at h₀
      nlinarith only [mul_le_mul_of_nonneg_right h₀ hLr.le,
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg' g), mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg' q)]
    have hD : D = 0 := by
      have hmagr : 2*(K:ℝ)*(g+q) < L := by exact_mod_cast hmag
      have hlt : |(D:ℝ)| < 1 := (lt_of_mul_lt_mul_right (by simpa using hDmag.trans_lt hmagr) hLr.le)
      have hlt' : |D| < 1 := by exact_mod_cast hlt
      exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg D))
    have habs : (g:ℝ) * |(q:ℝ)*x-p| = (q:ℝ) * |(g:ℝ)*x-r| := by
      rw [hD, Int.cast_zero] at heq
      have hh := congrArg (fun y : ℝ ↦ |y|) (sub_eq_zero.mp heq.symm)
      simpa only [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ q by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ g by positivity)] using hh
    have H : (g:ℝ)* |(q:ℝ)*x-p| *L ≤ 8*(K:ℝ)^2 := by
      rw [habs]
      have hqr : (q:ℝ) ≤ 4*K := by exact_mod_cast hq4
      nlinarith only [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg' q), mul_le_mul_of_nonneg_right hqr hKr.le]
    have hsp : L ≤ 128*K^2*g := hlow.trans (Nat.mul_le_mul_left _ hgd)
    have hspr : (L:ℝ) ≤ 128*(K:ℝ)^2*g := by exact_mod_cast hsp
    refine ⟨q, hq1, hq4, ?_⟩
    have HD := mul_le_mul_of_nonneg_right (distToInt_le_abs ((q:ℝ)*x) p) (sq_nonneg (L:ℝ))
    nlinarith only [HD, mul_le_mul_of_nonneg_left hspr (mul_nonneg (abs_nonneg ((q:ℝ)*x-p)) hLr.le),
      mul_le_mul_of_nonneg_left H (show 0 ≤ 128*(K:ℝ)^2 by positivity), pow_nonneg hKr.le 4]
  · refine ⟨1, le_rfl, by omega, ?_⟩
    have hsize : (L:ℝ) ≤ 128*(K:ℝ)^2 := by exact_mod_cast Nat.le_of_not_ge hlarge
    have hsq := (sq_le_sq₀ (Nat.cast_nonneg' L) (by positivity)).mpr hsize
    simp only [Nat.cast_one, one_mul]
    nlinarith only [hsq, mul_le_mul_of_nonneg_right (distToInt_le_half x) (sq_nonneg (L:ℝ))]

private lemma sum_eq_phase (a : ℤ) (L : ℕ) (α β : ℝ) :
    (∑ n ∈ Ico a (a+(L:ℤ)), e (α*(n:ℝ)^2 + β*(n:ℝ))) =
      ∑ n ∈ range L, phase a α β n := by
  simp only [Int.Ico_eq_finset_map, add_sub_cancel_left, Int.toNat_natCast, sum_map,
    Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
    Int.cast_add, Int.cast_natCast, phase]

/-- Division-free integer-parameter form. The large-sum hypothesis says that
its squared magnitude is at least `4*L^2/K`. There is no largeness assumption on `L`. -/
theorem inverse_quadratic_mul {a : ℤ} {L K : ℕ} {α β : ℝ} (hK : 0 < K)
    (hbig : 4*(L:ℝ)^2 ≤ (K:ℝ)*‖∑ n ∈ Ico a (a+(L:ℤ)), e (α*(n:ℝ)^2+β*(n:ℝ))‖^2) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 8*K ∧ distToInt ((q:ℝ)*α) * (L:ℝ)^2 ≤ 8192*(K:ℝ)^4 := by
  by_cases hL : L = 0
  · subst L
    refine ⟨1, le_rfl, by omega, ?_⟩
    simp
  rw [sum_eq_phase] at hbig
  obtain ⟨s,hs,hden,hx⟩ := dense_shifts a α β (Nat.pos_of_ne_zero hL) hK hbig
  obtain ⟨q,hq,hqK,hd⟩ := dense_inverse hs hden hx hK
  refine ⟨2*q, by omega, by omega, ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat, show 2*(q:ℝ)*α = q*(2*α) by ring] using hd

/-- Quantitative inverse quadratic Weyl estimate, unnormalized and uniform in
both the integer starting point and the real linear coefficient. No `U ≫ E`
condition is necessary: the distance-to-integers bound covers small scales. -/
theorem inverse_quadratic {a : ℤ} {L : ℕ} {α β C U E : ℝ}
    (hC : 1 ≤ C) (hE : 2 ≤ E) (hU : 0 < U) (hL : (L:ℝ) ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a (a+(L:ℤ)), e (α*(n:ℝ)^2 + β*(n:ℝ))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 40*(C*E)^2 ∧
      distToInt ((q:ℝ)*α) ≤ 5120000*C^8*E^10 / U^2 := by
  let S := ‖∑ n ∈ Ico a (a+(L:ℤ)), e (α*(n:ℝ)^2 + β*(n:ℝ))‖
  let K := ⌈4*(C*E)^2⌉₊
  have hEpos : 0 < E := by linarith only [hE]
  have hCpos : 0 < C := by linarith only [hC]
  have hKlo : 4*(C*E)^2 ≤ (K:ℝ) := Nat.le_ceil _
  have hKpos : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hKlo
  have hK : 0 < K := by exact_mod_cast hKpos
  have hCE : 1 ≤ C*E := one_le_mul_of_one_le_of_one_le hC (by linarith only [hE])
  have hKhi : (K:ℝ) ≤ 5*(C*E)^2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4*(C*E)^2 by positivity)
    change (K:ℝ) < _ at h
    linarith only [h, one_le_pow₀ hCE (n := 2)]
  have hSle : S ≤ L := by
    dsimp only [S]; rw [sum_eq_phase]
    exact (norm_sum_le _ _).trans_eq (by simp [phase])
  have hSE : U ≤ S*E := (div_le_iff₀ hEpos).mp hbig
  have hLS : (L:ℝ) ≤ (C*E)*S := hL.trans (by
    simpa only [mul_assoc, mul_comm E S] using mul_le_mul_of_nonneg_left hSE hCpos.le)
  have hnorm : 4*(L:ℝ)^2 ≤ (K:ℝ)*S^2 := calc
    _ ≤ 4*((C*E)*S)^2 := by gcongr
    _ = (4*(C*E)^2)*S^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hKlo (sq_nonneg _)
  obtain ⟨q,hq1,hqb,hprec⟩ := inverse_quadratic_mul hK hnorm
  have hqr : (q:ℝ) ≤ 8*K := by exact_mod_cast hqb
  refine ⟨q, hq1, by linarith only [hqr, hKhi], ?_⟩
  have hUL : U ≤ (L:ℝ)*E := hSE.trans (mul_le_mul_of_nonneg_right hSle hEpos.le)
  let δ := distToInt ((q:ℝ)*α)
  have hδ : 0 ≤ δ := distToInt_nonneg _
  apply (le_div_iff₀ (sq_pos_of_pos hU)).mpr
  calc
    δ*U^2 ≤ δ*((L:ℝ)*E)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU.le hUL 2) hδ
    _ = (δ*(L:ℝ)^2)*E^2 := by ring
    _ ≤ (8192*(K:ℝ)^4)*E^2 := mul_le_mul_of_nonneg_right hprec (sq_nonneg _)
    _ ≤ (8192*(5*(C*E)^2)^4)*E^2 := by gcongr
    _ = _ := by ring

/-- The common E773 chart convention writes the real argument first, followed
by multiplication by `I`. This API unfolds directly against that convention. -/
theorem inverse_quadratic_exp {a : ℤ} {L : ℕ} {α β C U E : ℝ}
    (hC : 1 ≤ C) (hE : 2 ≤ E) (hU : 0 < U) (hL : (L:ℝ) ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a (a+(L:ℤ)),
      Complex.exp ((2*Real.pi*(α*(n:ℝ)^2 + β*(n:ℝ)) : ℝ)*Complex.I)‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 40*(C*E)^2 ∧
      distToInt ((q:ℝ)*α) ≤ 5120000*C^8*E^10 / U^2 := by
  apply inverse_quadratic hC hE hU hL (a := a) (β := β)
  simpa only [e_eq_exp_I_mul, mul_comm Complex.I] using hbig

/-- Signed-length variant. A nonpositive length cannot meet the positive
large-sum threshold. -/
theorem inverse_quadratic_int {a L : ℤ} {α β C U E : ℝ}
    (hC : 1 ≤ C) (hE : 2 ≤ E) (hU : 0 < U) (hL : (L:ℝ) ≤ C*U)
    (hbig : U/E ≤ ‖∑ n ∈ Ico a (a+L), e (α*(n:ℝ)^2 + β*(n:ℝ))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 40*(C*E)^2 ∧
      distToInt ((q:ℝ)*α) ≤ 5120000*C^8*E^10 / U^2 := by
  by_cases hz : 0 ≤ L
  · have hcast : (L.toNat : ℤ) = L := Int.toNat_of_nonneg hz
    have hreal : (L.toNat : ℝ) = (L : ℝ) := by exact_mod_cast hcast
    exact inverse_quadratic (a := a) (L := L.toNat) (β := β) hC hE hU
      (by rwa [hreal]) (by rwa [hcast])
  · rw [Ico_eq_empty_of_le (by omega : a+L ≤ a), sum_empty, norm_zero] at hbig
    exact ((not_le.mpr (div_pos hU (by linarith only [hE]))) hbig).elim

end
end Erdos773.WeylInv

#print axioms Erdos773.WeylInv.inverse_quadratic_mul
#print axioms Erdos773.WeylInv.inverse_quadratic
#print axioms Erdos773.WeylInv.inverse_quadratic_exp
#print axioms Erdos773.WeylInv.inverse_quadratic_int
