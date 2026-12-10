import Submission.P773PairSymbol

/-!
# Inverse theorem for the free pair symbols

Significance is measured with the original `1/N²` normalization. We freeze a
horizontal row, then one real-coordinate residue modulo `d*d'`. Both rotated
square gates and the pivot box cut out a single integer interval in the
quotient coordinate. On it the phase is exactly quadratic: before reindexing,
the coefficient is `t-s` plus a correction of size at most `(A+B)/N²`.
Consequently the all-scale `P773Osc1D.quadratic_inverse` suffices; in particular
there is no dependence on the sizes of the Gaussian labels or any lower power
bound on `N`.

The four endpoints are `entry_inverse`, `featureMean_inverse`,
`panelEntry_inverse`, and `panelMean_inverse`.
-/

namespace P773FreeMinor
open Finset P773Kernel P773PivotGrid P773Osc1D P773PairSymbol
open scoped ComplexConjugate Classical
noncomputable section

private def pt (x y : ℤ) : G := ⟨x,y⟩

variable {d d' N : ℕ} {A B K t h u k s j v l : ℝ}

/-! ### Coordinates on the closed pivot box and on a residue progression -/

private def row (N : ℕ) : Finset ℤ := Icc (-(2*(N:ℤ))) (2*(N:ℤ))

private lemma mem_row {x : ℤ} : x ∈ row N ↔ |(x:ℝ)| ≤ 2*(N:ℝ) := by
  rw [row, mem_Icc, abs_le]; norm_cast

private lemma row_nonempty (N : ℕ) : (row N).Nonempty :=
  ⟨0, mem_row.mpr (by simp)⟩

private lemma card_row (hN : 0 < N) : ((row N).card:ℝ) ≤ 5*N := by
  have h : ((row N).card:ℤ) = 2*(N:ℤ)+1-(-(2*(N:ℤ))) :=
    Int.card_Icc_of_le _ _ (by omega)
  have hc : ((row N).card:ℝ) = 2*(N:ℝ)+1-(-(2*(N:ℝ))) := by exact_mod_cast h
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  linarith

private lemma sum_box_rows (N : ℕ) (F : G → ℂ) :
    ∑ Y ∈ box (2*(N:ℝ)), F Y = ∑ y ∈ row N, ∑ x ∈ row N, F (pt x y) := by
  let ij : G ≃ ℤ × ℤ := ⟨fun Y => (Y.im,Y.re), fun p => pt p.2 p.1,
    fun _ => rfl, fun _ => rfl⟩
  calc
    _ = ∑ p ∈ row N ×ˢ row N, F (pt p.2 p.1) := by
      apply sum_equiv ij
      · intro Y; rw [mem_product, mem_row, mem_row, mem_box]; exact and_comm
      · intro _ _; rfl
    _ = _ := sum_product ..

private def digits (D : ℕ) : Finset ℤ := Ico 0 (D:ℤ)

private def xs (D : ℕ) (m z : ℤ) : ℤ := m+(D:ℤ)*z

/-- The quotient is kept in the same symmetric bounding row even for negative
coordinates (integer division is floor division). -/
private def rawFiber (N D : ℕ) (m : ℤ) := (row N).filter fun z => xs D m z ∈ row N

private lemma div_mem_row {D : ℕ} (hD : 0 < D) {x : ℤ} (hx : x ∈ row N) : x / (D:ℤ) ∈ row N := by
  have hD' : (0:ℤ) < D := by exact_mod_cast hD
  have h₁ : (1:ℤ) ≤ D := by omega
  have hb : 0 ≤ 2*(N:ℤ) := by positivity
  have hi : 2*(N:ℤ) ≤ 2*(N:ℤ)*(D:ℤ) := (by simpa using mul_le_mul_of_nonneg_left h₁ hb)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  apply mem_Icc.mpr
  exact ⟨(Int.le_ediv_iff_mul_le hD').mpr (by rw [neg_mul]; exact (neg_le_neg hi).trans hl),
    Int.ediv_le_of_le_mul hD' (hu.trans hi)⟩

private lemma sum_row_digits {D : ℕ} (hD : 0 < D) (f : ℤ → ℂ) :
    ∑ x ∈ row N, f x = ∑ m ∈ digits D, ∑ z ∈ rawFiber N D m, f (xs D m z) := by
  have hD' : (0:ℤ) < D := by exact_mod_cast hD
  rw [sum_sigma']
  apply sum_nbij' (fun x : ℤ => (⟨x % (D:ℤ), x / (D:ℤ)⟩ : Σ _ : ℤ, ℤ))
    (fun p => xs D p.1 p.2)
  · intro x hx
    apply mem_sigma.mpr
    exact ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hD'.ne', Int.emod_lt_of_pos _ hD'⟩,
      mem_filter.mpr ⟨div_mem_row hD hx, by simpa only [xs, Int.emod_add_mul_ediv] using hx⟩⟩
  · intro p hp; exact (mem_filter.mp (mem_sigma.mp hp).2).2
  · intro x _; exact Int.emod_add_mul_ediv ..
  · rintro ⟨m,z⟩ hp
    obtain ⟨hm,hM⟩ := mem_Ico.mp (mem_sigma.mp hp).1
    simp only [xs, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hm hM,
      Int.add_mul_ediv_left _ _ hD'.ne', Int.ediv_eq_zero_of_lt hm hM, zero_add]
  · intro x _; simp only [xs, Int.emod_add_mul_ediv]

/-! ### Geometry of the two gates -/

private lemma between_affine {a x b : ℤ} {p q R : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (h₁ : |p*(a:ℝ)+q| ≤ R) (h₂ : |p*(b:ℝ)+q| ≤ R) : |p*(x:ℝ)+q| ≤ R := by
  have hax : (a:ℝ) ≤ x := by exact_mod_cast ha
  have hxb : (x:ℝ) ≤ b := by exact_mod_cast hb
  rw [abs_le] at *
  rcases le_total 0 p with hp | hp
  · exact ⟨h₁.1.trans (by gcongr), (show p*(x:ℝ)+q ≤ p*b+q by gcongr).trans h₂.2⟩
  · exact ⟨h₂.1.trans (add_le_add_left (mul_le_mul_of_nonpos_left hxb hp) _),
      (add_le_add_left (mul_le_mul_of_nonpos_left hax hp) _).trans h₁.2⟩

private lemma between_square (r : ℂ) {a x b y : ℤ} {R : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (h₁ : InSquare r R (pt a y:ℂ)) (h₂ : InSquare r R (pt b y:ℂ)) :
    InSquare r R (pt x y:ℂ) := by
  simp only [InSquare, Complex.mul_re, Complex.mul_im, ← GaussianInt.intCast_re,
    ← GaussianInt.intCast_im, pt, sub_eq_add_neg, add_comm (r.re*(y:ℝ))] at h₁ h₂ ⊢
  exact ⟨between_affine ha hb h₁.1 h₂.1, between_affine ha hb h₁.2 h₂.2⟩

private def gatedFiber (N D : ℕ) (r q : ℂ) (m y : ℤ) : Finset ℤ := by
  classical exact (rawFiber N D m).filter fun z => Pass r q N (pt (xs D m z) y:ℂ)

private lemma finite_interval (F : Finset ℤ)
    (h : ∀ a ∈ F, ∀ b ∈ F, ∀ z, a ≤ z → z ≤ b → z ∈ F) : ∃ a b, F = Icc a b := by
  by_cases hf : F.Nonempty
  · refine ⟨F.min' hf, F.max' hf, ext fun z => ⟨fun hz =>
        mem_Icc.mpr ⟨F.min'_le z hz, F.le_max' z hz⟩, fun hz => ?_⟩⟩
    exact h _ (min'_mem _ _) _ (max'_mem _ _) z (mem_Icc.mp hz).1 (mem_Icc.mp hz).2
  · exact ⟨1,0,by simpa using not_nonempty_iff_eq_empty.mp hf⟩

/-- Both rotations, the pivot box and the progression all remain in the mask.
No covering by approximately rectangular cells is involved. -/
private lemma gated_interval (N D : ℕ) (r q : ℂ) (m y : ℤ) :
    ∃ a b, gatedFiber N D r q m y = Icc a b := by
  classical
  apply finite_interval
  intro a ha b hb z h₁ h₂
  obtain ⟨ha',hra,hqa⟩ := mem_filter.mp ha
  obtain ⟨hb',hrb,hqb⟩ := mem_filter.mp hb
  obtain ⟨ha0,hax⟩ := mem_filter.mp ha'
  obtain ⟨hb0,hbx⟩ := mem_filter.mp hb'
  have mono : Monotone (xs D m) := fun _ _ hh => add_le_add_right (mul_le_mul_of_nonneg_left hh (by positivity)) _
  have hl := mono h₁
  have hu := mono h₂
  apply mem_filter.mpr
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ha0).1.trans h₁, h₂.trans (mem_Icc.mp hb0).2⟩,
    mem_Icc.mpr ⟨(mem_Icc.mp hax).1.trans hl, hu.trans (mem_Icc.mp hbx).2⟩⟩,
    between_square r hl hu hra hrb, between_square q hl hu hqa hqb⟩

/-! ### The exact polynomial on each row -/

/-- Contribution to the `x²` coefficient from the slow polynomial, in the
original (not progression-reindexed) horizontal coordinate. -/
private def bend (S : Split d N A t h u k) (r : ℂ) : ℝ := S.quad.slow * r.im^2 / (N:ℝ)^2

private lemma bend_bound (S : Split d N A t h u k) (hN : 0 < N) (r : ℂ) (hr : ‖r‖ = 1) :
    |bend S r * (N:ℝ)^2| ≤ A := by
  have hq : r.im^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr ((Complex.abs_im_le_norm r).trans_eq hr)
  rw [bend, div_mul_cancel₀ _ (by positivity), abs_mul, abs_of_nonneg (sq_nonneg r.im)]
  exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans S.quad.abs_slow

private def realPhase (S : Split d N A t h u k) (r : ℂ) (Y : G) : ℝ :=
  t * Complex.normSq (Y:ℂ) + slowPhase S (r*((Y:ℂ)/(N:ℂ)))

private def modPhase (S : Split d N A t h u k) (π Y : G) : ℝ :=
  ratPhase S (rotMod d π (residue d Y))

private lemma feature_product (S : Split d N A t h u k) (T : Split d' N B s j v l) (π τ Y : G) :
    Feature S π Y * conj (Feature T τ Y) =
      if Pass (rotation π) (rotation τ) N (Y:ℂ) then
        e (realPhase S (rotation π) Y - realPhase T (rotation τ) Y +
          (modPhase S π Y - modPhase T τ Y)) else 0 := by
  classical
  by_cases hp : InSquare (rotation π) N (Y:ℂ) <;> by_cases hq : InSquare (rotation τ) N (Y:ℂ)
  all_goals simp only [Feature, Pass, hp, hq, and_self, false_and, and_false,
    if_true, if_false, map_zero, zero_mul, mul_zero, conj_e, ← e_add, realPhase, modPhase]
  congr 1; ring

/-- An equality on the entire horizontal line, prior to imposing either gate.
In particular `linRe` and `linIm` never enter the leading coefficient. -/
private lemma phase_on_row (S : Split d N A t h u k) (r : ℂ) (y : ℤ) :
    ∃ L C : ℝ, ∀ x : ℤ, realPhase S r (pt x y) = (t+bend S r)*(x:ℝ)^2+L*x+C := by
  refine ⟨2*S.quad.slow*r.im*r.re*y/(N:ℝ)^2 + S.linRe.slow*r.re/N + S.linIm.slow*r.im/N,
    realPhase S r (pt 0 y), ?_⟩
  intro x
  simp only [realPhase, bend, slowPhase, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.div_natCast_re, Complex.div_natCast_im, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im,
    pt, Int.cast_zero]
  simp only [div_eq_mul_inv, ← inv_pow]; ring

private lemma residue_xs {d D : ℕ} (hd : d ∣ D) (m y z : ℤ) :
    residue d (pt (xs D m z) y) = residue d (pt m y) := by
  obtain ⟨j,rfl⟩ := hd
  simp [pt, xs, residue]

/-- Exact evaluation up to a constant unit phase. The only residue loss is
in selecting the progression, not in the size of its modular weight. -/
private lemma fiber_norm {D : ℕ} (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (hd : d ∣ D) (hd' : d' ∣ D) (π τ : G) (y m : ℤ) :
    ∃ a b : ℤ, ∃ L : ℝ, (∀ z ∈ Icc a b, |(z:ℝ)| ≤ 2*N) ∧
      ‖∑ z ∈ rawFiber N D m, Feature S π (pt (xs D m z) y) *
          conj (Feature T τ (pt (xs D m z) y))‖ =
        ‖∑ z ∈ Icc a b, e ((D:ℝ)^2 * ((t-s) + (bend S (rotation π)-bend T (rotation τ))) *
          (z:ℝ)^2 + L*z)‖ := by
  classical
  let r := rotation π
  let q := rotation τ
  let Q := (t-s)+(bend S r-bend T q)
  obtain ⟨L₁,C₁,h₁⟩ := phase_on_row S r y
  obtain ⟨L₂,C₂,h₂⟩ := phase_on_row T q y
  let L := (2*Q*m + (L₁-L₂))*(D:ℝ)
  let C := Q*(m:ℝ)^2 + (L₁-L₂)*m + (C₁-C₂) + (modPhase S π (pt m y)-modPhase T τ (pt m y))
  let f (z : ℤ) := e ((D:ℝ)^2*Q*(z:ℝ)^2 + L*z)
  have he : (∑ z ∈ rawFiber N D m, Feature S π (pt (xs D m z) y) *
      conj (Feature T τ (pt (xs D m z) y))) = (∑ z ∈ gatedFiber N D r q m y, f z) * e C := by
    rw [sum_mul, gatedFiber, sum_filter]
    apply sum_congr rfl
    intro z _
    rw [feature_product]
    by_cases hg : Pass r q N (pt (xs D m z) y:ℂ)
    · change (if Pass r q N _ then _ else _) = _
      rw [if_pos hg, if_pos hg]
      dsimp only [f]; rw [← e_add, h₁, h₂]
      simp only [C, modPhase, residue_xs hd, residue_xs hd']
      simp only [xs, Int.cast_add, Int.cast_mul, Int.cast_natCast, L, Q]; congr 1; ring
    · change (if Pass r q N _ then _ else _) = _
      rw [if_neg hg, if_neg hg]
  obtain ⟨a,b,hI⟩ := gated_interval N D r q m y
  refine ⟨a,b,L,?_,?_⟩
  · intro z hz
    rw [← hI] at hz
    exact mem_row.mp (mem_filter.mp (mem_filter.mp hz).1).1
  · rw [he, hI, norm_mul, norm_e, mul_one]

private lemma choose_term {ι : Type*} (U : Finset ι) (hU : U.Nonempty) (f : ι → ℂ) {w : ℝ}
    (h : (U.card:ℝ)*w ≤ ‖∑ i ∈ U, f i‖) : ∃ i ∈ U, w ≤ ‖f i‖ := by
  apply exists_le_of_sum_le hU (f := fun _ => w) (g := fun i => ‖f i‖)
  simpa only [sum_const, nsmul_eq_mul] using h.trans (norm_sum_le U f)

/-- Two pigeonholes, with the original normalized box mass. There are at most
`5*N` choices of row and exactly `D` choices of residue. -/
private lemma large_fiber {D : ℕ} (hD : 0 < D) (hN : 0 < N) (hK : 0 < K) (F : G → ℂ)
    (h : 1/K ≤ ‖(∑ Y ∈ box (2*(N:ℝ)), F Y)/(N:ℂ)^2‖) :
    ∃ y ∈ row N, ∃ m ∈ digits D, 5*(N:ℝ)/(25*K*D) ≤
      ‖∑ z ∈ rawFiber N D m, F (pt (xs D m z) y)‖ := by
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  rw [norm_div, norm_pow, Complex.norm_natCast, le_div_iff₀ (by positivity)] at h
  rw [sum_box_rows] at h
  let R (y : ℤ) := ∑ x ∈ row N, F (pt x y)
  have hR : ((row N).card:ℝ) * ((N:ℝ)/(5*K)) ≤ ‖∑ y ∈ row N, R y‖ := calc
    _ ≤ (5*(N:ℝ))*((N:ℝ)/(5*K)) := mul_le_mul_of_nonneg_right (card_row hN) (by positivity)
    _ = (1/K)*(N:ℝ)^2 := by ring
    _ ≤ _ := h
  obtain ⟨y,hy,hy'⟩ := choose_term _ (row_nonempty N) R hR
  dsimp only [R] at hy'
  rw [sum_row_digits hD] at hy'
  have hm : (digits D).Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hD⟩⟩
  have hc : ((digits D).card:ℝ) = D := by simp [digits, Int.card_Ico]
  refine ⟨y,hy,?_⟩
  apply choose_term _ hm _
  rw [hc]
  refine le_trans (le_of_eq ?_) hy'
  field_simp; norm_num

/-! ### Clearing the detected leading coefficient -/

private lemma piece_sub_bend {c : ℕ} {x η W V E : ℝ} (hc : 0 < c) (hN : 0 < N) (a : ℤ)
    (he : |(c:ℝ)*(x+η)-(a:ℝ)| ≤ W/(5*(N:ℝ))^2) (hη : |η*(N:ℝ)^2| ≤ V) (hE : W+V ≤ E) :
    Nonempty (Piece c ((N:ℝ)^2) E x) := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hc₁ : (1:ℝ) ≤ c := by exact_mod_cast hc
  let err := (c:ℝ)*(x+η)-(a:ℝ)
  have hh : |err| *(N:ℝ)^2 ≤ W :=
    (mul_le_mul_of_nonneg_left (show (N:ℝ)^2 ≤ (5*(N:ℝ))^2 by nlinarith [sq_nonneg (N:ℝ)])
      (abs_nonneg _)).trans ((le_div_iff₀ (by positivity)).mp he)
  have hid : (x-(a:ℝ)/c)*(N:ℝ)^2 = (err*(N:ℝ)^2)/c-η*(N:ℝ)^2 := by
    dsimp only [err]; field_simp; ring
  refine ⟨⟨a,?_⟩⟩
  rw [hid]
  refine ((abs_sub _ _).trans (add_le_add ?_ hη)).trans hE
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (N:ℝ)), abs_of_pos hc']
  exact (div_le_self (by positivity) hc₁).trans hh

private lemma inverse_to_piece {D : ℕ} {x η : ℝ} (hK : 2 ≤ K) (hN : 0 < N) (hD : 0 < D)
    (hdK : (D:ℝ) ≤ K^2) (hη : |η*(N:ℝ)^2| ≤ 2*K)
    (hh : ∃ q : ℤ, 1 ≤ q ∧ (q:ℝ) ≤ (K^8)^40 ∧
      ZNear ((q:ℝ)*((D:ℝ)^2*(x+η))) ((K^8)^40/(5*(N:ℝ))^2)) :
    ∃ c : ℕ, 0 < c ∧ (c:ℝ) ≤ K^512 ∧ Nonempty (Piece c ((N:ℝ)^2) (K^512) x) := by
  obtain ⟨q,hq,hqK,a,ha⟩ := hh
  rw [← pow_mul] at hqK ha
  have hK₁ : 1 ≤ K := by linarith
  have hqR : (q.toNat:ℝ) = (q:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ q by omega)
  let c := q.toNat * D^2
  have hc : 0 < c := Nat.mul_pos (by omega) (pow_pos hD _)
  have hcR : (c:ℝ) = (q:ℝ)*(D:ℝ)^2 := by simp only [c, Nat.cast_mul, Nat.cast_pow, hqR]
  refine ⟨c,hc,?_,?_⟩
  · calc
      _ = (q:ℝ)*(D:ℝ)^2 := hcR
      _ ≤ K^320*(K^2)^2 := by gcongr
      _ = K^324 := by ring
      _ ≤ K^512 := pow_le_pow_right₀ hK₁ (by decide)
  · have hm : 2*K ≤ K^320 := calc
      _ ≤ K*K := mul_le_mul_of_nonneg_right hK (by linarith)
      _ = K^2 := (sq K).symm
      _ ≤ _ := pow_le_pow_right₀ hK₁ (by decide)
    apply piece_sub_bend hc hN a (W := K^320) (V := 2*K) _ hη
    · calc
        _ ≤ K^320 + K^320 := add_le_add_right hm _
        _ = 2*K^320 := by ring
        _ ≤ K*K^320 := by gcongr
        _ = K^321 := by ring
        _ ≤ _ := pow_le_pow_right₀ hK₁ (by decide)
    · simpa only [hcR, mul_assoc] using ha

/-! ### Fixed-label carrier inverses -/

/-- A significant native **free** entry detects the difference of the two exact
carriers. There is no shell, prime-norm, or coprimality hypothesis. -/
theorem entry_inverse (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (hK : 2 ≤ K) (hN : 0 < N) (hd : 0 < d) (hd' : 0 < d')
    (hdK : (d:ℝ) ≤ K) (hd'K : (d':ℝ) ≤ K) (hA : 1+A ≤ K) (hB : 1+B ≤ K)
    (π τ : G) (hπ : π ≠ 0) (hτ : τ ≠ 0) (hsig : 1/K ≤ ‖entry S T π τ‖) :
    ∃ c : ℕ, 0 < c ∧ (c:ℝ) ≤ K^512 ∧ Nonempty (Piece c ((N:ℝ)^2) (K^512) (t-s)) := by
  let D := d*d'
  have hD : 0 < D := Nat.mul_pos hd hd'
  have hDk : (D:ℝ) ≤ K^2 := by
    rw [sq]; exact_mod_cast (show (d:ℝ)*(d':ℝ) ≤ K*K from mul_le_mul hdK hd'K (by positivity) (by linarith))
  have hK₀ : 0 < K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hK₈ : 2 ≤ K^8 := hK.trans (by simpa only [pow_one] using
    (pow_le_pow_right₀ hK₁ (by decide : 1 ≤ 8)))
  have h25 : (25:ℝ) ≤ K^5 := (by norm_num : (25:ℝ) ≤ 2^5).trans (pow_le_pow_left₀ (by norm_num) hK 5)
  have hcost : 25*K*(D:ℝ) ≤ K^8 := calc
    _ ≤ K^5*K*K^2 := by gcongr
    _ = _ := by ring
  obtain ⟨y,_,m,_,hs⟩ := large_fiber hD hN hK₀ (fun Y => Feature S π Y * conj (Feature T τ Y)) hsig
  obtain ⟨a,b,L,hJ,he⟩ := fiber_norm S T (Nat.dvd_mul_right d d') (Nat.dvd_mul_left d' d) π τ y m
  let η := bend S (rotation π) - bend T (rotation τ)
  have hη : |η*(N:ℝ)^2| ≤ 2*K := by
    rw [show η*(N:ℝ)^2 = bend S (rotation π)*(N:ℝ)^2 - bend T (rotation τ)*(N:ℝ)^2 by dsimp only [η]; ring]
    exact (abs_sub _ _).trans ((add_le_add (bend_bound S hN _ (norm_rotation hπ))
        (bend_bound T hN _ (norm_rotation hτ))).trans (by linarith))
  apply inverse_to_piece hK hN hD hDk hη
  apply quadratic_inverse (a := a) (b := b) (s := L) hK₈ (by positivity)
  · intro z hz; exact (hJ z hz).trans (by linarith [Nat.cast_nonneg (α := ℝ) N])
  · exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hcost).trans (hs.trans_eq he)

/-- The constant symbol is gated at the *same rotation* as the mean being
tested. A dummy at a different rotation could remove points of that mean. -/
private def dummy (N : ℕ) : Split 1 N 0 0 0 0 0 where
  quad := ⟨0, by simp⟩
  linRe := ⟨0, by simp⟩
  linIm := ⟨0, by simp⟩

private lemma dummy_mean (S : Split d N A t h u k) (π : G) :
    entry S (dummy N) π π = featureMean S π := by
  classical
  have hdum Y : Feature S π Y * conj (Feature (dummy N) π Y) = Feature S π Y := by
    by_cases hg : InSquare (rotation π) N (Y:ℂ)
    · have h1 : Feature (dummy N) π Y = 1 := by
        simp [Feature, hg, dummy, ratPhase, frac, slowPhase, Piece.slow, e]
      simp [h1]
    · simp only [Feature, if_neg hg, zero_mul]
  simp only [entry, featureMean, hdum]

/-- A significant single-label feature mean detects its unrestricted carrier. -/
theorem featureMean_inverse (S : Split d N A t h u k) (hK : 2 ≤ K) (hN : 0 < N) (hd : 0 < d)
    (hdK : (d:ℝ) ≤ K) (hA : 1+A ≤ K) (π : G) (hπ : π ≠ 0) (hsig : 1/K ≤ ‖featureMean S π‖) :
    ∃ c : ℕ, 0 < c ∧ (c:ℝ) ≤ K^512 ∧ Nonempty (Piece c ((N:ℝ)^2) (K^512) t) := by
  rw [← dummy_mean] at hsig
  simpa only [sub_zero] using entry_inverse S (dummy N) hK hN hd Nat.zero_lt_one hdK
    (by norm_num; linarith) hA (by linarith) π π hπ hπ hsig

/-! ### Independent prime panels -/

private lemma choose_average {ι : Type*} (U : Finset ι) (f : ι → ℂ) {w : ℝ} (hw : 0 < w)
    (h : w ≤ ‖(∑ i ∈ U, f i)/(U.card:ℂ)‖) : ∃ i ∈ U, w ≤ ‖f i‖ := by
  have hu : U.Nonempty := by
    by_contra hn
    simp only [not_nonempty_iff_eq_empty.mp hn, sum_empty, zero_div, norm_zero] at h
    exact hw.not_ge h
  rw [norm_div, Complex.norm_natCast, le_div_iff₀ (by exact_mod_cast card_pos.mpr hu)] at h
  exact choose_term U hu f (by simpa only [mul_comm w] using h)

/-- Panel pigeonhole with no factor involving either cardinality. Positivity
of the threshold rules out the empty panels automatically. -/
theorem entry_of_panelEntry (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (U V : Finset G) {w : ℝ} (hw : 0 < w) (hs : w ≤ ‖panelEntry S T U V‖) :
    ∃ π ∈ U, ∃ τ ∈ V, w ≤ ‖entry S T π τ‖ := by
  have he : panelEntry S T U V =
      (∑ π ∈ U, (∑ τ ∈ V, entry S T π τ)/(V.card:ℂ))/(U.card:ℂ) := by
    simp only [panelEntry_eq, ← sum_div, div_div, mul_comm (V.card:ℂ) (U.card:ℂ)]
  rw [he] at hs
  obtain ⟨π,hπ,hh⟩ := choose_average U _ hw hs
  exact ⟨π,hπ,choose_average V _ hw hh⟩

/-- Mean-panel pigeonhole with the same significance threshold. -/
theorem mean_of_panelMean (S : Split d N A t h u k) (U : Finset G) {w : ℝ} (hw : 0 < w)
    (hs : w ≤ ‖panelMean S U‖) : ∃ π ∈ U, w ≤ ‖featureMean S π‖ := by
  rw [panelMean_eq] at hs
  exact choose_average U _ hw hs

/-- Significant Gram-panel entry on independent copies of `U`. -/
theorem panelEntry_inverse (S : Split d N A t h u k) (T : Split d' N B s j v l)
    (hK : 2 ≤ K) (hN : 0 < N) (hd : 0 < d) (hd' : 0 < d')
    (hdK : (d:ℝ) ≤ K) (hd'K : (d':ℝ) ≤ K) (hA : 1+A ≤ K) (hB : 1+B ≤ K)
    (U : Finset G) (hu : ∀ π ∈ U, π ≠ 0) (hsig : 1/K ≤ ‖panelEntry S T U U‖) :
    ∃ c : ℕ, 0 < c ∧ (c:ℝ) ≤ K^512 ∧ Nonempty (Piece c ((N:ℝ)^2) (K^512) (t-s)) := by
  have hK₀ : 0 < K := by linarith
  obtain ⟨π,hπ,τ,hτ,hh⟩ := entry_of_panelEntry S T U U (by positivity) hsig
  exact entry_inverse S T hK hN hd hd' hdK hd'K hA hB π τ (hu π hπ) (hu τ hτ) hh

/-- Significant prime-panel mean on the ordinary pivot box. -/
theorem panelMean_inverse (S : Split d N A t h u k) (hK : 2 ≤ K) (hN : 0 < N) (hd : 0 < d)
    (hdK : (d:ℝ) ≤ K) (hA : 1+A ≤ K) (U : Finset G) (hu : ∀ π ∈ U, π ≠ 0)
    (hsig : 1/K ≤ ‖panelMean S U‖) :
    ∃ c : ℕ, 0 < c ∧ (c:ℝ) ≤ K^512 ∧ Nonempty (Piece c ((N:ℝ)^2) (K^512) t) := by
  have hK₀ : 0 < K := by linarith
  obtain ⟨π,hπ,hh⟩ := mean_of_panelMean S U (by positivity) hsig
  exact featureMean_inverse S hK hN hd hdK hA π (hu π hπ) hh

end
end P773FreeMinor
