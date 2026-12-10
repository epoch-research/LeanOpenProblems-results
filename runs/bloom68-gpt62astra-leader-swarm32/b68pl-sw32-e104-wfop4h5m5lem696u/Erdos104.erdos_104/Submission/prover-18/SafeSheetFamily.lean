import Submission.SlopeCertificate
import Submission.AlgebraicSheets

/-!
# Uniform ordinary-time slope windows for a meromorphic family

Temporal coefficients may have poles at zero, and the individual polynomials
at ordinary nonzero times need not be irreducible. Finite Bézout identities
and a power-lower bound on the exceptional value throughout a common disk
suffice to bound the slopes, and their inverses, by one power of the temporal
parameter, uniformly on all the holomorphic sheets of the disk.
-/

noncomputable section
namespace Erdos104.SafeSheetFamily
open Polynomial Filter Set SlopeCertificate
open scoped Polynomial Topology

private abbrev near := 𝓝[≠] (0 : ℂ)
private def scale (t : ℂ) := ‖t⁻¹‖

private theorem large (B : ℝ) : ∀ᶠ t in near, B ≤ scale t :=
  tendsto_norm_inv_nhdsNE_zero_atTop.eventually_ge_atTop B

/-- A scalar meromorphic germ has a power bound with unit coefficient after
shrinking its punctured parameter neighborhood. -/
theorem power_bound {f : ℂ → ℂ} (hf : MeromorphicAt f 0) :
    ∃ n : ℕ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖f t‖ ≤ ‖t⁻¹‖ ^ n := by
  obtain ⟨n,hn⟩ := hf
  let g (t : ℂ) := t^n * f t
  have hg : AnalyticAt ℂ g 0 := by simpa [g,smul_eq_mul] using hn
  have hB : ∀ᶠ t in 𝓝 (0:ℂ), ‖g t‖ < ‖g 0‖+1 := hg.continuousAt.norm.eventually_lt continuousAt_const (by linarith)
  refine ⟨n+1,?_⟩
  filter_upwards [hB.filter_mono nhdsWithin_le_nhds,large (‖g 0‖+1),self_mem_nhdsWithin] with t ht hs hn
  have hne : t ≠ 0 := hn
  have heq : t⁻¹^n*g t = f t := by simp [g,hne]
  rw [← heq, norm_mul,norm_pow,pow_succ]
  exact mul_le_mul_of_nonneg_left (ht.le.trans hs) (by positivity)

private lemma finite_powers {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, MeromorphicAt (f i) 0) : ∃ n : ℕ, ∀ᶠ t in near, ∀ i, ‖f i t‖ ≤ scale t ^ n := by
  classical
  choose exp h_exp using fun i => power_bound (hf i)
  refine ⟨Finset.univ.sup exp,?_⟩
  filter_upwards [large 1,eventually_all.mpr h_exp] with t ht h i
  exact (h i).trans (pow_le_pow_right₀ ht (Finset.le_sup (f := exp) (Finset.mem_univ i)))

/-- A bidegree box and meromorphicity of the finitely many coefficients.
The exact polynomial and its degree can depend on `t`. -/
structure Family (P : ℂ → ℂ[X][X]) (d : ℕ) : Prop where
  box : ∀ᶠ t in 𝓝[≠] (0:ℂ), (P t).natDegree ≤ d ∧ ∀ i, ((P t).coeff i).natDegree ≤ d
  mero : ∀ i j, MeromorphicAt (fun t => ((P t).coeff i).coeff j) 0

private lemma norm_eval {p : ℂ[X]} {M C : ℝ} {d : ℕ} {u : ℂ} (hM : 0 ≤ M) (hC : 1 ≤ C)
    (hdeg : p.natDegree ≤ d) (hc : ∀ i, ‖p.coeff i‖ ≤ M) (hu : ‖u‖ ≤ C) :
    ‖p.eval u‖ ≤ ((d+1:ℕ):ℝ)*C^d*M := by
  rw [eval_eq_sum_range]; apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range (p.natDegree+1), M*C^d := Finset.sum_le_sum fun i hi => by
      rw [norm_mul,norm_pow]
      exact mul_le_mul (hc i) ((pow_le_pow_left₀ (norm_nonneg _) hu i).trans
        (pow_le_pow_right₀ hC (by have := Finset.mem_range.mp hi; omega))) (by positivity) hM
    _ ≤ ((d+1:ℕ):ℝ)*(M*C^d) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      gcongr
    _ = _ := by ring

/-- All horizontal positions have power-bounded size near the puncture. -/
def Window (D : ℂ → Set ℂ) : Prop :=
  ∃ c : ℕ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ w ∈ D t, ‖w‖ ≤ ‖t⁻¹‖^c

private lemma norm_in_disk {o w : ℂ} {R : ℝ} (hw : w∈Metric.ball o R) : ‖w‖ ≤ ‖o‖+R := by
  have h := Metric.mem_ball.mp hw; rw [dist_eq_norm] at h
  have h' := norm_add_le (w-o) o; rw [sub_add_cancel] at h'; linarith

private lemma const_window (o : ℂ) (R : ℝ) : Window (fun _ => Metric.ball o R) := by
  refine ⟨1,?_⟩; filter_upwards [large (‖o‖+R)] with t ht w hw
  rw [pow_one]; exact (norm_in_disk hw).trans ht

/-- Uniform budget on an arbitrary moving window of power-bounded size. -/
theorem Family.budget_on {P : ℂ → ℂ[X][X]} {d : ℕ} (H : Family P d) {D : ℂ → Set ℂ} (hD : Window D) :
    ∃ n : ℕ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ w ∈ D t,
      Budget ((P t).map (evalRingHom w)) d (‖t⁻¹‖^n) := by
  have ex := finite_powers (fun (p : Fin (d+1) × Fin (d+1)) (t : ℂ) => ((P t).coeff p.1).coeff p.2)
    (fun p => H.mero _ _)
  obtain ⟨n,h⟩ := ex
  obtain ⟨c,hb⟩ := hD
  refine ⟨1+c*d+n,?_⟩
  filter_upwards [h,H.box,large 1,large ((d+1:ℕ):ℝ),hb] with t ht box hs hbig hpos w hw
  refine ⟨natDegree_map_le.trans box.1,?_⟩
  intro i
  rw [coeff_map,coe_evalRingHom]
  have hC (j) : ‖((P t).coeff i).coeff j‖ ≤ scale t^n := by
    by_cases hi : i ≤ d
    · by_cases hj : j ≤ d
      · exact ht (⟨i,by omega⟩,⟨j,by omega⟩)
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (box.2 i) (lt_of_not_ge hj)),norm_zero]
        exact pow_nonneg (norm_nonneg _) _
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt box.1 (lt_of_not_ge hi)),coeff_zero,norm_zero]
      exact pow_nonneg (norm_nonneg _) _
  have h := norm_eval (pow_nonneg (norm_nonneg _) _) (one_le_pow₀ (n:=c) hs) (box.2 i) hC (hpos w hw)
  apply h.trans
  change _ ≤ scale t^(1+c*d+n)
  rw [pow_add,pow_add, pow_one, pow_mul]
  dsimp only [scale] at hbig ⊢
  gcongr

/-- Uniform budget on a fixed bounded disk. -/
theorem Family.budget {P : ℂ → ℂ[X][X]} {d : ℕ} (H : Family P d) (o : ℂ) (R : ℝ) :
    ∃ n : ℕ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ w ∈ Metric.ball o R,
      Budget ((P t).map (evalRingHom w)) d (‖t⁻¹‖^n) := H.budget_on (const_window o R)

/-- Partial derivatives preserve the finite meromorphic coefficient box. -/
theorem Family.dx {P : ℂ → ℂ[X][X]} {d : ℕ} (h : Family P d) :
    Family (fun t => SlopeCertificate.dx (P t)) d := by
  constructor
  · filter_upwards [h.box] with t ht
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_),fun i => ?_⟩
    · rw [coeff_dx,coeff_eq_zero_of_natDegree_lt (ht.1.trans_lt hi),map_zero]
    · rw [coeff_dx]; exact (natDegree_derivative_le _).trans ((Nat.sub_le ..).trans (ht.2 i))
  · intro i j
    simp only [coeff_dx,coeff_derivative]
    exact (h.mero i (j+1)).fun_mul (.const _ _)

theorem Family.dy {P : ℂ → ℂ[X][X]} {d : ℕ} (h : Family P d) :
    Family (fun t => (P t).derivative) d := by
  constructor
  · filter_upwards [h.box] with t ht
    refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le ..).trans ht.1),?_⟩
    intro i
    rw [coeff_derivative,show (i : ℂ[X])+1 = C ((i:ℂ)+1) by simp]
    exact natDegree_mul_le.trans (by simpa only [natDegree_C,add_zero] using ht.2 (i+1))
  · intro i j
    simp only [coeff_derivative,show (i : ℂ[X])+1 = C ((i:ℂ)+1) by simp,coeff_mul_C]
    exact (h.mero (i+1) j).fun_mul (.const _ _)

/-- Output of the ordinary analytic uniformization at a single regular time. -/
def Sheets (P : ℂ[X][X]) (S : Finset (ℂ → ℂ)) (D : Set ℂ) {t : ℂ} (K : ℕ) : Prop :=
  (∀ g ∈ S, DifferentiableOn ℂ g D ∧ ∀ w ∈ D,
    P.evalEval w (g w) = 0 ∧ ‖t‖^K ≤ ‖deriv g w‖ ∧ ‖deriv g w‖ ≤ ‖t⁻¹‖^K) ∧
  ∀ w ∈ D, ∀ u, P.evalEval w u = 0 → ∃ g ∈ S, g w = u

private lemma exceptional_bound {t e : ℂ} {n : ℤ} (ht : t ≠ 0) (hs : 1 ≤ scale t)
    (h : ‖t‖^n ≤ ‖e‖) : e ≠ 0 ∧ ‖e⁻¹‖ ≤ scale t^n.natAbs := by
  have hp : 0 < ‖t‖^n := zpow_pos (norm_pos_iff.mpr ht) n
  have he := hp.trans_le h
  refine ⟨norm_pos_iff.mp he,?_⟩
  rw [norm_inv]
  calc
    _ ≤ (‖t‖^n)⁻¹ := (inv_le_inv₀ he hp).mpr h
    _ = scale t ^ n := by rw [scale,norm_inv,inv_zpow]
    _ ≤ scale t ^ (n.natAbs:ℤ) := zpow_le_zpow_right₀ hs (by rw [Int.natCast_natAbs]; exact le_abs_self _)
    _ = _ := zpow_natCast ..

/-- From finite algebraic identities and a lower bound for the exceptional
polynomial on a horizontal disk, produce global holomorphic sheets of uniform
power-bounded slope and reciprocal there at *every* sufficiently small time.

The hypotheses on `E,L,B,F` are stable under generic-to-ordinary specialization:
only finitely many polynomial identities, meromorphic scalar coefficients, and
an exceptional-value inequality on the disk must be transported. No ring
homomorphism which evaluates an entire meromorphic function field at ordinary
`t` is required, nor any irreducibility of the ordinary fibers. -/
theorem safe_disks {d : ℕ} {P B F : ℂ → ℂ[X][X]} {L E : ℂ → ℂ[X]}
    (hP : Family P d) (hB : Family B d) (hF : Family F d) (hL : Family (fun t => C (L t)) d)
    (o : ℂ → ℂ) {R : ℂ → ℝ} (hR : ∀ᶠ t in 𝓝[≠] (0:ℂ), 0 < R t)
    (bounded : Window (fun t => Metric.ball (o t) (R t))) {n : ℤ}
    (lead : ∀ᶠ t in 𝓝[≠] (0:ℂ), E t = (P t).leadingCoeff * L t)
    (cert : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ w u, (P t).evalEval w u = 0 →
      (SlopeCertificate.dx (P t)).evalEval w u * (B t).evalEval w u = (E t).eval w ∧
      (P t).derivative.evalEval w u * (F t).evalEval w u = (E t).eval w)
    (lower : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ w ∈ Metric.ball (o t) (R t), ‖t‖ ^ n ≤ ‖(E t).eval w‖) :
    ∃ K : ℕ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ S : Finset (ℂ → ℂ), S.card ≤ (P t).natDegree ∧
      Sheets (P t) S (Metric.ball (o t) (R t)) (t := t) K := by
  classical
  let Q : Fin 6 → ℂ → ℂ[X][X] := ![P,(fun t => SlopeCertificate.dx (P t)),(fun t => (P t).derivative),
    B,F,fun t => C (L t)]
  have hQ (i) : Family (Q i) d := by fin_cases i <;> first | exact hP | exact hP.dx | exact hP.dy | exact hB | exact hF | exact hL
  choose exp bgt using fun i => (hQ i).budget_on bounded
  let m := Finset.univ.sup exp
  have em (i : Fin 6) : exp i ≤ m := Finset.le_sup (f := exp) (Finset.mem_univ i)
  let p := m+n.natAbs+1
  let K := p*(6*d+3)+1
  use K
  filter_upwards [self_mem_nhdsWithin,large 2,large (((d+1:ℕ):ℝ)^2),eventually_all.mpr bgt,lead,cert,lower,hR]
    with t ht hscale hdom budgets eqL hc hl hr
  have h1 : 1 ≤ scale t := by linarith
  let M := scale t ^ p
  have big : 2 ≤ M := hscale.trans ((show scale t ^ 1 = scale t by simp).ge.trans
    (pow_le_pow_right₀ h1 (show 1 ≤ p by dsimp [p]; omega)))
  have bd (i : Fin 6) (w) (hw : w∈Metric.ball (o t) (R t)) : Budget (((Q i t).map (evalRingHom w))) d M := by
    have hi := budgets i w hw
    exact ⟨hi.deg,fun j => (hi.coeff j).trans (pow_le_pow_right₀ h1 ((em i).trans (by dsimp [p]; omega)))⟩
  have eb (w) (hw : w∈Metric.ball (o t) (R t)) := exceptional_bound (t := t) ht h1 (hl w hw)
  have lc (w) (hw : w∈Metric.ball (o t) (R t)) : (P t).leadingCoeff.eval w ≠ 0 ∧
      ‖((P t).leadingCoeff.eval w)⁻¹‖ ≤ M := by
    have e0 := (eb w hw).1
    have e1 : (P t).leadingCoeff.eval w * (L t).eval w = (E t).eval w := by rw [eqL,eval_mul]
    have hl0 : (P t).leadingCoeff.eval w ≠ 0 := left_ne_zero_of_mul (e1 ▸ e0)
    have hL0 : (L t).eval w ≠ 0 := right_ne_zero_of_mul (e1 ▸ e0)
    refine ⟨hl0,?_⟩
    have htL : ‖(L t).eval w‖ ≤ scale t^m := by
      have h := ((budgets 5 w hw).coeff 0).trans (pow_le_pow_right₀ h1 (em 5))
      change ‖((C (L t) : ℂ[X][X]).map (evalRingHom w)).coeff 0‖ ≤ scale t^m at h
      simpa only [Polynomial.map_C,coe_evalRingHom,coeff_C_zero] using h
    calc
      _ = ‖(L t).eval w * ((E t).eval w)⁻¹‖ := by rw [← e1]; congr 1; field_simp
      _ ≤ scale t^m * scale t^n.natAbs := by rw [norm_mul]; exact mul_le_mul htL (eb w hw).2 (norm_nonneg _) (by dsimp [scale]; positivity)
      _ ≤ M := by rw [← pow_add]; apply pow_le_pow_right₀ h1; exact Nat.le_succ _
  have sp (w) (hw : w∈Metric.ball (o t) (R t)) (u) (hz : (P t).evalEval w u = 0) : (P t).derivative.evalEval w u ≠ 0 :=
    left_ne_zero_of_mul ((hc w u hz).2 ▸ (eb w hw).1)
  obtain ⟨S,hn,hS,hfull⟩ := AlgebraicSheets.disk_sheets (P t) (o t) hr (fun w hw => (lc w hw).1) sp
  refine ⟨S,hn,⟨?_,hfull⟩⟩
  intro g hg; obtain ⟨gd,gg⟩ := hS g hg
  refine ⟨gd,?_⟩; intro w hw
  obtain ⟨hz,hd⟩ := gg w hw
  have hrr := hc w (g w) hz
  let q (i : Fin 6) := (Q i t).map (evalRingHom w)
  have valX : (q 1).eval (g w) = ((P t).eval (C (g w))).derivative.eval w := (map_evalRingHom_eval ..).trans (eval_dx ..)
  have valY : (q 2).eval (g w) = (P t).derivative.evalEval w (g w) := map_evalRingHom_eval ..
  have dl : (q 0).leadingCoeff = (P t).leadingCoeff.eval w :=
    leadingCoeff_map_of_leadingCoeff_ne_zero _ (lc w hw).1
  have hi : ‖((E t).eval w)⁻¹‖ ≤ M := (eb w hw).2.trans
    (pow_le_pow_right₀ h1 (show n.natAbs ≤ p by dsimp [p]; omega))
  have two := ratio_budget big (bd 0 w hw) (bd 1 w hw) (bd 2 w hw) (bd 3 w hw) (bd 4 w hw)
    (leadingCoeff_ne_zero.mp (dl ▸ (lc w hw).1)) (dl ▸ (lc w hw).2)
    ((map_evalRingHom_eval ..).trans hz)
    (show (q 1).eval (g w) * (q 3).eval (g w) = (E t).eval w by
      change ((SlopeCertificate.dx (P t)).map _).eval _ * ((B t).map _).eval _ = _
      simpa only [map_evalRingHom_eval] using hrr.1)
    (show (q 2).eval (g w) * (q 4).eval (g w) = (E t).eval w by
      change ((P t).derivative.map _).eval _ * ((F t).map _).eval _ = _
      simpa only [map_evalRingHom_eval] using hrr.2) (eb w hw).1 hi
  have bound : ((d+1:ℕ):ℝ)^2 * M^(6*d+3) ≤ scale t ^ K := by
    rw [show K = p*(6*d+3)+1 from rfl,pow_succ (scale t) (p*(6*d+3)),pow_mul (scale t) p (6*d+3),
      mul_comm (((d+1:ℕ):ℝ)^2)]
    dsimp [M]; gcongr
  have h' : deriv g w = -(q 1).eval (g w) / (q 2).eval (g w) := by rw [valX,valY,hd]
  have ne : (q 1).eval (g w) ≠ 0 := by
    rw [valX,← eval_dx]; exact left_ne_zero_of_mul (hrr.1 ▸ (eb w hw).1)
  have ne' : (q 2).eval (g w) ≠ 0 := valY ▸ sp w hw _ hz
  have dgn : deriv g w ≠ 0 := h' ▸ div_ne_zero (neg_ne_zero.mpr ne) ne'
  have up : ‖deriv g w‖ ≤ scale t^K := by simpa only [h',neg_div,norm_neg] using two.1.trans bound
  have inv : ‖deriv g w‖⁻¹ ≤ scale t^K := by
    rw [← norm_inv,h',neg_div,inv_neg,inv_div,norm_neg]; exact two.2.trans bound
  have down := (inv_le_comm₀ (norm_pos_iff.mpr dgn) (pow_pos (lt_of_lt_of_le zero_lt_one h1) K)).mp inv
  exact ⟨hz,by simpa [scale,norm_inv] using down,up⟩


/-- Fixed-disk specialization of `safe_disks`. -/
theorem safe_sheets {d : ℕ} {P B F : ℂ → ℂ[X][X]} {L E : ℂ → ℂ[X]}
    (hP : Family P d) (hB : Family B d) (hF : Family F d) (hL : Family (fun t => C (L t)) d)
    (o : ℂ) {R : ℝ} (hR : 0 < R) {n : ℤ}
    (lead : ∀ᶠ t in 𝓝[≠] (0:ℂ), E t = (P t).leadingCoeff * L t)
    (cert : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ w u, (P t).evalEval w u = 0 →
      (SlopeCertificate.dx (P t)).evalEval w u * (B t).evalEval w u = (E t).eval w ∧
      (P t).derivative.evalEval w u * (F t).evalEval w u = (E t).eval w)
    (lower : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ w ∈ Metric.ball o R, ‖t‖ ^ n ≤ ‖(E t).eval w‖) :
    ∃ K : ℕ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ S : Finset (ℂ → ℂ), S.card ≤ (P t).natDegree ∧
      Sheets (P t) S (Metric.ball o R) (t := t) K :=
  safe_disks hP hB hF hL (fun _ => o) (.of_forall fun _ => hR) (const_window o R) lead cert lower

/-- Fixed-disk sheets in a moving translated/dilated frame. The two coordinates
have the same dilation, so these derivatives are the actual, unscaled slopes. -/
def FramedSheets (P : ℂ[X][X]) (S : Finset (ℂ → ℂ)) (D : Set ℂ) (α β θ : ℂ) {t : ℂ} (K : ℕ) : Prop :=
  (∀ g ∈ S, DifferentiableOn ℂ g D ∧ ∀ x ∈ D,
    P.evalEval (α+θ*x) (β+θ*g x) = 0 ∧ ‖t‖^K ≤ ‖deriv g x‖ ∧ ‖deriv g x‖ ≤ ‖t⁻¹‖^K) ∧
  ∀ x ∈ D, ∀ y, P.evalEval (α+θ*x) (β+θ*y) = 0 → ∃ g ∈ S, g x = y

private lemma mem_affine_ball {α θ x o : ℂ} {R : ℝ} (hn : θ ≠ 0) :
    α+θ*x ∈ Metric.ball (α+θ*o) (‖θ‖*R) ↔ x ∈ Metric.ball o R := by
  rw [Metric.mem_ball,Metric.mem_ball,dist_eq_norm,dist_eq_norm,
    show α+θ*x-(α+θ*o)=θ*(x-o) by ring,norm_mul,mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hn)]

/-- Rechart every selected branch by `(g(α+θ*x)-β)/θ`. This does not require
any compatibility at all between the branch choices at distinct times. -/
theorem rechart {P : ℂ[X][X]} {S : Finset (ℂ → ℂ)} {o α β θ t : ℂ} {R : ℝ} {K : ℕ}
    (hn : θ ≠ 0) (h : Sheets P S (Metric.ball (α+θ*o) (‖θ‖*R)) (t:=t) K) :
    ∃ T : Finset (ℂ → ℂ), T.card ≤ S.card ∧ FramedSheets P T (Metric.ball o R) α β θ (t:=t) K := by
  classical
  let W (x : ℂ) := α+θ*x
  let G (g : ℂ → ℂ) (x : ℂ) := (g (W x) - β)/θ
  have mem (x : ℂ) (hx : x ∈ Metric.ball o R) : W x ∈ Metric.ball (α+θ*o) (‖θ‖*R) :=
    (mem_affine_ball hn).mpr hx
  have der {g} (hg : g∈S) {x : ℂ} (hx : x ∈ Metric.ball o R) : HasDerivAt (G g) (deriv g (W x)) x := by
    have hd : HasDerivAt W θ x := by simpa [W] using ((hasDerivAt_id x).const_mul θ).const_add α
    have hd' := (((h.1 g hg).1 _ (mem x hx)).differentiableAt (Metric.isOpen_ball.mem_nhds (mem x hx))).hasDerivAt
    convert (((hd'.comp x hd).sub_const β).div_const θ) using 1 <;> first | rfl | field_simp
  refine ⟨S.image G,Finset.card_image_le,⟨?_,?_⟩⟩
  · intro f hf; obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    refine ⟨fun x hx => (der hg hx).differentiableAt.differentiableWithinAt,?_⟩
    intro x hx
    have hG := (h.1 g hg).2 _ (mem x hx)
    have eq : β+θ*G g x = g (W x) := by dsimp [G]; field_simp; ring
    rw [eq,(der hg hx).deriv]; exact hG
  · intro x hx y hy
    obtain ⟨g,hg,eg⟩ := h.2 _ (mem x hx) _ hy
    refine ⟨G g,Finset.mem_image_of_mem _ hg,?_⟩
    dsimp only [G]; rw [eg]; field_simp; ring

private lemma frame_window {α θ : ℂ → ℂ} (ha : MeromorphicAt α 0) (hθ : MeromorphicAt θ 0)
    (o : ℂ) (R : ℝ) : Window (fun t => Metric.ball (α t + θ t*o) (‖θ t‖*R)) := by
  obtain ⟨na,ba⟩ := power_bound ha
  obtain ⟨nt,bt⟩ := power_bound hθ
  let k := max na (nt+1)
  refine ⟨k+1,?_⟩
  filter_upwards [ba,bt,large 2,large (‖o‖+|R|)] with t hA hT h2 hC w hw
  have h1 : 1 ≤ scale t := by linarith
  have hw' := norm_in_disk hw
  calc
    _ ≤ ‖α t‖ + ‖θ t‖*(‖o‖+|R|) := by
      have h := norm_add_le (α t) (θ t*o); rw [norm_mul] at h
      have h' := mul_le_mul_of_nonneg_left (le_abs_self R) (norm_nonneg (θ t)); linarith
    _ ≤ scale t ^ na + scale t^nt * scale t :=
      add_le_add hA (mul_le_mul hT hC (add_nonneg (norm_nonneg _) (abs_nonneg _)) (pow_nonneg (norm_nonneg _) _))
    _ ≤ scale t ^ k + scale t ^ k := by
      rw [← pow_succ]; exact add_le_add (pow_le_pow_right₀ h1 (le_max_left ..)) (pow_le_pow_right₀ h1 (le_max_right ..))
    _ ≤ _ := by change _ ≤ scale t^(k+1); rw [pow_succ,←mul_two]; gcongr

/-- Direct input for shell secant estimates. The only lower bound required is
on the *original* exceptional polynomial `E_t(α(t)+θ(t)x)`, for `x` in the
fixed normalized disk. No coefficient bounds for any recharted polynomial,
nor any lower bound for a recharted leading coefficient, are assumptions. -/
theorem affine_safe_sheets {d : ℕ} {P B F : ℂ → ℂ[X][X]} {L E : ℂ → ℂ[X]}
    (hP : Family P d) (hB : Family B d) (hF : Family F d) (hL : Family (fun t => C (L t)) d)
    {α θ : ℂ → ℂ} (β : ℂ → ℂ) (ha : MeromorphicAt α 0) (hθ : MeromorphicAt θ 0)
    (θ0 : ∀ᶠ t in 𝓝[≠] (0:ℂ), θ t ≠ 0) (o : ℂ) {R : ℝ} (hR : 0 < R) {n : ℤ}
    (lead : ∀ᶠ t in 𝓝[≠] (0:ℂ), E t = (P t).leadingCoeff * L t)
    (cert : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ w u, (P t).evalEval w u = 0 →
      (SlopeCertificate.dx (P t)).evalEval w u * (B t).evalEval w u = (E t).eval w ∧
      (P t).derivative.evalEval w u * (F t).evalEval w u = (E t).eval w)
    (lower : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ x ∈ Metric.ball o R, ‖t‖ ^ n ≤ (‖(E t).eval (α t+θ t*x)‖)) :
    ∃ K : ℕ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ S : Finset (ℂ → ℂ), S.card ≤ (P t).natDegree ∧
      FramedSheets (P t) S (Metric.ball o R) (α t) (β t) (θ t) (t:=t) K := by
  have hLow : ∀ᶠ t in near, ∀ w ∈ Metric.ball (α t+θ t*o) (‖θ t‖*R), ‖t‖^n ≤ ‖(E t).eval w‖ := by
    filter_upwards [lower,θ0] with t low hn w hw
    let x := (w-α t)/θ t
    have eq : α t+θ t*x = w := by dsimp only [x]; field_simp; ring
    exact eq ▸ low x ((mem_affine_ball hn).mp (eq ▸ hw))
  obtain ⟨K,h⟩ := safe_disks hP hB hF hL _ (θ0.mono fun t ht => mul_pos (norm_pos_iff.mpr ht) hR)
    (frame_window ha hθ o R) lead cert hLow
  refine ⟨K,?_⟩; filter_upwards [h,θ0] with t h ht
  obtain ⟨S,hS,hs⟩ := h
  obtain ⟨T,hT,good⟩ := rechart (β := β t) ht hs
  exact ⟨T,hT.trans hS,good⟩

end Erdos104.SafeSheetFamily
