import Submission.E773.Defs
import Submission.E773.GramLinElim
import Submission.E773.GramQuadElim
import Submission.E773.TorusApprox

/-! Selection estimates for mixed quadratic phases on signed integer frames.

An inverse estimate on a single frame is an input to `measured_of_large`, not an
assumption on a selected atom's other frames.  Even when the frame is signed,
one measurement constrains the radial difference and both anisotropies.  Two
nonparallel measurements suffice for the linear coefficients.  This gives a
cardinality estimate, which can be used with any finite sampling of the frames.
-/

namespace E773.GramElim
noncomputable section
open scoped BigOperators

/-- The error is normalized by the denominator, i.e. it is the error in a
*rational approximation to the point*, not to its multiple by `q`. -/
def Maj (Q : ℕ) (ε : ℝ) (t : T) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ‖(q : ℤ) • t‖ ≤ (q : ℝ) * ε

theorem Maj.decompose {Q : ℕ} {ε : ℝ} {t : T} (h : Maj Q ε t) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ a : ℤ, ∃ g : ℝ, t = ↑((a:ℝ)/q+g) ∧ |g| ≤ ε :=
  torus_major_iff.mp h

theorem Maj.of_decompose {Q : ℕ} {ε : ℝ} {t : T} {q : ℕ} {a : ℤ} {g : ℝ}
    (hq : 0 < q) (hQ : q ≤ Q) (ht : t = ↑((a:ℝ)/q+g)) (hg : |g| ≤ ε) :
    Maj Q ε t := torus_major_iff.mpr ⟨q, hq, hQ, a, g, ht, hg⟩

theorem Maj.of_residual {Q : ℕ} {ε : ℝ} {t : T} {q : ℤ}
    (hq : 0 < q) (hQ : q ≤ (Q:ℤ)) (ht : ‖q • t‖ ≤ (q:ℝ)*ε) : Maj Q ε t := by
  lift q to ℕ using hq.le
  exact ⟨q, by exact_mod_cast hq, by exact_mod_cast hQ, by simpa using ht⟩

theorem Maj.mono {Q R : ℕ} {ε ε' : ℝ} {t : T}
    (h : Maj Q ε t) (hQ : Q ≤ R) (hε : ε ≤ ε') : Maj R ε' t := by
  obtain ⟨q, hq, hqQ, h⟩ := h
  exact ⟨q, hq, hqQ.trans hQ, h.trans <| mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg q)⟩

theorem Maj.sub {Q R : ℕ} {ε δ : ℝ} {x y : T}
    (hx : Maj Q ε x) (hy : Maj R δ y) : Maj (Q*R) (ε+δ) (x-y) := by
  obtain ⟨q,hq,hqQ,a,g,rfl,hg⟩ := hx.decompose
  obtain ⟨r,hr,hrR,b,h,rfl,hh⟩ := hy.decompose
  apply Maj.of_decompose (q:=q*r) (a:=a*(r:ℤ)-b*(q:ℤ)) (g:=g-h)
    (Nat.mul_pos hq hr) (Nat.mul_le_mul hqQ hrR)
  · rw [← AddCircle.coe_sub]
    congr 1
    have hnq : (q:ℝ) ≠ 0 := by positivity
    have hnr : (r:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · exact (abs_sub _ _).trans (add_le_add hg hh)

/-- The coordinates of a gated atom are `α x² + c y² + β x + γ y`.
The eligibility test uses only the anisotropy `α−c`, and leaves `c` free. -/
structure PlanarAtom where
  α : T
  c : T
  β : T
  γ : T

def PlanarAtom.ani (p : PlanarAtom) : T := p.α - p.c

def Eligible (Q₂ Q₁ : ℕ) (ε₂ ε₁ : ℝ) (p : PlanarAtom) : Prop :=
  Maj Q₂ ε₂ p.ani ∧ Maj Q₁ ε₁ p.β ∧ Maj Q₁ ε₁ p.γ

/-- A successful scalar inverse estimate on the phase in the input square,
with the orientation `(du+ev,dv−eu)` first. Denominators for the quadratic
and linear coefficients may be different. All errors are normalized. -/
structure Measured (Q : ℕ) (ε₂ ε₁ : ℝ) (p p' : PlanarAtom) (w : Ang) : Prop where
  quad : ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧
    ‖(q:ℤ) • quadA w.1 w.2 p.ani p'.ani (p.c-p'.c)‖ ≤ (q:ℝ)*ε₂ ∧
    ‖(q:ℤ) • quadB w.1 w.2 p.ani p'.ani‖ ≤ (q:ℝ)*ε₂ ∧
    ‖(q:ℤ) • quadC w.1 w.2 p.ani p'.ani (p.c-p'.c)‖ ≤ (q:ℝ)*ε₂
  lin : ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧
    ‖(q:ℤ) • linL w.1 w.2 p.β p.γ p'.β p'.γ‖ ≤ (q:ℝ)*ε₁ ∧
    ‖(q:ℤ) • linV w.1 w.2 p.β p.γ p'.β p'.γ‖ ≤ (q:ℝ)*ε₁

private theorem quadB_norm_abs (q d e : ℤ) (x y : T) :
    ‖q • quadB d |e| x y‖ = ‖q • quadB d e x y‖ := by
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]
  rw [abs_of_neg he]
  simp only [quadB, quadV, mul_neg, neg_zsmul, smul_neg, norm_neg]

/-- Radial coherence and quadratic selection at each successful signed spin. -/
theorem Measured.quadratic_maj {Q M : ℕ} {ε₂ ε₁ : ℝ} {p p' : PlanarAtom} {d e : ℤ}
    (h : Measured Q ε₂ ε₁ p p' (d,e)) (he : 0 < |e|) (hed : |e| < d) (hd : d ≤ (M:ℤ)) :
    let R := Q * (2*M^2)^3
    Maj R ε₂ p.ani ∧ Maj R ε₂ p'.ani ∧ Maj R ε₂ (p.c-p'.c) := by
  obtain ⟨q,hq,hqQ,hA,hB,hC⟩ := h.quad
  change ‖(q:ℤ) • quadA d e _ _ _‖ ≤ _ at hA
  change ‖(q:ℤ) • quadB d e _ _‖ ≤ _ at hB
  change ‖(q:ℤ) • quadC d e _ _ _‖ ≤ _ at hC
  have hA' : ‖(q:ℤ) • quadA d |e| p.ani p'.ani (p.c-p'.c)‖ ≤ ((q:ℤ):ℝ)*ε₂ := by
    simpa [quadA, quadD, sq_abs] using hA
  have hC' : ‖(q:ℤ) • quadC d |e| p.ani p'.ani (p.c-p'.c)‖ ≤ ((q:ℤ):ℝ)*ε₂ := by
    simpa [quadC, quadD, sq_abs] using hC
  have hB' : ‖(q:ℤ) • quadB d |e| p.ani p'.ani‖ ≤ ((q:ℤ):ℝ)*ε₂ := by
    rw [quadB_norm_abs]
    exact_mod_cast hB
  obtain ⟨r,hr,hrl,h1,h2,h3⟩ := quad_common_normalized (Int.natCast_pos.mpr hq) he hed hA' hB' hC'
  have hD : quadD d |e| ≤ 2 * (M:ℤ)^2 := by
    have hd0 : 0 ≤ d := by omega
    unfold quadD
    nlinarith [sq_le_sq' (show -(M:ℤ) ≤ d by omega) hd,
      sq_le_sq' (show -(M:ℤ) ≤ |e| by omega) (hed.le.trans hd)]
  have hrQ : r ≤ ((Q * (2*M^2)^3:ℕ):ℤ) := by
    push_cast
    apply hrl.trans
    exact mul_le_mul (by exact_mod_cast hqQ)
      (pow_le_pow_left₀ (by unfold quadD; positivity) hD 3) (by unfold quadD; positivity) (by positivity)
  exact ⟨Maj.of_residual hr hrQ h1, Maj.of_residual hr hrQ h2, Maj.of_residual hr hrQ h3⟩

/-- Linear selection in two nonparallel measured frames, in a common bounding box. -/
theorem measured_linears {Q M : ℕ} {ε₂ ε₁ : ℝ} {p p' : PlanarAtom} {d e u v : ℤ}
    (h1 : Measured Q ε₂ ε₁ p p' (d,e)) (h2 : Measured Q ε₂ ε₁ p p' (u,v))
    (hdet : d*v-u*e ≠ 0) (hd : |d| ≤ (M:ℤ)) (he : |e| ≤ (M:ℤ))
    (hu : |u| ≤ (M:ℤ)) (hv : |v| ≤ (M:ℤ)) :
    let R := 4*Q^2*M^2
    let E := 2*(M:ℝ)*ε₁
    Maj R E p.β ∧ Maj R E p.γ ∧ Maj R E p'.β ∧ Maj R E p'.γ := by
  obtain ⟨q,hq,hqQ,hx,hy⟩ := h1.lin
  obtain ⟨s,hs,hsQ,hz,hw⟩ := h2.lin
  let r := linDen q s d e u v
  have hqz : 0 < (q:ℤ) := by exact_mod_cast hq
  have hsz : 0 < (s:ℤ) := by exact_mod_cast hs
  have hk : linDet d e u v ≠ 0 := hdet
  obtain ⟨hr,hle⟩ := lin_den_bounds hqz hsz hk hd he hu hv
  obtain ⟨hA,hB,hC,hD⟩ := lin_common_residuals hqz.le hsz.le hd he hu hv hx hy hz hw
  have hrQ : r ≤ ((4*Q^2*M^2:ℕ):ℤ) := by
    have hmul := Nat.mul_le_mul hqQ hsQ
    push_cast
    calc
      _ ≤ 4 * (q:ℤ) * s * (M:ℤ)^2 := hle
      _ = (4 * ((q*s:ℕ):ℤ)) * (M:ℤ)^2 := by push_cast; ring
      _ ≤ _ := by gcongr; exact_mod_cast (hmul.trans_eq (pow_two Q).symm)
  have hε : 0 ≤ ε₁ := by
    have hx0 := (norm_nonneg _).trans hx
    exact nonneg_of_mul_nonneg_right hx0 (Nat.cast_pos.mpr hq)
  have hrmul : ((2 * (q:ℤ) * s:ℤ):ℝ) ≤ (r:ℝ) := by
    have hk1 : 1 ≤ |linDet d e u v| := Int.add_one_le_iff.mpr (abs_pos.mpr hk)
    have hpre : 2*1*(q:ℤ)*s ≤ r := by
      dsimp [r, linDen]
      apply mul_le_mul_of_nonneg_right _ hsz.le
      apply mul_le_mul_of_nonneg_right _ hqz.le
      exact mul_le_mul_of_nonneg_left hk1 (by decide)
    exact_mod_cast (by simpa only [mul_one] using hpre : 2*(q:ℤ)*s ≤ r)
  have hcost : 2 * ((M:ℤ):ℝ) * (((s:ℤ):ℝ) * ((q:ℝ)*ε₁) + ((q:ℤ):ℝ)*((s:ℝ)*ε₁)) ≤
      (r:ℝ)*(2*(M:ℝ)*ε₁) := by
    have h0 : 0 ≤ 2*(M:ℝ)*ε₁ := by positivity
    calc
      _ = ((2*(q:ℤ)*s:ℤ):ℝ)*(2*(M:ℝ)*ε₁) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrmul h0
  exact ⟨Maj.of_residual hr hrQ (hA.trans hcost), Maj.of_residual hr hrQ (hB.trans hcost),
    Maj.of_residual hr hrQ (hC.trans hcost), Maj.of_residual hr hrQ (hD.trans hcost)⟩

/-- All spectral eligibility tests for an atomic tuple in two nonparallel frames. -/
theorem eligible_of_two {Q M : ℕ} {ε₂ ε₁ : ℝ} {p p' : PlanarAtom} {d e u v : ℤ}
    (h1 : Measured Q ε₂ ε₁ p p' (d,e)) (h2 : Measured Q ε₂ ε₁ p p' (u,v))
    (hdet : d*v-u*e ≠ 0) (he0 : 0 < |e|) (hed : |e| < d)
    (hd : |d| ≤ (M:ℤ)) (he : |e| ≤ (M:ℤ)) (hu : |u| ≤ (M:ℤ)) (hv : |v| ≤ (M:ℤ)) :
    let R₂ := Q * (2*M^2)^3; let R₁ := 4*Q^2*M^2; let E := 2*(M:ℝ)*ε₁
    Eligible R₂ R₁ ε₂ E p ∧ Eligible R₂ R₁ ε₂ E p' ∧ Maj R₂ ε₂ (p.c-p'.c) := by
  obtain ⟨q1,q2,q3⟩ := h1.quadratic_maj he0 hed ((le_abs_self d).trans hd)
  obtain ⟨l1,l2,l3,l4⟩ := measured_linears h1 h2 hdet hd he hu hv
  exact ⟨⟨q1,l1,l2⟩,⟨q2,l3,l4⟩,q3⟩

theorem Eligible.mono {Q₂ Q₁ R₂ R₁ : ℕ} {ε₂ ε₁ δ₂ δ₁ : ℝ} {p : PlanarAtom}
    (h : Eligible Q₂ Q₁ ε₂ ε₁ p) (h₂ : Q₂ ≤ R₂) (h₁ : Q₁ ≤ R₁) (he₂ : ε₂ ≤ δ₂)
    (he₁ : ε₁ ≤ δ₁) : Eligible R₂ R₁ δ₂ δ₁ p :=
  ⟨h.1.mono h₂ he₂,h.2.1.mono h₁ he₁,h.2.2.mono h₁ he₁⟩

/-- Box mean selection. `x,y` are the scalar (complex) means of the two
unconjugated atoms. Only the inverse tests for *large* scalar means are needed. -/
theorem ineligible_mean {Q R₂ R₁ : ℕ} {ε₂ ε₁ δ₂ δ₁ η : ℝ} (p : PlanarAtom)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxsel : η < ‖x‖ → Maj Q ε₂ p.α ∧ Maj Q ε₁ p.β)
    (hysel : η < ‖y‖ → Maj Q ε₂ p.c ∧ Maj Q ε₁ p.γ)
    (h₂ : Q*Q ≤ R₂) (h₁ : Q ≤ R₁) (he₂ : ε₂+ε₂ ≤ δ₂) (he₁ : ε₁ ≤ δ₁)
    (hn : ¬Eligible R₂ R₁ δ₂ δ₁ p) : ‖x*y‖ ≤ η := by
  rw [norm_mul]
  by_contra! h
  have hxa := hxsel (lt_of_lt_of_le h (by simpa using mul_le_mul_of_nonneg_left hy (norm_nonneg x)))
  have hya := hysel (lt_of_lt_of_le h (by simpa using mul_le_mul_of_nonneg_right hx (norm_nonneg y)))
  exact hn ⟨(hxa.1.sub hya.1).mono h₂ he₂,hxa.2.mono h₁ he₁,hya.2.mono h₁ he₁⟩

/-- Generic sparse-exception estimate for a bounded nonnegative or signed real
observable. It applies to the norm of a complex gated interaction without
assigning a sign to that interaction. -/
theorem sum_le_of_few_large {ι : Type*} (A : Finset ι) (w : ι → ℝ) (H ε : ℝ) (R : ℕ)
    (hH : 0 ≤ H) (hε : 0 ≤ ε) (hw : ∀ i ∈ A, w i ≤ H)
    (hcard : (A.filter (fun i => ε < w i)).card ≤ R) :
    ∑ i ∈ A, w i ≤ A.card * ε + R * H := by
  classical
  calc
    _ ≤ ∑ i ∈ A, (ε + if ε < w i then H else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with hb
      · linarith [hw i hi]
      · linarith
    _ = (A.card:ℝ)*ε + ((A.filter fun i => ε < w i).card:ℝ)*H := by
      rw [Finset.sum_add_distrib, Finset.sum_ite]
      simp
    _ ≤ _ := by gcongr

/-- If either atom is ineligible, the size of the large set is at most the
cap on one parallel fiber. Counted indices may be repeated orientations. -/
theorem ineligible_small {ι : Type*} (A : Finset ι) (ori : ι → Ang) (w : ι → ℝ)
    {Q M R : ℕ} {ε₂ ε₁ η : ℝ} {p p' : PlanarAtom}
    (hbox : ∀ i ∈ A, 0 < |(ori i).2| ∧ |(ori i).2| < (ori i).1 ∧ |(ori i).1| ≤ (M:ℤ))
    (hmeas : ∀ i ∈ A, η < w i → Measured Q ε₂ ε₁ p p' (ori i))
    (hcap : ∀ i ∈ A, (A.filter (fun j => linDet (ori i).1 (ori i).2 (ori j).1 (ori j).2 = 0)).card ≤ R)
    (hn : ¬ (Eligible (Q*(2*M^2)^3) (4*Q^2*M^2) ε₂ (2*(M:ℝ)*ε₁) p ∧
        Eligible (Q*(2*M^2)^3) (4*Q^2*M^2) ε₂ (2*(M:ℝ)*ε₁) p')) :
    (A.filter fun i => η < w i).card ≤ R := by
  classical
  by_cases h : (A.filter (fun i => η < w i)).Nonempty
  · obtain ⟨i,hiA, hi'⟩ := Finset.filter_nonempty_iff.mp h
    refine le_trans (Finset.card_le_card ?_) (hcap i hiA)
    intro j hj
    obtain ⟨hjA,hj'⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjA,?_⟩
    by_contra! Hdet
    obtain ⟨hi0, hied,hid⟩ := hbox i hiA
    obtain ⟨_, hjed,hjd⟩ := hbox j hjA
    exact hn (eligible_of_two (hmeas i hiA hi') (hmeas j hjA hj') Hdet hi0 hied
      hid (hied.le.trans ((le_abs_self _).trans hid)) hjd
      (hjed.le.trans ((le_abs_self _).trans hjd)) |>.imp_right And.left)
  · simp only [Finset.not_nonempty_iff_eq_empty] at h
    rw [h]; simp

end
end E773.GramElim
