import Submission.E773.WigDual
import Submission.E773.WigFejer
import Submission.E773.WigPopPin

/-! True Wigner peaks on many points of each affine ray give a selection of
original grid columns. The two Fejér indices have *signed* difference: the
quadrature bound is proved on the whole averaging square, not just the hits.
All transforms below use the original punctured `rootBox Y` and its mass
normalization. No parity restriction is made. -/

noncomputable section
namespace E773.WigRay
open Finset Wig WigPop

/-- Signed row radius. -/
def width (Y : ℕ) : ℕ := 16 * longU Y

/-- Alias-free grid for the whole square of Fejér indices. -/
def gridSize (Y : ℕ) : ℕ := 64 * rootN Y

/-- Popularity / Fejér budget, before slope pinning. -/
def fejerLoss (K : ℕ) : ℕ := (1024*K)^5

lemma rootN_factor (Y : ℕ) : rootN Y = longU Y * Y := by
  exact pow_succ Y 99

lemma le_width (Y : ℕ) : Y ≤ width Y :=
  (Nat.le_self_pow (by decide : 99 ≠ 0) Y).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))

lemma rootN_le_area (Y : ℕ) : rootN Y ≤ width Y * Y := by
  rw [rootN_factor]
  exact Nat.mul_le_mul_right Y (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))

/-- Positive height forces an actual pair in the punctured root box. This
applies both to the input ray and to each output gap; the gap itself is
in the doubled box, not necessarily in the punctured box. -/
lemma root_pair_of_peak {Y : ℕ} {v : Wave} (hv : Supported Y v) {h : ℤ} {t : ℝ}
    (hh : 0 < ‖W Y v h t‖) : ∃ z ∈ rootBox Y, z+h ∈ rootBox Y := by
  by_contra! ha
  have hz : W Y v h t = 0 := by
    unfold W mean
    rw [sum_eq_zero (fun z hz => by simp [hv (z+h) (ha z hz)])]
    exact zero_div _
  simp [hz] at hh

/-- `|j-l| ≤ 2Y`, `|x| ≤ 16U` give `|(j-l)x| ≤ 32N`. Even after the
extra `2N` root-difference cut in self-duality this is strictly below `64N`. -/
lemma grid_alias_free {Y : ℕ} (hY : 0 < Y) {x : ℤ} (hx : x ∈ intBox (width Y))
    {j l : ℕ} (hj : j < 2*Y) (hl : l < 2*Y) :
    2*(rootN Y:ℤ) + |((j:ℤ)-l)*x| < (gridSize Y:ℤ) := by
  have hx' : |x| ≤ (width Y:ℤ) := abs_le.mpr (mem_Icc.mp hx)
  have hm : |(j:ℤ)-l| ≤ 2*(Y:ℤ) := abs_le.mpr (by omega)
  have hn : 0 < rootN Y := Nat.pow_pos hY
  have hb := mul_le_mul hm hx' (abs_nonneg x) (show (0:ℤ) ≤ 2*Y by positivity)
  have hc : 2*(Y:ℤ)*width Y = 32*(rootN Y:ℤ) := by
    rw [width, rootN_factor]
    push_cast
    ring
  rw [hc] at hb
  rw [abs_mul, gridSize, Nat.cast_mul, Nat.cast_ofNat]
  omega

/-- Product-grid form of the original squared ray. The intercept is not
required to be near an integer. -/
lemma ray_rep {Y : ℕ} {v : Wave} (hv : Supported Y v) (hY : 0 < Y)
    {x : ℤ} (hx : x ∈ intBox (width Y)) (θ b : ℝ) {j l : ℕ} (hj : j < 2*Y) (hl : l < 2*Y) :
    ((‖W Y v (((j:ℤ)-l)*x) (((j:ℝ)-l)*θ+b)‖^2 : ℝ) : ℂ) =
      ∑ p ∈ intBox (2*rootN Y) ×ˢ range (gridSize Y),
        (gridWeight (gridSize Y) (W Y v) p : ℂ) * e ((p.1:ℝ)*(((j:ℝ)-l)*θ+b) -
          ((j:ℝ)-l)*(x:ℝ)*((p.2:ℝ)/gridSize Y)) := by
  rw [sum_product]
  simpa only [gridWeight, Int.cast_mul, Int.cast_sub, Int.cast_natCast, mul_div_assoc] using
    self_dual hv (((j:ℤ)-l)*x) (((j:ℝ)-l)*θ+b) (grid_alias_free hY hx hj hl)

private lemma fejer_dominates {K : ℕ} (hK : 0 < K) : 8*K^3 ≤ fejerLoss K := by
  let P := 1024*K
  have hP : 0 < P := by dsimp [P]; positivity
  have hKP : K ≤ P := by dsimp [P]; omega
  have h8 : 8 ≤ P := by dsimp [P]; omega
  calc
    _ ≤ P*P^3 := Nat.mul_le_mul h8 (Nat.pow_le_pow_left hKP _)
    _ = P^4 := by ring
    _ ≤ P^5 := Nat.pow_le_pow_right hP (by decide)

/-- The Fejér tail fits the density from the true hits: `u = F/Y` and it
suffices that `8K³ ≤ F`. The actual hit test is on heights (not squares). -/
lemma fejer_budget {Y K F c : ℕ} (hY : 0 < Y) (hK : 0 < K)
    (hF : 8*K^3 ≤ F) (hc : Y ≤ K*c) :
    1/(F:ℝ) + 1/(4*(Y:ℝ)*((F:ℝ)/Y))^2 ≤ (c:ℝ)*(1/(K:ℝ))^2/(4*Y) := by
  have hy : (0:ℝ) < Y := by exact_mod_cast hY
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hf : (1:ℝ) ≤ F := by exact_mod_cast (show 0 < F from (by positivity : 0 < 8*K^3).trans_le hF)
  have hf' : 8*(K:ℝ)^3 ≤ F := by exact_mod_cast hF
  have hc' : (Y:ℝ) ≤ K*c := by exact_mod_cast hc
  rw [show 4*(Y:ℝ)*((F:ℝ)/Y) = 4*F by field_simp]
  calc
    _ ≤ 1/(F:ℝ) + 1/F := by
      refine add_le_add le_rfl (one_div_le_one_div_of_le (show (0:ℝ) < F by linarith) ?_)
      nlinarith [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg F)]
    _ = 2/F := by ring
    _ ≤ 1/(4*(K:ℝ)^3) := (div_le_div_iff₀ (by linarith) (by positivity)).mpr (by linarith)
    _ = (((Y:ℝ)/K)*(1/(K:ℝ))^2)/(4*Y) := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mpr (by linarith)) (sq_nonneg _)

private lemma fejer_scale_cuts {K Y : ℕ} (hK : 0 < K) (hY : (1024*K)^22 ≤ Y) :
    0 < Y ∧ 64 ≤ fejerLoss K ∧ K ≤ fejerLoss K ∧
    8*returnLoss (fejerLoss K) ≤ width Y ∧ 32*pinDen (fejerLoss K)*fejerLoss K ≤ Y := by
  let P := 1024*K
  have hP : 1024 ≤ P := by dsimp [P]; omega
  have hp : 0 < P := by omega
  have hk : K ≤ P := by dsimp [P]; omega
  have h5 : P ≤ fejerLoss K := Nat.le_self_pow (by decide : 5 ≠ 0) P
  have hs : 8192 ≤ P^2 := (by decide : 8192 ≤ 1024^2).trans (Nat.pow_le_pow_left hP _)
  refine ⟨(Nat.pow_pos hp).trans_le hY, (by omega), hk.trans h5, ?_, ?_⟩
  · calc
      _ = 64*(P^5)^3 := by unfold returnLoss fejerLoss P; ring
      _ ≤ P*(P^5)^3 := Nat.mul_le_mul_right _ (by omega)
      _ = P^16 := by ring
      _ ≤ P^22 := Nat.pow_le_pow_right hp (by decide)
      _ ≤ Y := hY
      _ ≤ _ := le_width Y
  · calc
      _ = 8192*(P^5)^4 := by unfold pinDen returnLoss fejerLoss P; ring
      _ ≤ P^2*(P^5)^4 := Nat.mul_le_mul_right _ hs
      _ = P^22 := by ring
      _ ≤ Y := hY

/-- At the original ray indices, with no assumed spectral representation,
packing bound or returns callback, select original Wigner grid columns.
This first stage only needs `Y ≥ (1024K)^22`. -/
theorem select_nat {Y K : ℕ} {v : Wave} (S : Finset ℤ) (M : ℤ → Finset ℕ) (θ b : ℤ → ℝ)
    (hK : 0 < K) (hY : (1024*K)^22 ≤ Y) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hS : S ⊆ intBox (width Y)) (hSd : width Y ≤ K*S.card)
    (hM : ∀ x ∈ S, M x ⊆ Icc 0 Y) (hMd : ∀ x ∈ S, Y ≤ K*(M x).card)
    (hhit : ∀ x ∈ S, ∀ m ∈ M x, 1/(K:ℝ) ≤ ‖W Y v ((m:ℤ)*x) ((m:ℝ)*θ x + b x)‖) :
    Nonempty (RaySelection S (rootN Y) (gridSize Y) (fejerLoss K) (pinSlice (fejerLoss K))
      θ ((fejerLoss K:ℝ)/Y) (gridWeight (gridSize Y) (W Y v))) := by
  classical
  let N := rootN Y
  let D := gridSize Y
  let F := fejerLoss K
  let u := (F:ℝ)/Y
  let A := intBox (2*N) ×ˢ range D
  let μ := gridWeight D (W Y v)
  obtain ⟨hy,h64,hKF,hspan,hs⟩ := fejer_scale_cuts hK hY
  have hn : 0 < N := Nat.pow_pos hy
  have hf : 0 < F := hK.trans_le hKF
  have hu : 0 < u := by dsimp only [u]; positivity
  have hND : N ≤ D := Nat.le_mul_of_pos_left _ (by decide : 0 < 64)
  have hDN : D ≤ F*N := Nat.mul_le_mul_right N h64
  have hc : 2*(rootN Y:ℤ) < (D:ℤ) := by
    change 2*(N:ℤ) < ((64*N:ℕ):ℤ)
    push_cast
    omega
  have h0 : 0 ≤ massSq Y v := by unfold massSq; positivity
  have hm2 : massSq Y v ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ h0 hm 2
  have hμ : ∀ p ∈ A, 0 ≤ μ p := fun _ _ => by dsimp [μ, gridWeight]; positivity
  have hcap : ∀ p ∈ A, μ p ≤ 1/(D:ℝ) := fun p _ => div_le_div_of_nonneg_right
    ((norm_W_sq_le_massSq_sq hv _ _).trans hm2) (Nat.cast_nonneg D)
  have htot : ∑ p ∈ A, μ p ≤ 1 := by
    simpa only [A, μ, N, sum_product, gridWeight] using (grid_mass hv hc).le.trans hm2
  have hrow (x : ℤ) (hx : x ∈ S) : 1/(F:ℝ) ≤ ∑ p ∈ A with Hit D θ u x p.1 p.2, μ p := by
    let G (m : ℤ) := ‖W Y v (m*x) ((m:ℝ)*θ x + b x)‖^2
    have rep (j : ℕ) (hj : j < 2*Y) (l : ℕ) (hl : l < 2*Y) := ray_rep hv hy (hS hx) (θ x) (b x) hj hl
    have hdr := fejer_ray A μ Prod.fst (fun p => (p.2:ℝ)/D) hμ htot hy x (θ x) (b x) (1/(K:ℝ)) u hu G
      (fun _ => sq_nonneg _) (fun j hj l hl => by simpa only [G, Int.cast_sub, Int.cast_natCast] using rep j hj l hl)
      (M x) (fun _ hp => (mem_Icc.mp (hM x hx hp)).2) (fun m hp =>
        pow_le_pow_left₀ (by positivity) (hhit x hx m hp) 2)
    exact le_of_add_le_add_right ((fejer_budget hy hK (fejer_dominates hK) (hMd x hx)).trans hdr)
  exact extract_signed S θ u μ hn hf hND hDN (rootN_le_area Y) hspan hs hu.le le_rfl hS
    (hSd.trans (Nat.mul_le_mul_right _ hKF)) hμ hcap htot hrow

end E773.WigRay
