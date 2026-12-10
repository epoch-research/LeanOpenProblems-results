import Submission.E773.WigRayGrid
import Submission.E773.RichPin

/-! From large true Wigner rays to an ordinary affine phase on many original
integer columns. Pinning deliberately uses a *larger* parameter than the peak
height loss. Thus precision on the phase and the height can be used together
for a Lipschitz transfer, rather than weakened to unrelated power bounds. -/

-- Permit definitional comparison of the explicit input and cardinality exponents.
set_option exponentiation.threshold 1028000
noncomputable section
namespace E773.WigRay
open Finset Wig WigPop

/-- A single height denominator for both the original peak and its required precision. -/
def peakLoss (K : ℕ) : ℕ := (1024*K)^80

/-- Parameter passed to the rich-column pinning theorem, *not* the height loss. -/
def pinBudget (K : ℕ) : ℕ := (1024*K)^256

/-- Upper bound on inverse density of the final set of original gap labels. -/
def countLoss (K : ℕ) : ℕ := (1024*K)^771000

/-- Sufficient cutoff for all Fejér, extraction and original-column pinning steps. -/
def threshold (K : ℕ) : ℕ := (1024*K)^1028000

/-- Row-density, degree, original-height and precision budgets, in that order. -/
lemma pin_budgets {K : ℕ} (hK : 0 < K) :
    4*(fejerLoss K)^2 ≤ pinBudget K ∧
    16*(fejerLoss K)^2*pinSlice (fejerLoss K) ≤ pinBudget K ∧
    20*(fejerLoss K)*pinSlice (fejerLoss K) ≤ peakLoss K ∧
    16*peakLoss K ≤ pinBudget K := by
  let P := 1024*K
  let F := fejerLoss K
  have hP : 1024 ≤ P := by dsimp [P]; omega
  have hp : 0 < P := by omega
  have hf : 0 < F := Nat.pow_pos hp
  have hB := pinSlice_le hf
  have h4 : 4 ≤ P := by omega
  have h16 : 16 ≤ P := by omega
  have hC : 20*10^10 ≤ P^4 := (by decide : 20*10^10 ≤ 1024^4).trans (Nat.pow_le_pow_left hP _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ P*(P^5)^2 := Nat.mul_le_mul_right _ h4
      _ = P^11 := by ring
      _ ≤ P^256 := Nat.pow_le_pow_right hp (by decide)
  · calc
      _ ≤ 16*F^2*(10^10*F^13) := Nat.mul_le_mul_left _ hB
      _ = (16*10^10)*(P^5)^15 := by change 16*(P^5)^2*(10^10*(P^5)^13) = _; ring
      _ ≤ P^4*(P^5)^15 := Nat.mul_le_mul_right _ ((by decide : 16*10^10 ≤ 20*10^10).trans hC)
      _ = P^79 := by ring
      _ ≤ P^256 := Nat.pow_le_pow_right hp (by decide)
  · calc
      _ ≤ 20*F*(10^10*F^13) := Nat.mul_le_mul_left _ hB
      _ = (20*10^10)*(P^5)^14 := by change 20*P^5*(10^10*(P^5)^13) = _; ring
      _ ≤ P^4*(P^5)^14 := Nat.mul_le_mul_right _ hC
      _ = P^74 := by ring
      _ ≤ P^80 := Nat.pow_le_pow_right hp (by decide)
  · calc
      _ ≤ P*P^80 := Nat.mul_le_mul_right _ h16
      _ = P^81 := (Nat.mul_comm ..).trans (pow_succ ..).symm
      _ ≤ P^256 := Nat.pow_le_pow_right hp (by decide)

private lemma pin_pow_le {K : ℕ} (hK : 0 < K) (n : ℕ) :
    (1024*pinBudget K)^n ≤ (1024*K)^(257*n) := by
  let P := 1024*K
  have hP : 1024 ≤ P := by dsimp [P]; omega
  have h : 1024*pinBudget K ≤ P^257 := calc
    _ ≤ P*P^256 := Nat.mul_le_mul_right _ hP
    _ = P^257 := (Nat.mul_comm ..).trans (pow_succ P 256).symm
  exact (Nat.pow_le_pow_left h n).trans_eq (pow_mul ..).symm

/-- Natural hit labels. The row wave is the *same* `v` throughout and the
hypotheses involve true heights only on the specified `m ∈ M x`. Both the
height and the phase conclusion refer to the same `ξ h` on the same `H`.
Here `N = rootN Y`, `L = peakLoss K = (1024K)^80`. -/
theorem aligned_nat {Y K : ℕ} {v : Wave} (S : Finset ℤ) (M : ℤ → Finset ℕ) (θ b : ℤ → ℝ)
    (hK : 0 < K) (hY : threshold K ≤ Y) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hS : S ⊆ intBox (width Y)) (hSd : width Y ≤ K*S.card)
    (hM : ∀ x ∈ S, M x ⊆ Icc 0 Y) (hMd : ∀ x ∈ S, Y ≤ K*(M x).card)
    (hhit : ∀ x ∈ S, ∀ m ∈ M x, 1/(K:ℝ) ≤ ‖W Y v ((m:ℤ)*x) ((m:ℝ)*θ x + b x)‖) :
    ∃ (H : Finset ℤ) (a b' : ℝ) (ξ : ℤ → ℝ), H ⊆ intBox (2*rootN Y) ∧
      rootN Y ≤ countLoss K * H.card ∧ ∀ h ∈ H, 1/(peakLoss K:ℝ) ≤ ‖W Y v h (ξ h)‖ ∧
        ∃ j : ℤ, |ξ h - (a*(h:ℝ)+b') - j| ≤ 1/(16*(peakLoss K:ℝ)*rootN Y) := by
  classical
  let P := 1024*K
  let F := fejerLoss K
  let Q := pinBudget K
  let D := gridSize Y
  let N := rootN Y
  let X := width Y
  have hp : 0 < P := by dsimp [P]; positivity
  have hKF : K ≤ F := (show K ≤ P by dsimp [P]; omega).trans (Nat.le_self_pow (by decide : 5 ≠ 0) P)
  have hf : 0 < F := hK.trans_le hKF
  have hQ : 2 ≤ Q := (show 2 ≤ P by dsimp [P]; omega).trans (Nat.le_self_pow (by decide : 256 ≠ 0) P)
  have hFQ : F ≤ Q := Nat.pow_le_pow_right hp (by decide : 5 ≤ 256)
  have hL : 0 < peakLoss K := Nat.pow_pos hp
  change P^1028000 ≤ Y at hY
  have h22 : P^22 ≤ Y := (Nat.pow_le_pow_right hp (by decide : 22 ≤ 1028000)).trans hY
  have hY0 : 0 < Y := (Nat.pow_pos hp).trans_le h22
  have hn : 0 < N := Nat.pow_pos hY0
  have hND : N ≤ D := Nat.le_mul_of_pos_left _ (by decide : 0 < 64)
  have hRd : X ≤ F*S.card := hSd.trans (Nat.mul_le_mul_right _ hKF)
  have hw := select_nat S M θ b hK h22 hv hm hS hSd hM hMd hhit
  obtain ⟨T,E,j,C,hT,hE,_,hr,hstr,hC,hd,he⟩ := pin_columns hw (hn.trans_le hND) hf (pinSlice_pos hf) hND hRd
  let ξ (h : ℤ) := ((j h:ℕ):ℝ)/D
  obtain ⟨hrows,hcols,hheight,hprec⟩ := pin_budgets hK
  have hedge (x : ℤ) (hx : x ∈ E) (h : ℤ) (hh : h ∈ C x) :
      Pin.Near ((x:ℝ)*ξ h - (h:ℝ)*θ x) ((Q:ℝ)/Y) :=
    Pin.Near.mono (he x hx h hh) (div_le_div_of_nonneg_right (by exact_mod_cast hFQ) (Nat.cast_nonneg Y))
  have hyQ : (1024*Q)^4000 ≤ Y := (pin_pow_le hK 4000).trans hY
  have hNQ : N ≤ Q*X*Y := (rootN_le_area Y).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega : 0 < Q)))
  have hrc : ∀ x ∈ E, C x ⊆ Icc (-(2*N:ℤ)) (2*N) := by
    intro x _ h hh
    simpa only [intBox, Nat.cast_mul, Nat.cast_ofNat] using hT (hC x hh)
  obtain ⟨a,b',H,hH,hcard,hnear⟩ := Pin.rich_columns_pin (Y:=Y) (N:=N) (K:=Q) rfl hQ hyQ
    (le_width Y) hNQ (hE.trans hS) (hr.trans (Nat.mul_le_mul_right _ hrows)) hrc
    (fun x hx => (hd x hx).trans ((Nat.mul_le_mul_right _ hcols).trans_eq (Nat.mul_comm ..))) hedge
  have hcost : (1024*Q)^3000 ≤ countLoss K := pin_pow_le hK 3000
  have hHT : H ⊆ T := by
    intro h hh
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp (hH hh)
    exact hC x hx
  refine ⟨H,a,b',ξ,hHT.trans hT,hcard.trans (Nat.mul_le_mul_right _ hcost),?_⟩
  intro h hh
  have hB : 0 < pinSlice F := pinSlice_pos hf
  have hht : 20*(F:ℝ)*(pinSlice F:ℝ) ≤ peakLoss K := by exact_mod_cast hheight
  have hrp : 16*(peakLoss K:ℝ) ≤ Q := by exact_mod_cast hprec
  exact ⟨(one_div_le_one_div_of_le (by positivity) hht).trans (hstr h (hHT hh)).2.1,
    (hnear h hh).mono (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hrp (Nat.cast_nonneg N)))⟩

/-- Signed hit-label interface. Only `m ∈ [0,Y]` on the actual rows is
required. Taking `toNat` is injective on each such fiber, so no incidence or
height is lost, including at `m = 0`. The original `x` and `h` remain signed. -/
theorem aligned {Y K : ℕ} {v : Wave} (S : Finset ℤ) (M : ℤ → Finset ℤ) (θ b : ℤ → ℝ)
    (hK : 0 < K) (hY : threshold K ≤ Y) (hv : Supported Y v) (hm : massSq Y v ≤ 1)
    (hS : S ⊆ intBox (width Y)) (hSd : width Y ≤ K*S.card)
    (hM : ∀ x ∈ S, M x ⊆ Icc 0 (Y:ℤ)) (hMd : ∀ x ∈ S, Y ≤ K*(M x).card)
    (hhit : ∀ x ∈ S, ∀ m ∈ M x, 1/(K:ℝ) ≤ ‖W Y v (m*x) ((m:ℝ)*θ x + b x)‖) :
    ∃ (H : Finset ℤ) (a b' : ℝ) (ξ : ℤ → ℝ), H ⊆ intBox (2*rootN Y) ∧
      rootN Y ≤ countLoss K * H.card ∧ ∀ h ∈ H, 1/(peakLoss K:ℝ) ≤ ‖W Y v h (ξ h)‖ ∧
        ∃ j : ℤ, |ξ h - (a*(h:ℝ)+b') - j| ≤ 1/(16*(peakLoss K:ℝ)*rootN Y) := by
  classical
  let A (x : ℤ) := (M x).image Int.toNat
  apply aligned_nat S A θ b hK hY hv hm hS hSd
  · intro x hx t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    have := mem_Icc.mp (hM x hx hm)
    exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  · intro x hx
    have he : (A x).card = (M x).card := by
      apply card_image_of_injOn
      intro m hm m' hm' he
      have := (mem_Icc.mp (hM x hx hm)).1
      have := (mem_Icc.mp (hM x hx hm')).1
      omega
    rw [he]
    exact hMd x hx
  · intro x hx t ht
    obtain ⟨m,hmem,rfl⟩ := mem_image.mp ht
    have he := Int.toNat_of_nonneg (mem_Icc.mp (hM x hx hmem)).1
    have he' : (m.toNat:ℝ) = (m:ℝ) := by exact_mod_cast he
    simpa only [he, he'] using hhit x hx m hmem

end E773.WigRay
