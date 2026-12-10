import Submission.MiddleBudget773
import Submission.InverseTubeLaw
import Submission.HalfPeak773

/-! # Subpower budgets through the matched-row and affine-tube interfaces

The raw witnesses concern distinct original integer triples and ORDINARY Fourier
coefficients. The target is the real signed zero-extension of the finite root
word. No incoming ray theorem or large-correlation implication is postulated.
-/
namespace Erdos773.MatchBudgetLaw
open Finset Filter MiddleInput
open scoped Pointwise
noncomputable section

/-- All scalars in the Fourier witnesses are turns at the API boundary. -/
abbrev extWord {N : ℕ} (f : Fin N → ℝ) : ℤ → ℂ := fun x => (Bias.evenExt f x : ℂ)

def Disk (N : ℕ) (g : ℤ → ℂ) : Prop := (∀ x ∉ Bias.box N, g x = 0) ∧ ∀ x, ‖g x‖ ≤ 1

theorem disk_extWord {N : ℕ} {f : Fin N → ℝ} (hf : ∀ i, |f i| ≤ 1) : Disk N (extWord f) :=
  ⟨fun _ hx => by simp [extWord,Bias.evenExt_off _ hx],fun x => by
    simpa only [extWord,Complex.norm_real,Real.norm_eq_abs] using Bias.abs_evenExt_le_one hf x⟩

/-- The signed lag base is retained exactly, including its sign. -/
def InBox (M H : ℕ) (x : Triple) : Prop :=
  (M:ℤ) ≤ m x ∧ m x ≤ 2*(M:ℤ) ∧ M ≤ n x ∧ n x ≤ 2*(M:ℤ) ∧ |a x| ≤ H

/-- Exact finite data delivered by the raw flat-CRT theorem at its polynomial
thresholds. `C₀` caps the joint row weight by `C₀² / N`. -/
def RawAt (M H N : ℕ) (C₀ r : ℝ) (f : Fin N → ℝ) : Prop :=
  ∃ (R : Finset Triple) (g : ℤ → ℂ) (p freq : Triple → ℝ), Disk N g ∧
    (∀ x ∈ R, InBox M H x ∧ Good x ∧ a x ≠ 0) ∧
    1/r^3 ≤ ∑ x ∈ R, p x ∧ (∀ x∈R, p x ≤ C₀^2/N) ∧
    Raw R N N g (extWord f) (1/r^160) freq

/-- Uniform natural budget for the two spectra, before BSG and horizontal relabeling. -/
def MatchedAt (M H N K : ℕ) (f : Fin N → ℝ) : Prop :=
  ∃ (R : Finset Triple) (g : ℤ → ℂ) (t : Triple → ℝ), Disk N g ∧
    (∀ x ∈ R, InBox M H x ∧ m x % 2 = n x % 2) ∧
    N ≤ K*R.card ∧ FiberCap R lagMinus K ∧ FiberCap R lagPlus K ∧
    Matched R N g (extWord f) (1/(K:ℝ)) t

abbrev natBudget (N : ℕ) (C₀ r : ℝ) := graphBudget N (1/r^3) (C₀^2/N) (1/r^160)

theorem matched_of_raw {M H N : ℕ} (hn : 0<N) {C₀ r : ℝ} (hC : 0<C₀) (hr : 0<r)
    {f : Fin N → ℝ} (raw : RawAt M H N C₀ r f) : MatchedAt M H N (natBudget N C₀ r) f := by
  obtain ⟨R,g,p,θ,dg,bx,hm,hw,hraw⟩ := raw
  have hnR : (0:ℝ)<N := by exact_mod_cast hn
  have hf : ∀ x ∉ Bias.box N, extWord f x = 0 := fun _ hx => by simp [extWord,Bias.evenExt_off _ hx]
  obtain ⟨_,hd,hm',hp,hit⟩ := prepare_graph p hn (by positivity : 0<1/r^3)
    (by positivity : 0<1/r^160) (by positivity : 0<C₀^2/N) (fun x hx => (bx x hx).2) dg.1 hf hm hw hraw
  exact ⟨R,g,_,dg,fun x hx => ⟨(bx x hx).1,(bx x hx).2.1.parity⟩,hd,hm',hp,hit⟩

abbrev CheapNat (N K : ℕ → ℕ) := Slow N fun k => (K k : ℝ)

/-- Natural ceilings do not change the class of slow real sequences. -/
theorem cheap_ceil {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {x : ℕ → ℝ}
    (hx : Slow N x) : CheapNat N (fun k => ⌈x k⌉₊) := by
  have h2 := (Slow.const hN (c := 2) (by norm_num)).mul hx
  refine h2.of_le ?_ ?_
  · filter_upwards [hx.1] with k hk using hk.trans (Nat.le_ceil _)
  · filter_upwards [hx.1] with k hk using Nat.ceil_le_two_mul (by linarith : (2:ℝ)⁻¹ ≤ x k)

theorem cheap_natBudget {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {C₀ r : ℕ → ℝ}
    (hC : Slow N C₀) (hr : Slow N r) (hτ : CheapNat N fun k => FrameLag.maxTau (2*N k)) :
    CheapNat N (fun k => natBudget (N k) (C₀ k) (r k)) := by
  have hfour := (Slow.const hN (c := 4) (by norm_num)).mul (hτ.pow 2)
  have hmt := cheap_ceil hN ((hC.pow 2).mul (hr.pow 3)); have hpt := cheap_ceil hN (hr.pow 160)
  have hfit := hfour.max (hmt.max ((Slow.const hN (le_refl (1:ℝ))).max hpt))
  have he (k : ℕ) (hn : 0<N k) : ((natBudget (N k) (C₀ k) (r k) : ℕ):ℝ) =
    max (4*(FrameLag.maxTau (2*N k):ℝ)^2)
      (max (⌈(C₀ k)^2*(r k)^3⌉₊:ℝ) (max 1 (⌈(r k)^160⌉₊:ℝ))) := by
    rw [natBudget,graphBudget_f118 hn]; push_cast; rfl
  constructor
  · filter_upwards [hN.eventually_gt_atTop 0,hfit.1] with k hnk hk; rw [he k hnk]; exact hk
  · intro ε hε; filter_upwards [hN.eventually_gt_atTop 0,hfit.2 ε hε] with k hnk hk
    rw [he k hnk]; exact hk

theorem matched_seq_of_raw {N M H : ℕ → ℕ} (hN : Tendsto N atTop atTop) {C₀ r : ℕ → ℝ}
    (hC : Slow N C₀) (hr : Slow N r) (hτ : CheapNat N fun k => FrameLag.maxTau (2*N k))
    (f : (k : ℕ) → Fin (N k) → ℝ) (raw : ∀ᶠ k in atTop, RawAt (M k) (H k) (N k) (C₀ k) (r k) (f k)) :
    ∃ K : ℕ → ℕ, CheapNat N K ∧ ∀ᶠ k in atTop, MatchedAt (M k) (H k) (N k) (K k) (f k) := by
  refine ⟨_,cheap_natBudget hN hC hr hτ,?_⟩
  filter_upwards [hN.eventually_gt_atTop 0,hC.pos,hr.pos,raw] with k hn hck hrk hraw
  exact matched_of_raw hn hck hrk hraw

/-- The actual affine tube returned on the signed and horizontally doubled
selected spectrum certifies `Tube` on the ORIGINAL finite word, with no
change of cutoff, lags, or ordinary derivative frequencies. -/
theorem tube_of_halfThin {N K B : ℕ} {s : Bool} {f : Fin N → ℝ} {Y : Finset (ℤ × UnitAddCircle)}
    (hn : 0<N) (hk : 0<K) (hb : 0<B) (hp : HalfPeak.PeakHost false Y N (extWord f) (1/(K:ℝ)/2))
    (thin : ∃ v b : ℝ, N ≤ B*(HalfPeak.tubeLags (HalfPeak.push s Y) (v:UnitAddCircle) b (1/(N:ℝ))).card) :
    InverseTubeLaw.Tube f (max (B:ℝ) (2*K)) := by
  obtain ⟨v,b,ht⟩ := thin
  have ⟨A,ω,hA,hw,htop⟩ := HalfPeak.pullback_peaks hp s v b (1/(N:ℝ))
  rw [← hA] at ht
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  have hK : (0:ℝ)<K := by exact_mod_cast hk
  have hB : (0:ℝ)<B := by exact_mod_cast hb
  let T := max (B:ℝ) (2*K)
  have hTB : (B:ℝ) ≤ T := le_max_left ..; have hTK : 2*(K:ℝ) ≤ T := le_max_right ..
  have h1 : 1 ≤ T := (show (1:ℝ)≤B by exact_mod_cast hb).trans hTB
  have hsz : 1/T ≤ (A.card:ℝ)/N := by
    apply (div_le_div_iff₀ (hB.trans_le hTB) hN).mpr
    rw [one_mul,mul_comm (A.card:ℝ)]
    exact (show (N:ℝ)≤(B:ℝ)*A.card by exact_mod_cast ht).trans (mul_le_mul_of_nonneg_right hTB (Nat.cast_nonneg _))
  have hwt : 1/(N:ℝ) ≤ T/N := div_le_div_of_nonneg_right h1 hN.le
  have hpeak : 1/T ≤ 1/(K:ℝ)/2 := by
    rw [div_div, mul_comm (K:ℝ)]; exact one_div_le_one_div_of_le (by positivity) hTK
  refine ⟨A,ω,_,_,hsz,fun k h => (hw k h).trans hwt,fun k h => hpeak.trans (htop k h)⟩

end
end Erdos773.MatchBudgetLaw
