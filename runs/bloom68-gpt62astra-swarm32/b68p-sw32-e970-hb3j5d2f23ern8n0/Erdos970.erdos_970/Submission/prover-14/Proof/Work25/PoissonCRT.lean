import Submission.Proof.Work25.PoissonBox
import Submission.Proof.AbelOne
import Submission.Proof.CRTPhase2

/-!
# Fourier modes in an aligned two-marker box

For a common congruence label `a` (usually `a = -A` at signed origin `A`),
split the *actual* mode on `d*p*q` into the additive inverse kernel at the
reduced conductor and the real phase. Partial summation may be applied either
to the real phase and the Schwartz weight together, or just to the weight.
-/
namespace Erdos970.Work25
open AbelOne Finset CRTPhase2
open scoped BigOperators FourierTransform SchwartzMap
noncomputable section

/-- Modular part of the character, with its dependence on the common label.
The modulus `1` needs no case distinction. -/
def zKernel (v d : ℕ) [NeZero v] [NeZero d] (a u h : ℤ) (p q : ℕ) : ℂ :=
  let c := h * delta v a u
  let M := CRTPhase2.conductor (v*d) c
  ZMod.stdAddChar ((reducedNum (v*d) c : ZMod M) * (p : ZMod M)⁻¹ * (q : ZMod M)⁻¹)

/-- The real phase (without the Fourier amplitude), with signed numerator `u`. -/
def rKernel (v d : ℕ) (u h : ℤ) (p q : ℕ) : ℂ :=
  (Real.fourierChar ((h:ℝ)*u/((v:ℝ)*d*p*q)) : ℂ)

/-- Physical dyad mode on the congruence class of the common residue `a`. -/
def pqMode (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (d : ℕ) (a h : ℤ) (p q : ℕ) : ℂ :=
  rowMode ψ (X/((d:ℝ)*p*q)) ((a:ℝ)/((d:ℝ)*p*q)) h

/-- CRT and Poisson phase use the same Fourier convention, including negative h and a. -/
lemma rowMode_phase_split (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) {v d p q : ℕ}
    [NeZero v] [NeZero d] [NeZero p] [NeZero q] {a u h : ℤ}
    (hc : (p*q).Coprime (v*d)) (hdv : ((p*q:ℕ):ℤ) ∣ (v:ℤ)*a-u) :
    pqMode ψ X d a h p q = zKernel v d a u h p q *
      (((X/((d:ℝ)*p*q)) • ψ ((h:ℝ)*(X/((d:ℝ)*p*q)))) * rKernel v d u h p q) := by
  have he := phase_split_fourierChar (h:=h) hc (Int.ModEq.refl a) hdv
  rw [pqMode, rowMode_eq_fourierChar, ← mul_div_assoc (h:ℝ) (a:ℝ)]
  change _ * _ = _ * (_ * _)
  dsimp only [zKernel, rKernel]
  dsimp only at he
  rw [he]; ring

/-- A proof of the two exact alignment facts on the dyad. Both are usually supplied
by local marker primality, reducedness, and the sieving condition `p,q ∤ d`. -/
def PairAligned (s t : Finset ℕ) (v d : ℕ) (a u : ℤ) : Prop :=
  ∀ p ∈ s, ∀ q ∈ t, (p*q).Coprime (v*d) ∧ ((p*q:ℕ):ℤ) ∣ (v:ℤ)*a-u

private lemma bilinear_congr_on {s t : Finset ℕ} {B : ℝ} {K J : ℕ → ℕ → ℂ}
    (hB : BilinearBound s t K B) (he : ∀ p ∈ s, ∀ q ∈ t, J p q = K p q) :
    BilinearBound s t J B := by
  intro α β hα hβ
  rw [sum_congr rfl (fun p hp ↦ sum_congr rfl (fun q hq ↦ congrArg _ (he p hp q hq)))]
  apply hB _ _ hα hβ

private lemma ne_of_dyad {P : ℝ} (hP : 0<P) {s : Finset ℕ} (hs : s ⊆ dyadic P) {p}
    (hp : p∈s) : NeZero p := by
  have h := ((mem_dyadic hP.le).mp (hs hp)).1
  refine ⟨fun he ↦ ?_⟩
  subst p; simpa using hP.trans_le h

/-- A pure modular bilinear estimate implies the corresponding bound for the actual
Fourier row term. The real phase is included in the smooth amplitude in this case. -/
theorem pqMode_of_modular {s t : Finset ℕ} {v d : ℕ} [NeZero v] [NeZero d] {a u h : ℤ}
    {P Q B : ℝ} (hP : 0<P) (hQ : 0<Q) (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q)
    (hAlign : PairAligned s t v d a u) (hB : BilinearBound s t (zKernel v d a u h) B)
    (ψ : 𝓢(ℝ, ℂ)) (hh : h ≠ 0) (X : ℝ) :
    BilinearBound s t (pqMode ψ X d a h)
      (B * (16 * amplitudeConstant ψ * (1 + |(h:ℝ)*u/((v:ℝ)*d*P*Q)|)^2 / |(h:ℝ)|)) := by
  refine bilinear_congr_on (hB.poisson_twist_real hP hQ hs ht ψ (by exact_mod_cast hh) X d u v) ?_
  intro p hp q hq
  let _ := ne_of_dyad hP hs hp
  let _ := ne_of_dyad hQ ht hq
  exact rowMode_phase_split _ _ (hAlign _ hp _ hq).1 (hAlign _ hp _ hq).2

/-- If cancellation was proved for the product of the modular and real phases, the
variation of the real twist need not be paid. -/
theorem pqMode_of_oscillation {s t : Finset ℕ} {v d : ℕ} [NeZero v] [NeZero d] {a u h : ℤ}
    {P Q B : ℝ} (hP : 0<P) (hQ : 0<Q) (hs : s ⊆ dyadic P) (ht : t ⊆ dyadic Q)
    (hAlign : PairAligned s t v d a u)
    (hB : BilinearBound s t (fun p q ↦ zKernel v d a u h p q * rKernel v d u h p q) B)
    (ψ : 𝓢(ℝ, ℂ)) (hh : h ≠ 0) (X : ℝ) :
    BilinearBound s t (pqMode ψ X d a h) (B * ((5/2) * amplitudeConstant ψ / |(h:ℝ)|)) := by
  refine bilinear_congr_on (hB.poisson_real hP hQ hs ht ψ (by exact_mod_cast hh) X d) ?_
  intro p hp q hq
  let _ := ne_of_dyad hP hs hp
  let _ := ne_of_dyad hQ ht hq
  rw [rowMode_phase_split _ _ (hAlign _ hp _ hq).1 (hAlign _ hp _ hq).2]
  ring

end
end Erdos970.Work25
