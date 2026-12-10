import Submission.Proof.ClassSmooth126Window
import Submission.Proof.Supply126Readout

/-! # Physical row test for Extraction (4)

Use the actual installed digits (also outside the physical interval on the
support of the majorant). No positivity of mixed terms or extra private sites
on the enlarged support is assumed. The remaining sharp-count and mass tests
are those of `Supply126.raw_gain`, not hypotheses on a Fourier remainder.
-/
namespace Erdos970.Research.ClassSmooth126
open Finset Real Supply126
noncomputable section

def score (J : Finset ℕ) (r : (a : ℕ) → ZMod a) (x : ℤ) : ℝ :=
  ∑ j ∈ J, Xterm (fun a => (x:ZMod a)=r a) j

def energy (N b k p : ℕ) (J : Finset ℕ) (r : (a : ℕ) → ZMod a) : ℝ :=
  ∑ x ∈ sites N b k, weight N b k x * (if (x:ZMod p)=r p then (score J r x)^2 else 0)

/-- Finite surplus from genuine sites. `G=phiMass J`, `t=N/p`, `L=log N`.
The small numerical test `k/L³ ≤ ℓ/log t` is sufficient with no endpoint
correction, even when `N` is not a multiple of `p`. -/
theorem raw_surplus {N p : ℕ} (k : ℕ) (E : Finset ℤ) (J : Finset ℕ) (r : (a : ℕ) → ZMod a)
    (sf : ∀ j ∈ J, Squarefree j) (hE : ∀ x ∈ E, 0 ≤ x ∧ x < N)
    (hr : ∀ x ∈ E, (x:ZMod p)=r p)
    (avoid : ∀ x ∈ E, ∀ j ∈ J, ∀ a ∈ j.primeFactors, (x:ZMod a) ≠ r a)
    {K ℓ : ℝ} (hK : 0≤K) (hℓ : 0≤ℓ) (hN : 0<N) (hL : 1 ≤ log N) :
    let L := log N; let t := (N:ℝ)/p; let G := phiMass J
    1 < t → log t/2+(K+2)*ℓ ≤ G → G ≤ log t →
    2*t/log t-K*ℓ*t/(log t)^2 ≤ E.card → (k:ℝ)/L^3 ≤ ℓ/log t →
    t*ℓ ≤ energy N (radius N L) k p J r - (width N (radius N L) k : ℝ)/p * G := by
  dsimp only; intro ht lo hi rich budget
  let b := radius N (log N)
  have counted := private_test N b k E (score J r) (phiMass J) hE
    (fun x hx => score_at_private sf (avoid x hx)) (r p) hr
  have im := (window_scale k hN hL).2.1.trans (add_le_add_right budget 1)
  have h := raw_gain ht hℓ hK lo hi rich im counted
  change _ ≤ energy N b k p J r - ((width N b k:ℝ)/N)*((N:ℝ)/p)*phiMass J at h
  rwa [div_mul_div_cancel₀ (by exact_mod_cast hN.ne' : (N:ℝ)≠0)] at h

/-- Evaluate a real class-test expansion against the one physical window.
No restriction on shared primes, signs, repeats, or the number of moduli. -/
theorem energy_classes {ι : Type*} (I : Finset ι) (s : ι → ℕ) (a : (i : ι) → ZMod (s i))
    (c : ι → ℝ) (N b k p : ℕ) (J : Finset ℕ) (r : (v : ℕ) → ZMod v)
    (expand : ∀ x ∈ sites N b k, (if (x:ZMod p)=r p then score J r x ^ 2 else 0) =
      ∑ i ∈ I, c i * (if (x:ZMod (s i))=a i then 1 else 0)) :
    energy N b k p J r = ∑ i ∈ I, c i * cell N b k (a i) := by
  unfold energy
  calc _ = ∑ x ∈ sites N b k, weight N b k x * (∑ i ∈ I, c i * (if (x:ZMod (s i))=a i then 1 else 0)) :=
             sum_congr rfl fun x hx => congrArg _ (expand x hx)
       _ = _ := by simp only [cell,mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

end
end Erdos970.Research.ClassSmooth126
