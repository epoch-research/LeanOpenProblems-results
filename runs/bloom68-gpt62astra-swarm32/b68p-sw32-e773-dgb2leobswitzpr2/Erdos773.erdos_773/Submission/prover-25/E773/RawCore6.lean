import Submission.E773.Ensemble

/-! Indices and positive-frequency weights used between the physical lag detection
and the global rich-label extraction. `p` is the floor-plus-one packet base. -/

namespace E773.Raw6
open Finset
noncomputable section

abbrev Label := Ang × ℤ
def d (a : Ang) : ℕ := (D a).toNat
def u (a : Ang) : ℕ := (U a).toNat
def v (a : Ang) : ℕ := (V a).toNat
def pat (a : Ang) : ℕ := d a * u a * v a
def p (N : ℕ) (a : Ang) : ℕ := 8*N / (u a*v a) + 1
def mD (a : Ang) : ℕ := u a*v a
def mU (a : Ang) : ℕ := d a*v a
def mV (a : Ang) : ℕ := d a*u a
def q (N : ℕ) (a : Ang) : ℕ := p N a*pat a
def frac (q j : ℕ) : T := (((j:ℝ)/(q:ℝ):ℝ):T)

def trim (l J : ℕ) (a : Ang) : Prop :=
  (height l : ℤ) ≤ (J:ℤ)*U a ∧ (height l : ℤ) ≤ (J:ℤ)*V a
instance (l J : ℕ) (a : Ang) : Decidable (trim l J a) := inferInstanceAs (Decidable (_ ∧ _))

def lags (N : ℕ) (a : Ang) : Finset ℤ :=
  ((box (2*N)).filter (fun k => |D a*k| < (N:ℤ))).erase 0

def live {l : ℕ} (B : PrimeBand l) (J : ℕ) : Finset Label :=
  (B.angles ×ˢ box (2*bigN l)).filter fun r => trim l J r.1 ∧ r.2 ∈ lags (bigN l) r.1

lemma mem_live {l J : ℕ} {B : PrimeBand l} {a : Ang} {k : ℤ} :
    (a,k) ∈ live B J ↔ a∈B.angles ∧ trim l J a ∧ k∈lags (bigN l) a := by
  simp only [live, mem_filter, mem_product, and_assoc]
  constructor
  · rintro ⟨hA,hbox,htrim,hlag⟩; exact ⟨hA,htrim,hlag⟩
  · rintro ⟨hA,htrim,hlag⟩
    exact ⟨hA,(mem_filter.mp (mem_erase.mp hlag).2).1,htrim,hlag⟩

def weight {ι : Type*} (N : ℕ) (A : Finset ι) (r : Label) : ℝ :=
  (D r.1:ℝ) / ((N:ℝ)*A.card)

def amp (N : ℕ) (f : RF) (c : Ang → ℤ) (r : Label) (t : T) : ℝ :=
  ‖W N f (c r.1*r.2) t‖

def mass (N : ℕ) (zD zU zV : RF) (r : Label) : ℝ :=
  ∑ j ∈ range (q N r.1), amp N zD D r (D r.1 • frac (q N r.1) j) *
    amp N zU U r (U r.1 • frac (q N r.1) j) * amp N zV V r (V r.1 • frac (q N r.1) j)

def packetSq (P m : ℕ) (A : T → ℝ) (b : ℕ) : ℝ :=
  ∑ v ∈ range m, A (frac (P*m) (b+P*v))^2

def lowSq (P m : ℕ) (A : T → ℝ) (τ : ℝ) (b : ℕ) : ℝ :=
  ∑ v ∈ range m, if A (frac (P*m) (b+P*v)) < τ then A (frac (P*m) (b+P*v))^2 else 0

/-- A raw triple has *one* common phase; no existential choice per slot. -/
def rich (N : ℕ) (zD zU zV : RF) (η : ℝ) (r : Label) : Prop :=
  ∃ t : T, η ≤ amp N zD D r (D r.1 • t) ∧ η ≤ amp N zU U r (U r.1 • t) ∧
    η ≤ amp N zV V r (V r.1 • t)

/-- Exact flattening of the positive-lag measure, including its normalization. -/
theorem sum_weighted {l J : ℕ} (B : PrimeBand l) (F : Label → ℝ) :
    ∑ r ∈ live B J, weight (bigN l) B.angles r * F r =
      avg B.angles (fun a => if trim l J a then ((D a:ℝ)/(bigN l:ℝ))*
        ∑ k ∈ lags (bigN l) a, F (a,k) else 0) := by
  classical
  unfold live weight avg
  rw [sum_filter, sum_product, sum_div]
  refine sum_congr rfl fun a ha => ?_
  by_cases h : trim l J a
  · simp only [h, true_and, if_true]
    rw [sum_ite_mem]
    have hs : lags (bigN l) a ⊆ box (2*bigN l) := fun k hk =>
      (mem_filter.mp (mem_erase.mp hk).2).1
    rw [inter_eq_right.mpr hs, ← mul_sum]
    ring
  · simp [h]

end
end E773.Raw6
