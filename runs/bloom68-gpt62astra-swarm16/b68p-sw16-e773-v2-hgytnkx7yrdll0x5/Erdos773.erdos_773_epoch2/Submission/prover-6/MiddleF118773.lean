import Submission.MiddleChart773
import Submission.TriCRT773

/-! # Optional actual invocation of the bounded-word f118 theorem
Everything is sampled on the original `(m,n,a)` law. The first moment and the
three unconditional tails are premises, not outputs of the chart change. -/
namespace Erdos773.MiddleInput
open Finset TriCRT
noncomputable section

/-- The genuine half frame. Distinct odd primes are handled by `good_of_oddPrimes`. -/
def halfFrame (x : Triple) (hx : Good x) : PrimitiveFrame :=
  ⟨u x,v x,hx.primitive.1,hx.primitive.2.1,hx.primitive.2.2.1,hx.primitive.2.2.2⟩

/-- Total family for the `I → PrimitiveFrame` input of f253. Off the good
support the arbitrary default `(2,1)` has no mass and is never used. -/
def originalFrame (x : Triple) : PrimitiveFrame := by
  classical
  exact if hx : Good x then halfFrame x hx else
    ⟨2,1,isCoprime_one_right,⟨2,by decide⟩,by decide,by decide⟩

theorem originalFrame_coords {x : Triple} (hx : Good x) :
    (originalFrame x).m = u x ∧ (originalFrame x).n = v x := by
  simp [originalFrame,hx,halfFrame]

/-- Retract f253's result to the original labels. No choice of a new row set,
independent signs, or separately rounded frequencies. The returned `s` is the
actual common bin and `j` is one and the same branch for slots two and three.
Here `W` is the physical window; `N` is the Fourier normalization. -/
theorem bounded_original_f118 (rows : Finset Triple) (F : Triple → PrimitiveFrame) (p : Triple → ℝ)
    {W : ℕ} (N : ℕ) [NeZero N] (f g h : BoundedWord W) (D K A r ρ : ℝ)
    (hpar : ∀ x ∈ rows, m x % 2 = n x % 2)
    (hchart : ∀ x ∈ rows, (F x).m = u x ∧ (F x).n = v x)
    (hW : (W:ℝ) ≤ K*N) (hK : 1 ≤ K) (hD : 0 ≤ D) (hN : (K*D)^2 ≤ N)
    (hd : ∀ x ∈ rows, ∀ d ∈ ({(F x).row.a,(F x).row.b,(F x).row.c}:Finset ℕ),
      D ≤ K*d ∧ (d:ℝ) ≤ K*D)
    (hA : (27*K^4)^3 ≤ A) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hR : 10*A ≤ r*ρ)
    (hp : ∀ x ∈ rows, 0 ≤ p x) (hsub : ∑ x ∈ rows, p x ≤ 1)
    (hcount : ρ ≤ ∑ x ∈ rows, p x*‖(F x).flatCount N D (a x) f g h‖)
    (tails : let X := fun x => (F x).data N K (a x) f g h
      let τ := 1/r^160; let E := A*(τ+1/r^140)
      ∀ s : (x : Triple) → ZMod (X x).B,
        (∑ x ∈ rows, p x*((X x).T₁ τ (s x))^2) ≤ E ∧ (∑ x ∈ rows, p x*((X x).T₂ τ (s x))^2) ≤ E ∧
        (∑ x ∈ rows, p x*((X x).T₃ τ (s x))^2) ≤ E) :
    ∃ R ⊆ rows, 1/r^3 ≤ (∑ x ∈ R, p x) ∧ (∀ x ∈ R, ρ/2 ≤ ‖(F x).flatCount N D (a x) f g h‖) ∧
    ∃ (s : (x : Triple) → ZMod ((F x).row.B₀ (K*N))) (j : (x : Triple) → ZMod (F x).row.Q),
      Raw R W N g.val h.val (1/r^160) (fun x => (F x).row.freq (grid (s x)) (j x)) := by
  classical
  obtain ⟨s,R,hRsub,hm,hits⟩ := bounded_frame_f118 rows F a p N f g h D K A r ρ
    hW hK hD hN hd hA hρ hρ' hR hp hsub hcount tails
  let j (x : Triple) : ZMod (F x).row.Q := if hx : x ∈ R then (hits x hx).2.choose else 0
  refine ⟨R,hRsub,hm,fun x hx => (hits x hx).1,s,j,?_⟩
  intro x hx
  obtain ⟨hm,hn⟩ := hchart x (hRsub hx)
  obtain ⟨_,h₂,h₃,_,_⟩ := chart_minors (hpar x (hRsub hx))
  have he₂ : d₂ (F x).m (F x).n = eMinus (m x) (n x) := by rw [hm,hn]; exact h₂
  have he₃ : d₃ (F x).m (F x).n = ePlus (m x) (n x) := by rw [hm,hn]; exact h₃
  simpa only [j,dif_pos hx,lagMinus,lagPlus,he₂,he₃,Int.cast_neg] using (hits x hx).2.choose_spec.2

end
end Erdos773.MiddleInput
