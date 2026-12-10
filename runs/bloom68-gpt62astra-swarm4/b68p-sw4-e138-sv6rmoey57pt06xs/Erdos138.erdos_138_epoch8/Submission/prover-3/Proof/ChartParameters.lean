import Submission.Proof.ChartOrbit

/-! Parameter order: choose the detector for the prescribed dimension and
outside test first. Only then clear its return denominators and amplify. -/
namespace Erdos138.Bootstrap
open Finset GuideDetector

/-- A fixed grid and all of its constants, before `k,R,L` are chosen. -/
structure ChartParameters (m : ℕ) (ε ξ : ℝ) where
  B : ℕ
  Q : ℕ
  D : ℕ
  Λ : ℕ
  M : ℕ
  hB : 0 < B
  hQ : 0 < Q
  hD : 0 < D
  hΛ : 0 < Λ
  hM : 0 < M
  divΛ : ∀ q : ℕ, 0 < q → q ≤ Q → q ∣ Λ
  span : (D:ℝ)/M ≤ ξ
  H : Box (chartDim m) B → Fin 2
  detect : ∀ x θ : TorusN (chartDim m), ∀ z ω : Fin (m-1) → ℝ, ∀ k : ℕ,
    ε*(k:ℝ) ≤ ((outsideSlots ξ z ω k).card:ℝ) →
    (∀ c : Fin 2, ε*(k:ℝ) ≤ 8*(((outsideSlots ξ z ω k).filter
      (fun j ↦ gridColor hB H (x+j • θ)=c)).card:ℝ)) ∨
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ (k:ℝ)*‖q • θ‖ ≤ (D:ℝ)

/-- No bound involving the eventual radix or the eventual row length enters
this construction. `Q!` is used instead of an lcm, since only divisibility matters. -/
theorem chart_parameters (m : ℕ) (hm : 2 ≤ m) (ε ξ : ℝ) (hε : 0 < ε) (hξ : 0 < ξ) :
    Nonempty (ChartParameters m ε ξ) := by
  obtain ⟨B,_,hB,H,hh⟩ := relative_seam_detector (n:=chartDim m) (r:=m-1)
    (by dsimp [chartDim]; omega) ε hε ξ 1
  let Q := B^(chartDim m)
  let D := 2*⌈1/ε⌉₊*Q
  have hQ : 0 < Q := pow_pos hB _
  have hceil : 0 < ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt ((D:ℝ)/ξ)
  have hMp : 0 < (M:ℝ) := ((div_pos (by exact_mod_cast hD) hξ).trans hM)
  refine ⟨⟨B,Q,D,Q.factorial,M,hB,hQ,hD,Nat.factorial_pos _,Nat.cast_pos.mp hMp,
    fun _ hp hl ↦ Nat.dvd_factorial hp hl,?_,H,hh⟩⟩
  exact (div_le_iff₀ hMp).mpr (by simpa [mul_comm] using ((div_lt_iff₀ hξ).mp hM).le)

end Erdos138.Bootstrap
