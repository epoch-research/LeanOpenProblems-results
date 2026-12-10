import Submission.Compiler713.Excellent
import Submission.Compiler713.MacroCover

/-! # Unconditional macroscopic robustness in bounded-degree bare-compiler-free graphs -/
open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Macro

/-- The intersection on the right may use the client's own `DecidableEq`.
This matters, for example, when the host is `Fin n`. -/
theorem codeg_eq_inter {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h p : V) : codeg G h p = (G.neighborFinset h ∩ G.neighborFinset p).card := by
  apply congrArg Finset.card
  ext w
  simp [common]

end Compiler713.Macro
namespace Compiler713.Bare
noncomputable section
universe v

/-- `integer_tail` for the exact *strict* tail used in the pin counts. -/
theorem integer_pinned_tail {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : S.Free G) {M R Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (hM : 0<M) (hR : 20000*M^8 ≤ R+1) :
    M * Pinned.tail G R ≤ (4*Δ+14*M) * (∑ v, G.degree v) := by
  classical
  have h := integer_tail G free hΔ hM hR
  have e : Pinned.highPairs G R = (univ : Finset (V×V)).filter
      (fun z => z.1 ≠ z.2 ∧ R+1 ≤ Compiler713.co G z) := by
    ext z
    simp only [Pinned.highPairs, mem_filter, mem_univ, true_and, Nat.succ_le_iff]
    rfl
  unfold Pinned.tail
  rw [e]
  exact h

/-- The UI input in the pinned-path and macro-cover theorems follows from
bare-template freeness. Constants `R,N` are independent of the host. -/
theorem pinned_tail_uniform (D δ : ℝ) (hD : 0<D) (hd : 0<δ) :
    ∃ R N : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      S.Free G → N ≤ Fintype.card V → (∀ v, (G.degree v:ℝ) ≤ D * Real.sqrt (Fintype.card V)) →
      (Pinned.tail G R : ℝ) ≤ δ*(Fintype.card V:ℝ)^2 := by
  let M := ⌈8*D^2/δ⌉₊+1
  have hM : 0<M := by dsimp [M]; omega
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have coef : 8*D^2 ≤ (M:ℝ)*δ := (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))
  let R := 20000*M^8
  use R, ⌈(28*D/δ)^2⌉₊
  intro V _ G _ free hn cap
  let n := Fintype.card V
  let x := Real.sqrt n
  let Δ := ⌊D*x⌋₊
  have hx0 : 0≤x := Real.sqrt_nonneg _
  have hx2 : x^2 = n := Real.sq_sqrt (by positivity)
  have scale : 28*D ≤ δ*x := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))
  have hΔ (v : V) : G.degree v ≤ Δ := Nat.le_floor (cap v)
  have Δle : (Δ:ℝ) ≤ D*x := Nat.floor_le (mul_nonneg hD.le hx0)
  have vol : ∑ v, G.degree v ≤ n*Δ := by
    simpa [n] using (univ : Finset V).sum_le_card_nsmul (fun v : V => G.degree v) Δ (fun v _ => hΔ v)
  have H := (integer_pinned_tail G free hΔ hM (Nat.le_succ R)).trans (Nat.mul_le_mul_left _ vol)
  have H' : (M:ℝ) * (Pinned.tail G R:ℝ) ≤ (4*(Δ:ℝ)+14*M)*(n*Δ) := by exact_mod_cast H
  apply le_of_mul_le_mul_left (a := (M:ℝ)) _ hM'
  calc (M:ℝ) * (Pinned.tail G R:ℝ) ≤ (4*(Δ:ℝ)+14*M)*(n*Δ) := H'
       _ ≤ (4*(D*x)+14*M)*(n*(D*x)) := by gcongr
       _ = (4*D^2)*(n*x^2)+(14*D)*((M:ℝ)*n*x) := by ring
       _ ≤ ((M:ℝ)*δ/2)*(n*x^2)+(δ*x/2)*((M:ℝ)*n*x) := by
         gcongr <;> linarith only [coef,scale]
       _ = (M:ℝ)*(δ*(n:ℝ)^2) := by rw [←hx2]; ring

/-- For every targeted error and macro-codegree threshold, every sufficiently
large `S`-free host has an exceptional vertex set of at most `ε n`. This
statement itself assumes neither UI nor sparse nonexcellent pairs. -/
theorem macro_cover_uniform (u K : ℕ) (γ ε D : ℝ) (hg : 0<γ) (he : 0<ε) (hD : 0<D) :
    ∃ N : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      S.Free G → N ≤ Fintype.card V → (∀ v, (G.degree v:ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
      ∃ Z : Finset V, (Z.card:ℝ) ≤ ε*Fintype.card V ∧
        ∀ h p, h ∉ Z → p ∉ Z → h ≠ p → γ*Real.sqrt (Fintype.card V) ≤ Macro.codeg G h p → Robust G u K h p := by
  obtain ⟨δ,hd,H⟩ := Macro.small_cover_of_tail.{v} u K γ ε D hg he hD
  obtain ⟨R,N₁,h₁⟩ := pinned_tail_uniform.{v} D δ hD hd
  obtain ⟨N₂,h₂⟩ := H R
  refine ⟨max N₁ N₂,?_⟩
  intro V _ G _ free hn hΔ
  exact h₂ G ((le_max_right ..).trans hn) hΔ (h₁ G free ((le_max_left ..).trans hn) hΔ)

end
end Compiler713.Bare
