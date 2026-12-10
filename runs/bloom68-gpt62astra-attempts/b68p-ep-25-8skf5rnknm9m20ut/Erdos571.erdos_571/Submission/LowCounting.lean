import Submission.LCFrame
import Submission.LCSelection

/-! Low-path counting for a two-capped subdivision of a simple indexed parent. -/
namespace E571
open Finset SimpleGraph Function

namespace LC

/-- First select one position coloring. Then take a largest fiber of the
ordered pair of caps, and thin that fiber by conflicts. -/
private theorem extract {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (good : ∀ i, Finset (Seq V i)) (m F : ℕ)
    (hf : ∀ i, 0 < i → i ≤ m+1 → ∀ x y, (fiber (good i) x y).card ≤ F) :
    ∃ U : Finset (Seq V (m+3)), Nonempty (Frame G U) ∧ (tame G good m).card ≤
      ((m+4)^(m+4) * (F + m*(F*F))) * (Fintype.card V)^2 * U.card := by
  classical
  let T := tame G good m
  obtain ⟨c, hc⟩ := position_coloring (n := m+4) T (fun _ hp ↦ (mem_tame.mp hp).1.1)
  let A := T.filter fun p ↦ ∀ i, c (p i) = i
  let ends (p : Seq V (m+3)) := (p 0, p (.last (m+3)))
  let B (w : V × V) := A.filter fun p ↦ ends p = w
  obtain ⟨w, _, best⟩ := univ.exists_max_image (fun w ↦ (B w).card) univ_nonempty
  have ha : A.card ≤ (B w).card * (Fintype.card V)^2 := by
    have h := card_le_mul_card_image_of_maps_to (s := A) (t := univ) (f := ends)
      (fun _ _ ↦ mem_univ _) (B w).card best
    simpa only [card_univ, Fintype.card_prod, pow_two] using h
  have hBT : B w ⊆ fiber T w.1 w.2 := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact HE.mem_fib.mpr ⟨(mem_filter.mp hp).1, congrArg Prod.fst he, congrArg Prod.snd he⟩
  obtain ⟨U, hU, hsize, hcomp⟩ := thin (B w) Clash clash_refl clash_symm _
    (fun p _ ↦ clash_degree hBT hf p)
  have hp {p} (h : p ∈ U) := HE.mem_fib.mp (hBT (hU h))
  refine ⟨U, ⟨⟨w.1, w.2, c, fun _ h ↦ (mem_tame.mp (hp h).1).1,
    fun _ h ↦ (hp h).2.1, fun _ h ↦ (hp h).2.2,
    fun _ h ↦ (mem_filter.mp (mem_filter.mp (hU h)).1).2, hcomp⟩⟩, ?_⟩
  calc T.card ≤ (m+4)^(m+4) * A.card := hc
       _ ≤ (m+4)^(m+4) * ((B w).card * (Fintype.card V)^2) := Nat.mul_le_mul_left _ ha
       _ ≤ (m+4)^(m+4) * ((U.card * (F + m*(F*F))) * (Fintype.card V)^2) :=
         Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsize)
       _ = _ := by ac_rfl

end LC

/-- The low counting bound, with simplicity of the indexed parent imposed
before its ordinary extremal estimate. -/
theorem lowCounting (P : Pat) (m K F : ℕ) (β : ℝ) (hβ : 0 ≤ β) (_hβ' : β < 1)
    (hP : Injective fun e : Fin P.e ↦ (P.left e, P.right e)) (hup : Upper P β) :
    ∃ C : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      0 < d → (∀ v, G.degree v ≤ K*d) → ¬ Route P m G →
      ∀ good : ∀ i, Finset (Seq V i), (∀ i, 0 < i → i ≤ m+1 → ∀ x y, (fiber (good i) x y).card ≤ F) →
      ((tame G good m).card : ℝ) ≤ C * (Fintype.card V : ℝ)^2 * (d : ℝ)^(1+β) := by
  classical
  obtain ⟨Q, upper⟩ := hup
  let B := (m+4)^(m+4) * (F + m*(F*F))
  let J : ℕ := ⌈((2*K : ℕ) : ℝ)^(1+β)⌉₊
  refine ⟨B*Q*J, ?_⟩
  intro V _ G _ d _ hdeg hnr good hf
  by_cases hn : (tame G good m).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨p, _⟩ := hn
  let _ : Nonempty V := ⟨p 0⟩
  obtain ⟨U, ⟨D⟩, hcount⟩ := LC.extract G good m F hf
  have hu := D.bound hP (by linarith : 0 ≤ 1+β) hdeg hnr upper
  have hU : (U.card : ℝ) ≤ Q * (J : ℝ) * (d : ℝ)^(1+β) := calc
    _ ≤ Q * ((2*K*d : ℕ) : ℝ)^(1+β) := hu
    _ = Q * (((2*K : ℕ) : ℝ)^(1+β) * (d : ℝ)^(1+β)) := by
      rw [Nat.cast_mul (2*K) d, Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      exact Nat.le_ceil _
  calc ((tame G good m).card : ℝ) ≤ (B : ℝ) * (Fintype.card V : ℝ)^2 * (U.card : ℝ) := by
         exact_mod_cast hcount
       _ ≤ (B : ℝ) * (Fintype.card V : ℝ)^2 * (Q * (J : ℝ) * (d : ℝ)^(1+β)) :=
         mul_le_mul_of_nonneg_left hU (by positivity)
       _ = _ := by push_cast; ring

end E571
