import Submission.Root
import Submission.GCore4
import Submission.GCheck4

/-! Assemble coordinates and expose the points of the 168-site polygon. -/
namespace G4
open E97Cert

theorem realize : ∃ x y u v : Site → ℝ,
    (∀ i j : Site, i ≠ j → u i * x j + v i * y j < u i * x i + v i * y i) ∧
    (∀ i, Function.Injective (edge i)) ∧
    ∀ (i : Site) (k : Fin 4), (x i - x (edge i k))^2 + (y i - y (edge i k))^2 = 4 := by
  obtain ⟨t, hbox, hroot⟩ := root_exists
  let x (i : Site) := lin (X i) t
  let y₀ (i : Site) := lin (Y i) t
  let s : ℝ := Real.sqrt 3
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s^2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨x, fun i ↦ s * y₀ i, fun i ↦ s * (NX i : ℝ), fun i ↦ (NY i : ℝ), ?_, ?_, ?_⟩
  · intro i j hij
    have h := strictSupport (x:=x) (y:=y₀)
      (fun q ↦ nearLin hbox (X q) (CX q) (check q).1 (check q).2.2.1)
      (fun q ↦ nearLin hbox (Y q) (CY q) (check q).2.1 (check q).2.2.2.1)
      i j ((check i).2.2.2.2.1 j hij)
    linarith only [mul_lt_mul_of_pos_left h hs]
  · intro i k l hkl; exact (check i).2.2.2.2.2.1 k l hkl
  · intro i k
    obtain ⟨hlin, ha, hb, hc⟩ := (check i).2.2.2.2.2.2 k
    let r := rwid i k
    have hx : 2*(x i-x (edge i k)) = (Aa i k:ℝ)*lin (H r) t + (Bb i k:ℝ)*lin (L r) t :=
      linCombo _ _ _ _ _ _ _ (fun j ↦ (hlin j).1)
    have hy : 2*(y₀ i-y₀ (edge i k)) = (Cc i k:ℝ)*lin (H r) t + (Dd i k:ℝ)*lin (L r) t :=
      linCombo _ _ _ _ _ _ _ (fun j ↦ (hlin j).2)
    have hd := rotateForm _ _ _ _ _ _ _ _ hx hy ha hb hc (hroot r)
    simpa only [← mul_sub, mul_pow, hs2] using hd
end G4
