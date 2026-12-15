import Submission.Mix
import Submission.Segment
import Submission.WingDef

/-!
# Scattering for a six-letter block

On a proper interval, refresh the center at a key that is read just once.
For the full interval, split the code into three independent superletters
and use the twist estimate.
-/

namespace EP713
open Finset
open scoped Classical BigOperators
variable {X C : Type} [Fintype X] [Nonempty X] [Fintype C] [Nonempty C]
    {k : ℕ} [NeZero k] {δ : ℝ}

omit [Nonempty X] in
/-- The first coordinate of a uniformly sampled product is uniform. -/
private lemma mix2_marginal {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [Nonempty J] (P : I → Equiv.Perm X) (e : D ≃ I × J)
    (h : Mix2 (fun z => P (e z).1) δ) : Mix2 P δ := by
  intro f h₀ h₁
  let g (i : I) := 𝔼 x, 𝔼 y, f x y (P i x) (P i y)
  refine le_trans (le_of_eq ?_) (h f h₀ h₁)
  change (𝔼 i, g i) = 𝔼 z, g (e z).1
  calc
    _ = 𝔼 t : I × J, g t.1 := by
      rw [← univ_product_univ, expect_product]
      simp only [Fintype.expect_const]
    _ = _ := (Fintype.expect_equiv e _ _ fun _ => rfl).symm

/-- Exchanging a single center with an extra independent sample is an involution. -/
private def exchangeCenter (u : Fin 3) (v : Fin k) : Equiv.Perm (Codes k C × C) :=
  let s (z : Codes k C × C) :=
    (Function.update z.1 u (Function.update (z.1 u) v z.2), z.1 u v)
  have hs : Function.Involutive s := by
    rintro ⟨a, c⟩
    simp only [s, Function.update_self, Function.update_idem, Function.update_eq_self]
  ⟨s, s, hs, hs⟩

private lemma run_part_mix2 {F : C → Equiv.Perm X} (h : Mix2 F δ) (he : k%2 = 0)
    (i j : ℕ) (hlt : i < j) (hle : j ≤ 6*k) (hp : j-i < 6*k) :
    Mix2 (fun a : Codes k C => run F j a * (run F i a)⁻¹) δ := by
  obtain ⟨u, v, p, hu⟩ := run_single F he i j hlt hle hp
  have hproj : Mix2 (project F p) δ := by
    change Mix2 (fun c => project F p c) δ
    by_cases hpar : p % 2 = 0
    · simpa only [project, if_pos hpar] using h
    · simpa only [project, if_neg hpar] using h.inv
  refine mix2_marginal _ (exchangeCenter (C := C) u v) ?_
  refine Mix2.fst (fun (a : Codes k C) c =>
    let b := Function.update a u (Function.update (a u) v c)
    run F j b * (run F i b)⁻¹) ?_
  intro a
  obtain ⟨x, y, hc⟩ := hu a
  simpa only [hc] using hproj.lr x y

private def codesThree (k : ℕ) (C : Type) : Codes k C ≃ Three (Fin k → C) where
  toFun a := (a 0, a 1, a 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- In the complete word, the two occurrences of the first superletter
are separated by a one-point mixer on the remaining two superletters. -/
private lemma run_full_mix {F : C → Equiv.Perm X} (he : k%2 = 0)
    (hs : Mix2 (SuperMap (k := k) F) δ) : Mix (run (k := k) F (6*k)) (2*δ) := by
  let P := SuperMap (k := k) F
  let W (z : (Fin k → C) × (Fin k → C)) := P z.2 * (P z.1)⁻¹
  let V (z : (Fin k → C) × (Fin k → C)) := (P z.2)⁻¹ * P z.1
  have hw : Mix W δ := by
    refine Mix.fst (fun q r => P r * (P q)⁻¹) fun q => ?_
    simpa only [one_mul] using hs.one.lr 1 (P q)⁻¹
  have hr : run (k := k) F (6*k) = fun a =>
      V (a 1, a 2) * (P (a 0))⁻¹ * W (a 1, a 2) * P (a 0) := by
    funext a
    rw [run_full F he]
    simp only [V, W, P, mul_assoc]
  rw [hr, two_mul]
  exact (hs.twist hw V).equiv (codesThree k C)

theorem run_scatter {F : C → Equiv.Perm X} (h : Mix2 F δ) (hd : 0 ≤ δ) (he : k%2 = 0) :
    Scatter (run (k:=k) F) (6*k) (2*δ) := by
  have hk := NeZero.pos k
  have hs : Mix2 (SuperMap (k := k) F) δ := by
    refine mix2_marginal _ (codesThree k C) ?_
    change Mix2 (fun a : Codes k C => SuperMap F (a 0)) δ
    simpa only [run_first, run, inv_one, mul_one] using
      run_part_mix2 h he 0 k hk (by omega) (by omega)
  refine ⟨fun _ => rfl, run_full_mix he hs, ?_⟩
  intro i j hlt hle hp
  exact (run_part_mix2 h he i j hlt hle hp).mono (by linarith)

/-- Reversing the three rows exchanges the outer superletters and inverts the word. -/
theorem run_symmetry {X C : Type} [Fintype X] [Nonempty X] [Fintype C] [Nonempty C]
    {k : ℕ} [NeZero k] (F : C → Equiv.Perm X) (he : k%2=0) :
    ∃ e : Equiv.Perm (Codes k C), ∀ i, run F (6*k) (e i) = (run F (6*k) i)⁻¹ := by
  let e : Equiv.Perm (Codes k C) := Fin.revPerm.arrowCongr (Equiv.refl _)
  refine ⟨e, fun i => ?_⟩
  have h0 : e i 0 = i 2 := rfl
  have h1 : e i 1 = i 1 := rfl
  have h2 : e i 2 = i 0 := rfl
  rw [run_full F he, run_full F he]
  simp only [h0, h1, h2, mul_inv_rev, inv_inv, mul_assoc]

end EP713
