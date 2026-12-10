import Submission.Proof.GuideDetectorCount
import Submission.Proof.GuideDetectorGrid
import Submission.Proof.GuideDetectorStrands

/-!
# Uniform finite binary detector for straight rows on a torus

`torus_detector` is unconditional. One fixed half-open grid coloring works for
every start, step and length, with absolute fraction `1/8`. The alternative
uses the actual sup norm on `(UnitAddCircle)^n`. Both constants are `B^n`.
-/

namespace Erdos138.GuideDetector

open Finset

/-- Choose labels that balance **all** injective address traces in a finite library. -/
theorem balanced_traces {X : Type*} [Fintype X] [DecidableEq X] {t : ℕ}
    (L : Finset (Fin (4*t) → X)) (room : (L.card:ℝ)*2*(81/128:ℝ)^t < 1) :
    ∃ H : X → Fin 2, ∀ p∈L, Function.Injective p → ∀ c : Fin 2,
      t ≤ (univ.filter (fun j ↦ H (p j) = c)).card := by
  classical
  let I := L.filter Function.Injective
  let S := I.image (fun p : Fin (4*t) → X ↦ univ.image p)
  have hs (s) (h : s∈S) : s.card = 4*t := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [card_image_of_injective _ (mem_filter.mp hp).2]; simp
  have hsize : S.card ≤ L.card := card_image_le.trans (card_filter_le ..)
  obtain ⟨H,hH⟩ := balanced_family S hs (lt_of_le_of_lt (by gcongr) room)
  refine ⟨H, fun p hp hi c ↦ ?_⟩
  have h := hH _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hi⟩,rfl⟩) c
  rwa [filter_image,card_image_of_injective _ hi] at h

/-- Finite block property. It even suffices that *one* signed coordinate
step lies in the indicated band; the other coordinates are unrestricted. -/
theorem quarter_blocks {n t : ℕ} (ht : 0<t)
    (room : (((2*(4*t)*(4*t+1)*(16*t+1)+1)^(2*n):ℕ):ℝ)*2*(81/128:ℝ)^t < 1) :
    ∃ H : Box n (16*t) → Fin 2, ∀ x y : Fin n → ℝ, ∀ i : Fin n,
      1 ≤ ((16*t:ℕ):ℝ)*|y i| → ((4*t:ℕ):ℝ)*|y i| ≤ 1/2 → ∀ c : Fin 2,
      t ≤ (univ.filter (fun j : Fin (4*t) ↦ H (trace (by omega) (4*t) x y j) = c)).card := by
  have hB : 0<16*t := by omega
  obtain ⟨L,hL,hm⟩ := trace_library (n:=n) hB (4*t)
  obtain ⟨H,hH⟩ := balanced_traces L (lt_of_le_of_lt (by gcongr) room)
  exact ⟨H, fun x y i h1 h2 ↦ hH _ (hm x y) (injective_trace i h1 h2 x)⟩

abbrev TorusN (n : ℕ) := Fin n → UnitAddCircle

/-- Canonical real representative in `[0,1)`. -/
noncomputable def rep (x : UnitAddCircle) : ℝ := (AddCircle.equivIco (1:ℝ) 0 x : ℝ)

@[simp] theorem rep_coe (u : ℝ) : rep (u : UnitAddCircle) = Int.fract u := by
  simp [rep]

@[simp] theorem coe_rep (x : UnitAddCircle) : (rep x : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

/-- The finite rectangular-cell coloring on the actual torus. -/
noncomputable def gridColor {n B : ℕ} (hB : 0<B) (H : Box n B → Fin 2) (x : TorusN n) : Fin 2 :=
  H fun i ↦ cell hB (rep (x i))

private theorem coe_mul_rep (q : ℕ) (x : UnitAddCircle) :
    (((q:ℝ)*rep x : ℝ) : UnitAddCircle) = q • x := by
  rw [←nsmul_eq_mul, AddCircle.coe_nsmul, coe_rep]

private theorem gridColor_row {n B : ℕ} (hB : 0<B) (H : Box n B → Fin 2) (x θ : TorusN n) (j : ℕ) :
    gridColor hB H (x+j • θ) = H (fun i ↦ cell hB (rep (x i)+(j:ℝ)*rep (θ i))) := by
  apply congrArg H; funext i
  change cell hB (rep (x i + j • θ i)) = _
  have e : ((rep (x i)+(j:ℝ)*rep (θ i):ℝ):UnitAddCircle) = x i + j • θ i := by
    rw [AddCircle.coe_add, coe_rep, coe_mul_rep]
  rw [←e, rep_coe]; exact Fin.ext (by simp only [cell, Int.fract_fract])

/-- Explicit-scale detector. Take `B=16*t`, `Q=D=B^n`. The conclusion holds
for every `k`, not merely on a tail. The first inequality is integer-valued,
exactly `count ≥ k/8` without rounding down. -/
theorem detector_at {n t : ℕ} (hn : 0<n) (ht : 0<t)
    (room : (((2*(4*t)*(4*t+1)*(16*t+1)+1)^(2*n):ℕ):ℝ)*2*(81/128:ℝ)^t < 1) :
    ∃ H : Box n (16*t) → Fin 2, ∀ x θ : TorusN n, ∀ k : ℕ,
      (∀ c : Fin 2, k ≤ 8*count k (fun j ↦ gridColor (by omega) H (x+j • θ)) c) ∨
      (∃ q : ℕ, 0<q ∧ q≤(16*t)^n ∧ (k:ℝ)*‖q • θ‖ ≤ (((16*t)^n:ℕ):ℝ)) := by
  classical
  let B := 16*t
  let l := 4*t
  have hl : 0<l := by dsimp [l]; omega
  have hB : 0<B := by dsimp [B]; omega
  obtain ⟨H,hH⟩ := quarter_blocks (n:=n) ht room
  refine ⟨H, fun x θ k ↦ ?_⟩
  let θ' (i : Fin n) := rep (θ i)
  obtain ⟨q,hq,hQ,z,hz⟩ := simultaneous hB θ'
  let δ (i : Fin n) : ℝ := (q:ℝ)*θ' i - z i
  obtain ⟨a,_,hmax⟩ := univ.exists_max_image (fun i : Fin n ↦ |δ i|) ⟨⟨0,hn⟩,mem_univ _⟩
  let v := |δ a|
  have hve : 0≤v := abs_nonneg _
  by_cases res : (k:ℝ)*v ≤ ((B^n:ℕ):ℝ)
  · right; refine ⟨q,hq,hQ, (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α:=ℝ) k)).trans res⟩
    apply (pi_norm_le_iff_of_nonneg hve).mpr; intro i
    change ‖q • θ i‖ ≤ v
    rw [←coe_mul_rep, UnitAddCircle.norm_eq]
    exact (round_le _ (z i)).trans (hmax i (mem_univ i))
  · left
    have hkv := lt_of_not_ge res
    have hqa : (q:ℝ) < (k:ℝ)*v := (Nat.cast_le.mpr hQ).trans_lt hkv
    have hv : 0<v := by by_contra! he; linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) he,
                                                   Nat.cast_nonneg (α:=ℝ) q]
    obtain ⟨e,hlo,hhi,hspan⟩ := choose_stride hl (B:=B) (by dsimp [B,l]; omega) hv (hz a).le hqa
    let y (i : Fin n) := (e:ℝ)*δ i
    have hy : |y a| = (e:ℝ)*v := by rw [show y a = (e:ℝ)*δ a from rfl, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    intro c
    apply sliding_balance ht hspan _ c
    intro u
    let xu (i : Fin n) := rep (x i) + (u:ℝ)*θ' i
    have hh := hH xu y a (hy ▸ hlo) (hy ▸ hhi) c
    have he (j : Fin (4*t)) : gridColor hB H (x + (u+j.val*(q*e)) • θ) = H (trace hB l xu y j) := by
      rw [gridColor_row]; apply congrArg H; funext i
      have hid : rep (x i)+((u+j.val*(q*e):ℕ):ℝ)*rep (θ i) =
          (xu i+(j.val:ℝ)*y i) + ((j.val*(e:ℤ)*z i:ℤ):ℝ) := by
        dsimp [xu,y,δ,θ']; push_cast; ring
      rw [hid]; exact Fin.ext (by simp only [cell, trace, B, Int.fract_add_intCast])
    simpa only [he] using hh

/-- **Unconditional detector theorem.** Grid side `B` can exceed any prescribed
bound. Use the absolute fraction `1/8` and the constants `Q = D = B^n`.
The norm here is mathlib's sup norm on a finite product of unit circles. -/
theorem torus_detector (n : ℕ) (hn : 0<n) (B₀ : ℕ) :
    ∃ B : ℕ, B₀ ≤ B ∧ ∃ hB : 0<B, ∃ H : Box n B → Fin 2,
      ∀ x θ : TorusN n, ∀ k : ℕ,
        (∀ c : Fin 2, k ≤ 8*count k (fun j ↦ gridColor hB H (x+j • θ)) c) ∨
        (∃ q : ℕ, 0<q ∧ q≤B^n ∧ (k:ℝ)*‖q • θ‖ ≤ ((B^n:ℕ):ℝ)) := by
  obtain ⟨t,h₀,ht,hr⟩ := exists_scale n B₀
  exact ⟨16*t, by omega, by omega, detector_at hn ht hr⟩

end Erdos138.GuideDetector
