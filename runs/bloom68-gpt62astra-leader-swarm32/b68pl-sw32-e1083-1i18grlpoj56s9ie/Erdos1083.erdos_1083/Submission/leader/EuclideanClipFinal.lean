import Submission.EuclideanLineClip
import Submission.AffineLineDichotomy
import Submission.PinnedDistPlane
import Submission.PlanarSTFinal

/-! # Removing all long affine lines from a three-dimensional putative counterexample -/

namespace Erdos1083.EuclideanLineClip
open Finset Filter Classical
open scoped EuclideanGeometry InnerProductSpace

def clipConstant : ℕ := 18*((1061208+1)*1000002^3)

/-- Quantified heavy-line deletion bound for the actual distance palette. -/
theorem prune (P : Finset (ℝ^3)) {m:ℕ} (hm : 2 ≤ m)
    (hgap : 80^3 * (distinctDistances P+1)^3 < m^4) :
    ∃ Q ⊆ P, m^2*(P.card-Q.card) ≤ clipConstant*(distinctDistances P+1)^3 ∧
      ∀ (a u:ℝ^3), ‖u‖=1 → (bag Q a u).card < m := by
  classical
  apply clip_three PlanarST.partition2D (K:=1061208) (fun _ hdim _ hn =>
    PinnedDistPlane.pinned_distance PlanarST.partition2D hdim hn) P hm
  intro a u b v hu hv ha hb
  refine TwoLines.line_dichotomy_of_dist P (distanceSet P) ?_ a b u v hu hv m ha hb hgap
  intro x hx y hy hxy; exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩

/-- Half retention with a square-root population cap on every line. -/
theorem prune_half (P:Finset (ℝ^3)) (h : 2*clipConstant*(distinctDistances P+1)^3 ≤ P.card^2) :
    ∃ Q ⊆ P, P.card ≤ 2*Q.card ∧
      ∀ (a u:ℝ^3), ‖u‖=1 → (bag Q a u).card ≤ P.card.sqrt := by
  let m := P.card.sqrt+1
  have h1 : 0 < P.card := by
    by_contra! e; rw [Nat.le_zero.mp e] at h
    simp [clipConstant] at h
  have hm : 2 ≤ m := by dsimp only [m]; exact Nat.succ_le_succ ((Nat.sqrt_le_sqrt (m:=1) h1))
  have hlarge : P.card < m^2 := Nat.lt_succ_sqrt' _
  have hgap := calc 80^3 * (distinctDistances P+1)^3 ≤ 2*clipConstant*(distinctDistances P+1)^3 := by gcongr; decide
                    _ ≤ _ := h
                    _ < (m^2)^2 := Nat.pow_lt_pow_left hlarge (by decide)
                    _ = m^4 := by ring
  obtain ⟨Q,hQ,hMass,hc⟩ := prune P hm hgap
  refine ⟨Q,hQ,?_,fun a u hu => Nat.le_of_lt_succ (hc a u hu)⟩
  have bound := calc m^2 * (2*(P.card-Q.card)) = 2*(m^2*(P.card-Q.card)) := by ring
                     _ ≤ 2*(clipConstant*(distinctDistances P+1)^3) := Nat.mul_le_mul_left _ hMass
                     _ = _ := (mul_assoc ..).symm
                     _ ≤ _ := h
                     _ ≤ m^2*P.card := by rw [sq P.card]; gcongr
  have := Nat.le_of_mul_le_mul_left bound (by omega : 0 < m^2)
  omega

/-- Any fixed multiplicative constant at the square-root clipping scale is absorbed by a strict power gap. -/
theorem eventual_gap (C : ℕ) {δ:ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s:ℝ) < (n:ℝ)^((2:ℝ)/3-δ) → C*(s+1)^3 ≤ n^2 := by
  have hh := ((tendsto_rpow_atTop (show 0<3*δ by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (8*(C:ℝ))
  filter_upwards [hh,eventually_ge_atTop (max 1 C)] with n hn hN s hs
  have hn1 : 1 ≤ n := (le_max_left ..).trans hN
  have hCn : C ≤ n := (le_max_right ..).trans hN
  change 8*(C:ℝ) ≤ (n:ℝ)^(3*δ) at hn
  by_cases h0:s=0
  · simp [h0]; exact hCn.trans (by nlinarith)
  · have hN0 : (0:ℝ)<n := by exact_mod_cast hn1
    have hsg : (s:ℝ)+1 ≤ 2*(n:ℝ)^((2:ℝ)/3-δ) := by
      have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
      linarith
    have F := calc (C:ℝ)*((s:ℝ)+1)^3 ≤ (C:ℝ)*(2*(n:ℝ)^((2:ℝ)/3-δ))^3 := by gcongr
                   _ = (8*(C:ℝ))*(n:ℝ)^(((2:ℝ)/3-δ)*3) := by
                     rw [Real.rpow_mul hN0.le,Real.rpow_ofNat]; ring
                   _ ≤ (n:ℝ)^(3*δ)*(n:ℝ)^(((2:ℝ)/3-δ)*3) := by gcongr
                   _ = (n:ℝ)^2 := by rw [←Real.rpow_add hN0,show 3*δ+((2:ℝ)/3-δ)*3=2 by ring,Real.rpow_two]
    exact_mod_cast F

theorem eventual_prune_half {δ:ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P:Finset (ℝ^3), P.card=n → (distinctDistances P:ℝ) < (n:ℝ)^((2:ℝ)/3-δ) →
      ∃ Q ⊆ P, n ≤ 2*Q.card ∧ ∀ (a u:ℝ^3), ‖u‖=1 → (bag Q a u).card ≤ n.sqrt := by
  filter_upwards [eventual_gap (2*clipConstant) hδ] with n hn P hP hs
  subst n; exact prune_half P (hn _ hs)

end Erdos1083.EuclideanLineClip
