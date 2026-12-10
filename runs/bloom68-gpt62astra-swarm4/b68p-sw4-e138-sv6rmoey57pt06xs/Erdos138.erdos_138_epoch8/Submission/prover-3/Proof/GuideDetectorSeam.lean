import Submission.Proof.GuideDetectorRelative

/-! # Direct outside-the-seams interface for the relative torus detector -/

namespace Erdos138.GuideDetector

open Finset

/-- Outside every closed seam band, in every coordinate. Strict tests avoid
any assumption about the row not encountering a boundary. -/
def outsideSlot {r : ℕ} (ξ : ℝ) (z ω : Fin r → ℝ) (j : ℕ) : Prop :=
  ∀ i, ξ < Int.fract (z i + (j:ℝ)*ω i) ∧ Int.fract (z i+(j:ℝ)*ω i) < 1-ξ

noncomputable def outsideSlots {r : ℕ} (ξ : ℝ) (z ω : Fin r → ℝ) (k : ℕ) : Finset ℕ := by
  classical exact (range k).filter (outsideSlot ξ z ω)

/-- For every fixed `ε>0` and seam width `ξ`, the same grid handles ALL paired
torus rows and lengths. On outside density `≥ε` there are at least `ε*k/8`
of EACH color on the outside, or a bounded return. No independence assumptions. -/
theorem relative_seam_detector {n r : ℕ} (hn : 0<n) (ε : ℝ) (hε : 0<ε) (ξ : ℝ) (B₀ : ℕ) :
    ∃ B : ℕ, B₀ ≤ B ∧ ∃ hB : 0<B, ∃ H : Box n B → Fin 2,
      ∀ x θ : TorusN n, ∀ z ω : Fin r → ℝ, ∀ k : ℕ,
        ε*k ≤ ((outsideSlots ξ z ω k).card:ℝ) →
        (∀ c : Fin 2, ε*k ≤ 8*(((outsideSlots ξ z ω k).filter
          (fun j ↦ gridColor hB H (x+j • θ)=c)).card:ℝ)) ∨
        (∃ q : ℕ, 0<q ∧ q≤B^n ∧ (k:ℝ)*‖q • θ‖ ≤ ((2*⌈1/ε⌉₊*B^n:ℕ):ℝ)) := by
  classical
  let M := ⌈1/ε⌉₊
  have hM : 0<M := Nat.ceil_pos.mpr (by positivity)
  let cut (_ : Fin r) (a : Fin 2) := if a=0 then ξ else 1-ξ
  let R (A : Fin r → Fin 2 → Ordering) : Fin 2 := if ∀ i, A i 0 = .gt ∧ A i 1 = .lt then 1 else 0
  have he (z ω : Fin r → ℝ) (j : ℕ) : maskAt cut R z ω j=1 ↔ outsideSlot ξ z ω j := by
    simp [maskAt,cut,R,outsideSlot,compare_gt_iff_gt,compare_lt_iff_lt,lt_sub_iff_add_lt]
  obtain ⟨B,hb,hB,H,hH⟩ := relative_torus_detector hn M hM B₀ cut R
  refine ⟨B,hb,hB,H,fun x θ z ω k hd ↦ ?_⟩
  have hset : (range k).filter (fun j ↦ maskAt cut R z ω j=1) = outsideSlots ξ z ω k := by
    ext j; simp only [outsideSlots,mem_filter,he]
  have hkd : k ≤ M*((range k).filter (fun j ↦ maskAt cut R z ω j=1)).card := by
    rw [hset]
    have h1 : 1 ≤ (M:ℝ)*ε := (div_le_iff₀ hε).mp (Nat.le_ceil (1/ε))
    have h2 : (k:ℝ) ≤ (M:ℝ)*((outsideSlots ξ z ω k).card:ℝ) := calc
      _ ≤ ((M:ℝ)*ε)*(k:ℝ) := by simpa using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) k)
      _ = (M:ℝ)*(ε*(k:ℝ)) := by ring
      _ ≤ _ := by gcongr
    exact_mod_cast h2
  rcases hH x θ z ω k hkd with h | h
  · left; intro c
    apply hd.trans
    have hh := h c
    rw [←filter_filter,hset] at hh
    exact_mod_cast hh
  · exact Or.inr h

end Erdos138.GuideDetector
