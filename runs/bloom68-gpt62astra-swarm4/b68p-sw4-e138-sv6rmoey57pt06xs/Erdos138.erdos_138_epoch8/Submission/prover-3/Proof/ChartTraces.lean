import Submission.Proof.ChartDefs
import Submission.Proof.GuideDetectorSeam

/-! Uniform finite languages of the seam mask, guide and fine mesh, independent
of resonance. All bounds here are polynomial even for the `8*k` varying mesh. -/
namespace Erdos138.Bootstrap
open Finset GuideDetector Guide

noncomputable def chartAxis (m P R n : ℕ) (i : Fin (m-1)) : ℝ :=
  ((P*n:ℕ):ℝ)/(R:ℝ)^(i.val+1)

theorem chartAxis_row (m P R a j d : ℕ) (i : Fin (m-1)) :
    chartAxis m P R (a+j*d) i = chartAxis m P R a i + (j:ℝ)*chartAxis m P R d i := by
  dsimp [chartAxis]; push_cast; ring

theorem chartOutside_row (m P R a j d : ℕ) (ξ : ℝ) :
    chartOutside m P R ξ (a+j*d) = true ↔
      outsideSlot ξ (chartAxis m P R a) (chartAxis m P R d) j := by
  classical
  change decide (∀ i, ξ < Int.fract (chartAxis m P R (a+j*d) i) ∧
    Int.fract (chartAxis m P R (a+j*d) i) < 1-ξ) = true ↔ _
  simp only [decide_eq_true_eq,chartAxis_row,outsideSlot]

/-- A finite library of the literal Bool vectors, including exact cut hits. -/
theorem chartOutside_library (m Λ R k : ℕ) (ξ : ℝ) :
    ∃ O : Finset (Fin k → Bool), O.card ≤ 7^(2*(m-1)) * (k+1)^(4*(m-1)) ∧
      ∀ a d : ℕ, (fun j : Fin k ↦ chartOutside m Λ R ξ (a+j.val*d)) ∈ O := by
  classical
  let cut (_ : Fin (m-1)) (b : Fin 2) := if b=0 then ξ else 1-ξ
  let rd (s : Fin (m-1) → Fin 2 → Ordering) : Fin 2 := if ∀ i, s i 0 = .gt ∧ s i 1 = .lt then 1 else 0
  obtain ⟨P,hP,hm⟩ := Torus.torus_readout_library (k:=k) (fun _ _ ↦ 0) cut (fun _ ↦ rd)
  let f (s : Fin k → Fin 2) (j : Fin k) := decide (s j = 1)
  refine ⟨P.image f, card_image_le.trans (hP.trans (Torus.torus_bound_le_polynomial k _ 2)), fun a d ↦ ?_⟩
  refine mem_image.mpr ⟨_, hm (chartAxis m Λ R a) (chartAxis m Λ R d), ?_⟩
  funext j
  apply Bool.eq_iff_iff.mpr
  simp [f,rd,cut,chartOutside_row,outsideSlot,compare_gt_iff_gt,compare_lt_iff_lt,lt_sub_iff_add_lt]

/-- The whole internal mesh vector (not its color). -/
theorem chartFine_library (m Λ R k : ℕ) (hk : 0 < k) :
    ∃ F : Finset (Fin k → Fin (m-1) → ℤ), F.card ≤ 19^(2*(m-1)) * (k+1)^(6*(m-1)) ∧
      ∀ a d : ℕ, (fun j : Fin k ↦ (chartTag m Λ R k (a+j.val*d)).1) ∈ F := by
  classical
  have hK : 0 < 8*k := by omega
  obtain ⟨P,hP,hm⟩ := trace_library (n:=m-1) hK k
  let f (s : Fin k → Box (m-1) (8*k)) (j : Fin k) (i : Fin (m-1)) : ℤ := (s j i).val
  refine ⟨P.image f, card_image_le.trans (hP.trans ?_), fun a d ↦ ?_⟩
  · have hbase : 2*k*(k+1)*(8*k+1)+1 ≤ 19*(k+1)^3 := by ring_nf; omega
    exact (Nat.pow_le_pow_left hbase _).trans_eq (by rw [mul_pow,←pow_mul]; congr 2; omega)
  · refine mem_image.mpr ⟨_,hm (chartAxis m Λ R a) (chartAxis m Λ R d),?_⟩
    funext j i
    change (⌊((8*k:ℕ):ℝ)*Int.fract (chartAxis m Λ R a i+(j.val:ℝ)*chartAxis m Λ R d i)⌋₊:ℤ) =
      ⌊((8*k:ℕ):ℝ)*Int.fract (chartAxis m Λ R (a+j.val*d) i)⌋
    rw [chartAxis_row]
    exact Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))

/-- Pull the grid back along a literal natural orbit. -/
noncomputable def chartGrid {n B : ℕ} (hB : 0 < B) (H : Box n B → Fin 2)
    (α : Fin n → ℝ) (v : ℕ) : Fin 2 := H fun i ↦ cell hB (α i*(v:ℝ)+0)

theorem chartGrid_skew {n B : ℕ} (hB : 0 < B) (H : Box n B → Fin 2)
    (α : Fin n → ℝ) (k : ℕ) (w : Fin k → ℕ) :
    (Skew (chartGrid hB H α) w).card ≤ (2*B+3)^(2*n)*(k+1)^(4*n) :=
  (card_skewMasks_grid hB H α (fun _ ↦ 0) w).trans (Torus.torus_bound_le_polynomial k n B)

theorem chartGrid_mem {k : ℕ} (h : ℕ → Fin 2) (a d : ℕ) :
    (fun j : Fin k ↦ h (a+j.val*d)) ∈ Skew h (fun _ ↦ 0) := by
  apply Torus.mem_skewMasks.mpr; exact ⟨a,d,fun j ↦ by simp⟩

end Erdos138.Bootstrap
