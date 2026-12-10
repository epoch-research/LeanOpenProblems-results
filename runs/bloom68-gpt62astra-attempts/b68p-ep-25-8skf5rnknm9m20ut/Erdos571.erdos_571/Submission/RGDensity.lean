import Submission.RGCut
import Submission.RGSample

/-! A density maximizer over all disjoint rectangles in the host. The denominator uses
maximum side size; thus a `z` by `z` rectangle has scale `z`, with no rounding loss. -/
namespace E571.RG
open Finset SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

def scale (X Y : Finset V) := max X.card Y.card

noncomputable def score (η : ℝ) (X Y : Finset V) : ℝ :=
  (edges G X Y : ℝ) / (scale X Y : ℝ)^(1+η)

def Controls (η ρ : ℝ) : Prop := ∀ A B : Finset V, Disjoint A B →
  (edges G A B : ℝ) ≤ ρ * (scale A B : ℝ)^(1+η)

theorem score_mul (η : ℝ) (X Y : Finset V) :
    score G η X Y * (scale X Y : ℝ)^(1+η) = edges G X Y := by
  by_cases h : scale X Y = 0
  · have hX : X = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (h ▸ le_max_left .. : X.card ≤ 0))
    simp [score, hX, edges]
  · have hp : 0 < (scale X Y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne'

theorem maximizer [Fintype V] (η : ℝ) : ∃ X Y : Finset V, Disjoint X Y ∧
    Controls G η (score G η X Y) := by
  classical
  let boxes := (univ : Finset (Finset V × Finset V)).filter fun p ↦ Disjoint p.1 p.2
  have hn : boxes.Nonempty := ⟨(∅,∅), by simp [boxes]⟩
  obtain ⟨⟨X,Y⟩,hXY,hmax⟩ := boxes.exists_max_image (fun p ↦ score G η p.1 p.2) hn
  refine ⟨X,Y,(mem_filter.mp hXY).2,?_⟩
  intro A B hdis
  have hm := hmax (A,B) (show (A,B) ∈ boxes by simp [boxes,hdis])
  rw [← score_mul G η A B]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

/-- Sample at most `#A` vertices on the other side, retaining at least the
fraction `#A / n` of all crossing edges. -/
theorem capture (A B : Finset V) (n : ℕ) (ha : A.card ≤ n) (hb : B.card ≤ n) :
    ∃ T ⊆ B, T.card ≤ A.card ∧ A.card * edges G A B ≤ n * edges G A T := by
  classical
  by_cases h : A.card ≤ B.card
  · obtain ⟨T,ht,hc,hw⟩ := weighted_sample B (degTo G A) A.card h
    refine ⟨T, ht, hc.le, ?_⟩
    rw [edges_comm G A B, edges_comm G A T]
    exact hw.trans (Nat.mul_le_mul_right _ hb)
  · exact ⟨B, Subset.rfl, by omega, Nat.mul_le_mul_right _ ha⟩

/-- In a density-controlled rectangle of scale `n`, a thin side with at most `n/q`
vertices carries at most a quarter of the allowed edges, if `q^η ≥ 4`. -/
theorem thin_side {η ρ : ℝ} {q n : ℕ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hq : 4 ≤ (q:ℝ)^η) (hctl : Controls G η ρ) (A B : Finset V) (hab : Disjoint A B)
    (ha : A.card ≤ n) (hb : B.card ≤ n) (hsmall : q * A.card ≤ n) :
    4 * (edges G A B : ℝ) ≤ ρ * (n:ℝ)^(1+η) := by
  classical
  by_cases hz : A.card = 0
  · rw [card_eq_zero.mp hz]
    simp only [edges, sum_empty, Nat.cast_zero, mul_zero]
    positivity
  have hzpos : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  obtain ⟨T,ht,hzT,hcap⟩ := capture G A B n ha hb
  have hbound := hctl A T (hab.mono_right ht)
  rw [show scale A T = A.card from max_eq_left hzT, Real.rpow_add hzpos, Real.rpow_one] at hbound
  have realcap : (A.card:ℝ) * edges G A B ≤ (n:ℝ) * edges G A T := by exact_mod_cast hcap
  have main : (edges G A B : ℝ) ≤ (n:ℝ) * ρ * (A.card:ℝ)^η := by
    apply (mul_le_mul_iff_right₀ hzpos).mp
    calc
      _ ≤ (n:ℝ) * edges G A T := realcap
      _ ≤ n * (ρ * (A.card * (A.card:ℝ)^η)) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring
  have powbound : 4 * (A.card:ℝ)^η ≤ (n:ℝ)^η := calc
    _ ≤ (q:ℝ)^η * (A.card:ℝ)^η := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = ((q:ℝ)*A.card)^η := (Real.mul_rpow (by positivity) (by positivity)).symm
    _ ≤ (n:ℝ)^η := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsmall) hη
  rw [Real.rpow_add_of_nonneg (by positivity : 0 ≤ (n:ℝ)) zero_le_one hη, Real.rpow_one]
  calc
    _ ≤ 4 * ((n:ℝ)*ρ*(A.card:ℝ)^η) := by linarith only [main]
    _ = ρ * n * (4 * (A.card:ℝ)^η) := by ring
    _ ≤ ρ * n * (n:ℝ)^η := mul_le_mul_of_nonneg_left powbound (by positivity)
    _ = _ := by ring

end E571.RG
