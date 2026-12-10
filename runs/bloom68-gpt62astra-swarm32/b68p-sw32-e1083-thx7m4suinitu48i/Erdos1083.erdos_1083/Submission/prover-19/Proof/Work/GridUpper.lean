import FormalConjecturesUtil
import Submission.Proof.Work.AnalyticExponent
/-! # The integer-grid upper bound for Euclidean distinct distances -/
open Filter Finset
open scoped EuclideanGeometry Finset
namespace Erdos1083

private def gridMap {d k : ℕ} (x : Fin d → Fin k) : ℝ^d :=
  WithLp.toLp 2 fun i ↦ (x i).val

private theorem gridMap_inj {d k : ℕ} : Function.Injective (gridMap (d := d) (k := k)) := by
  intro x y h
  funext i
  apply Fin.ext
  have hh := congrArg (fun z : ℝ^d ↦ z i) h
  change ((x i).val : ℝ) = ((y i).val : ℝ) at hh
  exact_mod_cast hh

private theorem gridMap_sq {d k : ℕ} (x y : Fin d → Fin k) :
    ∃ q : ℕ, q ≤ d * k ^ 2 ∧ dist (gridMap x) (gridMap y) = Real.sqrt q := by
  let Δ := fun i : Fin d ↦ (x i).val.dist (y i).val
  have hΔ (i : Fin d) : Δ i ≤ k ∧ dist ((gridMap x) i) ((gridMap y) i) = (Δ i : ℝ) := by
    change (x i).val.dist (y i).val ≤ k ∧ |((x i).val : ℝ) - ((y i).val : ℝ)| = ↑((x i).val.dist (y i).val)
    rcases le_total (x i).val (y i).val with h|h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (by apply sub_nonpos.mpr; exact_mod_cast h : (x i : ℝ) - (y i : ℝ) ≤ 0)]
      exact ⟨by have := (y i).isLt; omega, by ring⟩
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonneg (by apply sub_nonneg.mpr; exact_mod_cast h : 0 ≤ (x i : ℝ) - (y i : ℝ))]
      exact ⟨by have := (x i).isLt; omega, by ring⟩
  refine ⟨∑ i, Δ i ^ 2, ?_, ?_⟩
  · calc
      _ ≤ ∑ _i : Fin d, k ^ 2 := sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (hΔ i).1 _
      _ = _ := by simp
  · simp only [EuclideanSpace.dist_eq, (hΔ _).2, Nat.cast_sum, Nat.cast_pow]

/-- Any `n ≤ k^d` points chosen from the `d`-dimensional grid of side `k` witness this bound. -/
theorem grid_upper {d k n : ℕ} (h : n ≤ k ^ d) :
    minimalDistinctDistances (ℝ^d) n ≤ d * k ^ 2 + 1 := by
  classical
  let G := (univ : Finset (Fin d → Fin k)).image gridMap
  have hG : #G = k ^ d := by simp [G, card_image_of_injective _ gridMap_inj]
  obtain ⟨P, hP, hcard⟩ := exists_subset_card_eq (s := G) (hG.symm ▸ h)
  apply le_trans (Nat.sInf_le (s := {m : ℕ | ∃ p : Finset (ℝ^d), #p = n ∧ distinctDistances p = m}) (show distinctDistances P ∈ _ from ⟨P,hcard,rfl⟩))
  let D := (range (d*k^2+1)).image (fun j : ℕ ↦ Real.sqrt j)
  have hsub : distanceSet P ⊆ D := by
    intro r hr
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hr
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hxy
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hP hx)
    obtain ⟨b,_,rfl⟩ := mem_image.mp (hP hy)
    obtain ⟨q,hq,hd⟩ := gridMap_sq a b
    exact mem_image.mpr ⟨q, mem_range.mpr (by omega), hd.symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-- Polynomial growth of the grid gives the expected upper exponent for every positive dimension. -/
theorem grid_exponent_upper {d : ℕ} (hd : 0 < d) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances (ℝ^d) n : ℝ) ≤
      (n : ℝ) ^ ((2 : ℝ) / d + ε) := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually_ge_atTop ((4:ℝ)*d+1)] with n hn hnε
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn₁
  set x : ℝ := (n : ℝ) ^ (d : ℝ)⁻¹ with hx
  have hx₁ : 1 ≤ x := Real.one_le_rpow hn₁ (by positivity)
  have hx0 : 0 ≤ x := zero_le_one.trans hx₁
  let k := ⌈x⌉₊
  have hkn : n ≤ k ^ d := by
    have hpow : x ^ d = n := Real.rpow_inv_natCast_pow hn₀.le hd.ne'
    exact_mod_cast hpow ▸ (pow_le_pow_left₀ hx0 (Nat.le_ceil x) d)
  have hk : (k : ℝ) ≤ 2*x := Nat.ceil_le_two_mul (by linarith)
  have hsq : (n : ℝ) ^ ((2:ℝ)/d) = x ^ 2 := by
    rw [hx, ← Real.rpow_mul_natCast hn₀.le]; norm_num [div_eq_mul_inv, mul_comm]
  have hraw : (minimalDistinctDistances (ℝ^d) n : ℝ) ≤ (d:ℝ) * (k:ℝ)^2 + 1 := by
    exact_mod_cast grid_upper hkn
  rw [Real.rpow_add hn₀, hsq]
  calc
    _ ≤ (d : ℝ) * (k : ℝ)^2+1 := hraw
    _ ≤ (4 * (d : ℝ)+1)*x^2 := by
      have hk' := pow_le_pow_left₀ (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) hk 2
      have hs := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
      nlinarith [one_le_pow₀ hx₁ (n := 2)]
    _ ≤ _ := by rw [mul_comm]; gcongr

private theorem min_le_distinct {X : Type*} [MetricSpace X] (P : Finset X) :
    minimalDistinctDistances X #P ≤ distinctDistances P := by
  exact Nat.sInf_le (show distinctDistances P ∈
      {m : ℕ | ∃ S : Finset X, #S = #P ∧ distinctDistances S = m} from ⟨P, rfl, rfl⟩)

private theorem min_attained (d n : ℕ) (hd : 0 < d) : ∃ P : Finset (ℝ^d),
    #P = n ∧ distinctDistances P = minimalDistinctDistances (ℝ^d) n := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (ℝ^d) n
  exact Nat.sInf_mem (s := {m : ℕ | ∃ S : Finset (ℝ^d), #S = n ∧ distinctDistances S = m})
    ⟨distinctDistances S, S, hS, rfl⟩

/-- For each fixed dimension the conjecture's displayed formula amounts exactly to the
conjectural uniform lower bound for all point sets. No upper-bound hypothesis is needed. -/
theorem grid_upper_reduces_to_lower {d : ℕ} (hd : 0 < d) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances (ℝ^d) n : ℝ) =
          (n : ℝ)^((2 : ℝ) / d - o n)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ P : Finset (ℝ^d), #P = n →
      (n : ℝ) ^ ((2 : ℝ) / d - ε) ≤ (distinctDistances P : ℝ) := by
  rw [exponent_iff (f := fun n ↦ (minimalDistinctDistances (ℝ^d) n : ℝ))]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with n hn
    rintro P rfl
    exact hn.1.trans (by exact_mod_cast min_le_distinct P)
  · intro h ε hε
    filter_upwards [h ε hε, grid_exponent_upper hd ε hε] with n hn hun
    obtain ⟨P, hP, hmin⟩ := min_attained d n hd
    exact ⟨hmin ▸ hn P hP, hun⟩
end Erdos1083
