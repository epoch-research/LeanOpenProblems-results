import Submission.RayLagCount773
import Submission.RowRays773

/-! # Exact common packet witnesses at divisor-counted lags -/

namespace Erdos773.RayLag

open Finset RowRays RayHost

/-- Uniform post-slope packets at the actual nonzero signed lags, for arbitrary
base-dependent multiplier sets. Both points come from the *same* `(a,r)`.
Pair this with `rich_nonzeroLags` (or `rich_nonzeroLags_log`) for the count. -/
theorem joint_packets {Yp Ym : Host} {A : Finset ℤ} {R : ℤ → Finset ℤ} {φ : ℤ → Phase}
    {V S : ℕ} {l : ℤ} {v : Phase} {e η : ℝ} (hη : 0 ≤ η)
    (hR : ∀ a ∈ A, ∀ r ∈ R a, |r| ≤ (V:ℤ))
    (base : ∀ a ∈ A, ‖S • φ a - a • v‖ ≤ η)
    (hits : ∀ a ∈ A, ∀ r ∈ R a, RayHit Yp Ym l a (φ a) r e)
    {h : ℤ} (hh : h ∈ nonzeroLags A R) :
    h ≠ 0 ∧ ∃ a ∈ A, ∃ r ∈ R a, a ≠ 0 ∧ r ≠ 0 ∧ r*a = h ∧ ∃ zp zm : Phase,
      (h,zp,zm) ∈ jointSupport (W Yp 1) (W Ym 1) ∧
      ‖((S:ℤ)*l) • zp - h • v‖ ≤ S*e + V*η ∧
      ‖((S:ℤ)*l) • zm - h • v‖ ≤ S*e + V*η := by
  refine ⟨ne_zero_of_mem_nonzeroLags hh,?_⟩
  obtain ⟨a,ha,r,hr,ha',hr',rfl⟩ := mem_nonzeroLags.mp hh
  obtain ⟨zp,zm,hp,ep,em⟩ := (hits a ha r hr).packet (base a ha)
  have hb : ‖r‖ ≤ (V:ℝ) := by rw [Int.norm_eq_abs,← Int.cast_abs]; exact_mod_cast hR a ha r hr
  have he := add_le_add_right (mul_le_mul_of_nonneg_right hb hη) ((S:ℝ)*e)
  exact ⟨a,ha,r,hr,ha',hr',rfl,zp,zm,hp,ep.trans he,em.trans he⟩

/-- Positive multiplier core in every fiber; the signed bases need not be positive. -/
def squareRayLags (A : Finset ℤ) (T : ℤ → Finset ℕ) : Finset ℤ :=
  nonzeroLags A (fun a => positiveDiffs (T a))

@[simp] theorem mem_squareRayLags {A : Finset ℤ} {T : ℤ → Finset ℕ} {h : ℤ} :
    h ∈ squareRayLags A T ↔ ∃ a ∈ A, a ≠ 0 ∧ ∃ n ∈ T a, ∃ m ∈ T a,
      m < n ∧ (sqZ n - sqZ m)*a = h := by
  rw [squareRayLags,mem_nonzeroLags]
  constructor
  · rintro ⟨a,ha,r,hr,ha',_,rfl⟩
    obtain ⟨n,hn,m,hm,hmn,rfl⟩ := mem_positiveDiffs.mp hr
    exact ⟨a,ha,ha',n,hn,m,hm,hmn,rfl⟩
  · rintro ⟨a,ha,ha',n,hn,m,hm,hlt,rfl⟩
    have hr := mem_positiveDiffs.mpr ⟨n,hn,m,hm,hlt,rfl⟩
    exact ⟨a,ha,_,hr,ha',(pos_of_mem_positiveDiffs hr).ne',rfl⟩

/-- Direct composed count, paying one divisor maximum at each of the two
factorizations and **not** requiring `2*(4J² dBound(4M²)) ≤ M²`. -/
theorem rich_squareRayLags {A : Finset ℤ} {T : ℤ → Finset ℕ} {H U M K J : ℕ}
    (hH : 2*K ≤ H) (hM : 2*J ≤ M) (hdA : H ≤ K*A.card)
    (hdT : ∀ a ∈ A, M ≤ J*(T a).card) (hA : ∀ a ∈ A, |a| ≤ (U:ℤ))
    (hT : ∀ a ∈ A, T a ⊆ Icc M (2*M)) :
    H*M^2 ≤ 16*K*J^2*dBound (4*M^2)*dBound (U*(4*M^2))*(squareRayLags A T).card := by
  have hh := rich_nonzeroLags_of_no_zero hH hdA
    (fun a ha => rich_positiveDiffs hM (hT a ha) (hdT a ha))
    (fun _ _ hr => (pos_of_mem_positiveDiffs hr).false) hA (V := 4*M^2)
    (fun a ha r hr => by simpa using abs_of_mem_squareDiffs (hT a ha) (positiveDiffs_subset _ hr))
  exact hh.trans_eq (by unfold squareRayLags; ring)

/-- Given a common base slope, keep both **original** host witnesses and the oriented
pair witnessing the same nonzero lag. The upper width no longer depends on the chosen pair. -/
theorem joint_square_packets {Yp Ym : Host} {A : Finset ℤ} {T : ℤ → Finset ℕ} {φ : ℤ → Phase}
    {M S : ℕ} {l : ℤ} {v : Phase} {e η : ℝ} (hη : 0 ≤ η)
    (hT : ∀ a ∈ A, T a ⊆ Icc M (2*M))
    (base : ∀ a ∈ A, ‖S • φ a - a • v‖ ≤ η)
    (hits : ∀ a ∈ A, ∀ r ∈ squareDiffs (T a), RayHit Yp Ym l a (φ a) r e)
    {h : ℤ} (hh : h ∈ squareRayLags A T) :
    h ≠ 0 ∧ ∃ a ∈ A, a ≠ 0 ∧ ∃ n ∈ T a, ∃ m ∈ T a,
      m < n ∧ (sqZ n - sqZ m)*a = h ∧ ∃ zp zm : Phase,
        (h,zp,zm) ∈ jointSupport (W Yp 1) (W Ym 1) ∧
        ‖((S:ℤ)*l) • zp - h • v‖ ≤ S*e + 4*(M:ℝ)^2*η ∧
        ‖((S:ℤ)*l) • zm - h • v‖ ≤ S*e + 4*(M:ℝ)^2*η := by
  refine ⟨ne_zero_of_mem_nonzeroLags hh,?_⟩
  obtain ⟨a,ha,ha',n,hn,m,hm,hmn,rfl⟩ := mem_squareRayLags.mp hh
  let r := sqZ n - sqZ m
  have hr : r ∈ squareDiffs (T a) := mem_squareDiffs.mpr ⟨n,hn,m,hm,rfl⟩
  obtain ⟨zp,zm,hp,ep,em⟩ := (hits a ha r hr).packet (base a ha)
  have habs : ‖r‖ ≤ 4*(M:ℝ)^2 := by
    rw [Int.norm_eq_abs,← Int.cast_abs]; exact_mod_cast abs_of_mem_squareDiffs (hT a ha) hr
  have herr := add_le_add_right (mul_le_mul_of_nonneg_right habs hη) ((S:ℝ)*e)
  exact ⟨a,ha,ha',n,hn,m,hm,hmn,rfl,zp,zm,hp,ep.trans herr,em.trans herr⟩

end Erdos773.RayLag
