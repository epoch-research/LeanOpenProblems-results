import Submission.Erdos213PellPowers

/-!
# Two-power triangles and their common characteristic

A strict triangle whose sides are powers of two is isosceles, and the
square-class of its Heron discriminant determines its exponent gap.  The
second assertion is the Pell rigidity theorem in `Erdos213PellPowers`.
-/
namespace Erdos213PowerTriangle
open Erdos213ParityResearch Erdos213CharacteristicGap Erdos213EvenPowerBounds
  Erdos213PellPowers Erdos213EquilateralArithmetic

lemma no_unique_largest_two_power (k u v : ℕ)
    (htri : (2 : ℤ)^k < (2 : ℤ)^u+(2 : ℤ)^v) : ¬ (u<k ∧ v<k) := by
  rintro ⟨hu,hv⟩
  rcases le_total u v with huv | hvu
  · have hm : (2 : ℤ)^u ≤ (2 : ℤ)^v := pow_le_pow_right₀ (by norm_num) huv
    have hn : (2 : ℤ)^(v+1) ≤ (2 : ℤ)^k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hn
    nlinarith
  · have hm : (2 : ℤ)^v ≤ (2 : ℤ)^u := pow_le_pow_right₀ (by norm_num) hvu
    have hn : (2 : ℤ)^(u+1) ≤ (2 : ℤ)^k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hn
    nlinarith

/-- In a strict triangle of two-powers the two largest exponents agree. -/
theorem two_power_triangle_isosceles (k u v : ℕ)
    (hk : (2 : ℤ)^k < (2 : ℤ)^u+(2 : ℤ)^v)
    (hu : (2 : ℤ)^u < (2 : ℤ)^k+(2 : ℤ)^v)
    (hv : (2 : ℤ)^v < (2 : ℤ)^k+(2 : ℤ)^u) :
    (u=v ∧ k≤u) ∨ (k=u ∧ v≤k) ∨ (k=v ∧ u≤k) := by
  have h1 := no_unique_largest_two_power k u v hk
  have h2 := no_unique_largest_two_power u k v hu
  have h3 := no_unique_largest_two_power v k u hv
  omega

/-- A triangle-shape certificate: one small side and two equal large sides,
with `j` the exponent gap and `m` the minimum exponent. -/
structure TwoPowerShape (a b c : ℤ) (m j : ℕ) : Prop where
  shape : (a=(2 : ℤ)^m ∧ b=(2 : ℤ)^(m+j) ∧ c=(2 : ℤ)^(m+j)) ∨
    (a=(2 : ℤ)^(m+j) ∧ b=(2 : ℤ)^m ∧ c=(2 : ℤ)^(m+j)) ∨
    (a=(2 : ℤ)^(m+j) ∧ b=(2 : ℤ)^(m+j) ∧ c=(2 : ℤ)^m)

theorem two_power_triangle_shape (k u v : ℕ)
    (hk : (2 : ℤ)^k < (2 : ℤ)^u+(2 : ℤ)^v)
    (hu : (2 : ℤ)^u < (2 : ℤ)^k+(2 : ℤ)^v)
    (hv : (2 : ℤ)^v < (2 : ℤ)^k+(2 : ℤ)^u) :
    ∃ m j, TwoPowerShape ((2 : ℤ)^k) ((2 : ℤ)^u) ((2 : ℤ)^v) m j := by
  rcases two_power_triangle_isosceles k u v hk hu hv with h | h | h
  · refine ⟨k,u-k,?_⟩
    constructor
    left
    have he : k+(u-k)=u := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [he]
    · rw [he,h.1]
  · refine ⟨v,k-v,?_⟩
    constructor
    right; right
    have he : v+(k-v)=k := by omega
    refine ⟨?_, ?_, rfl⟩
    · rw [he]
    · rw [he,h.1]
  · refine ⟨u,k-u,?_⟩
    constructor
    right; left
    have he : u+(k-u)=k := by omega
    refine ⟨?_, rfl, ?_⟩
    · rw [he]
    · rw [he,h.1]

/-- Relative to the first side, the equal-gap isosceles triangle has
one of three orientation types. -/
theorem TwoPowerShape.base_cases {a b c : ℤ} {m j : ℕ}
    (h : TwoPowerShape a b c m j) :
    (b=a*(2 : ℤ)^j ∧ c=a*(2 : ℤ)^j) ∨
    (a=b*(2 : ℤ)^j ∧ c=a) ∨ (a=c*(2 : ℤ)^j ∧ b=a) := by
  have he : (2 : ℤ)^(m+j) = (2 : ℤ)^m*(2 : ℤ)^j := pow_add 2 m j
  rcases h.shape with h | h | h
  · obtain ⟨ha,hb,hc⟩ := h
    left
    rw [ha,hb,hc,he]
    exact ⟨rfl,rfl⟩
  · obtain ⟨ha,hb,hc⟩ := h
    right; left
    rw [ha,hb,hc,he]
    exact ⟨rfl,rfl⟩
  · obtain ⟨ha,hb,hc⟩ := h
    right; right
    rw [ha,hb,hc,he]
    exact ⟨rfl,rfl⟩

/-- Its Heron discriminant is a square times `2^(2j+2)-1`. -/
theorem TwoPowerShape.heron {a b c : ℤ} {m j : ℕ} (h : TwoPowerShape a b c m j) :
    heronSq (a^2) (b^2) (c^2) = ((2 : ℤ)^m)^4 * (((2 : ℤ)^(j+1))^2-1) := by
  have he : (2 : ℤ)^(m+j) = (2 : ℤ)^m*(2 : ℤ)^j := pow_add 2 m j
  rcases h.shape with h | h | h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;>
    rw [he,pow_succ] <;> simp only [heronSq] <;> ring

/-- Disjoint triangles of two-power sides must have the same exponent gap
if their Heron discriminants have the same square class. -/
theorem two_power_shapes_same_gap {a b c x y z : ℤ} {m j n k : ℕ}
    (h1 : TwoPowerShape a b c m j) (h2 : TwoPowerShape x y z n k)
    (w : ℤ) (hprod : heronSq (a^2) (b^2) (c^2) *
      heronSq (x^2) (y^2) (z^2) = w^2) : j=k := by
  rw [h1.heron,h2.heron] at hprod
  have hprod' : (((2 : ℤ)^m)^2*((2 : ℤ)^n)^2)^2 *
      ((((2 : ℤ)^(j+1))^2-1)*(((2 : ℤ)^(k+1))^2-1)) = w^2 := by
    nlinarith only [hprod]
  obtain ⟨q,hq⟩ := square_after_cancel_square_factor
    (((2 : ℤ)^m)^2*((2 : ℤ)^n)^2) _ w (by positivity) hprod'
  have he := two_power_minus_one_squareclasses_distinct (j+1) (k+1)
    (by omega) (by omega) q hq
  omega

#print axioms no_unique_largest_two_power
#print axioms two_power_triangle_isosceles
#print axioms two_power_triangle_shape
#print axioms TwoPowerShape.base_cases
#print axioms TwoPowerShape.heron
#print axioms two_power_shapes_same_gap
end Erdos213PowerTriangle
