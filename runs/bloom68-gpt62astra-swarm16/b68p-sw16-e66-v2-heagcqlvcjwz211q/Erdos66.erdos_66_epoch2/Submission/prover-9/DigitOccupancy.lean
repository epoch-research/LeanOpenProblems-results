import FormalConjecturesUtil

/-! # Interval occupancy for products of sparse digit sets

Graph digits with bounded fibers of their upper half obey a square-root bound in arbitrary
intervals.  This bound tensorizes in mixed radix, up to a fixed constant per digit. -/

namespace Erdos66.Digit
open Finset

/-- Portion of a finite integer set in a half-open interval. -/
def slice (A : Finset ℕ) (a R : ℕ) : Finset ℕ := A ∩ Ico a (a+R)

@[simp] lemma mem_slice {A : Finset ℕ} {a R x : ℕ} :
    x ∈ slice A a R ↔ x ∈ A ∧ a ≤ x ∧ x < a+R := by simp [slice]

/-- Square-root upper bound for occupancy in every interval, including intervals longer
than the period. -/
def RootBound (A : Finset ℕ) (c : ℝ) := ∀ a R, ((slice A a R).card : ℝ) ≤ c*Real.sqrt R

lemma card_slice_le (A : Finset ℕ) (a R : ℕ) : #(slice A a R) ≤ R := by
  simpa only [slice, Nat.card_Ico, Nat.add_sub_cancel_left] using
    card_le_card (inter_subset_right : A ∩ Ico a (a+R) ⊆ _)

/-- Digits from `L` and `H`, stacked with radix `m` of the low digit. -/
def stack (m : ℕ) (L H : Finset ℕ) : Finset ℕ := H.biUnion fun h ↦ L.image (· + m*h)

lemma quotient_window {z a R m : ℕ} (hz : a ≤ z) (hz' : z < a+R) :
    a/m ≤ z/m ∧ z/m < a/m + (R/m+2) := by
  refine ⟨Nat.div_le_div_right hz, ?_⟩
  have := Nat.div_le_div_right (c := m) hz'.le
  have := Nat.add_div_le_div_add_div_add_one a R m
  omega

lemma card_slice_stack {m : ℕ} (hm : 0 < m) {L H : Finset ℕ} (hl : ∀ l∈L, l < m) (a R : ℕ) :
    #(slice (stack m L H) a R) ≤ ∑ h ∈ slice H (a/m) (R/m+2), #(slice L (a-m*h) R) := by
  let T := slice H (a/m) (R/m+2)
  let F (h : ℕ) := (slice L (a-m*h) R).image (· + m*h)
  calc
    _ ≤ #(T.biUnion F) := by
      apply card_le_card; intro z hz
      obtain ⟨hz',h₁,h₂⟩ := mem_slice.mp hz
      obtain ⟨h,hh,hz''⟩ := mem_biUnion.mp hz'
      obtain ⟨l,hl',rfl⟩ := mem_image.mp hz''
      have hq := quotient_window (m := m) h₁ h₂
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (hl l hl'), Nat.zero_add] at hq
      exact mem_biUnion.mpr ⟨h,mem_slice.mpr ⟨hh,hq⟩, mem_image.mpr
        ⟨l, mem_slice.mpr ⟨hl',by omega,by omega⟩,rfl⟩⟩
    _ ≤ ∑ h ∈ T, #(F h) := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun _ _ ↦ card_image_le)

/-- A product of two digit sets preserves square-root occupancy. -/
lemma rootBound_stack {m : ℕ} (hm : 0 < m) {L H : Finset ℕ} (hl : ∀ l∈L, l < m)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 1 ≤ d) (hL : RootBound L c) (hH : RootBound H d) :
    RootBound (stack m L H) (2*c*d) := by
  intro a R
  have hLfull : slice L 0 m = L := by ext x; simp; exact hl x
  have hcard : (#L : ℝ) ≤ c*Real.sqrt m := by simpa only [hLfull] using hL 0 m
  let T := slice H (a/m) (R/m+2)
  have hmain : (#(slice (stack m L H) a R) : ℝ) ≤ ∑ h ∈ T, (#(slice L (a-m*h) R) : ℝ) := by
    exact_mod_cast card_slice_stack hm hl a R
  apply hmain.trans
  by_cases h : R < m
  · have hN : (#T : ℝ) ≤ 2 := by
      exact_mod_cast (by simpa [Nat.div_eq_of_lt h,T] using card_slice_le H (a/m) (R/m+2) : #T ≤ 2)
    calc
      _ ≤ ∑ _ ∈ T, c*Real.sqrt R := sum_le_sum fun h _ ↦ hL (a-m*h) R
      _ = #T * (c*Real.sqrt R) := by simp
      _ ≤ 2 * (c*Real.sqrt R) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hc (Real.sqrt_nonneg (R : ℝ))) (sub_nonneg.mpr hd)]
  · have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hR : (m:ℝ)≤R := by exact_mod_cast Nat.le_of_not_gt h
    have hM : ((R / m + 2 : ℕ) : ℝ) * m ≤ 4 * R := by
      have := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := R) (n := m)) hm'.le
      rw [div_mul_cancel₀ _ hm'.ne'] at this; push_cast; linarith
    have hroot : Real.sqrt (R/m+2 : ℕ) * Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt R := by
      rw [← Real.sqrt_mul (by positivity)]
      have h4 : Real.sqrt 4 = 2 := by norm_num
      simpa only [Real.sqrt_mul (by norm_num : (0:ℝ)≤4), h4] using Real.sqrt_le_sqrt hM
    have hN : (#T : ℝ) ≤ d * Real.sqrt (R/m + 2 : ℕ) := hH _ _
    calc
      _ ≤ ∑ _ ∈ T, c * Real.sqrt m := sum_le_sum fun i _ ↦ le_trans
        (by exact_mod_cast card_le_card (inter_subset_left : slice L (a-m*i) R ⊆ L)) hcard
      _ = #T * (c*Real.sqrt m) := by simp
      _ ≤ (d * Real.sqrt (R/m+2 : ℕ)) * (c * Real.sqrt m) := by gcongr
      _ = c*d*(Real.sqrt (R/m+2 : ℕ)*Real.sqrt m) := by ring
      _ ≤ c*d*(2*Real.sqrt R) := by gcongr
      _ = _ := by ring

private lemma card_le_rows (A T : Finset ℕ) (f : ℕ → ℕ) (b : ℕ) (hT : ∀ x∈A, f x ∈ T)
    (hb : ∀ i∈T, #(A.filter (fun x ↦ f x = i)) ≤ b) : #A ≤ #T*b := by
  calc
    _ ≤ #(T.biUnion (fun i ↦ A.filter (fun x ↦ f x = i))) := by
      apply card_le_card
      intro x hx
      exact mem_biUnion.mpr ⟨f x,hT x hx,mem_filter.mpr ⟨hx,rfl⟩⟩
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ T, b := sum_le_sum hb
    _ = _ := by simp

/-- An encoded square digit has square-root occupancy when all horizontal fibers
have bounded size. Translations of parabola graphs have bound `b=2`. -/
lemma rootBound_square {p b : ℕ} (hp : 0 < p) {D : Finset ℕ} (hD : ∀x∈D, x < p*p)
    (hb : ∀ h, #(D.filter fun x ↦ x/p=h) ≤ b) : RootBound D (3*b) := by
  have hfull : #D ≤ p*b := by
    have hh := card_le_rows D (range p) (· / p) b
    simpa using hh (fun x hx ↦ mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (hD x hx)))
      (fun i _ ↦ hb i)
  intro a R
  let T := Ico (a/p) (a/p+(R/p+2))
  have hmain : #(slice D a R) ≤ (R/p + 2)*b := by
    have hh := card_le_rows (slice D a R) T (· / p) b
    apply le_trans <| hh (fun x hx ↦ mem_Ico.mpr <| quotient_window (mem_slice.mp hx).2.1
      (mem_slice.mp hx).2.2) (fun i _ ↦ (card_le_card (filter_subset_filter _ inter_subset_left)).trans
        (hb i))
    simp [T]
  by_cases hR : p*p ≤ R
  · have hP : (p:ℝ) ≤ Real.sqrt R := by
      rw [Real.le_sqrt (by positivity) (by positivity),sq]; exact_mod_cast hR
    calc
      _ ≤ (p:ℝ)*b := by exact_mod_cast (card_le_card (inter_subset_left : slice D a R ⊆ D)).trans hfull
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hP (show (0:ℝ) ≤ b by positivity),
          mul_nonneg (show (0:ℝ) ≤ b by positivity) (Real.sqrt_nonneg (R:ℝ))]
  · by_cases hz : R=0
    · simp [hz,slice]
    have h₁ : (1:ℝ) ≤ Real.sqrt R := by
      have hh : (1:ℝ)≤R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      simpa using Real.sqrt_le_sqrt hh
    have h₂ : Real.sqrt R ≤ p := by
      have h₃ : (R:ℝ)≤p*p := by exact_mod_cast Nat.le_of_not_ge hR
      simpa [Real.sqrt_mul_self (show (0:ℝ)≤p by positivity)] using Real.sqrt_le_sqrt h₃
    have h₄ : ((R/p : ℕ) : ℝ) ≤ Real.sqrt R := by
      refine Nat.cast_div_le.trans ((div_le_iff₀ (by exact_mod_cast hp : (0:ℝ)<p)).mpr ?_)
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤R by positivity),
        mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg (R:ℝ))]
    calc
      _ ≤ (((R/p : ℕ) : ℝ) + 2)*b := by exact_mod_cast hmain
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ b by positivity),
                  mul_le_mul_of_nonneg_right h₄ (show (0:ℝ) ≤ b by positivity)]

end Erdos66.Digit
