import Mathlib

/-! Finite sign expansion for the sums of curvature-mask representation counts. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66

open scoped BigOperators

/-- A fiber of curvature pairs with fixed curvature sum. The correction term
for a nonempty subset of the shared digits is its signed correlation times a
product of discriminant signs, all of absolute value at most one. -/
theorem signProductFiber_bound {ι α : Type*}
    (w : Finset ι) (s : Finset α) (F : ι → α → ℝ) (η : ι → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hη : ∀ i ∈ w, |η i| ≤ 1)
    (hF : ∀ K ⊆ w, K.Nonempty → |∑ p ∈ s, ∏ i ∈ K, F i p| ≤ b) :
    |(∑ p ∈ s, ∏ i ∈ w, (1 + F i p * η i)) - s.card| ≤ 2 ^ w.card * b := by
  classical
  let φ : Finset ι → ℝ := fun K => (∑ p ∈ s, ∏ i ∈ K, F i p) * ∏ i ∈ K, η i
  have expand : (∑ p ∈ s, ∏ i ∈ w, (1 + F i p * η i)) = ∑ K ∈ w.powerset, φ K := by
    simp_rw [Finset.prod_one_add, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun K _ => (Finset.sum_mul ..).symm
  have h0 : φ ∅ = s.card := by simp [φ]
  have hcard : ((w.powerset.erase ∅).card : ℝ) ≤ 2 ^ w.card := by
    exact_mod_cast ((Finset.card_erase_le (s := w.powerset) (a := ∅)).trans_eq w.card_powerset)
  rw [expand, ← h0, ← Finset.sum_erase_eq_sub (by simp : ∅ ∈ w.powerset)]
  calc
    _ ≤ ∑ K ∈ w.powerset.erase ∅, |φ K| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _K ∈ w.powerset.erase ∅, b := by
      refine Finset.sum_le_sum fun K hK => ?_
      obtain ⟨hKn, hKs⟩ := Finset.mem_erase.mp hK
      have hsub := Finset.mem_powerset.mp hKs
      have hprod : |∏ i ∈ K, η i| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i hi => hη i (hsub hi))
      calc
        |φ K| = |∑ p ∈ s, ∏ i ∈ K, F i p| * |∏ i ∈ K, η i| := abs_mul _ _
        _ ≤ |∑ p ∈ s, ∏ i ∈ K, F i p| := mul_le_of_le_one_right (abs_nonneg _) hprod
        _ ≤ b := hF K hsub (Finset.nonempty_iff_ne_empty.mpr hKn)
    _ = ((w.powerset.erase ∅).card : ℝ) * b := by simp
    _ ≤ 2 ^ w.card * b := mul_le_mul_of_nonneg_right hcard hb

/-- Sum over all allowed curvature pairs, grouped by the actual curvature sum
`label`.  For example the pairs can be `(u,v)` indexing the two masks, with
`F i (u,v) = ξ i u * ξ i v` and `η i H` the common discriminant sign. -/
theorem signProductSum_bound {ι α κ : Type*} [DecidableEq κ]
    (w : Finset ι) (s : Finset α) (t : Finset κ) (label : α → κ)
    (hmap : ∀ p ∈ s, label p ∈ t) (F : ι → α → ℝ) (η : ι → κ → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hη : ∀ i ∈ w, ∀ h ∈ t, |η i h| ≤ 1)
    (hF : ∀ h ∈ t, ∀ K ⊆ w, K.Nonempty →
      |∑ p ∈ s with label p = h, ∏ i ∈ K, F i p| ≤ b) :
    |(∑ p ∈ s, ∏ i ∈ w, (1 + F i p * η i (label p))) - s.card| ≤
      t.card * (2 ^ w.card * b) := by
  classical
  let D : α → ℝ := fun p => (∏ i ∈ w, (1 + F i p * η i (label p))) - 1
  change |(∑ p ∈ s, ∏ i ∈ w, (1 + F i p * η i (label p))) - s.card| ≤ _
  have heq : (∑ p ∈ s, ∏ i ∈ w, (1 + F i p * η i (label p))) - s.card = ∑ p ∈ s, D p := by
    simp [D, Finset.sum_sub_distrib]
  rw [heq, ← Finset.sum_fiberwise_of_maps_to hmap D]
  calc
    _ ≤ ∑ h ∈ t, |∑ p ∈ s with label p = h, D p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ t, (2 ^ w.card * b) := by
      refine Finset.sum_le_sum fun h hh => ?_
      let s' := s.filter fun p => label p = h
      have fiberEq : (∑ p ∈ s', D p) = ∑ p ∈ s', ((∏ i ∈ w, (1 + F i p * η i h)) - 1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [D, (Finset.mem_filter.mp hp).2]
      change |∑ p ∈ s', D p| ≤ _
      rw [fiberEq, Finset.sum_sub_distrib]
      simpa using signProductFiber_bound w s' F (fun i => η i h) b hb
        (fun i hi => hη i hi h hh) (hF h hh)
    _ = t.card * (2 ^ w.card * b) := by simp

/-- All pairs with the specified sum in the common low tag modulus `j`. -/
def curvaturePairs (j J t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range j) ×ˢ (Finset.range J)).filter (fun p => (p.1+p.2) % j = t)

theorem mem_curvaturePairs {j J t u v : ℕ} :
    (u,v) ∈ curvaturePairs j J t ↔ u < j ∧ v < J ∧ (u+v) % j = t := by
  simp [curvaturePairs, and_assoc]

/-- Each large tag `v` can be paired with exactly one small tag `u`. -/
theorem card_curvaturePairs (j J t : ℕ) (hj : 0 < j) (ht : t < j) : (curvaturePairs j J t).card = J := by
  let u := fun v : ℕ => (t + j - (v % j)) % j
  have hmod (v : ℕ) : (u v + v) % j = t := by
    have hv := Nat.mod_lt v hj
    change (((t+j - v%j)%j)+v)%j=t
    have hv' := (Nat.mod_modEq (t+j-v%j) j).add (Nat.mod_modEq v j).symm
    rw [Nat.sub_add_cancel (show v % j ≤ t+j by omega)] at hv'
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ht] using hv'
  have huniq (v u' : ℕ) (hu' : u'<j) (huv : (u'+v)%j=t) : u' = u v := by
    have hh : u'+v ≡ u v + v [MOD j] := huv.trans (hmod v).symm
    exact (hh.add_right_cancel' v).eq_of_lt_of_lt hu' (Nat.mod_lt _ hj)
  have hpairs : curvaturePairs j J t = (Finset.range J).image fun v => (u v,v) := by
    ext ⟨u',v⟩
    rw [mem_curvaturePairs, Finset.mem_image]
    constructor
    · rintro ⟨hu',hv,huv⟩
      exact ⟨v, Finset.mem_range.mpr hv, Prod.ext (huniq v u' hu' huv).symm rfl⟩
    · rintro ⟨v',hv',heq⟩
      cases heq
      exact ⟨Nat.mod_lt _ hj, Finset.mem_range.mp hv', hmod _⟩
  rw [hpairs, Finset.card_image_of_injective _ (fun _ _ hh => congrArg Prod.snd hh), Finset.card_range]

/-- Possible actual sums for a prescribed residue `t` in the range of a
common label pair. -/
def curvatureSums (j J t : ℕ) : Finset ℕ :=
  (Finset.range (J / j + 1)).image fun q => t+j*q

theorem card_curvatureSums_le (j J t : ℕ) : (curvatureSums j J t).card ≤ J / j + 1 := by
  simpa [curvatureSums] using (Finset.card_image_le (s := Finset.range (J/j+1)) (f := fun q => t+j*q))

theorem curvature_sum_mem {j J t : ℕ} (hj : 0<j) (hd : j ∣ J) {p : ℕ × ℕ}
    (hp : p ∈ curvaturePairs j J t) : p.1 + p.2 ∈ curvatureSums j J t := by
  obtain ⟨u,v⟩ := p
  obtain ⟨hu,hv,ht⟩ := mem_curvaturePairs.mp hp
  refine Finset.mem_image.mpr ⟨(u+v)/j, Finset.mem_range.mpr ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hj, Nat.add_mul, Nat.div_mul_cancel hd, Nat.one_mul]
    omega
  · simpa only [ht] using Nat.mod_add_div (u+v) j

/-- A configuration consists of an actual tag sum, two endpoints of a tag
support interval, and a set of shared sign rows.  Each of the first three
indices lies in an explicitly bounded finite range. -/
abbrev SignConfiguration (J : ℕ) {ι : Type*} (w : Finset ι) :=
  Fin (2*J+1) × (Fin (J+1) × Fin (J+1)) × ↥w.powerset

theorem card_signConfiguration {ι : Type*} (J : ℕ) (w : Finset ι) :
    Fintype.card (SignConfiguration J w) = (2*J+1) * ((J+1)^2 * 2^w.card) := by
  simp [SignConfiguration, Fintype.card_prod, sq]

/-- Fixing the actual sum removes the congruence condition. What is left
is a single truncated interval of values of the small tag. -/
theorem curvatureFiber_eq_image {j J t H : ℕ} (hH : H%j = t) :
    (curvaturePairs j J t).filter (fun p => p.1+p.2 = H) =
    (Finset.Ico (H+1-J) (min (H+1) j)).image fun u => (u,H-u) := by
  ext ⟨u,v⟩
  simp only [Finset.mem_filter, mem_curvaturePairs, Finset.mem_image, Finset.mem_Ico,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hu,hv,ht⟩,hs⟩
    exact ⟨u, ⟨by omega, by omega⟩, rfl, by omega⟩
  · rintro ⟨u',⟨hul,huh⟩,rfl,rfl⟩
    have hs : u'+(H-u')=H := by omega
    exact ⟨⟨by omega, by omega, by rwa [hs]⟩,hs⟩

theorem sum_curvatureFiber {j J t H : ℕ} {M : Type*} [AddCommMonoid M]
    (hH : H%j=t) (f : ℕ × ℕ → M) :
    ∑ p ∈ curvaturePairs j J t with p.1+p.2=H, f p =
      ∑ u ∈ Finset.Ico (H+1-J) (min (H+1) j), f (u,H-u) := by
  rw [curvatureFiber_eq_image hH, Finset.sum_image]
  exact fun _ _ _ _ hh => congrArg Prod.fst hh

/-- If `j ∣ J`, an admissible ordered type pair contributes to exactly one of
at most `J / j + 1` profiles. Cancellation on the truncated antidiagonals
gives the relative mean estimate after multiplying the digit multiplicities. -/
theorem signProductCyclic_bound {ι : Type*} (w : Finset ι) (j J t : ℕ)
    (hj : 0 < j) (ht : t < j) (hd : j ∣ J) (ξ η : ι → ℕ → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hη : ∀ i ∈ w, ∀ H < j+J, |η i H| ≤ 1)
    (hcor : ∀ H < j+J, ∀ K ⊆ w, K.Nonempty →
      |∑ u ∈ Finset.Ico (H+1-J) (min (H+1) j), ∏ i ∈ K, (ξ i u * ξ i (H-u))| ≤ b) :
    |(∑ p ∈ curvaturePairs j J t, ∏ i ∈ w,
      (1 + (ξ i p.1 * ξ i p.2) * η i (p.1+p.2))) - J| ≤ (J/j+1 : ℕ) * (2^w.card * b) := by
  classical
  have bounds (H : ℕ) (hh : H ∈ curvatureSums j J t) : H < j+J ∧ H%j=t := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hh
    have hle : j*r ≤ J := calc
      j*r ≤ j*(J/j) := Nat.mul_le_mul_left _ (show r≤J/j from Nat.le_of_lt_succ (Finset.mem_range.mp hr))
      _ = J := by rw [Nat.mul_comm, Nat.div_mul_cancel hd]
    exact ⟨by omega, by simp [Nat.mod_eq_of_lt ht]⟩
  have hh := signProductSum_bound w (curvaturePairs j J t) (curvatureSums j J t)
    (fun p => p.1+p.2) (fun _ hp => curvature_sum_mem hj hd hp)
    (fun i p => ξ i p.1 * ξ i p.2) η b hb (fun i hi H hH => hη i hi H (bounds H hH).1)
    (by
      intro H hH K hKw hK
      rw [sum_curvatureFiber (bounds H hH).2]
      exact hcor H (bounds H hH).1 K hKw hK)
  rw [card_curvaturePairs j J t hj ht] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_curvatureSums_le j J t) (by positivity))

end Erdos66
