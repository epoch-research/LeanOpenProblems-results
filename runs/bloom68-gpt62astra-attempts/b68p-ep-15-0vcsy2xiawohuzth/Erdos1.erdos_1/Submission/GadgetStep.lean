import Submission.Framework

/-! A rounding gate followed by a correct gadget, and the serial composition of two such stages. -/

namespace RootReset

/-- Weights for the new gate digit and the digits of the old gadget. -/
def stageW {ι : Type} (Q M : ℤ) (w : ι → ℤ) : (Unit ⊕ ι) → ℤ :=
  Sum.elim (fun _ => M) (fun i => Q * w i)

/-- Weights of the two stages after eliminating their intermediate output. -/
def pairW {ι : Type} (Q D M l : ℤ) (w : ι → ℤ) : ((Unit ⊕ ι) ⊕ (Unit ⊕ ι)) → ℤ :=
  Sum.elim (fun i => (Q * D - l * M) * stageW Q M w i)
    (fun i => (Q * D) * stageW Q M w i)

/-- Undo the elimination of an integer wire: `b ∣ a*u` and coprimality give `b ∣ u`. -/
private theorem recoverWire {a b u v : ℤ} (hab : IsCoprime a b) (hb : b ≠ 0)
    (h : b * v = a * u) : ∃ z : ℤ, u = b * z ∧ v = a * z := by
  obtain ⟨z, hz⟩ := hab.symm.dvd_of_dvd_mul_left (show b ∣ a * u from ⟨v, h.symm⟩)
  refine ⟨z, hz, mul_left_cancel₀ hb ?_⟩
  rw [h, hz, mul_left_comm]

/-- The ideal gate numerator lies between `Q * min t s` and `Q * max t s`.
An error strictly smaller than `Q` cannot move its integer quotient past either endpoint. -/
private theorem gateBounds {Q p t s c e : ℤ} (hQ : 0 < Q) (hp : 0 ≤ p) (hpQ : p ≤ Q)
    (he : |e| < Q) (h : (Q - p) * t + p * s + e = Q * c) :
    min t s ≤ c ∧ c ≤ max t s := by
  obtain ⟨he₁, he₂⟩ := abs_lt.mp he
  have hlo := add_le_add
    (mul_le_mul_of_nonneg_left (min_le_left t s) (sub_nonneg.mpr hpQ))
    (mul_le_mul_of_nonneg_left (min_le_right t s) hp)
  have hhi := add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left t s) (sub_nonneg.mpr hpQ))
    (mul_le_mul_of_nonneg_left (le_max_right t s) hp)
  constructor
  · by_contra! hlt
    have hstep : c + 1 ≤ min t s := by omega
    linarith only [mul_le_mul_of_nonneg_left hstep hQ.le, hlo, he₁, h]
  · by_contra! hlt
    have hstep : max t s + 1 ≤ c := by omega
    linarith only [mul_le_mul_of_nonneg_left hstep hQ.le, hhi, he₂, h]

/-- One stage has reset sum `p * (t - s)` rather than `Q * (t - s)`. -/
private theorem stageCorrect {ι : Type} [Fintype ι] {Q D M p : ℤ} {w : ι → ℤ}
    (hc : Correct Q D M w) (hQ : 0 < Q) (hp : 0 ≤ p) (hpQ : p ≤ Q) (hm : IsCoprime M Q)
    (t s y : ℤ) (e : (Unit ⊕ ι) → ℤ) (he : ∀ i, |e i| < Q)
    (hy : (Q * D) * y = (Q * D - p * M) * t + (p * M) * s + ∑ i, stageW Q M w i * e i) :
    (min t s ≤ y ∧ y ≤ max t s) ∧
    (y = t → ∑ i, e i = p * (t - s)) ∧
    (t = s → ∀ i, e i = 0) := by
  let E := ∑ i, w i * e (.inr i)
  have hsum : ∑ i, stageW Q M w i * e i = M * e (.inl ()) + Q * E := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [stageW, Sum.elim_inl, Sum.elim_inr, E, Finset.mul_sum, mul_assoc]
  rw [hsum] at hy
  have hfactor : Q * (D * y - (D - M) * t - E) = M * ((Q - p) * t + p * s + e (.inl ())) := by
    linear_combination hy
  obtain ⟨c, hgate, hrest⟩ := recoverWire hm hQ.ne' hfactor
  have hcs := gateBounds hQ hp hpQ (he (.inl ())) hgate
  have hold : D * y = (D - M) * t + M * c + E := by linear_combination hrest
  obtain ⟨hyc, hreset, hzero⟩ := hc t c y (fun i => e (.inr i)) (fun i => he (.inr i)) hold
  refine ⟨⟨(le_min (min_le_left t s) hcs.1).trans hyc.1,
    hyc.2.trans (max_le (le_max_left t s) hcs.2)⟩, ?_, ?_⟩
  · intro hyt
    rw [Fintype.sum_sum_type, Fintype.sum_unique, hreset hyt]
    linear_combination hgate
  · intro hts
    subst s
    have htc : t = c := le_antisymm (by simpa using hcs.1) (by simpa using hcs.2)
    subst c
    rintro (u | i)
    · cases u
      linear_combination hgate
    · exact hzero rfl i

/-- Serial composition of a `k` stage from `(t,s)` to `y` and an `l` stage from `(y,s)` to `x`. -/
theorem pairCorrect {ι : Type} [Fintype ι] {Q D M k l : ℤ} {w : ι → ℤ}
    (hc : Correct Q D M w) (hQ : 0 < Q) (hD : 0 < D) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hkl : k + l = Q) (hm : IsCoprime M Q) (hg : IsCoprime (Q * D - l * M) (Q * D)) :
    Correct Q ((Q * D) ^ 2) (Q * (Q * D) * M - k * l * M ^ 2) (pairW Q D M l w) := by
  have hkQ : k ≤ Q := by omega
  have hlQ : l ≤ Q := by omega
  intro t s x e he hx
  set g := Q * D
  let e₁ : (Unit ⊕ ι) → ℤ := fun i => e (.inl i)
  let e₂ : (Unit ⊕ ι) → ℤ := fun i => e (.inr i)
  let E₁ := ∑ i, stageW Q M w i * e₁ i
  let E₂ := ∑ i, stageW Q M w i * e₂ i
  have hsum : ∑ i, pairW Q D M l w i * e i = (g - l * M) * E₁ + g * E₂ := by
    rw [Fintype.sum_sum_type]
    simp only [pairW, Sum.elim_inl, Sum.elim_inr, E₁, E₂, e₁, e₂, g, Finset.mul_sum, mul_assoc]
  rw [hsum] at hx
  -- The first stage numerator times `(g - l*M)` is a multiple of `g`.
  have hfactor : g * (g * x - l * M * s - E₂) =
      (g - l * M) * ((g - k * M) * t + k * M * s + E₁) := by
    linear_combination hx + (g * M * (t - s)) * hkl
  obtain ⟨y, hfirst, hlast⟩ := recoverWire hg (mul_pos hQ hD).ne' hfactor
  have hsecond : g * x = (g - l * M) * y + l * M * s + E₂ := by linear_combination hlast
  obtain ⟨hys, hr₁, hz₁⟩ := stageCorrect hc hQ hk hkQ hm t s y e₁ (fun i => he (.inl i)) hfirst.symm
  obtain ⟨hxs, hr₂, hz₂⟩ := stageCorrect hc hQ hl hlQ hm y s x e₂ (fun i => he (.inr i)) hsecond
  refine ⟨⟨(le_min hys.1 (min_le_right t s)).trans hxs.1,
    hxs.2.trans (max_le hys.2 (le_max_right t s))⟩, ?_, ?_⟩
  · intro hxt
    subst x
    have hyt : y = t := Set.eq_of_mem_uIcc_of_mem_uIcc (c := s) hys hxs
    rw [Fintype.sum_sum_type]
    change (∑ i, e₁ i) + (∑ i, e₂ i) = Q * (t - s)
    rw [hr₁ hyt, hr₂ hyt.symm, hyt, ← add_mul, hkl]
  · intro hts
    subst s
    have hyt : y = t := le_antisymm (by simpa using hys.2) (by simpa using hys.1)
    rintro (i | i)
    · exact hz₁ rfl i
    · exact hz₂ hyt i

end RootReset
