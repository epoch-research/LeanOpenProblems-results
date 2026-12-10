import FormalConjecturesUtil
/-! # Rational height on a pair of positive naturals

Triangle inequality and diameter-endpoint covering for Erdos 126.
-/
namespace E126

private lemma redNum_le_of_cross {a b x y : ℕ} (ha : 0 < a) (hx : 0 < x)
    (he : a * y = b * x) : a / (a.gcd b) ≤ x := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h : (a / (a.gcd b)) * y = (b / (a.gcd b)) * x := by
    apply Nat.mul_right_cancel hg
    calc
      (a / a.gcd b * y) * a.gcd b = (a / a.gcd b * a.gcd b) * y := by ac_rfl
      _ = a * y := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a b)]
      _ = b * x := he
      _ = (b / a.gcd b * a.gcd b) * x := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
      _ = (b / a.gcd b * x) * a.gcd b := by ac_rfl
  have hd : a / (a.gcd b) ∣ b / (a.gcd b) * x := ⟨y, h.symm⟩
  exact Nat.le_of_dvd hx <| (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left hd

/-- The maximum of the reduced numerator and denominator of a ratio. -/
def ratioSize (a b : ℕ) : ℕ := max a b / a.gcd b

theorem ratioSize_eq_max (a b : ℕ) : ratioSize a b = max (a / a.gcd b) (b / a.gcd b) :=
  (show Monotone (fun x : ℕ ↦ x / (a.gcd b)) from fun _ _ h => Nat.div_le_div_right h).map_max

theorem ratioSize_pos {a b : ℕ} (ha : 0 < a) : 0 < ratioSize a b := by
  rw [ratioSize_eq_max]
  exact lt_of_lt_of_le (Nat.div_pos (Nat.gcd_le_left b ha) (Nat.gcd_pos_of_pos_left b ha)) (le_max_left ..)

theorem ratioSize_comm (a b : ℕ) : ratioSize a b = ratioSize b a := by
  simp only [ratioSize, max_comm, Nat.gcd_comm]

theorem ratioSize_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ratioSize a c ≤ ratioSize a b * ratioSize b c := by
  let f := a.gcd b
  let g := b.gcd c
  have hf : 0 < f := Nat.gcd_pos_of_pos_left b ha
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c hb
  have he : a * ((b / f) * (c / g)) = c * ((a / f) * (b / g)) := by
    apply Nat.mul_right_cancel (Nat.mul_pos hf hg)
    calc
      a * (b / f * (c / g)) * (f * g) = a * (b / f * f) * (c / g * g) := by ac_rfl
      _ = a * b * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right a b), Nat.div_mul_cancel (Nat.gcd_dvd_right b c)]
      _ = c * (a / f * f) * (b / g * g) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a b), Nat.div_mul_cancel (Nat.gcd_dvd_left b c)]; ac_rfl
      _ = c * (a / f * (b / g)) * (f * g) := by ac_rfl
  have h1 : a / a.gcd c ≤ a / f * (b / g) := redNum_le_of_cross ha
    (Nat.mul_pos (Nat.div_pos (Nat.gcd_le_left b ha) hf) (Nat.div_pos (Nat.gcd_le_left c hb) hg)) he
  have h2 : c / a.gcd c ≤ (b / f) * (c / g) := by
    rw [Nat.gcd_comm a c]
    exact redNum_le_of_cross hc (Nat.mul_pos (Nat.div_pos (Nat.gcd_le_right a hb) hf)
      (Nat.div_pos (Nat.gcd_le_right b hc) hg)) he.symm
  rw [ratioSize_eq_max a c, ratioSize_eq_max a b, ratioSize_eq_max b c]
  exact max_le (h1.trans (Nat.mul_le_mul (le_max_left ..) (le_max_left ..)))
    (h2.trans (Nat.mul_le_mul (le_max_right ..) (le_max_right ..)))

/-- The logarithmic rational height. -/
noncomputable def ratioHeight (a b : ℕ) : ℝ := Real.log (ratioSize a b : ℝ)

theorem ratioHeight_eq_log_div {a b : ℕ} (ha : 0 < a) :
    ratioHeight a b = Real.log ((max a b : ℕ) / (a.gcd b : ℝ)) := by
  change Real.log ((max a b / a.gcd b : ℕ) : ℝ) = _
  congr 1
  apply Nat.cast_div _ (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left b ha)).ne'
  rcases le_total a b with H | H
  · rw [max_eq_right H]; exact Nat.gcd_dvd_right a b
  · rw [max_eq_left H]; exact Nat.gcd_dvd_left a b

theorem ratioHeight_comm (a b : ℕ) : ratioHeight a b = ratioHeight b a := by rw [ratioHeight, ratioHeight, ratioSize_comm a b]

theorem ratioHeight_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ratioHeight a c ≤ ratioHeight a b + ratioHeight b c := by
  simp only [ratioHeight]
  rw [← Real.log_mul (Nat.cast_pos.mpr (ratioSize_pos ha)).ne' (Nat.cast_pos.mpr (ratioSize_pos hb)).ne']
  exact Real.log_le_log (Nat.cast_pos.mpr (ratioSize_pos ha)) (by exact_mod_cast ratioSize_triangle ha hb hc)

/-- Every vertex is farther than a quarter of the endpoint distance from some endpoint.
    Strict quarter (instead of non-strict half) is convenient for far-bucket estimates. -/
theorem card_le_add_two_far_cards (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a)
    {b t : ℕ} (hb : 0 < b) (ht : 0 < t) {L : ℝ} (hL : 2 * L < ratioHeight b t) :
    A.card ≤ (A.filter (fun a ↦ L < ratioHeight b a)).card + (A.filter (fun a ↦ L < ratioHeight t a)).card := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro a ha
  have h := ratioHeight_triangle hb (hA a ha) ht
  rw [ratioHeight_comm a t] at h
  by_cases h' : L < ratioHeight b a
  · exact Finset.mem_union_left _ <| Finset.mem_filter.mpr ⟨ha, h'⟩
  · exact Finset.mem_union_right _ <| Finset.mem_filter.mpr ⟨ha, by linarith [not_lt.mp h']⟩

end E126
