import FormalConjecturesUtil

/-!
# A finite Weyl differencing estimate

A large quadratic exponential sum over a (possibly translated) integer interval yields
many lags at which twice the quadratic coefficient is nearly integral.
-/

noncomputable section

namespace E773.Weyl25

open Finset
open scoped BigOperators ComplexConjugate

/-- The additive character of period one, with positive phase. -/
def E (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

@[simp] lemma E_zero : E 0 = 1 := by simp [E]

@[simp] lemma norm_E (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  simp only [E, mul_add, Complex.ofReal_add, Complex.exp_add]

lemma conj_E (x : ℝ) : conj (E x) = E (-x) := by
  simp only [E, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg,
    Complex.ofReal_neg, neg_mul]

lemma E_sub (x y : ℝ) : E (x - y) = E x * conj (E y) := by
  rw [sub_eq_add_neg, E_add, conj_E]

lemma E_nat_mul (n : ℕ) (x : ℝ) : E ((n : ℝ) * x) = E x ^ n := by
  unfold E
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma E_int_mul (z : ℤ) (x : ℝ) : E ((z : ℝ) * x) = E x ^ z := by
  unfold E
  rw [← Complex.exp_int_mul]
  push_cast
  congr 1
  ring

@[simp] lemma E_int (z : ℤ) : E (z : ℝ) = 1 := by
  rw [E, ← Complex.exp_int_mul_two_pi_mul_I z]
  push_cast
  congr 1
  ring

@[simp] lemma E_add_int (x : ℝ) (z : ℤ) : E (x + (z : ℝ)) = E x := by
  rw [E_add, E_int, mul_one]

@[simp] lemma E_sub_int (x : ℝ) (z : ℤ) : E (x - (z : ℝ)) = E x := by
  simpa only [Int.cast_neg, sub_eq_add_neg] using E_add_int x (-z)

lemma E_chord_eq (x : ℝ) : ‖E x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [E, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp [show 2 * Real.pi * x / 2 = Real.pi * x by ring]

/-- Upper chord estimate, valid without a smallness assumption. -/
lemma E_chord_upper (x : ℝ) : ‖E x - 1‖ ≤ 2 * Real.pi * |x| := by
  simpa [E, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x))

lemma E_chord_upper_sub (x y : ℝ) : ‖E x - E y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : E x - E y = (E (x - y) - 1) * E y := by
    rw [sub_mul, ← E_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_E, mul_one]
  exact E_chord_upper _

/-- Jordan's inequality on the half-period around zero. -/
lemma E_chord_lower {x : ℝ} (hx : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖E x - 1‖ := by
  have hp : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hp
  rw [abs_mul, abs_of_pos Real.pi_pos] at hs
  rw [E_chord_eq]
  have hh : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp
  rw [hh] at hs
  linarith

lemma E_chord_lower_round (x : ℝ) : 4 * |x - round x| ≤ ‖E x - 1‖ := by
  simpa only [E_sub_int] using E_chord_lower (abs_sub_round x)

/-- Finite geometric progression with arbitrary integer starting point and constant phase. -/
lemma geom_Icc_factor (lo hi : ℤ) (t c : ℝ) :
    (∑ n ∈ Icc lo hi, E (t * (n : ℝ) + c)) =
      E (t * (lo : ℝ) + c) * ∑ k ∈ range (Icc lo hi).card, E t ^ k := by
  rw [Int.card_Icc, Int.Icc_eq_finset_map, sum_map, mul_sum]
  apply sum_congr rfl
  intro k _
  change E (t * ((lo + (k : ℤ) : ℤ) : ℝ) + c) = E _ * E t ^ k
  push_cast
  rw [← E_nat_mul, ← E_add]
  congr 1
  ring

/-- Geometric sum identity without a division (includes integral `t` and empty intervals). -/
lemma geom_Icc_mul (lo hi : ℤ) (t c : ℝ) :
    (∑ n ∈ Icc lo hi, E (t * (n : ℝ) + c)) * (E t - 1) =
      E (t * (lo : ℝ) + c) * (E t ^ (Icc lo hi).card - 1) := by
  rw [geom_Icc_factor, mul_assoc, geom_sum_mul]

lemma geom_Icc_norm_mul (lo hi : ℤ) (t c : ℝ) :
    ‖∑ n ∈ Icc lo hi, E (t * (n : ℝ) + c)‖ * ‖E t - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_Icc_mul, norm_mul, norm_E, one_mul]
  calc _ ≤ ‖E t ^ (Icc lo hi).card‖ + ‖(1 : ℂ)‖ := norm_sub_le ..
       _ = 2 := by simp [norm_pow]; norm_num

/-- A division-free inverse bound for a linear exponential sum. -/
lemma geom_Icc_return (lo hi : ℤ) (t c : ℝ) :
    |t - round t| * ‖∑ n ∈ Icc lo hi, E (t * (n : ℝ) + c)‖ ≤ 1 / 2 := by
  have h := (mul_le_mul_of_nonneg_left (E_chord_lower_round t)
    (norm_nonneg (∑ n ∈ Icc lo hi, E (t * (n : ℝ) + c)))).trans (geom_Icc_norm_mul lo hi t c)
  linarith only [h]

/-- The possible second coordinates `m` when both `m` and `m+h` belong to `[lo, hi]`. -/
def lagInterval (lo hi h : ℤ) : Finset ℤ := Icc (max lo (lo - h)) (min hi (hi - h))

lemma mem_lagInterval {lo hi h m : ℤ} :
    m ∈ lagInterval lo hi h ↔ m ∈ Icc lo hi ∧ m + h ∈ Icc lo hi := by
  simp only [lagInterval, mem_Icc, max_le_iff, le_min_iff]
  omega

/-- Group a norm-square expansion by the difference of its two indices. -/
lemma lag_decomposition {X : ℕ} {lo hi : ℤ} (hI : (Icc lo hi).card ≤ X) (f : ℤ → ℂ) :
    (∑ n ∈ Icc lo hi, f n) * conj (∑ m ∈ Icc lo hi, f m) =
      ∑ h ∈ Icc (-(X : ℤ)) (X : ℤ), ∑ m ∈ lagInterval lo hi h, f (m + h) * conj (f m) := by
  classical
  let I := Icc lo hi
  let H := Icc (-(X : ℤ)) (X : ℤ)
  have hmap : ∀ p ∈ I ×ˢ I, p.1 - p.2 ∈ H := by
    rintro ⟨n, m⟩ hp
    obtain ⟨hn, hm⟩ := mem_product.mp hp
    simp only [I, mem_Icc] at hn hm
    rw [Int.card_Icc, Int.toNat_le] at hI
    apply mem_Icc.mpr
    dsimp
    omega
  have hfiber (h : ℤ) :
      (∑ p ∈ I ×ˢ I with p.1 - p.2 = h, f p.1 * conj (f p.2)) =
        ∑ m ∈ lagInterval lo hi h, f (m + h) * conj (f m) := by
    refine sum_nbij' Prod.snd (fun m => (m + h, m)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
    · rintro ⟨n, m⟩ hp
      obtain ⟨hpI, heq⟩ := mem_filter.mp hp
      obtain ⟨hn, hm⟩ := mem_product.mp hpI
      have he : m + h = n := by change n - m = h at heq; omega
      exact mem_lagInterval.mpr ⟨hm, he.symm ▸ hn⟩
    · intro m hm
      obtain ⟨hm, hn⟩ := mem_lagInterval.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hn, hm⟩, by dsimp; omega⟩
    · rintro ⟨n, m⟩ hp
      have heq : n - m = h := (mem_filter.mp hp).2
      exact Prod.ext (by dsimp; omega) rfl
    · rintro ⟨n, m⟩ hp
      have heq : n - m = h := (mem_filter.mp hp).2
      change f n * conj (f m) = f (m + h) * conj (f m)
      rw [show m + h = n by omega]
  calc
    _ = ∑ p ∈ I ×ˢ I, f p.1 * conj (f p.2) := by
      change (∑ n ∈ I, f n) * conj (∑ m ∈ I, f m) = _
      rw [map_sum, sum_mul_sum, sum_product]
    _ = ∑ h ∈ H, ∑ p ∈ I ×ˢ I with p.1 - p.2 = h, f p.1 * conj (f p.2) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ = _ := sum_congr rfl fun h _ => hfiber h

/-- The sum on the `h`-th diagonal of the quadratic norm-square expansion. -/
def lagSum (lo hi : ℤ) (a b : ℝ) (h : ℤ) : ℂ :=
  ∑ m ∈ lagInterval lo hi h,
    E ((h : ℝ) * (2 * a) * (m : ℝ) + (a * (h : ℝ) ^ 2 + b * (h : ℝ)))

lemma quad_energy_le {X : ℕ} {lo hi : ℤ} (hI : (Icc lo hi).card ≤ X) (a b : ℝ) :
    ‖∑ n ∈ Icc lo hi, E (a * (n : ℝ) ^ 2 + b * n)‖ ^ 2 ≤
      ∑ h ∈ Icc (-(X : ℤ)) (X : ℤ), ‖lagSum lo hi a b h‖ := by
  let f : ℤ → ℂ := fun n => E (a * (n : ℝ) ^ 2 + b * n)
  have hpoly (m h : ℤ) : f (m + h) * conj (f m) =
      E ((h : ℝ) * (2 * a) * (m : ℝ) + (a * (h : ℝ) ^ 2 + b * (h : ℝ))) := by
    dsimp only [f]
    rw [← E_sub]
    push_cast
    congr 1
    ring
  calc
    _ = ‖(∑ n ∈ Icc lo hi, f n) * conj (∑ n ∈ Icc lo hi, f n)‖ := by
      rw [norm_mul, Complex.norm_conj, ← sq]
    _ = ‖∑ h ∈ Icc (-(X : ℤ)) (X : ℤ), lagSum lo hi a b h‖ := by
      rw [lag_decomposition hI]
      simp only [hpoly, lagSum]
    _ ≤ _ := norm_sum_le ..

lemma lagSum_norm_le {X : ℕ} {lo hi : ℤ} (hI : (Icc lo hi).card ≤ X) (a b : ℝ) (h : ℤ) :
    ‖lagSum lo hi a b h‖ ≤ X := by
  have hsub : lagInterval lo hi h ⊆ Icc lo hi := fun _ hm => (mem_lagInterval.mp hm).1
  calc
    _ ≤ ∑ m ∈ lagInterval lo hi h,
        ‖E ((h : ℝ) * (2 * a) * (m : ℝ) + (a * (h : ℝ) ^ 2 + b * (h : ℝ)))‖ := norm_sum_le ..
    _ = ((lagInterval lo hi h).card : ℝ) := by simp
    _ ≤ (X : ℝ) := by exact_mod_cast (card_le_card hsub).trans hI

lemma lagSum_return (lo hi : ℤ) (a b : ℝ) (h : ℤ) :
    |(h : ℝ) * (2 * a) - round ((h : ℝ) * (2 * a))| * ‖lagSum lo hi a b h‖ ≤ 1 / 2 :=
  geom_Icc_return _ _ _ _

/-- Explicit-constant form of `many_lags`. Only positivity of the ambient length is needed. -/
theorem many_lags_explicit {X K : ℕ} (hX : 0 < X) {lo hi : ℤ} (hI : (Icc lo hi).card ≤ X)
    {a b : ℝ} (hbig : (X : ℝ) ≤ K * ‖∑ n ∈ Icc lo hi, E (a * (n : ℝ) ^ 2 + b * n)‖) :
    ∃ S : Finset ℤ, S ⊆ Icc (-(X : ℤ)) (X : ℤ) ∧ X ≤ 4 * K ^ 2 * S.card ∧
      ∀ h ∈ S, ∃ z : ℤ, |(h : ℝ) * (2 * a) - z| * (X : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by
  classical
  let H := Icc (-(X : ℤ)) (X : ℤ)
  let C : ℝ := 4 * (K : ℝ) ^ 2
  let F : ℤ → ℝ := fun h => C * ‖lagSum lo hi a b h‖
  let S := H.filter (fun h => (X : ℝ) ≤ F h)
  have hsub : S ⊆ H := filter_subset ..
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  let W := ∑ n ∈ Icc lo hi, E (a * (n : ℝ) ^ 2 + b * n)
  have hmass : 4 * (X : ℝ) ^ 2 ≤ ∑ h ∈ H, F h := calc
    _ ≤ 4 * ((K : ℝ) * ‖W‖) ^ 2 := by
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx.le (by positivity)).mpr hbig) (by norm_num)
    _ = C * ‖W‖ ^ 2 := by dsimp [C]; ring
    _ ≤ C * ∑ h ∈ H, ‖lagSum lo hi a b h‖ :=
      mul_le_mul_of_nonneg_left (quad_energy_le hI a b) hC
    _ = _ := mul_sum ..
  have hlen : H.card ≤ 3 * X := by
    simp only [H, Int.card_Icc, Int.toNat_le]
    omega
  have hgood : ∑ h ∈ S, F h ≤ (S.card : ℝ) * (C * X) := by
    simpa only [nsmul_eq_mul] using
      sum_le_card_nsmul S F (C * X) (fun h _ => mul_le_mul_of_nonneg_left (lagSum_norm_le hI a b h) hC)
  have hbad : ∑ h ∈ H \ S, F h ≤ (3 * (X : ℝ)) * X := by
    have hb (h : ℤ) (hh : h ∈ H \ S) : F h ≤ X := by
      obtain ⟨hhH, hhS⟩ := mem_sdiff.mp hh
      exact le_of_not_ge fun hlarge => hhS (mem_filter.mpr ⟨hhH, hlarge⟩)
    have hlen' : (H \ S).card ≤ 3 * X := (card_le_card sdiff_subset).trans hlen
    calc _ ≤ ((H \ S).card : ℝ) * X := by
          simpa only [nsmul_eq_mul] using sum_le_card_nsmul (H \ S) F (X : ℝ) hb
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen') hx.le
  have hpart := sum_sdiff (f := F) hsub
  have hbound : (X : ℝ) * X ≤ (C * (S.card : ℝ)) * X := by
    linarith only [hmass, hpart, hgood, hbad]
  have hcount : (X : ℝ) ≤ C * S.card := (mul_le_mul_iff_left₀ hx).mp hbound
  refine ⟨S, hsub, ?_, ?_⟩
  · dsimp only [C] at hcount
    exact_mod_cast hcount
  · intro h hh
    let t : ℝ := (h : ℝ) * (2 * a)
    refine ⟨round t, ?_⟩
    have hlarge : (X : ℝ) ≤ F h := (mem_filter.mp hh).2
    calc |t - round t| * (X : ℝ) ≤ |t - round t| * F h :=
           mul_le_mul_of_nonneg_left hlarge (abs_nonneg _)
         _ = C * (|t - round t| * ‖lagSum lo hi a b h‖) := by dsimp only [F]; ring
         _ ≤ C * (1 / 2) := mul_le_mul_of_nonneg_left (lagSum_return lo hi a b h) hC
         _ = _ := by dsimp [C]; ring

/-- At least `X / K³` lags of absolute size at most `X` make `2ah` nearly integral. -/
theorem many_lags {X K : ℕ} (hK : 8 ≤ K) (hX : K ^ 8 ≤ X) {lo hi : ℤ}
    (hI : (Icc lo hi).card ≤ X) {a b : ℝ}
    (hbig : (X : ℝ) ≤ K * ‖∑ n ∈ Icc lo hi, E (a * (n : ℝ) ^ 2 + b * n)‖) :
    ∃ S : Finset ℤ, S ⊆ Icc (-(X : ℤ)) (X : ℤ) ∧ X ≤ K ^ 3 * S.card ∧
      ∀ h ∈ S, ∃ z : ℤ, |(h : ℝ) * (2 * a) - z| * (X : ℝ) ≤ (K : ℝ) ^ 3 := by
  have hx : 0 < X := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < K)) hX
  obtain ⟨S, hsub, hcard, hret⟩ := many_lags_explicit hx hI hbig
  have h4 : 4 * K ^ 2 ≤ K ^ 3 := calc
    _ ≤ K * K ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  refine ⟨S, hsub, hcard.trans (Nat.mul_le_mul_right _ h4), ?_⟩
  intro h hh
  obtain ⟨z, hz⟩ := hret h hh
  refine ⟨z, hz.trans ?_⟩
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  calc 2 * (K : ℝ) ^ 2 ≤ (K : ℝ) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
       _ = _ := by ring

end E773.Weyl25
