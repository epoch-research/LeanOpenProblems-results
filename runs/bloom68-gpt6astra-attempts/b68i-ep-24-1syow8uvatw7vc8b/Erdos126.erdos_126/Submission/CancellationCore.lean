import FormalConjecturesUtil

/-!
# Cancellation heights and finite quadratic forms

Elementary gcd identities, signed positive-semidefinite matrix estimates,
and the cardinality estimate used for pairwise sums with restricted prime support.
-/

open scoped BigOperators

namespace E126Independent

/-- Equivalent to `gcd (a+b) |a-b|`, but more convenient on natural numbers. -/
def cancelDen (a b : ℕ) : ℕ := Nat.gcd (a + b) (2 * a)

def cancelExp (a b : ℕ) : ℕ := (a + b) / cancelDen a b

lemma cancelDen_dvd_sum (a b : ℕ) : cancelDen a b ∣ a + b :=
  Nat.gcd_dvd_left _ _

lemma cancelDen_dvd_two_left (a b : ℕ) : cancelDen a b ∣ 2 * a :=
  Nat.gcd_dvd_right _ _

lemma cancelDen_dvd_two_right (a b : ℕ) : cancelDen a b ∣ 2 * b := by
  apply (Nat.dvd_add_iff_right (cancelDen_dvd_two_left a b)).mpr
  simpa only [Nat.mul_add] using
    dvd_mul_of_dvd_right (cancelDen_dvd_sum a b) 2

lemma cancelDen_symm (a b : ℕ) : cancelDen a b = cancelDen b a := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (by simpa [Nat.add_comm] using cancelDen_dvd_sum a b)
      (cancelDen_dvd_two_right a b)
  · exact Nat.dvd_gcd (by simpa [Nat.add_comm] using cancelDen_dvd_sum b a)
      (cancelDen_dvd_two_right b a)

lemma cancelDen_eq_gcd_abs_sub (a b : ℕ) :
    cancelDen a b = Nat.gcd (a + b) ((a : ℤ) - b).natAbs := by
  have h : Int.gcd ((a : ℤ) + b) (2 * (a : ℤ)) =
      Int.gcd ((a : ℤ) + b) ((a : ℤ) - b) := by
    rw [← Int.gcd_sub_self_right ((a : ℤ) + b) (2 * (a : ℤ))]
    congr 1
    ring
  have htwo : (2 : ℤ).natAbs = 2 := rfl
  simpa only [Int.gcd_def, ← Int.natCast_add, Int.natAbs_mul,
    Int.natAbs_natCast, htwo, cancelDen] using h

/-- The key multiplicative divisibility; no positivity assumptions are needed. -/
lemma cancelDen_mul_dvd (a b k : ℕ) :
    cancelDen a k * cancelDen k b ∣ 2 * k * cancelDen a b := by
  let d := Nat.gcd (cancelDen a k) (cancelDen k b)
  have hd₁ : d ∣ cancelDen a k := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ cancelDen k b := Nat.gcd_dvd_right _ _
  have hda : d ∣ a + k := hd₁.trans (cancelDen_dvd_sum a k)
  have hdb : d ∣ k + b := hd₂.trans (cancelDen_dvd_sum k b)
  have hdk : d ∣ 2 * k := hd₁.trans (cancelDen_dvd_two_right a k)
  have hdab : d ∣ a + b := by
    apply (Nat.dvd_add_iff_left hdk).mpr
    convert Nat.dvd_add hda hdb using 1
    ring
  have hd : d ∣ cancelDen a b := Nat.dvd_gcd hdab
    (hd₁.trans (cancelDen_dvd_two_left a k))
  have hl : Nat.lcm (cancelDen a k) (cancelDen k b) ∣ 2 * k :=
    Nat.lcm_dvd (cancelDen_dvd_two_right a k) (cancelDen_dvd_two_left k b)
  have h := Nat.mul_dvd_mul hd hl
  simpa only [d, Nat.gcd_mul_lcm, Nat.mul_comm (cancelDen a b)] using h

lemma cancelDen_pos {a b : ℕ} (ha : 0 < a) : 0 < cancelDen a b :=
  Nat.gcd_pos_of_pos_left _ (by omega)

lemma cancelDen_mul_cancelExp (a b : ℕ) : cancelDen a b * cancelExp a b = a + b :=
  Nat.mul_div_cancel' (cancelDen_dvd_sum a b)

lemma cancelExp_pos {a b : ℕ} (ha : 0 < a) : 0 < cancelExp a b :=
  Nat.div_pos (Nat.le_of_dvd (by omega) (cancelDen_dvd_sum a b)) (cancelDen_pos ha)

lemma two_le_cancelExp {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    2 ≤ cancelExp a b := by
  have hepos := cancelExp_pos (b := b) ha
  by_contra ht
  have he : cancelExp a b = 1 := by omega
  have hd : cancelDen a b = a + b := by
    simpa only [he, Nat.mul_one] using cancelDen_mul_cancelExp a b
  have hdiv : a + b ∣ 2 * a := hd ▸ cancelDen_dvd_two_left a b
  have heq : 2 * a = a + b :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) hdiv (by omega)
  exact hab (by omega)

/-- Stronger than the factor-four rational-height estimate in the candidate. -/
lemma cancelExp_triangle_mul {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    cancelExp a b < 2 * cancelExp a k * cancelExp k b := by
  have hd : cancelDen a k * cancelDen k b ≤ 2 * k * cancelDen a b :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hk) (cancelDen_pos ha))
      (cancelDen_mul_dvd a b k)
  apply Nat.lt_of_mul_lt_mul_left (a := k * cancelDen a b)
  calc
    (k * cancelDen a b) * cancelExp a b = k * (a + b) := by
      rw [Nat.mul_assoc, cancelDen_mul_cancelExp]
    _ < (a + k) * (k + b) := by nlinarith
    _ = (cancelDen a k * cancelDen k b) * (cancelExp a k * cancelExp k b) := by
      rw [← cancelDen_mul_cancelExp a k, ← cancelDen_mul_cancelExp k b]
      ring
    _ ≤ (2 * k * cancelDen a b) * (cancelExp a k * cancelExp k b) :=
      Nat.mul_le_mul_right _ hd
    _ = (k * cancelDen a b) * (2 * cancelExp a k * cancelExp k b) := by ring

lemma cancelExp_triangle_sq {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hak : a ≠ k) (hkb : k ≠ b) :
    cancelExp a b < (cancelExp a k * cancelExp k b) ^ 2 := by
  have h₁ := two_le_cancelExp ha hk hak
  have h₂ := two_le_cancelExp hk hb hkb
  have hmul := cancelExp_triangle_mul ha hb hk
  have hx : 2 ≤ cancelExp a k * cancelExp k b := by nlinarith
  have hsq : 2 * (cancelExp a k * cancelExp k b) ≤
      (cancelExp a k * cancelExp k b) ^ 2 := by nlinarith
  nlinarith

lemma log_cancelExp_triangle {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hak : a ≠ k) (hkb : k ≠ b) :
    Real.log (cancelExp a b : ℝ) ≤
      2 * (Real.log (cancelExp a k : ℝ) + Real.log (cancelExp k b : ℝ)) := by
  have hpos₁ : 0 < (cancelExp a k : ℝ) := by exact_mod_cast cancelExp_pos (b := k) ha
  have hpos₂ : 0 < (cancelExp k b : ℝ) := by exact_mod_cast cancelExp_pos (b := b) hk
  have hpos : 0 < (cancelExp a b : ℝ) := by exact_mod_cast cancelExp_pos (b := b) ha
  have hheight : (cancelExp a b : ℝ) ≤
      ((cancelExp a k : ℝ) * (cancelExp k b : ℝ)) ^ 2 := by
    exact_mod_cast (cancelExp_triangle_sq ha hb hk hak hkb).le
  have h := Real.log_le_log hpos hheight
  simpa only [Real.log_pow, Real.log_mul hpos₁.ne' hpos₂.ne', Nat.cast_ofNat] using h

section QuadraticForms

variable {ι : Type*} [Fintype ι]

/-- An entirely elementary finite quadratic form. -/
def q (M : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * x i * x j

/-- The Z-matrix estimate requires neither eigenspaces nor Perron--Frobenius. -/
lemma z_q_le_twice_diag (G : ι → ι → ℝ)
    (hpsd : ∀ x, 0 ≤ q G x) (hoff : ∀ i j, i ≠ j → G i j ≤ 0)
    (x : ι → ℝ) :
    q G x ≤ 2 * ∑ i, G i i * x i ^ 2 := by
  classical
  have hentry (i j : ι) :
      G i j * (x i * x j + |x i| * |x j|) ≤
        if i = j then 2 * (G i i * x i ^ 2) else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      simp only [← pow_two, sq_abs]
      ring_nf
      exact le_rfl
    · rw [if_neg hij]
      have hnon : 0 ≤ x i * x j + |x i| * |x j| := by
        have h := neg_abs_le (x i * x j)
        rw [abs_mul] at h
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) hnon
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hentry i j))
  have heq : q G x + q G (fun i => |x i|) =
      ∑ i, ∑ j, G i j * (x i * x j + |x i| * |x j|) := by
    simp only [q, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  have hrhs : (∑ i, ∑ j, if i = j then 2 * (G i i * x i ^ 2) else 0) =
      2 * ∑ i, G i i * x i ^ 2 := by simp [Finset.mul_sum]
  rw [← heq, hrhs] at hsum
  have hnon := hpsd (fun i => |x i|)
  linarith

lemma q_sum {π : Type*} [Fintype π] (M : π → ι → ι → ℝ) (x : ι → ℝ) :
    q (fun i j => ∑ p, M p i j) x = ∑ p, q (M p) x := by
  simp only [q, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ p, M p i j * x i * x j) =
        ∑ i, ∑ p, ∑ j, M p i j * x i * x j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, M p i j * x i * x j := Finset.sum_comm

/-- The explicit finite sum-of-squares certificate used for local tree matrices. -/
lemma q_gram_eq {β : Type*} [Fintype β] (v : β → ι → ℝ) (x : ι → ℝ) :
    q (fun i j => ∑ b, v b i * v b j) x = ∑ b, (∑ i, v b i * x i) ^ 2 := by
  rw [q_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [q, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma q_gram_nonneg {β : Type*} [Fintype β] (v : β → ι → ℝ) (x : ι → ℝ) :
    0 ≤ q (fun i j => ∑ b, v b i * v b j) x := by
  rw [q_gram_eq]
  exact Finset.sum_nonneg (fun b _ => sq_nonneg _)

/-- Each `M p` here already includes its positive logarithmic weight. -/
lemma signed_family_q_bound {π : Type*} [Fintype π]
    (M : π → ι → ι → ℝ) (ε : π → ι → ℝ)
    (hpsd : ∀ p x, 0 ≤ q (M p) x)
    (hsign : ∀ p i, ε p i ^ 2 = 1)
    (habs : ∀ p i j, |M p i j| = ε p i * ε p j * M p i j)
    (hoff : ∀ i j, i ≠ j → (∑ p, M p i j) ≤ 0)
    (x : ι → ℝ) :
    q (fun i j => ((∑ p, |M p i j|) - ∑ p, M p i j) / 2) x ≤
      (Fintype.card π : ℝ) * ∑ i, (∑ p, M p i i) * x i ^ 2 := by
  classical
  let G : ι → ι → ℝ := fun i j => ∑ p, M p i j
  have hG : ∀ y, 0 ≤ q G y := by
    intro y
    change 0 ≤ q (fun i j => ∑ p, M p i j) y
    rw [q_sum]
    exact Finset.sum_nonneg (fun p _ => hpsd p y)
  have hsingle (p : π) (y : ι → ℝ) : q (M p) y ≤ q G y := by
    change q (M p) y ≤ q (fun i j => ∑ p, M p i j) y
    rw [q_sum]
    exact Finset.single_le_sum (fun r _ => hpsd r y) (Finset.mem_univ p)
  have heach (p : π) : q (fun i j => |M p i j|) x ≤
      2 * ∑ i, G i i * x i ^ 2 := by
    calc
      q (fun i j => |M p i j|) x = q (M p) (fun i => ε p i * x i) := by
        unfold q
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp only
        rw [habs]
        ring
      _ ≤ q G (fun i => ε p i * x i) := hsingle _ _
      _ ≤ 2 * ∑ i, G i i * (ε p i * x i) ^ 2 :=
        z_q_le_twice_diag G hG hoff _
      _ = 2 * ∑ i, G i i * x i ^ 2 := by simp only [mul_pow, hsign, one_mul]
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => heach p)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have heq :
      q (fun i j => ((∑ p, |M p i j|) - ∑ p, M p i j) / 2) x =
        ((∑ p, q (fun i j => |M p i j|) x) - q G x) / 2 := by
    rw [← q_sum]
    simp only [q, G, div_mul_eq_mul_div, sub_mul,
      ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [heq]
  have hnon := hG x
  change ((∑ p, q (fun i j => |M p i j|) x) - q G x) / 2 ≤
    (Fintype.card π : ℝ) * ∑ i, G i i * x i ^ 2
  nlinarith

lemma signed_family_q_bound_uniform {π : Type*} [Fintype π]
    (M : π → ι → ι → ℝ) (ε : π → ι → ℝ) (R : ℝ)
    (hpsd : ∀ p x, 0 ≤ q (M p) x)
    (hsign : ∀ p i, ε p i ^ 2 = 1)
    (habs : ∀ p i j, |M p i j| = ε p i * ε p j * M p i j)
    (hoff : ∀ i j, i ≠ j → (∑ p, M p i j) ≤ 0)
    (hdiag : ∀ i, (∑ p, M p i i) ≤ (Fintype.card π : ℝ) * R)
    (x : ι → ℝ) :
    q (fun i j => ((∑ p, |M p i j|) - ∑ p, M p i j) / 2) x ≤
      (Fintype.card π : ℝ)^2 * R * ∑ i, x i ^ 2 := by
  calc
    _ ≤ (Fintype.card π : ℝ) * ∑ i, (∑ p, M p i i) * x i ^ 2 :=
      signed_family_q_bound M ε hpsd hsign habs hoff x
    _ ≤ (Fintype.card π : ℝ) * ∑ i, ((Fintype.card π : ℝ) * R) * x i ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg (x i)))
    _ = (Fintype.card π : ℝ)^2 * R * ∑ i, x i ^ 2 := by
      rw [← Finset.mul_sum]
      ring

/-- A spectral-free last step. The two anchors are `none` and `some none`.
The other vertices have type `ι`, so the total number of vertices is `card ι + 2`.
Use `Equiv.optionSubtypeNe` twice to put any two selected vertices in this form. -/
lemma card_bound_two_anchors
    (C : Option (Option ι) → Option (Option ι) → ℝ) (R m : ℝ)
    (hR : 0 < R) (hm : 1 ≤ m)
    (hsym : ∀ i j, C i j = C j i)
    (hnonneg : ∀ i j, 0 ≤ C i j)
    (hdiag : ∀ i, C i i = 0)
    (hedge : C none (some none) = R)
    (htri : ∀ k, R ≤ 2 * (C (some (some k)) none + C (some (some k)) (some none)))
    (hbudget : ∀ x, q C x ≤ m * R * ∑ i, x i ^ 2) :
    (Fintype.card ι : ℝ) ≤ 8 * m * (m - 1) := by
  let x : Option (Option ι) → ℝ
    | none => 2 * m
    | some none => 2 * m
    | some (some _) => 1
  have hnorm : (∑ i, x i ^ 2) = 8 * m ^ 2 + (Fintype.card ι : ℝ) := by
    simp only [Fintype.sum_option, x, one_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hmass : (Fintype.card ι : ℝ) * R ≤
      2 * ∑ i, (C (some (some i)) none + C (some (some i)) (some none)) := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => htri i)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] using h
  have hrest : 0 ≤ ∑ i, ∑ j, C (some (some i)) (some (some j)) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnonneg _ _))
  have hswap : C (some none) none = R := (hsym _ _).trans hedge
  have hswap₀ (i : ι) : C none (some (some i)) = C (some (some i)) none := hsym _ _
  have hswap₁ (i : ι) : C (some none) (some (some i)) =
      C (some (some i)) (some none) := hsym _ _
  have hq : q C x = 8 * m ^ 2 * R +
      4 * m * (∑ i, (C (some (some i)) none + C (some (some i)) (some none))) +
      ∑ i, ∑ j, C (some (some i)) (some (some j)) := by
    simp only [q, Fintype.sum_option, x, hdiag, hedge, hswap, hswap₀, hswap₁,
      zero_mul, zero_add, mul_one,
      Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have hbudgetx := hbudget x
  rw [hnorm, hq] at hbudgetx
  have hm0 : 0 < m := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2 * m)
  have htest : 8 * m ^ 2 * R + 2 * m * ((Fintype.card ι : ℝ) * R) ≤
      m * R * (8 * m ^ 2 + (Fintype.card ι : ℝ)) := by
    nlinarith only [hscaled, hbudgetx, hrest]
  have hfac : m * R * ((Fintype.card ι : ℝ) - 8 * m * (m - 1)) ≤ 0 := by
    nlinarith only [htest]
  by_contra h
  have hN : 0 < (Fintype.card ι : ℝ) - 8 * m * (m - 1) := by linarith
  have hpos := mul_pos (mul_pos hm0 hR) hN
  linarith

lemma q_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (C : ι → ι → ℝ) (x : ι → ℝ) :
    q (fun i j => C (e i) (e j)) (fun i => x (e i)) = q C x := by
  unfold q
  calc
    (∑ i, ∑ j, C (e i) (e j) * x (e i) * x (e j)) =
        ∑ i, ∑ j, C (e i) j * x (e i) * x j := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun j : ι => C (e i) j * x (e i) * x j)
    _ = ∑ i, ∑ j, C i j * x i * x j :=
      e.sum_comp (fun i : ι => ∑ j : ι, C i j * x i * x j)

/-- The same last step for an arbitrary finite vertex type, with selected anchors. -/
lemma card_le_of_q_budget
    (C : ι → ι → ℝ) (u v : ι) (huv : u ≠ v) (R m : ℝ)
    (hR : 0 < R) (hm : 1 ≤ m)
    (hsym : ∀ i j, C i j = C j i)
    (hnonneg : ∀ i j, 0 ≤ C i j)
    (hdiag : ∀ i, C i i = 0)
    (hedge : C u v = R)
    (htri : ∀ k, k ≠ u → k ≠ v → R ≤ 2 * (C k u + C k v))
    (hbudget : ∀ x, q C x ≤ m * R * ∑ i, x i ^ 2) :
    (Fintype.card ι : ℝ) ≤ 8 * m * (m - 1) + 2 := by
  classical
  let κ := {i : ι // i ≠ u}
  let v' : κ := ⟨v, huv.symm⟩
  let τ := {i : κ // i ≠ v'}
  let e : Option (Option τ) ≃ ι :=
    (Equiv.optionCongr (Equiv.optionSubtypeNe v')).trans (Equiv.optionSubtypeNe u)
  have he₀ : e none = u := rfl
  have he₁ : e (some none) = v := rfl
  have htri' (k : τ) : R ≤
      2 * (C (e (some (some k))) (e none) + C (e (some (some k))) (e (some none))) := by
    rw [he₀, he₁]
    apply htri
    · intro h
      have := e.injective (h.trans he₀.symm)
      cases this
    · intro h
      have := e.injective (h.trans he₁.symm)
      cases this
  have hbudget' (x : Option (Option τ) → ℝ) :
      q (fun i j => C (e i) (e j)) x ≤ m * R * ∑ i, x i ^ 2 := by
    let y : ι → ℝ := fun i => x (e.symm i)
    have hq : q (fun i j => C (e i) (e j)) x = q C y := by
      simpa only [y, Equiv.symm_apply_apply] using q_equiv e C y
    have hn : (∑ i, x i ^ 2) = ∑ i, y i ^ 2 := by
      simpa only [y, Equiv.symm_apply_apply] using e.sum_comp (fun i => y i ^ 2)
    rw [hq, hn]
    exact hbudget y
  have hb := card_bound_two_anchors (fun i j => C (e i) (e j)) R m hR hm
    (fun i j => hsym _ _) (fun i j => hnonneg _ _) (fun i => hdiag _)
    (by simpa only [he₀, he₁] using hedge) htri' hbudget'
  have hc : (Fintype.card ι : ℝ) = (Fintype.card τ : ℝ) + 2 := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_option] at h
    exact_mod_cast (show Fintype.card ι = Fintype.card τ + 2 by omega)
  linarith

end QuadraticForms


end E126Independent
