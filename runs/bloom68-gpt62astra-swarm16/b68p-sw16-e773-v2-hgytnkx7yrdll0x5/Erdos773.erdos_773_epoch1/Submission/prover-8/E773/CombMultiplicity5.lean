import Mathlib

/-! # Four periodic tables on a common frequency grid

`idx` adds the four frequencies on the grid of denominator `Q = lcmᵢ qᵢ`.
Its additive image contains a subgroup of order `q i` for every `i`, so its
order is divisible by `Q` and it is the entire grid. Thus every residue has
exactly `(∏ i, q i) / Q q` lifts.
-/

namespace E773.CombMultiplicity5
open Finset

/-- Common frequency denominator. -/
def Q (q : Fin 4 → ℕ) : ℕ := univ.lcm q

lemma dvd_Q (q : Fin 4 → ℕ) (i : Fin 4) : q i ∣ Q q := dvd_lcm (mem_univ i)

lemma Q_pos (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) : 0 < Q q :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (hq i).ne')

/-- Unreduced numerator on the common grid. -/
def numerator (q : Fin 4 → ℕ) (u : ∀ i, Fin (q i)) : ℕ :=
  ∑ i, (Q q / q i) * (u i).val

/-- The residue of the sum of the four frequencies. No coprimality is assumed. -/
def idx (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) (u : ∀ i, Fin (q i)) : Fin (Q q) :=
  ⟨numerator q u % Q q, Nat.mod_lt _ (Q_pos q hq)⟩

lemma idx_val (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) (u : ∀ i, Fin (q i)) :
    (idx q hq u).val = (∑ i, (Q q / q i) * (u i).val) % Q q := rfl

/-- Product indices contributing to one frequency bin. -/
def fiber (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) (r : Fin (Q q)) : Finset (∀ i, Fin (q i)) :=
  univ.filter fun u => idx q hq u = r

@[simp] lemma mem_fiber {q : Fin 4 → ℕ} {hq : ∀ i, 0 < q i} {r : Fin (Q q)}
    {u : ∀ i, Fin (q i)} : u ∈ fiber q hq r ↔ idx q hq u = r := by simp [fiber]

/-! ## The common-grid homomorphism -/

private lemma scale_pos {d n : ℕ} [NeZero d] [NeZero n] (h : d ∣ n) : 0 < n / d :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) h) (NeZero.pos d)

/-- Insert a single frequency grid in a grid of multiple denominator. -/
private def gridHom {d n : ℕ} [NeZero d] [NeZero n] (h : d ∣ n) : Fin d →+ Fin n where
  toFun x := ⟨(n / d) * x.val, by
    simpa only [Nat.div_mul_cancel h] using Nat.mul_lt_mul_of_pos_left x.isLt (scale_pos h)⟩
  map_zero' := Fin.ext (Nat.mul_zero _)
  map_add' x y := by
    apply Fin.ext
    change (n / d) * ((x.val + y.val) % d) = ((n / d) * x.val + (n / d) * y.val) % n
    rw [← Nat.mul_add, ← Nat.mul_mod_mul_left, Nat.div_mul_cancel h]

private lemma gridHom_injective {d n : ℕ} [NeZero d] [NeZero n] (h : d ∣ n) :
    Function.Injective (gridHom h) := fun _ _ e =>
  Fin.ext (Nat.mul_left_cancel (scale_pos h) (congrArg Fin.val e))

instance instNeZeroQ (q : Fin 4 → ℕ) [∀ i, NeZero (q i)] : NeZero (Q q) :=
  ⟨(Q_pos q fun i => NeZero.pos (q i)).ne'⟩

open scoped Fin.CommRing in
private lemma idx_eq_sum (q : Fin 4 → ℕ) [∀ i, NeZero (q i)] (hq : ∀ i, 0 < q i)
    (u : ∀ i, Fin (q i)) : idx q hq u = ∑ i, gridHom (dvd_Q q i) (u i) := by
  change ((∑ i, (Q q / q i) * (u i).val : ℕ) : Fin (Q q)) = _
  rw [Nat.cast_sum]
  exact sum_congr rfl fun i _ => Fin.cast_val_eq_self (gridHom (dvd_Q q i) (u i))

/-- Additive homomorphism whose underlying function is exactly `idx`. -/
def idxHom (q : Fin 4 → ℕ) [∀ i, NeZero (q i)] : (∀ i, Fin (q i)) →+ Fin (Q q) where
  toFun := idx q fun i => NeZero.pos (q i)
  map_zero' := by rw [idx_eq_sum]; simp
  map_add' u v := by simp only [idx_eq_sum, Pi.add_apply, map_add, sum_add_distrib]

lemma idxHom_apply (q : Fin 4 → ℕ) [∀ i, NeZero (q i)] (hq : ∀ i, 0 < q i)
    (u : ∀ i, Fin (q i)) : idxHom q u = idx q hq u := rfl

private lemma idxHom_single (q : Fin 4 → ℕ) [∀ i, NeZero (q i)] (i : Fin 4)
    (x : Fin (q i)) : idxHom q (Pi.single i x) = gridHom (dvd_Q q i) x := by
  rw [idxHom_apply q (fun j => NeZero.pos (q j)), idx_eq_sum, sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

theorem idxHom_surjective (q : Fin 4 → ℕ) [∀ i, NeZero (q i)] :
    Function.Surjective (idxHom q) := by
  apply AddMonoidHom.range_eq_top.mp
  apply AddSubgroup.eq_top_of_le_card
  rw [Nat.card_fin]
  apply Nat.le_of_dvd Nat.card_pos
  apply Finset.lcm_dvd
  intro i _
  let f := (gridHom (dvd_Q q i)).codRestrict (idxHom q).range fun x =>
    ⟨Pi.single i x, idxHom_single q i x⟩
  simpa only [Nat.card_fin] using AddSubgroup.card_dvd_of_injective f
    (fun a b h => gridHom_injective (dvd_Q q i) (congrArg Subtype.val h))

theorem idx_surjective (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) :
    Function.Surjective (idx q hq) := by
  let (i : Fin 4) : NeZero (q i) := ⟨(hq i).ne'⟩
  exact idxHom_surjective q

theorem card_fiber_eq (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) (r t : Fin (Q q)) :
    (fiber q hq r).card = (fiber q hq t).card := by
  let (i : Fin 4) : NeZero (q i) := ⟨(hq i).ne'⟩
  exact AddMonoidHom.card_fiber_eq_of_mem_range (idxHom q) (idxHom_surjective q r)
    (idxHom_surjective q t)

/-- Exact multiplicity, including when the moduli are not pairwise coprime. -/
theorem card_fiber_mul_Q (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) (r : Fin (Q q)) :
    (fiber q hq r).card * Q q = ∏ i, q i := by
  have h : (univ : Finset (∀ i, Fin (q i))).card = ∑ t : Fin (Q q), (fiber q hq t).card :=
    card_eq_sum_card_fiberwise (f := idx q hq) fun _ _ => mem_univ _
  simpa only [card_fiber_eq q hq _ r, sum_const, card_univ, Fintype.card_pi,
    Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_comm (Q q)] using h.symm

theorem card_fiber_eq_div (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) (r : Fin (Q q)) :
    (fiber q hq r).card = (∏ i, q i) / Q q := by
  rw [← card_fiber_mul_Q q hq r, Nat.mul_div_cancel _ (Q_pos q hq)]

theorem card_fiber_cast_eq_div (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) (r : Fin (Q q)) :
    ((fiber q hq r).card : ℝ) = (∏ i, (q i : ℝ)) / (Q q : ℝ) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Q_pos q hq).ne')).mpr
  exact_mod_cast card_fiber_mul_Q q hq r

/-! ## The arithmetic loss from overlapping grids -/

lemma Q_eq_nested_lcm (q : Fin 4 → ℕ) : Q q = (q 0).lcm ((q 1).lcm ((q 2).lcm (q 3))) := by
  simp only [Q, show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
    lcm_insert, lcm_singleton, normalize_eq]
  rfl

/-- The product of the six pairwise gcds (each unordered pair occurs once). -/
def pairGcdProd (q : Fin 4 → ℕ) : ℕ :=
  ((q 0).gcd (q 1) * ((q 0).gcd (q 2) * (q 0).gcd (q 3))) *
    ((q 1).gcd (q 2) * (q 1).gcd (q 3)) * (q 2).gcd (q 3)

private lemma gcd_lcm_le {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    a.gcd (b.lcm c) ≤ a.gcd b * a.gcd c := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ ha))
  exact (Nat.gcd_dvd_gcd_of_dvd_right a (Nat.lcm_dvd_mul b c)).trans (gcd_mul_dvd_mul_gcd a b c)

private lemma four_decompose (a b c d : ℕ) :
    (a.gcd (b.lcm (c.lcm d)) * b.gcd (c.lcm d) * c.gcd d) *
      a.lcm (b.lcm (c.lcm d)) = a*b*c*d := by
  let L := c.lcm d
  let M := b.lcm L
  change (a.gcd M * b.gcd L * c.gcd d) * a.lcm M = _
  calc
    _ = (a.gcd M * a.lcm M) * b.gcd L * c.gcd d := by ac_rfl
    _ = a * (b.gcd L * M) * c.gcd d := by rw [Nat.gcd_mul_lcm]; ac_rfl
    _ = a*b*(c.gcd d * L) := by dsimp only [M]; rw [Nat.gcd_mul_lcm]; ac_rfl
    _ = _ := by dsimp only [L]; rw [Nat.gcd_mul_lcm]; ac_rfl

/-- The arithmetic estimate is independent of the homomorphism/fiber counting. -/
theorem prod_le_pairGcdProd_mul_Q (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) :
    (∏ i, q i) ≤ pairGcdProd q * Q q := by
  let L := (q 2).lcm (q 3)
  let M := (q 1).lcm L
  have h₀ := (gcd_lcm_le (hq 0) (q 1) L).trans (Nat.mul_le_mul_left _ (gcd_lcm_le (hq 0) (q 2) (q 3)))
  have h₁ := gcd_lcm_le (hq 1) (q 2) (q 3)
  calc
    _ = ((q 0).gcd M * (q 1).gcd L * (q 2).gcd (q 3)) * Q q := by
      rw [Fin.prod_univ_four, Q_eq_nested_lcm]; exact (four_decompose ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₀ h₁))

theorem pairGcdProd_le_pow_six (q : Fin 4 → ℕ) {D : ℕ}
    (hg : ∀ i j, i ≠ j → (q i).gcd (q j) ≤ D) : pairGcdProd q ≤ D^6 := by
  calc
    _ ≤ (D*(D*D))*(D*D)*D := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (hg 0 1 (by decide)) (Nat.mul_le_mul (hg 0 2 (by decide)) (hg 0 3 (by decide))))
      (Nat.mul_le_mul (hg 1 2 (by decide)) (hg 1 3 (by decide)))) (hg 2 3 (by decide))
    _ = _ := by ring

theorem prod_le_pow_six_mul_Q (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) {D : ℕ}
    (hg : ∀ i j, i ≠ j → (q i).gcd (q j) ≤ D) : (∏ i, q i) ≤ D^6 * Q q :=
  (prod_le_pairGcdProd_mul_Q q hq).trans (Nat.mul_le_mul_right _ (pairGcdProd_le_pow_six q hg))

theorem card_fiber_le_pairGcdProd (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) (r : Fin (Q q)) :
    (fiber q hq r).card ≤ pairGcdProd q := by
  apply Nat.le_of_mul_le_mul_right _ (Q_pos q hq)
  rw [card_fiber_mul_Q]; exact prod_le_pairGcdProd_mul_Q q hq

theorem card_fiber_le (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) {D : ℕ}
    (hg : ∀ i j, i ≠ j → (q i).gcd (q j) ≤ D) (r : Fin (Q q)) :
    (fiber q hq r).card ≤ D^6 :=
  (card_fiber_le_pairGcdProd q hq r).trans (pairGcdProd_le_pow_six q hg)

/-- Real-threshold variant (no need to round a cutoff such as `s^(-1/2)` by hand). -/
theorem card_fiber_le_real (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) {D : ℝ}
    (hg : ∀ i j, i ≠ j → ((q i).gcd (q j) : ℝ) ≤ D) (r : Fin (Q q)) :
    ((fiber q hq r).card : ℝ) ≤ D^6 := by
  have hD := (Nat.cast_nonneg _).trans (hg 0 1 (by decide))
  calc
    _ ≤ (⌊D⌋₊ : ℝ)^6 := by
      exact_mod_cast card_fiber_le q hq (fun i j hij => Nat.le_floor (hg i j hij)) r
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hD) _

/-! ## Regrouping, small coefficients, and the phase -/

theorem sum_by_idx {A : Type*} [AddCommMonoid A] (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i)
    (w : (∀ i, Fin (q i)) → A) :
    (∑ u, w u) = ∑ r, ∑ u ∈ fiber q hq r, w u :=
  (sum_fiberwise univ (idx q hq) w).symm

/-- Direct expansion and regrouping of a product of four finite sums. -/
theorem prod_sum_by_idx {R : Type*} [CommSemiring R] (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i)
    (w : ∀ i, Fin (q i) → R) :
    (∏ i, ∑ x, w i x) = ∑ r, ∑ u ∈ fiber q hq r, ∏ i, w i (u i) :=
  (Fintype.prod_sum w).trans (sum_by_idx q hq _)

/-- Group an arbitrary product-index weight against a kernel on the common grid. -/
theorem sum_mul_idx {R : Type*} [NonUnitalNonAssocSemiring R] (q : Fin 4 → ℕ)
    (hq : ∀ i, 0 < q i) (w : (∀ i, Fin (q i)) → R) (K : Fin (Q q) → R) :
    (∑ u, w u * K (idx q hq u)) = ∑ r, (∑ u ∈ fiber q hq r, w u) * K r := by
  rw [sum_by_idx q hq]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun u hu => by rw [mem_fiber.mp hu]

/-- Four-tail coefficient bound with the exact multiplicity retained. -/
theorem norm_fiber_sum_prod_le_exact (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) {s : ℝ}
    (w : ∀ i, Fin (q i) → ℂ) (hw : ∀ i x, ‖w i x‖ ≤ s) (r : Fin (Q q)) :
    ‖∑ u ∈ fiber q hq r, ∏ i, w i (u i)‖ ≤ ((∏ i, (q i : ℝ)) / (Q q : ℝ)) * s^4 := by
  have hp (u : ∀ i, Fin (q i)) : ‖∏ i, w i (u i)‖ ≤ s^4 := by
    rw [Complex.norm_prod]
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      prod_le_prod (s := univ) (fun i _ => norm_nonneg (w i (u i))) (fun i _ => hw i (u i))
  calc
    _ ≤ ∑ u ∈ fiber q hq r, ‖∏ i, w i (u i)‖ := norm_sum_le ..
    _ ≤ ∑ _u ∈ fiber q hq r, s^4 := sum_le_sum fun u _ => hp u
    _ = ((fiber q hq r).card : ℝ) * s^4 := by rw [sum_const, nsmul_eq_mul]
    _ = _ := by rw [card_fiber_cast_eq_div]

/-- A single four-tail frequency bin costs at most `D^6 * s^4`. -/
theorem norm_fiber_sum_prod_le (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) {D s : ℝ}
    (hg : ∀ i j, i ≠ j → ((q i).gcd (q j) : ℝ) ≤ D) (w : ∀ i, Fin (q i) → ℂ)
    (hw : ∀ i x, ‖w i x‖ ≤ s) (r : Fin (Q q)) :
    ‖∑ u ∈ fiber q hq r, ∏ i, w i (u i)‖ ≤ D^6 * s^4 := by
  apply (norm_fiber_sum_prod_le_exact q hq w hw r).trans
  rw [← card_fiber_cast_eq_div q hq r]
  exact mul_le_mul_of_nonneg_right (card_fiber_le_real q hq hg r) (by positivity)

/-- The weighted four-tail sum with the exact arithmetic loss. -/
theorem norm_four_tail_sum_le_exact (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) {s : ℝ}
    (w : ∀ i, Fin (q i) → ℂ) (hw : ∀ i x, ‖w i x‖ ≤ s) (K : Fin (Q q) → ℂ) :
    ‖∑ u : (∀ i, Fin (q i)), (∏ i, w i (u i)) * K (idx q hq u)‖ ≤
      (((∏ i, (q i : ℝ)) / (Q q : ℝ)) * s^4) * ∑ r, ‖K r‖ := by
  rw [sum_mul_idx q hq (fun u => ∏ i, w i (u i)) K, mul_sum]
  exact (norm_sum_le ..).trans <| sum_le_sum fun r _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_fiber_sum_prod_le_exact q hq w hw r) (norm_nonneg _)

/-- The good-sector estimate, keeping the kernel's actual `ℓ¹` sum (no extra `Q` factor). -/
theorem norm_four_tail_sum_le (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) {D s : ℝ}
    (hg : ∀ i j, i ≠ j → ((q i).gcd (q j) : ℝ) ≤ D) (w : ∀ i, Fin (q i) → ℂ)
    (hw : ∀ i x, ‖w i x‖ ≤ s) (K : Fin (Q q) → ℂ) :
    ‖∑ u : (∀ i, Fin (q i)), (∏ i, w i (u i)) * K (idx q hq u)‖ ≤
      (D^6 * s^4) * ∑ r, ‖K r‖ := by
  rw [sum_mul_idx q hq (fun u => ∏ i, w i (u i)) K, mul_sum]
  exact (norm_sum_le ..).trans <| sum_le_sum fun r _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_fiber_sum_prod_le q hq hg w hw r) (norm_nonneg _)

/-- Lifting the frequency out of the common grid adds exactly the Euclidean quotient. -/
theorem sum_div_eq_idx_div_add (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) (u : ∀ i, Fin (q i)) :
    (∑ i, ((u i).val : ℝ) / (q i : ℝ)) = ((idx q hq u).val : ℝ) / (Q q : ℝ) +
      ((numerator q u / Q q : ℕ) : ℝ) := by
  have hQ : (Q q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q_pos q hq).ne'
  have hnum : (numerator q u : ℝ) = (∑ i, ((u i).val : ℝ) / (q i : ℝ)) * (Q q : ℝ) := by
    simp only [numerator, Nat.cast_sum, Nat.cast_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_div (dvd_Q q i) (Nat.cast_ne_zero.mpr (hq i).ne')]; ring
  have h : ((idx q hq u).val : ℝ) + (Q q : ℝ) * ((numerator q u / Q q : ℕ) : ℝ) =
      (numerator q u : ℝ) := by exact_mod_cast Nat.mod_add_div (numerator q u) (Q q)
  calc
    _ = (numerator q u : ℝ) / (Q q : ℝ) := (eq_div_iff hQ).mpr hnum.symm
    _ = _ := by rw [← h, add_div, mul_div_cancel_left₀ _ hQ]

/-- For a tuple in the fiber of `r`, `r/Q` minus the unreduced sum of phases is an integer. -/
theorem fiber_phase (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) {r : Fin (Q q)}
    {u : ∀ i, Fin (q i)} (hu : u ∈ fiber q hq r) :
    ∃ k : ℤ, (r.val : ℝ) / (Q q : ℝ) - (∑ i, ((u i).val : ℝ) / (q i : ℝ)) = (k : ℝ) := by
  refine ⟨-((numerator q u / Q q : ℕ) : ℤ), ?_⟩
  rw [← mem_fiber.mp hu, sum_div_eq_idx_div_add q hq u]
  simp only [Int.cast_neg, Int.cast_natCast]; ring

/-- Thus any period-one kernel sees exactly the frequency represented by `idx`. -/
theorem periodic_sum_div {A : Type*} (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i)
    {K : ℝ → A} (hK : Function.Periodic K 1) (u : ∀ i, Fin (q i)) :
    K (∑ i, ((u i).val : ℝ) / (q i : ℝ)) = K (((idx q hq u).val : ℝ) / (Q q : ℝ)) := by
  rw [sum_div_eq_idx_div_add q hq u]
  simpa only [mul_one] using hK.nat_mul (numerator q u / Q q) (((idx q hq u).val : ℝ) / (Q q : ℝ))

end E773.CombMultiplicity5
