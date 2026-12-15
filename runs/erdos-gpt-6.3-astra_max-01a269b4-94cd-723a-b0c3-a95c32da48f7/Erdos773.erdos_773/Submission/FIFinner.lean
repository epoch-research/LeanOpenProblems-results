import Submission.FourierData

/-! # Finite Finner bound for a Fourier scan

Partition the scan by one residue, then apply Cauchy–Schwarz on each fibre.
Two elementary multiplicity bounds replace any coprimality assumptions.
-/

noncomputable section
open Finset
namespace E773.FI
namespace Finner

/-- If the image determines the residue modulo `m`, at most `d` copies of
any given weight occur on a range of length `d*m`. -/
private lemma sum_residue_le {α : Type*} {n m d : ℕ} (hm : 0 < m) (hn : d*m = n)
    (s : Finset α) (F : ℕ → α) (W : α → ℝ) (hF : ∀ q, F q ∈ s)
    (hmod : ∀ q q', F q = F q' → q ≡ q' [MOD m]) (hW : ∀ x, 0 ≤ W x) :
    (∑ q ∈ range n, W (F q)) ≤ (d : ℝ) * ∑ x ∈ s, W x := by
  classical
  let i := fun q => (q / m, F q)
  have hi : Set.InjOn i ↑(range n) := by
    intro q _ q' _ h
    exact Nat.ext_div_modEq (congrArg Prod.fst h) (hmod q q' (congrArg Prod.snd h))
  have hs : (range n).image i ⊆ range d ×ˢ s := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
      ((mem_range.mp hq).trans_eq hn.symm)), hF q⟩
  calc
    _ = ∑ x ∈ (range n).image i, W x.2 := (sum_image (f := fun x => W x.2) hi).symm
    _ ≤ ∑ x ∈ range d ×ˢ s, W x.2 := sum_le_sum_of_subset_of_nonneg hs fun x _ _ => hW x.2
    _ = _ := by simp [sum_product]

private lemma periodic_mod {A : ℕ → ℝ} {m : ℕ} (hA : Function.Periodic A m) (q : ℕ) :
    A (q % m) = A q := by
  simpa only [Nat.cast_id, Nat.mod_add_div'] using (hA.nat_mul (q/m) (q%m)).symm

/-- The pair of residues determines `q` modulo the lcm. -/
private lemma pair_sum {u v g : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u.gcd v ≤ g)
    {A B : ℕ → ℝ} (hA : Function.Periodic A v) (hB : Function.Periodic B u) :
    (∑ q ∈ range (u*v), (A q * B q)^2) ≤
      (g : ℝ) * ((∑ i ∈ range v, A i ^ 2) * ∑ j ∈ range u, B j ^ 2) := by
  let F := fun q => (q % v, q % u)
  let W := fun x : ℕ × ℕ => A x.1 ^ 2 * B x.2 ^ 2
  have h := sum_residue_le (Nat.lcm_pos hu hv) (Nat.gcd_mul_lcm u v) (range v ×ˢ range u) F W
    (fun q => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt q hv), mem_range.mpr (Nat.mod_lt q hu)⟩)
    (fun _ _ he => Nat.mod_lcm (congrArg Prod.snd he) (congrArg Prod.fst he))
    (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    _ = ∑ q ∈ range (u*v), W (F q) := by simp only [W, F, periodic_mod hA, periodic_mod hB, mul_pow]
    _ ≤ _ := h
    _ ≤ _ := by
      rw [sum_product, sum_mul_sum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast huv) (by dsimp [W]; positivity)

/-- Multiplication by `w` modulo `m` has multiplicity at most `gcd m w`. -/
private lemma skew_sum {m w : ℕ} (hm : 0 < m) (r : ℕ) {C : ℕ → ℝ}
    (hC : Function.Periodic C m) :
    (∑ q ∈ range m, C (q*w+r)^2) ≤ (m.gcd w : ℝ) * ∑ k ∈ range m, C k ^ 2 := by
  have hd := Nat.div_pos (Nat.gcd_le_left w hm) (Nat.gcd_pos_of_pos_left w hm)
  have h := sum_residue_le hd (Nat.mul_div_cancel' (Nat.gcd_dvd_left m w)) (range m)
    (fun q => (q*w+r)%m) (fun k => C k ^ 2) (fun _ => mem_range.mpr (Nat.mod_lt _ hm))
    (fun _ _ he => Nat.ModEq.cancel_right_div_gcd hm (Nat.ModEq.add_right_cancel' r he))
    (fun _ => sq_nonneg _)
  simpa only [periodic_mod hC] using h

private lemma split_range (m w : ℕ) (A : ℕ → ℝ) :
    ∑ k ∈ range (m*w), A k = ∑ r ∈ range w, ∑ q ∈ range m, A (q*w+r) := by
  rw [sum_comm]
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private lemma periodic_slice {v w : ℕ} {A : ℕ → ℝ} (r : ℕ) (hA : Function.Periodic A (v*w)) :
    Function.Periodic (fun q => A (q*w+r)) v := by
  intro q
  dsimp only
  rw [Nat.add_mul, add_right_comm, hA]

private lemma cs_scaled {s : Finset ℕ} {K : ℝ} {Z X Y : ℕ → ℝ}
    (hK : 0 ≤ K) (hX : ∀ i ∈ s, 0 ≤ X i) (hY : ∀ i ∈ s, 0 ≤ Y i)
    (hZ : ∀ i ∈ s, Z i ^ 2 ≤ K * X i * Y i) :
    (∑ i ∈ s, Z i)^2 ≤ K * (∑ i ∈ s, X i) * ∑ i ∈ s, Y i := by
  rw [mul_sum s X]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i hi => mul_nonneg hK (hX i hi)) hY hZ

/-- Triangle Finner inequality on a full period, allowing arbitrary pairwise
gcds up to `g`. The inputs need not be nonnegative. -/
theorem periodic_triangle {u v w g : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huv : u.gcd v ≤ g) (huw : u.gcd w ≤ g) (hvw : v.gcd w ≤ g)
    {A B C : ℕ → ℝ} (hA : Function.Periodic A (v*w)) (hB : Function.Periodic B (u*w))
    (hC : Function.Periodic C (u*v)) :
    (∑ k ∈ range (u*v*w), A k * B k * C k)^2 ≤
      (g : ℝ)^3 * (∑ i ∈ range (v*w), A i ^ 2) * (∑ i ∈ range (u*w), B i ^ 2) *
      (∑ i ∈ range (u*v), C i ^ 2) := by
  have hd : (u*v).gcd w ≤ g*g := by
    rw [Nat.gcd_comm]
    refine le_trans ?_ (Nat.mul_le_mul (n₁ := w.gcd u) (m₁ := w.gcd v)
      (by rwa [Nat.gcd_comm]) (by rwa [Nat.gcd_comm]))
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right w hu)
      (Nat.gcd_pos_of_pos_right w hv)) (gcd_mul_dvd_mul_gcd w u v)
  let X r := ∑ q ∈ range v, A (q*w+r)^2
  let Y r := ∑ q ∈ range u, B (q*w+r)^2
  let M := ∑ k ∈ range (u*v), C k^2
  rw [split_range]
  calc
    _ ≤ (g:ℝ)^3 * M * (∑ r ∈ range w, X r) * ∑ r ∈ range w, Y r := by
      apply cs_scaled (by dsimp [M]; positivity) (by intro _ _; dsimp [X]; positivity)
        (by intro _ _; dsimp [Y]; positivity)
      intro r _
      have h1 := pair_sum hu hv huv (periodic_slice r hA) (periodic_slice r hB)
      have h2 : (∑ q ∈ range (u*v), C (q*w+r)^2) ≤ ((g:ℝ)*g)*M :=
        (skew_sum (Nat.mul_pos hu hv) r hC).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity))
      refine (sum_mul_sq_le_sq_mul_sq (range (u*v)) (fun q => A (q*w+r) * B (q*w+r))
        (fun q => C (q*w+r))).trans ?_
      refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
      dsimp [X, Y]
      ring
    _ = _ := by
      rw [split_range v w, split_range u w]
      dsimp [X, Y, M]
      ring

/-- Hölder with exponents 4,4,2 for a term carrying at least one third
of the full sum `S`. -/
private lemma holder {s : Finset ℕ} {g : ℕ} {S : ℝ} {Z X Y W : ℕ → ℝ}
    (hS : 0 ≤ S) (hbig : S ≤ 3 * ∑ j ∈ s, Z j)
    (hX : ∀ j ∈ s, 0 ≤ X j) (hY : ∀ j ∈ s, 0 ≤ Y j) (hW : ∀ j ∈ s, 0 ≤ W j)
    (hZ : ∀ j ∈ s, Z j ^ 2 ≤ (g:ℝ)^3 * X j * Y j * W j) :
    S^4 ≤ (3:ℝ)^4 * (g:ℝ)^6 * (∑ j ∈ s, X j ^ 2) * (∑ j ∈ s, Y j ^ 2) *
      (∑ j ∈ s, W j)^2 := by
  have h2 : (∑ j ∈ s, Z j)^2 ≤ (g:ℝ)^3 * (∑ j ∈ s, X j * Y j) * ∑ j ∈ s, W j := by
    apply cs_scaled (by positivity) (fun i hi => mul_nonneg (hX i hi) (hY i hi)) hW
    intro i hi
    rw [← mul_assoc]
    exact hZ i hi
  calc
    _ ≤ (3 * ∑ j ∈ s, Z j)^4 := pow_le_pow_left₀ hS hbig 4
    _ = (3:ℝ)^4 * ((∑ j ∈ s, Z j)^2)^2 := by ring
    _ ≤ (3:ℝ)^4 * ((g:ℝ)^3 * (∑ j ∈ s, X j * Y j) * ∑ j ∈ s, W j)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h2 2) (by positivity)
    _ = (3:ℝ)^4 * (g:ℝ)^6 * (∑ j ∈ s, X j * Y j)^2 * (∑ j ∈ s, W j)^2 := by ring
    _ ≤ _ := by
      rw [mul_assoc ((3:ℝ)^4 * (g:ℝ)^6) (∑ j ∈ s, X j ^ 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sum_mul_sq_le_sq_mul_sq s X Y) (by positivity)) (sq_nonneg _)

private def row (L : ℕ) (A B C : ℕ → ℝ) := ∑ k ∈ range L, A k * B k * C k

private def truncSmall (η x : ℝ) := if x ≤ η then x else 0

private lemma cut_sq (η x : ℝ) : truncSmall η x ^ 2 = if x ≤ η then x ^ 2 else 0 := by
  unfold truncSmall
  split <;> simp

private lemma cut_three {x y z η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ η ∨ y ≤ η ∨ z ≤ η) :
    x*y*z ≤ truncSmall η x * y * z + x * truncSmall η y * z + x * y * truncSmall η z := by
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ truncSmall η t := by unfold truncSmall; split <;> positivity
  have := hn x hx
  have := hn y hy
  have := hn z hz
  rcases h with h | h | h
  · rw [show truncSmall η x = x from if_pos h]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [show truncSmall η y = y from if_pos h]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
  · rw [show truncSmall η z = z from if_pos h]
    exact le_add_of_nonneg_left (by positivity)

/-- The three truncations cover every term, possibly with overlap. -/
private lemma split_cut {J L : ℕ} {S η : ℝ} (A B C : ℕ → ℕ → ℝ)
    (hS : S = ∑ j ∈ range J, row L (A j) (B j) (C j))
    (hA : ∀ j k, 0 ≤ A j k) (hB : ∀ j k, 0 ≤ B j k) (hC : ∀ j k, 0 ≤ C j k)
    (hsmall : ∀ j ∈ range J, ∀ k ∈ range L, A j k ≤ η ∨ B j k ≤ η ∨ C j k ≤ η) :
    S ≤ 3 * ∑ j ∈ range J, row L (truncSmall η ∘ A j) (B j) (C j) ∨
    S ≤ 3 * ∑ j ∈ range J, row L (A j) (truncSmall η ∘ B j) (C j) ∨
    S ≤ 3 * ∑ j ∈ range J, row L (A j) (B j) (truncSmall η ∘ C j) := by
  suffices S ≤ (∑ j ∈ range J, row L (truncSmall η ∘ A j) (B j) (C j)) +
      (∑ j ∈ range J, row L (A j) (truncSmall η ∘ B j) (C j)) +
      (∑ j ∈ range J, row L (A j) (B j) (truncSmall η ∘ C j)) by
    by_contra! h
    linarith only [this, h.1, h.2.1, h.2.2]
  simp only [hS, row, ← sum_add_distrib]
  exact sum_le_sum fun j hj => sum_le_sum fun k hk =>
    cut_three (hA j k) (hB j k) (hC j k) (hsmall j hj k hk)

private lemma ft_add_int (n : ℕ) (f : Fn) (a : ℝ) (s : ℤ) :
    ft n f (a + s) = ft n f a := by
  unfold ft
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have he : -((a + s) * (x:ℝ)) = -(a * x) - ((s*x:ℤ):ℝ) := by push_cast; ring
  rw [he, e_sub_intCast]

private lemma periodic_sample (n : ℕ) {m : ℕ} (hm : 0 < m) (f : Fn) (s : ℤ) (a : ℝ) (j : ℕ) :
    Function.Periodic (fun k => ‖ft n f (site n m s a j k)‖) m := by
  intro k
  have h : site n m s a j (k+m) = site n m s a j k + (s:ℝ) := by
    simp only [site, Nat.cast_add]
    field_simp
    ring
  simp only [h, ft_add_int]

private lemma angle_eq_site {n m : ℕ} {x : ℤ} {p : ZZ} (hx : x ≠ 0) (hm : 0 < m)
    (he : scaleLen p = x.natAbs*m) (a : ℝ) (j k : ℕ) :
    a + (x:ℝ) * angle n p j k = site n m x.sign a j k := by
  have h : (x:ℝ) = (x.sign:ℝ) * (x.natAbs:ℝ) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:ℝ)) (Int.sign_mul_natAbs x).symm
  have hx' := Int.natAbs_pos.mpr hx
  rw [angle, he, Nat.cast_mul, h, site]
  field_simp

end Finner

open Finner in
/-- If no sample is large in all three coordinates, one truncated mass
controls the fourth power of the scan. No bounds on the inputs are needed. -/
theorem scan_le_of_small {n g : ℕ} {p : ZZ} {f h t : Fn} {a b c η : ℝ}
    (hu : pyU p ≠ 0) (hv : pyV p ≠ 0) (hw : pyW p ≠ 0)
    (huv : (pyU p).gcd (pyV p) ≤ g) (huw : (pyU p).gcd (pyW p) ≤ g)
    (hvw : (pyV p).gcd (pyW p) ≤ g)
    (hsmall : ∀ j ∈ range (grid n), ∀ k ∈ range (scaleLen p),
      ‖ft n f (a + (pyU p:ℝ) * angle n p j k)‖ ≤ η ∨
      ‖ft n h (b + (pyV p:ℝ) * angle n p j k)‖ ≤ η ∨
      ‖ft n t (c + (pyW p:ℝ) * angle n p j k)‖ ≤ η) :
    (scan n p f h t a b c)^4 ≤ (3:ℝ)^4 * (g:ℝ)^6 *
      (∑ j ∈ range (grid n), (smallMass n f (m1 p) (pyU p).sign a η j)^2) *
      (∑ j ∈ range (grid n), (mass n h (m2 p) (pyV p).sign b j)^2) *
      (∑ j ∈ range (grid n), mass n t (m3 p) (pyW p).sign c j)^2 ∨
    (scan n p f h t a b c)^4 ≤ (3:ℝ)^4 * (g:ℝ)^6 *
      (∑ j ∈ range (grid n), (smallMass n h (m2 p) (pyV p).sign b η j)^2) *
      (∑ j ∈ range (grid n), (mass n f (m1 p) (pyU p).sign a j)^2) *
      (∑ j ∈ range (grid n), mass n t (m3 p) (pyW p).sign c j)^2 ∨
    (scan n p f h t a b c)^4 ≤ (3:ℝ)^4 * (g:ℝ)^6 *
      (∑ j ∈ range (grid n), (smallMass n t (m3 p) (pyW p).sign c η j)^2) *
      (∑ j ∈ range (grid n), (mass n f (m1 p) (pyU p).sign a j)^2) *
      (∑ j ∈ range (grid n), mass n h (m2 p) (pyV p).sign b j)^2 := by
  have hu' := Int.natAbs_pos.mpr hu
  have hv' := Int.natAbs_pos.mpr hv
  have hw' := Int.natAbs_pos.mpr hw
  have hm1 : 0 < m1 p := Nat.mul_pos hv' hw'
  have hm2 : 0 < m2 p := Nat.mul_pos hu' hw'
  have hm3 : 0 < m3 p := Nat.mul_pos hu' hv'
  have ha := angle_eq_site (p := p) (n := n) hu hm1 (by unfold scaleLen m1; ring) a
  have hb := angle_eq_site (p := p) (n := n) hv hm2 (by unfold scaleLen m2; ring) b
  have hc := angle_eq_site (p := p) (n := n) hw hm3 (by unfold scaleLen m3; ring) c
  let A j k := ‖ft n f (site n (m1 p) (pyU p).sign a j k)‖
  let B j k := ‖ft n h (site n (m2 p) (pyV p).sign b j k)‖
  let C j k := ‖ft n t (site n (m3 p) (pyW p).sign c j k)‖
  have hS : scan n p f h t a b c = ∑ j ∈ range (grid n), row (scaleLen p) (A j) (B j) (C j) := by
    simp only [scan, ha, hb, hc, A, B, C, row]
  simp only [ha, hb, hc] at hsmall
  have hsplit := split_cut A B C hS (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _) hsmall
  have hs : 0 ≤ scan n p f h t a b c := by unfold scan; positivity
  have hA : ∀ j, Function.Periodic (A j) (m1 p) := periodic_sample n hm1 f (pyU p).sign a
  have hB : ∀ j, Function.Periodic (B j) (m2 p) := periodic_sample n hm2 h (pyV p).sign b
  have hC : ∀ j, Function.Periodic (C j) (m3 p) := periodic_sample n hm3 t (pyW p).sign c
  have htri {X Y Z : ℕ → ℝ} (hX : Function.Periodic X (m1 p))
      (hY : Function.Periodic Y (m2 p)) (hZ : Function.Periodic Z (m3 p)) :=
    periodic_triangle (w := (pyW p).natAbs) hu' hv' huv huw hvw hX hY hZ
  have hpos {F : Fn} {m : ℕ} {s x : ℝ} (j : ℕ) (_ : j ∈ range (grid n)) :
      0 ≤ mass n F m s x j := by unfold mass; positivity
  have hpos' {F : Fn} {m : ℕ} {s x : ℝ} (j : ℕ) (_ : j ∈ range (grid n)) :
      0 ≤ smallMass n F m s x η j := by
    unfold smallMass
    exact sum_nonneg fun _ _ => by split <;> positivity
  rcases hsplit with h1 | h2 | h3
  · left
    refine holder hs h1 hpos' hpos hpos ?_
    intro j _
    refine (htri ((hA j).comp (truncSmall η)) (hB j) (hC j)).trans_eq ?_
    simp only [Function.comp_apply, cut_sq]
    rfl
  · right; left
    refine holder hs h2 hpos' hpos hpos ?_
    intro j _
    refine (htri (hA j) ((hB j).comp (truncSmall η)) (hC j)).trans_eq ?_
    simp only [Function.comp_apply, cut_sq]
    rw [mul_right_comm ((g:ℝ)^3)]
    rfl
  · right; right
    refine holder hs h3 hpos' hpos hpos ?_
    intro j _
    refine (htri (hA j) (hB j) ((hC j).comp (truncSmall η))).trans_eq ?_
    simp only [Function.comp_apply, cut_sq]
    rw [mul_right_comm ((g:ℝ)^3 * _), mul_right_comm ((g:ℝ)^3)]
    rfl

end E773.FI
