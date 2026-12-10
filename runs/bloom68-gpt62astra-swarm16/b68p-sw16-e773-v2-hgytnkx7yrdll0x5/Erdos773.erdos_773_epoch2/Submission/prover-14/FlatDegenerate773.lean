import Submission.FlatLaw773

/-!
# Degeneracy and short diagonal strips of the canonical flat frame law

A bad physical tuple has a zero or a repeated **absolute** slot. For a fixed
positive short pair `m ≠ n` its bad long parameters are covered by at most
sixteen proper lines: four zeros, and two signs for each of six pairs. We
count on the actual row-dependent rectangle, with the original weights.
-/

namespace Erdos773.FlatDegenerate

open FlatLaw Finset

noncomputable section

/-- Same literal four-element list as `DenseRoots.FourDistinct`; no nonzero test. -/
abbrev DistinctAbs (u : Row) : Prop :=
  [(z u 0).natAbs, (z u 1).natAbs, (z u 2).natAbs, (z u 3).natAbs].Nodup

/-- A zero or an absolute-value coincidence in the physical coordinates of `FlatLaw.z`. -/
def Bad (u : Row) : Prop :=
  (∃ i, z u i = 0) ∨ ¬ Function.Injective (fun i => (z u i).natAbs)

theorem distinctAbs_iff (u : Row) :
    DistinctAbs u ↔ Function.Injective (fun i => (z u i).natAbs) := by
  simpa only [DistinctAbs, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, (show (2 : Fin 3).succ = 3 by decide)] using
    (List.nodup_ofFn (f := fun i => (z u i).natAbs))

theorem bad_iff (u : Row) : Bad u ↔ (∃ i, z u i = 0) ∨ ¬ DistinctAbs u := by
  rw [Bad, distinctAbs_iff]

theorem not_bad_iff (u : Row) : ¬ Bad u ↔ (∀ i, z u i ≠ 0) ∧ DistinctAbs u := by
  rw [bad_iff, not_or, not_exists, not_not]

private abbrev Point := ℤ × ℤ

private def coeff (m n : ℤ) : Fin 4 → Point := ![(m,n), (n,-m), (m,-n), (n,m)]

private def dot (a x : Point) : ℤ := a.1 * x.1 + a.2 * x.2

private theorem z_dot (m n : ℕ) (v : Point) (i : Fin 4) :
    z ((m,n),v) i = dot (coeff m n i) v := by
  fin_cases i <;> simp [z, dot, coeff] <;> ring

private theorem dot_sub (a b x : Point) : dot (a-b) x = dot a x - dot b x := by
  change (a.1-b.1)*x.1+(a.2-b.2)*x.2 = _; unfold dot; ring

private theorem dot_add (a b x : Point) : dot (a+b) x = dot a x + dot b x := by
  change (a.1+b.1)*x.1+(a.2+b.2)*x.2 = _; unfold dot; ring

private def pairs : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 < p.2

private def normals (m n : ℤ) : Finset Point :=
  (univ.image (coeff m n) ∪ pairs.image (fun p => coeff m n p.1 - coeff m n p.2)) ∪
    pairs.image (fun p => coeff m n p.1 + coeff m n p.2)

private theorem card_normals (m n : ℤ) : (normals m n).card ≤ 16 := by
  have hp : pairs.card = 6 := by decide
  unfold normals
  calc
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_union_le _ _) card_image_le
    _ ≤ (univ : Finset (Fin 4)).card + pairs.card + pairs.card :=
      Nat.add_le_add_right (Nat.add_le_add card_image_le card_image_le) _
    _ = 16 := by simp [hp]

private theorem coeff_pos {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (i : Fin 4) :
    0 < (coeff m n i).1 := by fin_cases i <;> simp [coeff, hm, hn]

private theorem coeff_inj {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    Function.Injective (coeff m n) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [coeff] at h ⊢ <;> omega

private theorem normals_ne_zero {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n)
    {a : Point} (ha : a ∈ normals m n) : a ≠ 0 := by
  simp only [normals, mem_union, mem_image, mem_univ, true_and] at ha
  rcases ha with ((⟨i, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, _, rfl⟩)
  · exact fun h => (coeff_pos hm hn i).ne' (congrArg Prod.fst h)
  · exact sub_ne_zero.mpr fun h => (mem_filter.mp hp).2.ne (coeff_inj hm hn hmn h)
  · intro h
    have h' : (coeff m n p.1).1 + (coeff m n p.2).1 = 0 := congrArg Prod.fst h
    exact (add_pos (coeff_pos hm hn _) (coeff_pos hm hn _)).ne' h'

private theorem repeated_line (m n : ℕ) (v : Point) {i j : Fin 4} (hij : i < j)
    (hz : (z ((m,n),v) i).natAbs = (z ((m,n),v) j).natAbs) :
    ∃ a ∈ normals m n, dot a v = 0 := by
  have hp : (i,j) ∈ pairs := mem_filter.mpr ⟨mem_univ _, hij⟩
  simp only [z_dot] at hz
  rcases Int.natAbs_eq_natAbs_iff.mp hz with h | h
  · refine ⟨_, mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp)), ?_⟩
    exact (dot_sub ..).trans (sub_eq_zero.mpr h)
  · refine ⟨_, mem_union_right _ (mem_image_of_mem _ hp), ?_⟩
    rw [dot_add]; exact add_eq_zero_iff_eq_neg.mpr h

private theorem bad_line (m n : ℕ) (v : Point) (hbad : Bad ((m,n),v)) :
    ∃ a ∈ normals m n, dot a v = 0 := by
  rcases hbad with ⟨i, hi⟩ | h
  · exact ⟨_, mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
      (z_dot ..).symm.trans hi⟩
  · by_contra hno
    apply h
    intro i j hij
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact False.elim (hno (repeated_line m n v hlt hij))
    · exact he
    · exact False.elim (hno (repeated_line m n v hgt hij.symm))

/-- A proper integer line meets a finite rectangle at most once per point of
one of its two axes. In particular this includes both horizontal and vertical lines. -/
theorem card_line_le (s t : Finset ℤ) {a b : ℤ} (hab : (a,b) ≠ (0,0)) :
    ((s ×ˢ t).filter fun x => a*x.1 + b*x.2 = 0).card ≤ max s.card t.card := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun h => hab (Prod.ext h hb)
    refine le_trans (card_le_card_of_injOn Prod.snd
      (fun x hx => (mem_product.mp (mem_filter.mp hx).1).2) ?_) (le_max_right _ _)
    intro x hx y hy he
    apply Prod.ext _ he
    apply mul_left_cancel₀ ha
    simpa only [hb, zero_mul, add_zero] using (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · refine le_trans (card_le_card_of_injOn Prod.fst
      (fun x hx => (mem_product.mp (mem_filter.mp hx).1).1) ?_) (le_max_left _ _)
    intro x hx y hy he
    apply Prod.ext he
    apply mul_left_cancel₀ hb
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    change x.1 = y.1 at he
    rw [he] at ex
    exact add_left_cancel (ex.trans ey.symm)

open Classical in
/-- Count on the true long rectangle, before normalizing. -/
def rowCount (m n T V : ℕ) (E : Row → Prop) : ℕ :=
  ((FlatLaw.box T ×ˢ FlatLaw.box V).filter fun v => E ((m,n),v)).card

/-- Four zeros and twelve signed coincidences give at most sixteen proper lines. -/
theorem rowCount_bad_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) (T V : ℕ) :
    rowCount m n T V Bad ≤ 16 * max (2*T+1) (2*V+1) := by
  classical
  let R := FlatLaw.box T ×ˢ FlatLaw.box V
  let lines := fun a : Point => R.filter fun v => dot a v = 0
  have hsub : (R.filter fun v => Bad ((m,n),v)) ⊆ (normals m n).biUnion lines := by
    intro v hv
    obtain ⟨hmem,hbad⟩ := mem_filter.mp hv
    obtain ⟨a,ha,he⟩ := bad_line m n v hbad
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hmem,he⟩⟩
  calc
    _ ≤ ((normals m n).biUnion lines).card := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _a ∈ normals m n, max (FlatLaw.box T).card (FlatLaw.box V).card := by
      apply sum_le_sum
      intro a ha
      exact card_line_le (FlatLaw.box T) (FlatLaw.box V) (a := a.1) (b := a.2)
        (normals_ne_zero (by exact_mod_cast hm) (by exact_mod_cast hn) (by exact_mod_cast hmn) ha)
    _ ≤ _ := by simpa only [sum_const, smul_eq_mul, card_box] using
                  Nat.mul_le_mul_right (max (2*T+1) (2*V+1)) (card_normals m n)

/-- Conditional probability after fixing the ordered short pair; no factor of `#P` here. -/
def rowProb (m n T V : ℕ) (E : Row → Prop) : ℝ :=
  (rowCount m n T V E : ℝ) / ((2 * (T:ℝ) + 1) * (2 * (V:ℝ) + 1))

theorem rowProb_le_one (m n T V : ℕ) (E : Row → Prop) : rowProb m n T V E ≤ 1 := by
  classical
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (2*(T:ℝ)+1)*(2*(V:ℝ)+1))).mpr
  rw [one_mul]
  exact_mod_cast (card_filter_le _ _).trans_eq
    ((card_product (FlatLaw.box T) (FlatLaw.box V)).trans (by rw [card_box, card_box]))

theorem rowProb_congr {m n T V : ℕ} {E F : Row → Prop}
    (h : ∀ v ∈ FlatLaw.box T ×ˢ FlatLaw.box V, E ((m,n),v) ↔ F ((m,n),v)) :
    rowProb m n T V E = rowProb m n T V F := by
  classical
  unfold rowProb rowCount; rw [filter_congr h]

/-- Off the diagonal, the conditional loss is controlled by the shorter actual side. -/
theorem rowProb_bad_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) (T V : ℕ) :
    rowProb m n T V Bad ≤ 16 / min (2*(T:ℝ)+1) (2*(V:ℝ)+1) := by
  let x : ℝ := 2*T+1
  let y : ℝ := 2*V+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hmin : 0 < min x y := lt_min hx hy
  have hmax : 0 < max x y := hx.trans_le (le_max_left ..)
  have hcard : (rowCount m n T V Bad : ℝ) ≤ 16 * max x y := by
    dsimp [x,y]; exact_mod_cast rowCount_bad_le hm hn hmn T V
  change _ / (x*y) ≤ 16 / min x y
  rw [← min_mul_max x y]
  apply (div_le_iff₀ (mul_pos hmin hmax)).mpr
  exact hcard.trans_eq (by field_simp)

/-- Rounding `S/(m*n)` still leaves at least `L` integer points on the `t` axis. -/
theorem width_ge {M L m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hm' : m ≤ 2*M) (hn' : n ≤ 2*M) :
    L ≤ 2 * ((2*M)*(M*L)/(m*n)) + 1 := by
  have h : L/2 ≤ (2*M)*(M*L)/(m*n) := (Nat.le_div_iff_mul_le (Nat.mul_pos hm hn)).mpr (calc
    L/2 * (m*n) ≤ L/2 * ((2*M)*(2*M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hm' hn')
    _ = (L/2*2) * (2*M*M) := by ring
    _ ≤ L*(2*M*M) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self L 2)
    _ = _ := by ring)
  omega

theorem rowProb_bad_le_canonical {M L m n : ℕ} (hL : 0 < L) (hm : 0 < m) (hn : 0 < n)
    (hm' : m ≤ 2*M) (hn' : n ≤ 2*M) (hmn : m ≠ n) :
    rowProb m n ((2*M)*(M*L)/(m*n)) L Bad ≤ 16 / (L:ℝ) := by
  refine (rowProb_bad_le hm hn hmn ..).trans (div_le_div_of_nonneg_left (by norm_num)
    (Nat.cast_pos.mpr hL) (le_min ?_ ?_))
  · exact_mod_cast width_ge (L := L) hm hn hm' hn'
  · linarith only [Nat.cast_nonneg (α := ℝ) L]

open Classical in
/-- Original, unrenormalized mass of a set of frames. -/
def mass (P : Finset ℕ) (S V : ℕ) (E : Row → Prop) : ℝ :=
  ∑ u ∈ support P S V with E u, weight P S V u

/-- Expose the literal filtered-weight sum for any client-side decision procedure. -/
theorem mass_apply (P : Finset ℕ) (S V : ℕ) (E : Row → Prop) [d : DecidablePred E] :
    mass P S V E = ∑ u ∈ support P S V with E u, weight P S V u := by
  exact congrArg (fun s => ∑ u ∈ s, weight P S V u) (filter_congr_decidable _ E _)

private theorem weight_nonneg' (P : Finset ℕ) (S V : ℕ) (u : Row) : 0 ≤ weight P S V u := by
  unfold weight; positivity

theorem mass_mono {P : Finset ℕ} {S V : ℕ} {E F : Row → Prop}
    (h : ∀ u ∈ support P S V, E u → F u) : mass P S V E ≤ mass P S V F := by
  classical
  apply sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => weight_nonneg' P S V u)
  intro u hu
  obtain ⟨hu,hE⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,h u hu hE⟩

/-- Disintegration against the uniform ordered short pair, retaining both actual long widths. -/
theorem mass_eq (P : Finset ℕ) (S V : ℕ) (E : Row → Prop) :
    mass P S V E = (∑ m ∈ P, ∑ n ∈ P, rowProb m n (S/(m*n)) V E) / (P.card:ℝ)^2 := by
  classical
  rw [mass, sum_filter, sum_support]
  simp_rw [sum_div]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  let T := S/(m*n)
  let d : ℝ := 1 / ((P.card:ℝ)^2 * (2*(T:ℝ)+1) * (2*(V:ℝ)+1))
  change (∑ t ∈ FlatLaw.box T, ∑ h ∈ FlatLaw.box V, if E ((m,n),(t,h)) then d else 0) = _
  calc
    _ = ∑ v ∈ FlatLaw.box T ×ˢ FlatLaw.box V with E ((m,n),v), d := by rw [sum_filter, sum_product]
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, rowProb, rowCount, d, T, div_eq_mul_inv, mul_inv_rev]
      ring

/-- Event depending only on the ordered short pair. -/
abbrev Short (K : ℕ → ℕ → Prop) (u : Row) : Prop := K u.1.1 u.1.2

open Classical in
theorem rowProb_short (K : ℕ → ℕ → Prop) (m n T V : ℕ) :
    rowProb m n T V (Short K) = if K m n then 1 else 0 := by
  by_cases h : K m n
  · simp only [rowProb, rowCount, Short, h, filter_true, card_product, card_box, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, if_true]
    exact div_self (by positivity)
  · simp [rowProb, rowCount, Short, h]

open Classical in
/-- Exact mass of any short-pair strip for arbitrary `P`, not a box-volume surrogate. -/
theorem mass_short_eq (P : Finset ℕ) (S V : ℕ) (K : ℕ → ℕ → Prop) :
    mass P S V (Short K) = (((P ×ˢ P).filter fun p => K p.1 p.2).card : ℝ) / (P.card:ℝ)^2 := by
  rw [mass_eq, natCast_card_filter, sum_product]; simp_rw [rowProb_short]

theorem mass_diagonal (P : Finset ℕ) (S V : ℕ) :
    mass P S V (Short Eq) = 1 / (P.card:ℝ) := by
  let _ : DecidableEq ℕ := fun m n => Classical.propDecidable (m = n)
  rw [mass_eq]; simp_rw [rowProb_short]
  have h : (∑ m ∈ P, ∑ n ∈ P, if m = n then (1:ℝ) else 0) = P.card := by
    simp [sum_ite_eq]
  rw [h]
  by_cases hc : (P.card:ℝ) = 0 <;> simp [hc, pow_two]

/-- Closed strip in the short integer coordinates, including both signs and the diagonal. -/
def Near (r m n : ℕ) : Prop := |(m:ℤ) - n| ≤ r

open Classical in
theorem card_near_le (P : Finset ℕ) (r m : ℕ) : (P.filter (Near r m)).card ≤ 2*r+1 := by
  rw [← card_box]
  apply card_le_card_of_injOn (fun n : ℕ => (m:ℤ)-n)
  · intro n hn
    exact mem_Icc.mpr (abs_le.mp (mem_filter.mp hn).2)
  · intro n _ n' _ he
    simpa only [sub_right_inj, Nat.cast_inj] using he

theorem mass_near_le (P : Finset ℕ) (S V r : ℕ) :
    mass P S V (Short (Near r)) ≤ (2*(r:ℝ)+1) / P.card := by
  classical
  rw [mass_eq]; simp_rw [rowProb_short, sum_boole]
  calc
    _ ≤ (∑ _m ∈ P, (2*(r:ℝ)+1)) / (P.card:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact sum_le_sum fun m _ => by exact_mod_cast card_near_le P r m
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul]
      by_cases hc : (P.card:ℝ) = 0
      · simp [hc]
      · field_simp

/-- An arbitrary nonnegative real strip width can be rounded down exactly. -/
theorem near_floor_iff {r : ℝ} (hr : 0 ≤ r) (m n : ℕ) :
    Near ⌊r⌋₊ m n ↔ |(m:ℝ) - n| ≤ r := by
  have h := congrArg (fun x : ℤ => (x:ℝ)) (Int.abs_eq_natAbs ((m:ℤ)-n))
  simp only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] at h
  rw [h, ← Nat.le_floor_iff hr, Near, Int.abs_eq_natAbs, Nat.cast_le]

theorem mass_near_real_le (P : Finset ℕ) (S V : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    mass P S V (fun u => |(u.1.1:ℝ) - u.1.2| ≤ r) ≤ (2*r+1) / P.card := by
  have he : (fun u : Row => |(u.1.1:ℝ) - u.1.2| ≤ r) = Short (Near ⌊r⌋₊) :=
    funext fun u => propext (near_floor_iff hr u.1.1 u.1.2).symm
  rw [he]
  exact (mass_near_le ..).trans (div_le_div_of_nonneg_right (by linarith [Nat.floor_le hr])
    (Nat.cast_nonneg _))

/-- If only short pairs in `K` can have conditional event probability greater
than `C`, the cost is at most the exact mass of `K`, plus `C`. -/
theorem mass_le_short_add (P : Finset ℕ) (S V : ℕ) (E : Row → Prop) (K : ℕ → ℕ → Prop)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m ∈ P, ∀ n ∈ P, ¬ K m n → rowProb m n (S/(m*n)) V E ≤ C) :
    mass P S V E ≤ mass P S V (Short K) + C := by
  classical
  by_cases he : P = ∅
  · subst P; simpa [mass_eq] using hC
  have hJ : (P.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
  rw [mass_eq, mass_eq]
  calc
    _ ≤ (∑ m ∈ P, ∑ n ∈ P, (rowProb m n (S/(m*n)) V (Short K) + C)) / (P.card:ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply sum_le_sum; intro m hm
      apply sum_le_sum; intro n hn
      rw [rowProb_short]
      by_cases hmn : K m n
      · rw [if_pos hmn]; exact (rowProb_le_one ..).trans (le_add_of_nonneg_right hC)
      · simpa [hmn] using h m hm n hn hmn
    _ = _ := by simp only [sum_add_distrib, sum_const, nsmul_eq_mul]; field_simp

/-- Every short diagonal row really is nongenuine, regardless of the long pair. -/
theorem bad_diagonal (m : ℕ) (v : ℤ × ℤ) : ¬ DistinctAbs ((m,m),v) := by
  intro h
  apply (show (0:Fin 4) ≠ 3 by decide)
  exact ((distinctAbs_iff _).mp h) (by simp [z])

/-- All zero slots or repeated absolute slots, with the actual normalization.
The lower dyadic endpoint and primality are not needed. -/
theorem mass_bad_le {P : Finset ℕ} {M L : ℕ} (hL : 0 < L)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) :
    mass P ((2*M)*(M*L)) L Bad ≤ 1 / (P.card:ℝ) + 16 / L := by
  rw [← mass_diagonal P ((2*M)*(M*L)) L]
  apply mass_le_short_add _ _ _ _ Eq (by positivity)
  intro m hm n hn hmn
  exact rowProb_bad_le_canonical hL (hp m hm).1 (hp n hn).1 (hp m hm).2 (hp n hn).2 hmn

/-- The exact distinctness-only mask of `FrameForm`, which allows a single zero,
is at least as permissive as the nonzero-and-distinct mask. -/
theorem mass_not_distinctAbs_le {P : Finset ℕ} {M L : ℕ} (hL : 0 < L)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) :
    mass P ((2*M)*(M*L)) L (fun u => ¬ DistinctAbs u) ≤ 1 / (P.card:ℝ) + 16 / L :=
  (mass_mono fun u _ hu => (bad_iff u).mpr (Or.inr hu)).trans (mass_bad_le hL hp)

/-- Simultaneously discarding the closed strip and the degeneracies costs no
additional diagonal error: the diagonal already belongs to the strip. -/
theorem mass_bad_or_near_le {P : Finset ℕ} {M L : ℕ} (hL : 0 < L)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) (r : ℕ) :
    mass P ((2*M)*(M*L)) L (fun u => Bad u ∨ Short (Near r) u) ≤
      (2*(r:ℝ)+1) / P.card + 16 / L := by
  refine (mass_le_short_add _ _ _ _ (Near r) (by positivity : (0:ℝ) ≤ 16/L) ?_).trans
    (add_le_add (mass_near_le ..) le_rfl)
  intro m hm n hn hnear
  have hmn : m ≠ n := fun e => hnear (by simp [Near,e])
  rw [rowProb_congr (F := Bad) (fun _ _ => by simp [Short,hnear])]
  exact rowProb_bad_le_canonical hL (hp m hm).1 (hp n hn).1 (hp m hm).2 (hp n hn).2 hmn

/-- Original (not renormalized) masked test versus the complete test. The bound
on the test is needed only on actually omitted samples. -/
theorem norm_mask_error {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Finset ℕ) (S V : ℕ) (keep : Row → Prop) [DecidablePred keep] (F : Row → X) (B : ℝ)
    (hB : ∀ u ∈ support P S V, ¬ keep u → ‖F u‖ ≤ B) :
    ‖(∑ u ∈ support P S V, if keep u then weight P S V u • F u else 0) -
      ∑ u ∈ support P S V, weight P S V u • F u‖ ≤ B * mass P S V (fun u => ¬ keep u) := by
  classical
  rw [← sum_sub_distrib, mass, sum_filter, mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro u hu
  by_cases hk : keep u
  · simp [hk]
  · have hw := weight_nonneg' P S V u
    simp only [if_neg hk, if_pos hk, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (hB u hu hk) hw).trans_eq (mul_comm ..)

/-- In particular, bounded complex words on the four physical slots cost
`B^4` times the omitted original mass; the four words need not agree. -/
theorem norm_four_mask_error (P : Finset ℕ) (S V : ℕ) (keep : Row → Prop) [DecidablePred keep]
    (G : Fin 4 → ℤ → ℂ) (B : ℝ)
    (hB : ∀ u ∈ support P S V, ¬ keep u → ∀ i, ‖G i (z u i)‖ ≤ B) :
    ‖(∑ u ∈ support P S V, if keep u then
        (weight P S V u : ℂ) * ∏ i, G i (z u i) else 0) -
      ∑ u ∈ support P S V, (weight P S V u : ℂ) * ∏ i, G i (z u i)‖ ≤
        B^4 * mass P S V (fun u => ¬ keep u) := by
  simp only [← Complex.real_smul]
  apply norm_mask_error
  intro u hu hk
  rw [norm_prod]
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    prod_le_prod (s := univ) (fun i _ => norm_nonneg (G i (z u i))) (fun i _ => hB u hu hk i)

end
end Erdos773.FlatDegenerate
