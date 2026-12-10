import Submission.E773.Base

/-! Finite fiber differencing on a fixed axis of the E773 chart. Slot 2 is
omitted, and slot 1 need not be bounded pointwise. There is no `Clean`
condition here: this module deals solely with the unstarred form. -/

noncomputable section
namespace E773.Fiber15
open Finset Complex

/-- Unstarred axis, with the same normalization and slot order as `E773.axis`. -/
def rawAxis (Y m n : ℕ) (f g h k : Wave) : ℂ :=
  (∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y,
    f (L1 m n x y) * g (L2 m n x y) * h (L3 m n x y) * k (L4 m n x y)) /
      (longU Y : ℂ)^2

/-- The positively translated factor comes first. -/
def delta (t : ℤ) (w : Wave) : Wave := fun z => w (z+t) * star (w z)

/-- The full ternary correlation: in particular there is no condition on `L2`. -/
def S (Y m n : ℕ) (d : ℤ) (f h k : Wave) : ℂ :=
  (∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y,
    delta (2*(m:ℤ)*n*d) f (L1 m n x y) *
    delta (((m:ℤ)^2+(n:ℤ)^2)*d) h (L3 m n x y) *
    delta (((n:ℤ)^2-(m:ℤ)^2)*d) k (L4 m n x y)) / (longU Y : ℂ)^2

private abbrev Point := ℤ × ℤ
private def points (Y : ℕ) := paramBox Y ×ˢ paramBox Y
private def level (m n : ℕ) (p : Point) := L2 m n p.1 p.2
private def retained (m n : ℕ) (f h k : Wave) (p : Point) : ℂ :=
  f (L1 m n p.1 p.2) * h (L3 m n p.1 p.2) * k (L4 m n p.1 p.2)
private def fiber (Y m n : ℕ) (z : ℤ) := (points Y).filter fun p => level m n p = z

/-- Unweighted sum on a single `L2` fiber. Defined even when `z ∉ rootBox Y`. -/
def fiberSum (Y m n : ℕ) (f h k : Wave) (z : ℤ) : ℂ :=
  ∑ p ∈ fiber Y m n z, retained m n f h k p

private def move (m n : ℕ) (p : Point) (d : ℤ) : Point :=
  (p.1 + (n:ℤ)*d, p.2 + (m:ℤ)*d)

private lemma mem_intBox {j : ℤ} {r : ℕ} : j ∈ intBox r ↔ |j| ≤ (r : ℤ) := by
  simp only [intBox, mem_Icc, abs_le]

private lemma dyad {Y p : ℕ} (hp : p ∈ palette Y) :
    p.Prime ∧ p ≤ Y ∧ Y ≤ 2*p :=
  ⟨(mem_filter.mp hp).2.1, (mem_Icc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.2⟩

private lemma scaleNU (Y : ℕ) : rootN Y = Y * longU Y := by
  unfold rootN longU; ring

private lemma scaleUH (Y : ℕ) : longU Y = Y * gapH Y := by
  unfold longU gapH; ring

private lemma scaleNH (Y : ℕ) : rootN Y * gapH Y = longU Y ^ 2 := by
  unfold rootN longU gapH; ring

/-- The intact `L3,L4` pair cuts out the coordinate support, without using `L2`. -/
theorem coords_of_roots {Y m n : ℕ} {x y : ℤ}
    (h₃ : L3 m n x y ∈ rootBox Y) (h₄ : L4 m n x y ∈ rootBox Y) :
    (n : ℤ) * |x| ≤ (rootN Y : ℤ) ∧ (m : ℤ) * |y| ≤ (rootN Y : ℤ) := by
  have h3 := mem_Icc.mp (mem_of_mem_erase h₃)
  have h4 := mem_Icc.mp (mem_of_mem_erase h₄)
  change -(rootN Y : ℤ) ≤ (n:ℤ)*x + (m:ℤ)*y ∧ (n:ℤ)*x + (m:ℤ)*y ≤ (rootN Y : ℤ) at h3
  change -(rootN Y : ℤ) ≤ (n:ℤ)*x - (m:ℤ)*y ∧ (n:ℤ)*x - (m:ℤ)*y ≤ (rootN Y : ℤ) at h4
  have hx : |(n:ℤ)*x| ≤ (rootN Y : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |(m:ℤ)*y| ≤ (rootN Y : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] using And.intro hx hy

private lemma param_of_mul_le {Y a : ℕ} {z : ℤ} (ha : a ∈ palette Y)
    (hz : (a : ℤ)*|z| ≤ (rootN Y : ℤ)) : z ∈ paramBox Y := by
  have ha' : 0 < (a:ℤ) := by exact_mod_cast (dyad ha).1.pos
  have hY : (Y:ℤ) ≤ 2*(a:ℤ) := by exact_mod_cast (dyad ha).2.2
  rw [scaleNU, Nat.cast_mul] at hz
  apply mem_intBox.mpr
  push_cast
  apply (mul_le_mul_iff_right₀ ha').mp
  nlinarith only [hz, mul_le_mul_of_nonneg_right hY (Int.natCast_nonneg (longU Y))]

theorem mem_paramBox_of_roots {Y m n : ℕ} {x y : ℤ}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (h₃ : L3 m n x y ∈ rootBox Y) (h₄ : L4 m n x y ∈ rootBox Y) :
    x ∈ paramBox Y ∧ y ∈ paramBox Y := by
  obtain ⟨hx,hy⟩ := coords_of_roots h₃ h₄
  exact ⟨param_of_mul_le hn hx, param_of_mul_le hm hy⟩

private lemma retained_outside {Y m n : ℕ} {f h k : Wave} (hm : m ∈ palette Y)
    (hn : n ∈ palette Y) (hh : Supported Y h) (hk : Supported Y k)
    {p : Point} (hp : p ∉ points Y) : retained m n f h k p = 0 := by
  by_cases h3 : L3 m n p.1 p.2 ∈ rootBox Y
  · by_cases h4 : L4 m n p.1 p.2 ∈ rootBox Y
    · exact (hp (mem_product.mpr (mem_paramBox_of_roots hm hn h3 h4))).elim
    · simp [retained, hk _ h4]
  · simp [retained, hh _ h3]

/-- The signed level range includes every point of the parameter square. -/
theorem level_mem {Y m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    {x y : ℤ} (hx : x ∈ paramBox Y) (hy : y ∈ paramBox Y) :
    L2 m n x y ∈ intBox (4*rootN Y) := by
  have hm' : (m:ℤ) ≤ (Y:ℤ) := by exact_mod_cast (dyad hm).2.1
  have hn' : (n:ℤ) ≤ (Y:ℤ) := by exact_mod_cast (dyad hn).2.1
  have hx' := mem_intBox.mp hx
  have hy' := mem_intBox.mp hy
  apply mem_intBox.mpr
  calc |(m:ℤ)*x - (n:ℤ)*y| ≤ |(m:ℤ)*x| + |(n:ℤ)*y| := abs_sub _ _
    _ = (m:ℤ)*|x| + (n:ℤ)*|y| := by simp [abs_mul]
    _ ≤ (Y:ℤ)*(2*longU Y : ℕ) + (Y:ℤ)*(2*longU Y : ℕ) :=
      add_le_add (mul_le_mul hm' hx' (abs_nonneg _) (Int.natCast_nonneg _))
        (mul_le_mul hn' hy' (abs_nonneg _) (Int.natCast_nonneg _))
    _ = _ := by rw [scaleNU]; push_cast; ring

private lemma maps_level {Y m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y) :
    ∀ p ∈ points Y, level m n p ∈ intBox (4*rootN Y) :=
  fun _ hp => level_mem hm hn (mem_product.mp hp).1 (mem_product.mp hp).2

private lemma level_move (m n : ℕ) (p : Point) (d : ℤ) :
    level m n (move m n p d) = level m n p := by unfold level L2 move; dsimp; ring

private lemma move_inj {m n : ℕ} (hn : 0 < n) (p : Point) :
    Function.Injective (move m n p) := by
  intro d e h
  have h' := congr_arg Prod.fst h
  change p.1 + (n:ℤ)*d = p.1 + (n:ℤ)*e at h'
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0) (add_left_cancel h')

private lemma exists_move {m n : ℕ} (hc : m.Coprime n) (hn : 0 < n) {p q : Point}
    (he : level m n q = level m n p) : ∃ d : ℤ, move m n p d = q := by
  have e : (m:ℤ) * (q.1-p.1) = (n:ℤ) * (q.2-p.2) := by
    unfold level L2 at he; linear_combination he
  have dv : (n:ℤ) ∣ (m:ℤ)*(q.1-p.1) := ⟨_,e⟩
  obtain ⟨d, hd⟩ := hc.symm.isCoprime.dvd_of_dvd_mul_left dv
  have ey : q.2-p.2 = (m:ℤ)*d := by
    apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0)
    rw [← e, hd]; ring
  exact ⟨d, Prod.ext (by change p.1 + (n:ℤ)*d = q.1; omega)
    (by change p.2 + (m:ℤ)*d = q.2; omega)⟩

private lemma move_gap {Y m n : ℕ} (hn : n ∈ palette Y) {p : Point} {d : ℤ}
    (hp : p ∈ points Y) (hq : move m n p d ∈ points Y) : d ∈ intBox (8*gapH Y) := by
  have hp' := mem_intBox.mp (mem_product.mp hp).1
  have hq' := mem_intBox.mp (mem_product.mp hq).1
  change |p.1 + (n:ℤ)*d| ≤ ((2*longU Y : ℕ) : ℤ) at hq'
  rw [abs_le] at hp' hq'
  push_cast at hp' hq'
  have hd : |(n:ℤ)*d| ≤ 4*(longU Y : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg n), scaleUH, Nat.cast_mul] at hd
  have hY : (Y:ℤ) ≤ 2*(n:ℤ) := by exact_mod_cast (dyad hn).2.2
  apply mem_intBox.mpr
  push_cast
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast (dyad hn).1.pos : (0:ℤ) < n)).mp
  nlinarith only [hd, mul_le_mul_of_nonneg_right hY (Int.natCast_nonneg (gapH Y))]

/-- Two points in the square with the same `L2` differ by exactly one
`(n*d,m*d)`; the signed gap belongs to the indicated finite interval. -/
theorem unique_gap {Y m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hne : m ≠ n)
    {x y x' y' : ℤ} (hx : x ∈ paramBox Y) (hy : y ∈ paramBox Y)
    (hx' : x' ∈ paramBox Y) (hy' : y' ∈ paramBox Y)
    (he : L2 m n x' y' = L2 m n x y) :
    ∃! d : ℤ, d ∈ intBox (8*gapH Y) ∧ x+(n:ℤ)*d=x' ∧ y+(m:ℤ)*d=y' := by
  have hc := (Nat.coprime_primes (dyad hm).1 (dyad hn).1).mpr hne
  obtain ⟨d, hd⟩ := exists_move (p := (x,y)) (q := (x',y')) hc (dyad hn).1.pos he
  have hq : move m n (x,y) d ∈ points Y := hd ▸ mem_product.mpr ⟨hx',hy'⟩
  refine ⟨d, ⟨move_gap hn (mem_product.mpr ⟨hx,hy⟩) hq, congr_arg Prod.fst hd,
    congr_arg Prod.snd hd⟩, ?_⟩
  rintro t ⟨_,ht₁,ht₂⟩
  exact move_inj (dyad hn).1.pos (x,y) ((Prod.ext ht₁ ht₂ : move m n (x,y) t = (x',y')).trans hd.symm)

private lemma fiber_image {Y m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hne : m ≠ n) {p : Point} (hp : p ∈ points Y) :
    fiber Y m n (level m n p) =
      ((intBox (8*gapH Y)).filter (fun d => move m n p d ∈ points Y)).image (move m n p) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hq', he⟩ := mem_filter.mp hq
    obtain ⟨d, hd⟩ := exists_move ((Nat.coprime_primes (dyad hm).1 (dyad hn).1).mpr hne)
      (dyad hn).1.pos he
    have hq'' : move m n p d ∈ points Y := hd ▸ hq'
    exact mem_image.mpr ⟨d, mem_filter.mpr ⟨move_gap hn hp hq'', hq''⟩, hd⟩
  · intro hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hd).2, level_move m n p d⟩

private lemma fiber_reindex {Y m n : ℕ} {f h k : Wave} (hm : m ∈ palette Y)
    (hn : n ∈ palette Y) (hne : m ≠ n) (hh : Supported Y h) (hk : Supported Y k)
    {p : Point} (hp : p ∈ points Y) :
    (∑ q ∈ fiber Y m n (level m n p), retained m n f h k q * star (retained m n f h k p)) =
    ∑ d ∈ intBox (8*gapH Y), retained m n f h k (move m n p d) * star (retained m n f h k p) := by
  rw [fiber_image hm hn hne hp, sum_image (move_inj (m := m) (dyad hn).1.pos p).injOn]
  apply sum_subset (filter_subset _ _)
  intro d hd hbad
  have hb : move m n p d ∉ points Y := fun h => hbad (mem_filter.mpr ⟨hd,h⟩)
  rw [retained_outside hm hn hh hk hb, zero_mul]

private lemma shift_term (m n : ℕ) (f h k : Wave) (d : ℤ) (p : Point) :
    retained m n f h k (move m n p d) * star (retained m n f h k p) =
    delta (2*(m:ℤ)*n*d) f (L1 m n p.1 p.2) *
    delta (((m:ℤ)^2+(n:ℤ)^2)*d) h (L3 m n p.1 p.2) *
    delta (((n:ℤ)^2-(m:ℤ)^2)*d) k (L4 m n p.1 p.2) := by
  have r1 : L1 m n (move m n p d).1 (move m n p d).2 = L1 m n p.1 p.2 + 2*(m:ℤ)*n*d := by
    unfold move L1; dsimp; ring
  have r3 : L3 m n (move m n p d).1 (move m n p d).2 = L3 m n p.1 p.2 + ((m:ℤ)^2+(n:ℤ)^2)*d := by
    unfold move L3; dsimp; ring
  have r4 : L4 m n (move m n p d).1 (move m n p d).2 = L4 m n p.1 p.2 + ((n:ℤ)^2-(m:ℤ)^2)*d := by
    unfold move L4; dsimp; ring
  simp only [retained, r1, r3, r4, delta, star_mul]; ring

private lemma S_eq (Y m n : ℕ) (d : ℤ) (f h k : Wave) :
    S Y m n d f h k = (∑ p ∈ points Y, retained m n f h k (move m n p d) *
      star (retained m n f h k p)) / (longU Y : ℂ)^2 := by
  simp only [points, shift_term, sum_product, S]

private lemma fiber_energy {Y m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (f h k : Wave) :
    ((∑ z ∈ intBox (4*rootN Y), ‖fiberSum Y m n f h k z‖^2 : ℝ) : ℂ) =
    ∑ p ∈ points Y, ∑ q ∈ fiber Y m n (level m n p),
      retained m n f h k q * star (retained m n f h k p) := by
  let A := retained m n f h k
  calc _ = ∑ z ∈ intBox (4*rootN Y), fiberSum Y m n f h k z * star (fiberSum Y m n f h k z) := by
             simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.star_def, Complex.mul_conj]
       _ = ∑ z ∈ intBox (4*rootN Y), ∑ p ∈ fiber Y m n z, ∑ q ∈ fiber Y m n z, A q * star (A p) := by
             simp only [fiberSum, star_sum, mul_sum, sum_mul, A]
       _ = ∑ z ∈ intBox (4*rootN Y), ∑ p ∈ fiber Y m n z,
             ∑ q ∈ fiber Y m n (level m n p), A q * star (A p) := by
             apply sum_congr rfl; intro z _; apply sum_congr rfl; intro p hp
             rw [(mem_filter.mp hp).2]
       _ = _ := sum_fiberwise_of_maps_to (maps_level hm hn) _

/-- Exact real-energy identity: sum over ALL `L2` levels first, and only then
expand. Thus all cutoffs in `S` are those of the retained waves themselves. -/
theorem sum_re_S_eq {Y m n : ℕ} {f h k : Wave} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hne : m ≠ n) (hh : Supported Y h) (hk : Supported Y k) :
    (∑ d ∈ intBox (8*gapH Y), (S Y m n d f h k).re) =
      (∑ z ∈ intBox (4*rootN Y), ‖fiberSum Y m n f h k z‖^2) / (longU Y : ℝ)^2 := by
  have e := fiber_energy hm hn f h k
  have e' : ((∑ z ∈ intBox (4*rootN Y), ‖fiberSum Y m n f h k z‖^2 : ℝ) : ℂ) =
      ∑ d ∈ intBox (8*gapH Y), ∑ p ∈ points Y,
      retained m n f h k (move m n p d) * star (retained m n f h k p) := by
    rw [e, sum_comm (s := intBox (8*gapH Y)) (t := points Y)]
    exact sum_congr rfl fun _ hp => fiber_reindex hm hn hne hh hk hp
  rw [← Complex.re_sum]
  simp_rw [S_eq]
  rw [← Finset.sum_div, ← e', ← Complex.ofReal_natCast (longU Y), ← Complex.ofReal_pow,
    Complex.div_ofReal_re, Complex.ofReal_re]

private lemma raw_eq {Y m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y) (f g h k : Wave) :
    rawAxis Y m n f g h k =
      (∑ z ∈ intBox (4*rootN Y), g z * fiberSum Y m n f h k z) / (longU Y : ℂ)^2 := by
  unfold rawAxis
  congr 1
  calc _ = ∑ p ∈ points Y, g (level m n p) * retained m n f h k p := by
             simp only [points, sum_product, retained, level]; apply sum_congr rfl; intro x _
             apply sum_congr rfl; intro y _; ring
       _ = ∑ z ∈ intBox (4*rootN Y), ∑ p ∈ fiber Y m n z, g (level m n p) * retained m n f h k p :=
             (sum_fiberwise_of_maps_to (maps_level hm hn) _).symm
       _ = _ := by
             apply sum_congr rfl; intro z _; rw [fiberSum, mul_sum]
             apply sum_congr rfl; intro p hp; rw [(mem_filter.mp hp).2]

private lemma signed_weight_bound {Y : ℕ} {g : Wave} (hg : Supported Y g) (hg' : UnitBound g) :
    (∑ z ∈ intBox (4*rootN Y), ‖g z‖^2) ≤ 2*(rootN Y : ℝ) := by
  have hs : rootBox Y ⊆ intBox (4*rootN Y) := by
    intro z hz
    have h := mem_intBox.mp (mem_of_mem_erase hz)
    apply mem_intBox.mpr; push_cast; omega
  have e := sum_subset (f := fun z => ‖g z‖^2) hs (fun z _ hz => by simp [hg z hz])
  have hc : (rootBox Y).card = 2*rootN Y := by
    have hz : (0:ℤ) ∈ intBox (rootN Y) := mem_intBox.mpr (by simp)
    rw [rootBox, card_erase_of_mem hz, intBox, Int.card_Icc]; omega
  calc _ = ∑ z ∈ rootBox Y, ‖g z‖^2 := e.symm
       _ ≤ ∑ _z ∈ rootBox Y, (1:ℝ) := sum_le_sum fun z _ => by
             simpa using pow_le_pow_left₀ (norm_nonneg (g z)) (hg' z) 2
       _ = _ := by simp [hc]

/-- Sharpened estimate. The omitted wave costs at most `2*N` in squared
signed mass. No mass/pointwise hypothesis on the tested wave is needed here. -/
theorem rawAxis_sq_le_two {Y m n : ℕ} {f g h k : Wave}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hne : m ≠ n)
    (hg : Supported Y g) (hh : Supported Y h) (hk : Supported Y k) (hg' : UnitBound g) :
    ‖rawAxis Y m n f g h k‖^2 ≤ (2 / (gapH Y : ℝ)) *
      ∑ d ∈ intBox (8*gapH Y), (S Y m n d f h k).re := by
  let T := intBox (4*rootN Y)
  let A := fiberSum Y m n f h k
  have hcs : ‖∑ z ∈ T, g z * A z‖^2 ≤
      (2 * (rootN Y : ℝ)) * ∑ z ∈ T, ‖A z‖^2 := by
    calc _ ≤ (∑ z ∈ T, ‖g z‖*‖A z‖)^2 := by
               apply pow_le_pow_left₀ (norm_nonneg _)
               simpa only [norm_mul] using norm_sum_le T (fun z => g z * A z)
         _ ≤ (∑ z ∈ T, ‖g z‖^2) * ∑ z ∈ T, ‖A z‖^2 := sum_mul_sq_le_sq_mul_sq ..
         _ ≤ _ := mul_le_mul_of_nonneg_right (signed_weight_bound hg hg') (sum_nonneg fun _ _ => sq_nonneg _)
  have hY : 0 < Y := lt_of_lt_of_le (dyad hn).1.pos (dyad hn).2.1
  have hU : (longU Y : ℝ) ≠ 0 := by unfold longU; positivity
  have hH : (gapH Y : ℝ) ≠ 0 := by unfold gapH; positivity
  have hscale : (rootN Y : ℝ) * (gapH Y : ℝ) = (longU Y : ℝ)^2 := by exact_mod_cast scaleNH Y
  rw [raw_eq hm hn, sum_re_S_eq hm hn hne hh hk, norm_div, norm_pow, Complex.norm_natCast, div_pow]
  calc _ ≤ ((2*(rootN Y : ℝ)) * ∑ z ∈ T, ‖A z‖^2) / ((longU Y : ℝ)^2)^2 :=
             div_le_div_of_nonneg_right hcs (sq_nonneg _)
       _ = _ := by
             change _ = (2/(gapH Y : ℝ))*((∑ z ∈ T, ‖A z‖^2) / (longU Y : ℝ)^2)
             field_simp
             linear_combination (∑ z ∈ T, ‖A z‖^2) * hscale

/-- Endpoint-chart version with a single absolute constant `C=8` for both
the prefactor and the gap radius. Oddness and the three unused norm bounds
are not needed for Cauchy differencing; the stronger lemma above drops them. -/
theorem rawAxis_sq_le {Y m n : ℕ} {f g h k : Wave}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hne : m ≠ n)
    (_hf : Supported Y f) (hg : Supported Y g) (hh : Supported Y h) (hk : Supported Y k)
    (_hf₂ : massSq Y f ≤ 1) (hg' : UnitBound g) (_hh' : UnitBound h) (_hk' : UnitBound k) :
    ‖rawAxis Y m n f g h k‖^2 ≤ (8 / (gapH Y : ℝ)) *
      ∑ d ∈ intBox (8*gapH Y), (S Y m n d f h k).re := by
  have hnonneg : 0 ≤ ∑ d ∈ intBox (8*gapH Y), (S Y m n d f h k).re := by
    rw [sum_re_S_eq hm hn hne hh hk]; positivity
  exact (rawAxis_sq_le_two hm hn hne hg hh hk hg').trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) hnonneg)

end E773.Fiber15
