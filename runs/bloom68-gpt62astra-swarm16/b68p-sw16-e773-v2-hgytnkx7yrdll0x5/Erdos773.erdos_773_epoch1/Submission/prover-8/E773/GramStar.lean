import Submission.E773.GramPacketDefs

/-! # The cost of imposing the clean-root condition

The exceptional points for two distinct positive slopes lie on at most sixteen
lines: the four roots can vanish, and each of the six pairs can agree up to either
sign. Coordinate projection bounds a line in `S ×ˢ S` by `S.card`. Thus the
clean-root mask costs only one inverse power of the parameter-box scale.
-/

noncomputable section
namespace E773.Gram
open Finset Complex

/-- The clipped chirps are globally unit bounded. -/
theorem norm_val_le_one (Y : ℕ) (a : Atom) (z : ℤ) : ‖val Y a z‖ ≤ 1 := by
  rw [val, norm_mul, chirp, e, Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold cut; split <;> simp

/-- The coefficient mass controls the wave everywhere, including outside the root box. -/
theorem Expansion.norm_wave_le_size (p : Expansion) (Y : ℕ) (z : ℤ) :
    ‖p.wave Y z‖ ≤ p.size := by
  unfold Expansion.wave Expansion.size
  apply (norm_sum_le _ _).trans
  apply sum_le_sum; intro i _; rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_val_le_one ..)

namespace Star

/-- The exceptional points in an arbitrary integer square. -/
def badPoints (S : Finset ℤ) (m n : ℕ) : Finset (ℤ × ℤ) :=
  (S ×ˢ S).filter fun z => ¬ Clean (L1 m n z.1 z.2) (L2 m n z.1 z.2)
    (L3 m n z.1 z.2) (L4 m n z.1 z.2)

/-- Use the same list for coefficient vectors and for their values at a point. -/
private def forms {A : Type*} [AddGroup A] (a b c d : A) : List A :=
  [a, b, c, d, a-b, a+b, a-c, a+c, a-d, a+d, b-c, b+c, b-d, b+d, c-d, c+d]

private theorem clean_iff (a b c d : ℤ) : Clean a b c d ↔ 0 ∉ forms a b c d := by
  simp [Clean, forms, Int.natAbs_eq_natAbs_iff, eq_comm (a := (0 : ℤ)),
    sub_eq_zero, add_eq_zero_iff_eq_neg, not_or, and_assoc]

private def normals (m n : ℕ) : List (ℤ × ℤ) :=
  forms ((m:ℤ), (n:ℤ)) (m, -(n:ℤ)) (n, m) (n, -(m:ℤ))

private theorem normals_nonzero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    (0 : ℤ × ℤ) ∉ normals m n := by
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  have hmn' : (m:ℤ) ≠ (n:ℤ) := by exact_mod_cast hmn
  simp only [normals, forms, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

private def dot (z : ℤ × ℤ) : ℤ × ℤ →+ ℤ where
  toFun v := v.1 * z.1 + v.2 * z.2
  map_zero' := by simp
  map_add' v w := by simp [add_mul]; ring

private theorem map_forms {A B : Type*} [AddGroup A] [AddGroup B] (f : A →+ B) (a b c d : A) :
    (forms a b c d).map f = forms (f a) (f b) (f c) (f d) := by simp [forms]

private theorem eval_normals (m n : ℕ) (z : ℤ × ℤ) :
    (normals m n).map (dot z) =
      forms (L1 m n z.1 z.2) (L2 m n z.1 z.2) (L3 m n z.1 z.2) (L4 m n z.1 z.2) := by
  rw [normals, map_forms]
  simp [dot, L1, L2, L3, L4, sub_eq_add_neg]

private def line (S : Finset ℤ) (v : ℤ × ℤ) := (S ×ˢ S).filter fun z => dot z v = 0

/-- Project to a coordinate such that the line equation determines the other one. -/
private theorem card_line_le (S : Finset ℤ) {v : ℤ × ℤ} (hv : v ≠ 0) :
    (line S v).card ≤ S.card := by
  obtain ⟨a, b⟩ := v
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun h => hv (Prod.ext h hb)
    apply card_le_card_of_injOn Prod.snd
    · exact fun z hz => (mem_product.mp (mem_filter.mp hz).1).2
    · rintro ⟨x, y⟩ hz ⟨u, w⟩ ht (h : y = w)
      subst w
      have hz' : a*x + b*y = 0 := (mem_filter.mp hz).2
      have ht' : a*u + b*y = 0 := (mem_filter.mp ht).2
      exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel (hz'.trans ht'.symm))) rfl
  · apply card_le_card_of_injOn Prod.fst
    · exact fun z hz => (mem_product.mp (mem_filter.mp hz).1).1
    · rintro ⟨x, y⟩ hz ⟨u, w⟩ ht (h : x = u)
      subst u
      have hz' : a*x + b*y = 0 := (mem_filter.mp hz).2
      have ht' : a*x + b*w = 0 := (mem_filter.mp ht).2
      exact Prod.ext rfl (mul_left_cancel₀ hb (add_left_cancel (hz'.trans ht'.symm)))

/-- Count a finite set covered by the kernels of the nonzero vectors in a list. -/
private theorem card_of_cover (S : Finset ℤ) (T : Finset (ℤ × ℤ)) (vs : List (ℤ × ℤ))
    (hn : (0 : ℤ × ℤ) ∉ vs) (h : ∀ z ∈ T, z ∈ S ×ˢ S ∧ (0 : ℤ) ∈ vs.map (dot z)) :
    T.card ≤ vs.length * S.card := by
  have cover : T ⊆ vs.toFinset.biUnion (line S) := by
    intro z hz
    obtain ⟨hzS, hzero⟩ := h z hz
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hzero
    exact mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, mem_filter.mpr ⟨hzS, he⟩⟩
  apply (card_le_card cover).trans
  apply (card_biUnion_le_card_mul vs.toFinset (line S) S.card ?_).trans
    (Nat.mul_le_mul_right _ vs.toFinset_card_le)
  intro v hv
  exact card_line_le S fun eq => hn (eq ▸ List.mem_toFinset.mp hv)

/-- No primality is needed in the line count, only positivity and unequal slopes. -/
theorem card_badPoints_le (S : Finset ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    (badPoints S m n).card ≤ 16 * S.card := by
  apply card_of_cover S (badPoints S m n) (normals m n) (normals_nonzero hm hn hmn)
  intro z hz
  simp only [badPoints, mem_filter] at hz
  refine ⟨hz.1, ?_⟩
  rw [eval_normals]; by_contra h; exact hz.2 ((clean_iff ..).mpr h)

/-- In the actual parameter square each line therefore costs at most `4 * longU Y + 1` points. -/
theorem paramBox_card_eq (Y : ℕ) : (paramBox Y).card = 4 * longU Y + 1 := by
  simp only [paramBox, intBox, Int.card_Icc]; omega

/-- The unmasked per-slope-pair form, with the second pair conjugated. -/
def rawAxis (Y m n : ℕ) (g k : Wave) : ℂ :=
  (∑ x ∈ paramBox Y, ∑ v ∈ paramBox Y,
    (g (L1 m n x v) * k (L2 m n x v)) * star (g (L3 m n x v) * k (L4 m n x v))) /
    (longU Y : ℂ)^2

/-- Precise finite-box cost, before using `paramBox.card = 4 * longU Y + 1`. -/
theorem norm_axis_sub_rawAxis_le_count (Y : ℕ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) (g k : Wave) {G K : ℝ}
    (gr : ∀ z, (g z).im = 0) (kr : ∀ z, (k z).im = 0)
    (hg : ∀ z, ‖g z‖ ≤ G) (hk : ∀ z, ‖k z‖ ≤ K) :
    ‖axis Y m n g k g k - rawAxis Y m n g k‖ ≤
      16 * ((paramBox Y).card : ℝ) * (G*K)^2 / (longU Y : ℝ)^2 := by
  classical
  let S := paramBox Y
  let raw (z : ℤ × ℤ) := (g (L1 m n z.1 z.2) * k (L2 m n z.1 z.2)) *
    star (g (L3 m n z.1 z.2) * k (L4 m n z.1 z.2))
  let cleanTerm (z : ℤ × ℤ) := starTerm (L1 m n z.1 z.2) (L2 m n z.1 z.2)
    (L3 m n z.1 z.2) (L4 m n z.1 z.2) g k g k
  let clean (z : ℤ × ℤ) := Clean (L1 m n z.1 z.2) (L2 m n z.1 z.2)
    (L3 m n z.1 z.2) (L4 m n z.1 z.2)
  have hreal (a b : ℤ) : star (g a * k b) = g a * k b := by
    apply Complex.ext <;> simp [Complex.mul_im, gr, kr]
  have diff (z : ℤ × ℤ) : cleanTerm z - raw z = if ¬ clean z then -raw z else 0 := by
    by_cases h : clean z
    · simp only [if_neg (not_not_intro h)]; apply sub_eq_zero.mpr
      simp only [cleanTerm, starTerm, if_pos (show Clean _ _ _ _ from h), raw, hreal, mul_assoc]
    · simp only [cleanTerm, starTerm, if_neg (show ¬ Clean _ _ _ _ from h), if_pos h, zero_sub]
  have hG : 0 ≤ G := (norm_nonneg (g 0)).trans (hg 0)
  have hK : 0 ≤ K := (norm_nonneg (k 0)).trans (hk 0)
  have pairBound (a b : ℤ) : ‖g a * k b‖ ≤ G*K := by
    rw [norm_mul]; exact mul_le_mul (hg a) (hk b) (norm_nonneg _) hG
  have hraw (z : ℤ × ℤ) : ‖raw z‖ ≤ (G*K)^2 := by
    dsimp only [raw]; rw [norm_mul, norm_star, sq]
    exact mul_le_mul (pairBound ..) (pairBound ..) (norm_nonneg _) (mul_nonneg hG hK)
  change ‖(∑ x ∈ S, ∑ v ∈ S, cleanTerm (x,v)) / _ - (∑ x ∈ S, ∑ v ∈ S, raw (x,v)) / _‖ ≤ _
  rw [← sub_div, ← sum_product S S cleanTerm, ← sum_product S S raw, ← sum_sub_distrib]
  simp_rw [diff]; rw [← sum_filter, sum_neg_distrib, norm_div, norm_neg, norm_pow, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  change ‖∑ z ∈ badPoints S m n, raw z‖ ≤ 16 * (S.card : ℝ) * (G*K)^2
  calc
    _ ≤ ∑ z ∈ badPoints S m n, ‖raw z‖ := norm_sum_le ..
    _ ≤ ∑ _z ∈ badPoints S m n, (G*K)^2 := sum_le_sum fun z _ => hraw z
    _ = ((badPoints S m n).card : ℝ) * (G*K)^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_badPoints_le S hm hn hmn) (sq_nonneg _)

/-- A single off-diagonal slope pair already has the claimed error. -/
theorem norm_axis_sub_rawAxis_le {Y m n : ℕ} (hY : 0 < Y)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) (g k : Wave) {G K : ℝ}
    (gr : ∀ z, (g z).im = 0) (kr : ∀ z, (k z).im = 0)
    (hg : ∀ z, ‖g z‖ ≤ G) (hk : ∀ z, ‖k z‖ ≤ K) :
    ‖axis Y m n g k g k - rawAxis Y m n g k‖ ≤ 80 * (G*K)^2 / (Y : ℝ)^99 := by
  apply (norm_axis_sub_rawAxis_le_count Y hm hn hmn g k gr kr hg hk).trans
  have hU : 0 < longU Y := pow_pos hY _
  have hU' : (0 : ℝ) < longU Y := by exact_mod_cast hU
  have hc : ((paramBox Y).card : ℝ) ≤ 5 * (longU Y : ℝ) := by
    exact_mod_cast (by rw [paramBox_card_eq]; omega : (paramBox Y).card ≤ 5 * longU Y)
  rw [show (Y : ℝ)^99 = (longU Y : ℝ) by simp [longU], div_le_div_iff₀ (sq_pos_of_pos hU') hU']
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg (G*K))) hU'.le]

private theorem norm_avgOff_le (Y : ℕ) (f : ℕ → ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ m ∈ palette Y, ∀ n ∈ (palette Y).erase m, ‖f m n‖ ≤ B) : ‖avgOff Y f‖ ≤ B := by
  by_cases hS : (palette Y).card = 0
  · simp [avgOff, hS, hB]
  have hpos : (0 : ℝ) < (palette Y).card := by exact_mod_cast Nat.pos_of_ne_zero hS
  have row (m : ℕ) (hm : m ∈ palette Y) : ‖∑ n ∈ (palette Y).erase m, f m n‖ ≤
      ((palette Y).card : ℝ) * B := calc
    _ ≤ ∑ n ∈ (palette Y).erase m, ‖f m n‖ := norm_sum_le ..
    _ ≤ ∑ _n ∈ (palette Y).erase m, B := sum_le_sum (h m hm)
    _ = (((palette Y).erase m).card : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_erase_le (s := palette Y) (a := m))) hB
  rw [avgOff, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (sq_pos_of_pos hpos)]
  apply (norm_sum_le _ _).trans <| (sum_le_sum row).trans_eq ?_
  simp [nsmul_eq_mul]; ring

end Star

/-- The matched Gram form before deleting zeros and ties. -/
def starRaw (Y : ℕ) (g k : Wave) : ℂ := avgOff Y (fun m n => Star.rawAxis Y m n g k)

/-- Removing zeros and equal absolute roots from the unmasked Gram costs `80/U`.
The waves need not be supported in the root box, and the palette may be empty. -/
theorem norm_tradeForm_sub_starRaw_le (Y : ℕ) (g k : Wave) {G K : ℝ}
    (gr : ∀ z, (g z).im = 0) (kr : ∀ z, (k z).im = 0)
    (hg : ∀ z, ‖g z‖ ≤ G) (hk : ∀ z, ‖k z‖ ≤ K) :
    ‖tradeForm Y g k g k - starRaw Y g k‖ ≤ 80 * (G*K)^2 / (Y : ℝ)^99 := by
  have hd : tradeForm Y g k g k - starRaw Y g k =
      avgOff Y (fun m n => axis Y m n g k g k - Star.rawAxis Y m n g k) := by
    simp only [tradeForm, starRaw, avgOff, sum_sub_distrib, sub_div]
  rw [hd]; apply Star.norm_avgOff_le _ _ (by positivity)
  intro m hm n hn
  obtain ⟨hne, hn'⟩ := mem_erase.mp hn
  have hpm : m.Prime := (mem_filter.mp hm).2.1
  have hpn : n.Prime := (mem_filter.mp hn').2.1
  have hY : 0 < Y := hpm.pos.trans_le (mem_Icc.mp (mem_filter.mp hm).1).2
  exact Star.norm_axis_sub_rawAxis_le hY hpm.pos hpn.pos hne.symm g k gr kr hg hk

/-- In particular one may take the global bounds to be the two coefficient masses. -/
theorem Expansion.norm_tradeForm_sub_starRaw_le (p q : Expansion) (Y : ℕ)
    (hp : ∀ z, (p.wave Y z).im = 0) (hq : ∀ z, (q.wave Y z).im = 0) :
    ‖tradeForm Y (p.wave Y) (q.wave Y) (p.wave Y) (q.wave Y) - starRaw Y (p.wave Y) (q.wave Y)‖ ≤
      80 * (p.size*q.size)^2 / (Y : ℝ)^99 :=
  Gram.norm_tradeForm_sub_starRaw_le Y _ _ hp hq (p.norm_wave_le_size Y) (q.norm_wave_le_size Y)

end E773.Gram
