import Submission.E773.GramPacketDefs
import Submission.E773.GramSnap

/-! # Finite assembly of the ordered, mixed Gram

The two approximation hypotheses in `mixedRaw_lower` concern individual
ordered atom pairs only. The conclusion concerns the actual expanded waves.
We keep both the `Y/m` row weight and the conjugation on the second pair
when completing the Gram.
-/
noncomputable section
namespace E773.Gram
open Finset Complex

/-- Ordered physical form with the diagonal `m = n` omitted, but without the
`Clean` mask. Conjugation is on the *second copy of the same ordered pair*. -/
def mixedRaw (Y : ℕ) (g k : Wave) : ℂ :=
  avgOff Y (fun m n =>
    (∑ x ∈ paramBox Y, ∑ v ∈ paramBox Y,
      (g (L1 m n x v) * k (L2 m n x v)) * star (g (L3 m n x v) * k (L4 m n x v))) /
      (longU Y : ℂ)^2)

namespace Assembly

/-- A finite table of complex coefficients on (possibly repeated) atoms. -/
structure Table (α : Type) where
  idx : Type
  terms : Finset idx
  coef : idx → ℂ
  loc : idx → α

namespace Table
variable {α β ι : Type}

def eval (u : Table α) (f : α → ℂ) : ℂ := ∑ i ∈ u.terms, u.coef i * f (u.loc i)
def mass (u : Table α) : ℝ := ∑ i ∈ u.terms, ‖u.coef i‖

def tensor (u : Table α) (v : Table β) : Table (α × β) :=
  ⟨u.idx × v.idx, u.terms ×ˢ v.terms, fun i => u.coef i.1 * v.coef i.2,
    fun i => (u.loc i.1, v.loc i.2)⟩

def adj (u : Table α) : Table α := ⟨u.idx, u.terms, fun i => star (u.coef i), u.loc⟩

theorem eval_tensor (u : Table α) (v : Table β) (f : α → ℂ) (g : β → ℂ) :
    (u.tensor v).eval (fun s => f s.1 * g s.2) = u.eval f * v.eval g := by
  unfold eval; dsimp only [tensor]; rw [sum_product, sum_mul]
  apply sum_congr rfl; intro i _; rw [mul_sum]
  apply sum_congr rfl; intro j _; ring

theorem eval_adj (u : Table α) (f : α → ℂ) :
    u.adj.eval (fun a => star (f a)) = star (u.eval f) := by
  simp only [eval, adj, star_sum, star_mul, mul_comm]

theorem mass_tensor (u : Table α) (v : Table β) :
    (u.tensor v).mass = u.mass * v.mass := by
  simp only [mass, tensor, sum_product, norm_mul, sum_mul, mul_sum]
  exact sum_comm

theorem mass_adj (u : Table α) : u.adj.mass = u.mass := by
  simp [mass, adj]

theorem eval_sum (u : Table α) (s : Finset ι) (f : ι → α → ℂ) :
    u.eval (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, u.eval (f i) := by
  simp only [eval, mul_sum]; exact sum_comm

theorem eval_div (u : Table α) (f : α → ℂ) (d : ℂ) :
    u.eval (fun a => f a / d) = u.eval f / d := by
  simp only [eval, sum_div, mul_div_assoc]

theorem eval_sub (u : Table α) (f g : α → ℂ) :
    u.eval (fun a => f a - g a) = u.eval f - u.eval g := by
  simp only [eval, mul_sub, sum_sub_distrib]

theorem norm_eval_le (u : Table α) (f : α → ℂ) (e : ℝ) (he : ∀ a, ‖f a‖ ≤ e) :
    ‖u.eval f‖ ≤ u.mass * e := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, mass, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)

theorem eval_avgOff (u : Table α) (Y : ℕ) (f : ℕ → ℕ → α → ℂ) :
    u.eval (fun a => avgOff Y (fun m n => f m n a)) =
      avgOff Y (fun m n => u.eval (f m n)) := by
  simp only [avgOff, eval_div, eval_sum]

theorem eval_avgAll (u : Table α) (Y : ℕ) (f : ℕ → ℕ → α → ℂ) :
    u.eval (fun a => avgAll Y (fun m n => f m n a)) =
      avgAll Y (fun m n => u.eval (f m n)) := by
  simp only [avgAll, eval_div, eval_sum]

end Table

def atoms (p : Expansion) : Table Atom := ⟨p.idx, p.terms, p.coef, p.loc⟩
def pairs (p q : Expansion) : Table Pair := (atoms p).tensor (atoms q)
def crosses (p q : Expansion) : Table (Pair × Pair) := (pairs p q).tensor (pairs p q).adj

theorem pairs_mass (p q : Expansion) : (pairs p q).mass = p.size * q.size :=
  Table.mass_tensor _ _

theorem crosses_mass (p q : Expansion) : (crosses p q).mass = (p.size * q.size)^2 := by
  rw [crosses, Table.mass_tensor, Table.mass_adj, pairs_mass, sq]

theorem pairs_eval_mul (p q : Expansion) (Y : ℕ) (a c : ℤ) :
    (pairs p q).eval (fun s => val Y s.1 a * val Y s.2 c) = p.wave Y a * q.wave Y c :=
  Table.eval_tensor (atoms p) (atoms q) (fun b => val Y b a) (fun b => val Y b c)

theorem crosses_eval_mul_star (p q : Expansion) (f g : Pair → ℂ) :
    (crosses p q).eval (fun s => f s.1 * star (g s.2)) =
      (pairs p q).eval f * star ((pairs p q).eval g) := by
  rw [crosses, Table.eval_tensor _ _ f (fun s => star (g s)), Table.eval_adj]

theorem parity_eq (p q : Expansion) (Y : ℕ) :
    (pairs p q).eval (parityTarget Y) = waveParity Y (p.wave Y) (q.wave Y) := by
  unfold parityTarget waveParity
  rw [Table.eval_div, Table.eval_sum]
  congr 1; apply sum_congr rfl; intro a _; rw [Table.eval_sum]
  apply sum_congr rfl; intro c _
  by_cases h : a % 2 = c % 2
  · simp only [if_pos h, pairs_eval_mul]
  · simp [h, Table.eval]

theorem thin_eq (p q : Expansion) (Y : ℕ) :
    (crosses p q).eval (fun s => avgOff Y (fun m n => thin Y m n s.1 s.2)) =
      mixedRaw Y (p.wave Y) (q.wave Y) := by
  rw [Table.eval_avgOff]; unfold mixedRaw
  congr 1; funext m n
  simp only [thin, Table.eval_div, Table.eval_sum]
  congr 1; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro v _
  rw [crosses_eval_mul_star _ _ (fun b => pairAt Y m n b x v) (fun b => pairAt Y n m b x v)]
  simp only [pairAt, pairs_eval_mul, L1, L2, L3, L4]

/-- The common integral rectangle, in the lifted product coordinate. -/
def packetBox (Y : ℕ) : Finset (ℤ × ℤ) := paramBox Y ×ˢ bigBox Y

/-- The ordered coefficient expansion before slope averaging. -/
def expandedPacket (Y H m : ℕ) (p q : Expansion) (x y : ℤ) : ℂ :=
  (pairs p q).eval (fun b => packet Y H m b x y)

theorem expandedPacket_eq (Y H m : ℕ) (p q : Expansion) (x y : ℤ) :
    expandedPacket Y H m p q x y = ∑ i ∈ p.terms, ∑ j ∈ q.terms,
      (p.coef i * q.coef j) * packet Y H m (p.loc i, q.loc j) x y := by
  simp only [expandedPacket, pairs, Table.eval, Table.tensor, atoms]
  exact sum_product _ _ _

def rowWeight (Y m : ℕ) : ℝ := (Y : ℝ) / m

private theorem slope_spec {Y m : ℕ} (hm : m ∈ palette Y) :
    m.Prime ∧ m ≤ Y ∧ Y ≤ 2*m := by
  simpa [palette, and_assoc, and_left_comm, and_comm] using hm

theorem rowWeight_bounds {Y m : ℕ} (hm : m ∈ palette Y) :
    1 ≤ rowWeight Y m ∧ rowWeight Y m ≤ 2 := by
  obtain ⟨hp, h₁, h₂⟩ := slope_spec hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hp.pos
  unfold rowWeight; rw [le_div_iff₀ hm', div_le_iff₀ hm', one_mul]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem avg_rowWeight_bounds {Y : ℕ} (hs : (palette Y).card ≠ 0) :
    1 ≤ (∑ m ∈ palette Y, rowWeight Y m) / ((palette Y).card : ℝ) ∧
      (∑ m ∈ palette Y, rowWeight Y m) / ((palette Y).card : ℝ) ≤ 2 := by
  have hpos : (0:ℝ) < (palette Y).card := by exact_mod_cast Nat.pos_of_ne_zero hs
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos, one_mul]; constructor
  · simpa using sum_le_sum (s := palette Y) (f := fun _ => (1:ℝ)) (fun m hm => (rowWeight_bounds hm).1)
  · simpa [nsmul_eq_mul, mul_comm] using sum_le_sum (s := palette Y) (g := fun _ => (2:ℝ))
      (fun m hm => (rowWeight_bounds hm).2)

/-- The row sum must be weighted by `Y/m`, not averaged unweighted. -/
def weightedPacket (Y H : ℕ) (p q : Expansion) (x y : ℤ) : ℂ :=
  (∑ m ∈ palette Y, (rowWeight Y m : ℂ) * expandedPacket Y H m p q x y) /
    ((palette Y).card : ℂ)

def gramEnergy (Y H : ℕ) (p q : Expansion) : ℝ :=
  (∑ z ∈ packetBox Y, ‖weightedPacket Y H p q z.1 z.2‖^2) / (rootN Y : ℝ)^2

private theorem eval_pDense (p q : Expansion) (Y H m n : ℕ) :
    (crosses p q).eval (fun s => pDense Y H m n s.1 s.2) =
      (∑ z ∈ packetBox Y, expandedPacket Y H m p q z.1 z.2 *
        star (expandedPacket Y H n p q z.1 z.2)) / ((longU Y : ℂ)^2 * m * n) := by
  simp only [pDense, packetBox, sum_product, Table.eval_div, Table.eval_sum]
  congr 1; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  exact crosses_eval_mul_star p q (fun b => packet Y H m b x y) (fun b => packet Y H n b x y)

private theorem gram_factor {Y m n : ℕ} (hY : 0 < Y) (hs : (palette Y).card ≠ 0)
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (a b : ℂ) :
    a * star b / ((longU Y : ℂ)^2 * m * n) / ((palette Y).card : ℂ)^2 =
      (((rowWeight Y m : ℂ) * a / (palette Y).card) *
        star ((rowWeight Y n : ℂ) * b / (palette Y).card)) / (rootN Y : ℂ)^2 := by
  have hU : 0 < longU Y := pow_pos hY _
  have hU' : (longU Y : ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (slope_spec hm).1.ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (slope_spec hn).1.ne_zero
  have hs' : ((palette Y).card : ℂ) ≠ 0 := by exact_mod_cast hs
  have hN : (rootN Y : ℂ) = (longU Y : ℂ) * Y := by exact_mod_cast (rfl : rootN Y = longU Y * Y)
  simp only [rowWeight, Complex.ofReal_div, Complex.ofReal_natCast, star_div₀, star_mul,
    star_natCast, hN]
  field_simp

/-- The full atom-coefficient Gram identity, including *both* slope weights.
In particular its value is real and nonnegative. -/
theorem weighted_gram {Y : ℕ} (hY : 0 < Y) (hs : (palette Y).card ≠ 0) (H : ℕ)
    (p q : Expansion) :
    (crosses p q).eval (fun s => avgAll Y (fun m n => pDense Y H m n s.1 s.2)) =
      (gramEnergy Y H p q : ℂ) := by
  let A (m : ℕ) (z : ℤ × ℤ) : ℂ :=
    (rowWeight Y m : ℂ) * expandedPacket Y H m p q z.1 z.2 / (palette Y).card
  rw [Table.eval_avgAll]; simp only [avgAll, eval_pDense]
  calc
    _ = (∑ m ∈ palette Y, ∑ n ∈ palette Y, ∑ z ∈ packetBox Y,
          A m z * star (A n z)) / (rootN Y : ℂ)^2 := by
      simp only [sum_div]; apply sum_congr rfl; intro m hm
      apply sum_congr rfl; intro n hn; apply sum_congr rfl; intro z _
      exact gram_factor hY hs hm hn _ _
    _ = _ := by
      rw [MixedGram.matched_gram]; simp only [gramEnergy, weightedPacket, sum_div, A,
        Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]

theorem crosses_eval_eq (p q : Expansion) (F : Pair → Pair → ℂ) :
    (crosses p q).eval (fun s => F s.1 s.2) =
      ∑ i ∈ p.terms, ∑ j ∈ q.terms, ∑ i' ∈ p.terms, ∑ j' ∈ q.terms,
        (p.coef i * q.coef j) * star (p.coef i' * q.coef j') *
          F (p.loc i, q.loc j) (p.loc i', q.loc j') := by
  change (∑ a ∈ (p.terms ×ˢ q.terms) ×ˢ (p.terms ×ˢ q.terms),
    (p.coef a.1.1 * q.coef a.1.2) * star (p.coef a.2.1 * q.coef a.2.2) *
      F (p.loc a.1.1, q.loc a.1.2) (p.loc a.2.1, q.loc a.2.2)) = _
  simp only [sum_product]

/-- The same identity with all four coefficient indices and all physical
coordinates displayed. In particular no assumption that atom locations are
distinct is necessary. -/
theorem weighted_gram_explicit {Y : ℕ} (hY : 0 < Y) (hs : (palette Y).card ≠ 0)
    (H : ℕ) (p q : Expansion) :
    (∑ i ∈ p.terms, ∑ j ∈ q.terms, ∑ i' ∈ p.terms, ∑ j' ∈ q.terms,
      (p.coef i * q.coef j) * star (p.coef i' * q.coef j') *
        avgAll Y (fun m n => pDense Y H m n (p.loc i, q.loc j) (p.loc i', q.loc j'))) =
      (( (∑ x ∈ paramBox Y, ∑ y ∈ bigBox Y,
        ‖(∑ m ∈ palette Y, ((Y:ℂ)/m) * (∑ i ∈ p.terms, ∑ j ∈ q.terms,
          (p.coef i * q.coef j) * packet Y H m (p.loc i, q.loc j) x y)) /
          ((palette Y).card : ℂ)‖^2) / (rootN Y : ℝ)^2 : ℝ) : ℂ) := by
  rw [← crosses_eval_eq p q (fun b c => avgAll Y (fun m n => pDense Y H m n b c)),
    weighted_gram hY hs]
  simp only [gramEnergy, packetBox, sum_product, weightedPacket, rowWeight,
    Complex.ofReal_div, Complex.ofReal_natCast, expandedPacket_eq]

theorem mixedRaw_close {Y H : ℕ} (hY : 0 < Y) (hs : (palette Y).card ≠ 0)
    (p q : Expansion) {ec : ℝ}
    (Hcross : ∀ b c : Pair, ‖avgOff Y (fun m n => thin Y m n b c) -
      avgAll Y (fun m n => pDense Y H m n b c)‖ ≤ ec) :
    ‖mixedRaw Y (p.wave Y) (q.wave Y) - (gramEnergy Y H p q : ℂ)‖ ≤
      (p.size * q.size)^2 * ec := by
  have h := (crosses p q).norm_eval_le _ ec (fun s => Hcross s.1 s.2)
  simpa only [Table.eval_sub, thin_eq, weighted_gram hY hs, crosses_mass] using h

theorem row_close {Y H m : ℕ} (hm : m ∈ palette Y) (p q : Expansion) {em : ℝ}
    (Hmean : ∀ m ∈ palette Y, ∀ b : Pair, ‖pMean Y H m b - parityTarget Y b‖ ≤ em) :
    ‖(pairs p q).eval (pMean Y H m) - waveParity Y (p.wave Y) (q.wave Y)‖ ≤
      (p.size * q.size) * em := by
  have h := (pairs p q).norm_eval_le _ em (Hmean m hm)
  simpa only [Table.eval_sub, parity_eq, pairs_mass] using h

/-- Constant mode of the weighted sum. -/
def packetMean (Y H : ℕ) (p q : Expansion) : ℂ :=
  (∑ z ∈ packetBox Y, weightedPacket Y H p q z.1 z.2) / (rootN Y : ℂ)^2

theorem eval_pMean (p q : Expansion) (Y H m : ℕ) :
    (pairs p q).eval (pMean Y H m) =
      (∑ z ∈ packetBox Y, expandedPacket Y H m p q z.1 z.2) / (rootN Y : ℂ)^2 := by
  unfold pMean; simp only [Table.eval_div, Table.eval_sum, packetBox, sum_product, expandedPacket]

theorem packetMean_eq (Y H : ℕ) (p q : Expansion) :
    packetMean Y H p q =
      (∑ m ∈ palette Y, (rowWeight Y m : ℂ) * (pairs p q).eval (pMean Y H m)) /
        ((palette Y).card : ℂ) := by
  simp only [packetMean, weightedPacket, eval_pMean, sum_div, mul_sum, ← mul_div_assoc]
  rw [sum_comm]; apply sum_congr rfl; intro m _; apply sum_congr rfl; intro z _; ring

theorem packetBox_card_le {Y : ℕ} (hY : 0 < Y) :
    ((packetBox Y).card : ℝ) ≤ 15 * (rootN Y : ℝ)^2 := by
  have hU : 0 < longU Y := pow_pos hY _
  have hV : 0 < rootN Y * Y := Nat.mul_pos (pow_pos hY _) hY
  have hu : (paramBox Y).card ≤ 5 * longU Y := by simp only [paramBox, intBox, Int.card_Icc]; omega
  have hv : (bigBox Y).card ≤ 3 * (rootN Y * Y) := by simp only [bigBox, intBox, Int.card_Icc]; omega
  have hb : (packetBox Y).card ≤ 15 * rootN Y ^ 2 := calc
    _ = (paramBox Y).card * (bigBox Y).card := card_product _ _
    _ ≤ _ := Nat.mul_le_mul hu hv
    _ = _ := by rw [show rootN Y = longU Y * Y from rfl]; ring
  exact_mod_cast hb

/-- The normalized constant mode costs a factor of at most 15, irrespective
of either expansion or the number of slopes. -/
theorem packet_density {Y H : ℕ} (hY : 0 < Y) (p q : Expansion) :
    (1/15 : ℝ) * ‖packetMean Y H p q‖^2 ≤ gramEnergy Y H p q := by
  let K (z : ℤ × ℤ) := weightedPacket Y H p q z.1 z.2
  let d : ℝ := (rootN Y : ℝ)^2
  have hN : 0 < rootN Y := pow_pos hY _
  have hd : 0 < d := by dsimp [d]; positivity
  have h := (MixedGram.gram_density (packetBox Y) K).trans
    (mul_le_mul_of_nonneg_right (packetBox_card_le hY) (sum_nonneg (fun _ _ => sq_nonneg _)))
  rw [packetMean, norm_div, norm_pow, Complex.norm_natCast, gramEnergy]
  change (1/15 : ℝ) * (‖∑ z ∈ packetBox Y, K z‖ / d)^2 ≤ (∑ z ∈ packetBox Y, ‖K z‖^2) / d
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hd) hd]
  change ‖∑ z ∈ packetBox Y, K z‖^2 ≤ 15 * d * (∑ z ∈ packetBox Y, ‖K z‖^2) at h
  nlinarith only [mul_le_mul_of_nonneg_right h hd.le]

private theorem re_lower_of_close {a b : ℂ} {e : ℝ} (h : ‖a - b‖ ≤ e) :
    b.re - e ≤ a.re := by
  have h' := neg_le_of_abs_le ((Complex.abs_re_le_norm (a-b)).trans h)
  rw [Complex.sub_re] at h'; linarith

/-- We clip the *lower bound* before squaring: a negative real parity dot
never yields a spurious positive lower bound by taking its square. -/
theorem parity_le_packetMean_norm {Y H : ℕ} (hs : (palette Y).card ≠ 0)
    (p q : Expansion) {em : ℝ}
    (Hmean : ∀ m ∈ palette Y, ∀ b : Pair, ‖pMean Y H m b - parityTarget Y b‖ ≤ em) :
    max 0 ((waveParity Y (p.wave Y) (q.wave Y)).re - (p.size*q.size)*em) ≤
      ‖packetMean Y H p q‖ := by
  apply max_le (norm_nonneg _)
  let t := (waveParity Y (p.wave Y) (q.wave Y)).re - (p.size*q.size)*em
  change t ≤ _
  by_cases ht : 0 ≤ t
  · have hrow (m : ℕ) (hm : m ∈ palette Y) : t ≤ ((pairs p q).eval (pMean Y H m)).re :=
      re_lower_of_close (row_close hm p q Hmean)
    have hw (m : ℕ) (hm : m ∈ palette Y) :
        t ≤ rowWeight Y m * ((pairs p q).eval (pMean Y H m)).re := calc
      t ≤ _ := hrow m hm
      _ ≤ _ := le_mul_of_one_le_left (ht.trans (hrow m hm)) (rowWeight_bounds hm).1
    have hp : (0:ℝ) < (palette Y).card := by exact_mod_cast Nat.pos_of_ne_zero hs
    apply le_trans ?_ (Complex.re_le_norm _)
    rw [packetMean_eq, Complex.div_natCast_re, Complex.re_sum, le_div_iff₀ hp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa only [sum_const, nsmul_eq_mul, mul_comm t] using (sum_le_sum hw)
  · exact (le_of_not_ge ht).trans (norm_nonneg _)

end Assembly

/-- Finite ordered-pair endpoint. Only the stated per-pair and per-row
errors are charged. No sign assumption is necessary: we take a positive
part *before* squaring. The estimate even holds for complex expanded waves
when the other copy is conjugated, as in `mixedRaw`. -/
theorem mixedRaw_lower {Y H : ℕ} (hY : 0 < Y) (hs : (palette Y).card ≠ 0)
    (p q : Expansion) {ec em : ℝ}
    (Hcross : ∀ b c : Pair, ‖avgOff Y (fun m n => thin Y m n b c) -
      avgAll Y (fun m n => pDense Y H m n b c)‖ ≤ ec)
    (Hmean : ∀ m ∈ palette Y, ∀ b : Pair, ‖pMean Y H m b - parityTarget Y b‖ ≤ em) :
    (1/15 : ℝ) * (max 0 ((waveParity Y (p.wave Y) (q.wave Y)).re - (p.size*q.size)*em))^2 -
      (p.size*q.size)^2 * ec ≤ (mixedRaw Y (p.wave Y) (q.wave Y)).re := by
  have hmode := Assembly.parity_le_packetMean_norm hs p q Hmean
  have hgram := Assembly.packet_density (H := H) hY p q
  have hcross := Assembly.re_lower_of_close (Assembly.mixedRaw_close hY hs p q Hcross)
  rw [Complex.ofReal_re] at hcross
  have hsquare := pow_le_pow_left₀ (le_max_left 0 _) hmode 2
  exact (sub_le_sub_right ((mul_le_mul_of_nonneg_left hsquare (by norm_num : 0 ≤ (1/15:ℝ))).trans
    hgram) _).trans hcross

/-- On real inputs the conjugated Gram form is precisely the ordinary
ordered four-wave count (without deleting coincidences of roots). -/
theorem mixedRaw_eq_of_real (Y : ℕ) (g k : Wave) (hg : ∀ z, (g z).im = 0)
    (hk : ∀ z, (k z).im = 0) :
    mixedRaw Y g k = avgOff Y (fun m n =>
      (∑ x ∈ paramBox Y, ∑ v ∈ paramBox Y,
        g (L1 m n x v) * k (L2 m n x v) * g (L3 m n x v) * k (L4 m n x v)) /
        (longU Y : ℂ)^2) := by
  have hreal (a b : ℤ) : star (g a * k b) = g a * k b := by
    apply Complex.ext <;> simp [Complex.mul_im, hg, hk]
  simp only [mixedRaw, hreal, mul_assoc]

end E773.Gram
