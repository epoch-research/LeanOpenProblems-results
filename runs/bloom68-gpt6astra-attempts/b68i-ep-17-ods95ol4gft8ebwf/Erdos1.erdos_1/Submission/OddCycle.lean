import Mathlib

/-!
# Odd-cycle lattice certificates

This file is independent of `Submission.Spec`.  `SquareCertificate` is the
full-square rational interface: its integer row image avoids the open cube,
and only its distinguished row has nonzero coordinate sum.

`arbitrarily_small_flat_certificates` supplies rational rectangular bases in
the flat hyperplane, with standard integer-row admissibility, nonzero projected
determinant, and projected determinant below any positive rational epsilon.
The real-epsilon variant is `arbitrarily_small_flat_certificates_real`.

`exists_certificate_pow` proves the geometric bound `(32/45)^r`; all local,
substitution, determinant, and normalization arguments are proved below.
-/

noncomputable section

namespace Erdos1OddCycle

open scoped BigOperators

/-- A rational, full-rank, cube-admissible row lattice with a designated height row. -/
structure SquareCertificate (ι : Type*) [Fintype ι] [DecidableEq ι] where
  matrix : Matrix ι ι ℚ
  root : ι
  height : ℚ
  height_pos : 0 < height
  det_ne_zero : matrix.det ≠ 0
  row_sum : ∀ i, ∑ j, matrix i j = if i = root then height else 0
  admissible : ∀ z : ι → ℤ,
    (∀ j, |∑ i, (z i : ℚ) * matrix i j| < 1) → ∀ i, z i = 0

/-- The determinant of the flat section, normalized by the all-ones normal. -/
def SquareCertificate.normalizedDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : SquareCertificate ι) : ℚ := |C.matrix.det| / C.height

/-- Target interface for arbitrarily small rational flat-section certificates. -/
def ArbitrarilySmallCertificates : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∃ C : SquareCertificate (Fin (n + 1)),
    C.normalizedDet < ε

/-- The initial one-dimensional lattice is the ordinary integer lattice. -/
def baseCertificate : SquareCertificate (Fin 1) where
  matrix := 1
  root := 0
  height := 1
  height_pos := by norm_num
  det_ne_zero := by simp
  row_sum := by intro i; fin_cases i; simp [Matrix.one_apply]
  admissible := by
    intro z hz i
    have h := hz 0
    simp at h
    have : -1 < z 0 ∧ z 0 < 1 := by exact_mod_cast abs_lt.mp h
    have : z 0 = 0 := by omega
    fin_cases i
    exact this

@[simp] theorem baseCertificate_normalizedDet : baseCertificate.normalizedDet = 1 := by
  simp [SquareCertificate.normalizedDet, baseCertificate]

/-- Consecutive open-cube inequalities, with one arbitrary initial coordinate. -/
def HalfChain (a : ℝ) : List ℤ → Prop
  | [] => True
  | b :: l => |(b : ℝ) + a / 2| < 1 ∧ HalfChain (b : ℝ) l

/-- Terminal coordinate of the chain, including the initial coordinate for an empty chain. -/
def terminal (a : ℝ) (l : List ℤ) : ℝ := (l.map (fun b : ℤ => (b : ℝ))).getLastD a

@[simp] theorem terminal_nil (a : ℝ) : terminal a [] = a := rfl

@[simp] theorem terminal_cons (a : ℝ) (b : ℤ) (l : List ℤ) :
    terminal a (b :: l) = terminal (b : ℝ) l := by
  simp only [terminal, List.map_cons, List.getLastD_cons]

/-- A zero initial coordinate propagates through all the integer coordinates. -/
theorem halfChain_zero {l : List ℤ} (h : HalfChain 0 l) :
    l.sum = 0 ∧ terminal 0 l = 0 ∧ ∀ b ∈ l, b = 0 := by
  induction l with
  | nil => simp [terminal]
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := h
    have hb' : -1 < b ∧ b < 1 := by
      exact_mod_cast (abs_lt.mp (by simpa using hb : |(b : ℝ)| < 1))
    have hb0 : b = 0 := by omega
    subst b
    obtain ⟨hs, ht, hz⟩ := ih (by simpa using hl)
    simp only [List.sum_cons, zero_add, terminal_cons, Int.cast_zero, hs, ht,
      List.mem_cons, true_and]
    intro b hb
    rcases hb with rfl | hb
    · rfl
    · exact hz b hb

/-- Finite-state form of the alternating-sign argument for an even tail. -/
theorem halfChain_even_positive {l : List ℤ} {a : ℝ} (ha : 0 < a)
    (he : Even l.length) (hb : ∀ b ∈ l, -1 ≤ b ∧ b ≤ 1)
    (hc : HalfChain a l) :
    0 ≤ terminal a l ∧ (l.sum = 0 ∨ (l.sum = -1 ∧ terminal a l = 0)) := by
  induction l using List.twoStepInduction generalizing a with
  | nil => simp [terminal, ha.le]
  | singleton b => simp at he
  | cons_cons b c l ih _ =>
    have he' : Even l.length := by
      obtain ⟨k, hk⟩ := he
      refine ⟨k - 1, ?_⟩
      simp only [List.length_cons] at hk
      omega
    have hb' : ∀ d ∈ l, -1 ≤ d ∧ d ≤ 1 := by
      intro d hd
      exact hb d (by simp [hd])
    obtain ⟨hab, hbc, hcl⟩ := hc
    have bb := hb b (by simp)
    have bc := hb c (by simp)
    have bnonpos : b ≤ 0 := by
      have h : (b : ℝ) < 1 := by linarith [(abs_lt.mp hab).2]
      have : b < 1 := by exact_mod_cast h
      omega
    have bcases : b = 0 ∨ b = -1 := by omega
    rcases bcases with rfl | rfl
    · obtain ⟨hs, ht, _⟩ := halfChain_zero (l := c :: l) (by
        simpa [HalfChain] using And.intro hbc hcl)
      constructor
      · simpa using ht.ge
      · left; simpa using hs
    · have cnonneg : 0 ≤ c := by
        have h : (-1 : ℝ) < c := by norm_num at hbc; linarith [(abs_lt.mp hbc).1]
        have : -1 < c := by exact_mod_cast h
        omega
      have ccases : c = 0 ∨ c = 1 := by omega
      rcases ccases with rfl | rfl
      · obtain ⟨hs, ht, _⟩ := halfChain_zero (by simpa using hcl)
        simp [hs, ht]
      · obtain ⟨ht, hs⟩ := ih (a := 1) (by norm_num) he' hb' (by simpa using hcl)
        simpa using And.intro ht hs

/-- A coordinate is controlled by its output and a bound on its predecessor. -/
theorem abs_lt_one_add_half {a b M : ℝ} (h : |a + b / 2| < 1)
    (hb : |b| ≤ M) : |a| < 1 + M / 2 := by
  have ht := abs_add_le (a + b / 2) (-b / 2)
  have he : a + b / 2 + -b / 2 = a := by ring
  rw [he] at ht
  simp only [abs_div, abs_neg] at ht
  norm_num at ht
  linarith

/-- The chain inequalities control every integer coordinate by a uniform predecessor bound. -/
theorem halfChain_bound {l : List ℤ} {a M : ℝ} (h : HalfChain a l)
    (ha : |a| ≤ M) (hb : ∀ b ∈ l, |(b : ℝ)| ≤ M) :
    ∀ b ∈ l, |(b : ℝ)| < 1 + M / 2 := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hfirst, htail⟩ := h
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact abs_lt_one_add_half hfirst ha
    · exact ih htail (hb b (by simp)) (fun e he => hb e (by simp [he])) d hd

/-- The maximum-coordinate estimate for a closed half-cycle. -/
theorem closedHalfChain_bound {l : List ℤ} {a : ℝ} (h : HalfChain a l)
    (hclose : |a + terminal a l / 2| < 1) :
    ∀ b ∈ a :: l.map (fun z : ℤ => (z : ℝ)), |b| < 2 := by
  classical
  let s := (a :: l.map (fun z : ℤ => (z : ℝ))).toFinset
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image s abs (by simp [s])
  have hmax' : ∀ d ∈ a :: l.map (fun z : ℤ => (z : ℝ)), |d| ≤ |b| := by
    simpa [s] using hmax
  have ha : |a| ≤ |b| := hmax' a (by simp)
  have htail : ∀ z ∈ l, |(z : ℝ)| ≤ |b| := by
    intro z hz
    exact hmax' z (by simp [hz])
  have ht : |terminal a l| ≤ |b| := hmax' _ List.getLastD_mem_cons
  have hentry : ∀ d ∈ a :: l.map (fun z : ℤ => (z : ℝ)), |d| < 1 + |b| / 2 := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact abs_lt_one_add_half hclose ht
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
      exact halfChain_bound h ha htail z hz
  have hbb := hentry b (by simpa [s] using hb)
  have htwo : |b| < 2 := by linarith
  exact fun d hd => lt_of_le_of_lt (hmax' d hd) htwo

@[simp] theorem halfChain_neg {l : List ℤ} {a : ℝ} :
    HalfChain (-a) (l.map (fun b => -b)) ↔ HalfChain a l := by
  induction l generalizing a with
  | nil => simp [HalfChain]
  | cons b l ih =>
    simp only [List.map_cons, HalfChain, Int.cast_neg, ih]
    have he : -(b : ℝ) + -a / 2 = -((b : ℝ) + a / 2) := by ring
    rw [he, abs_neg]

@[simp] theorem terminal_neg (a : ℝ) (l : List ℤ) :
    terminal (-a) (l.map (fun b => -b)) = -terminal a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, terminal_cons, Int.cast_neg, ih]

/-- The positive-initial-coordinate case, including its nonvanishing assertion. -/
theorem one_free_coordinate_list_positive {l : List ℤ} {a : ℝ}
    (ha : 0 < a) (he : Even l.length) (h : HalfChain a l)
    (hclose : |a + terminal a l / 2| < 1) :
    |a + (l.sum : ℝ)| < 1 ∧ a + (l.sum : ℝ) ≠ 0 := by
  have hb : ∀ b ∈ l, -1 ≤ b ∧ b ≤ 1 := by
    intro b hbl
    have hh := closedHalfChain_bound h hclose (b : ℝ) (by simp [hbl])
    have hh' : -2 < b ∧ b < 2 := by exact_mod_cast abs_lt.mp hh
    omega
  obtain ⟨ht, hs⟩ := halfChain_even_positive ha he hb h
  have ha1 : a < 1 := by linarith [(abs_lt.mp hclose).2]
  rcases hs with hs | ⟨hs, _⟩
  · simp only [hs, Int.cast_zero, add_zero]
    exact ⟨abs_lt.mpr (by constructor <;> linarith), ne_of_gt ha⟩
  · simp only [hs, Int.cast_neg, Int.cast_one]
    constructor
    · apply abs_lt.mpr; constructor <;> linarith
    · linarith

/-- The one-free-coordinate odd-cycle lemma, for every real initial coordinate.

The list is the integer tail. Its even length makes the complete cycle odd.
No boundedness, sign-pattern, or finite-search hypothesis is assumed. -/
theorem one_free_coordinate_list {l : List ℤ} {a : ℝ} (he : Even l.length)
    (h : HalfChain a l) (hclose : |a + terminal a l / 2| < 1) :
    |a + (l.sum : ℝ)| < 1 ∧
      (a + (l.sum : ℝ) = 0 → a = 0 ∧ ∀ b ∈ l, b = 0) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hp : 0 < -a := neg_pos.mpr ha
    have he' : Even (l.map (fun b => -b)).length := by simpa using he
    have hc' : |-a + terminal (-a) (l.map (fun b => -b)) / 2| < 1 := by
      rw [terminal_neg]
      have hh : -a + -terminal a l / 2 = -(a + terminal a l / 2) := by ring
      rw [hh, abs_neg]
      exact hclose
    obtain ⟨hs, hn⟩ := one_free_coordinate_list_positive hp he' (halfChain_neg.mpr h) hc'
    rw [← List.sum_neg, Int.cast_neg, ← neg_add, abs_neg] at hs
    rw [← List.sum_neg, Int.cast_neg, ← neg_add, neg_ne_zero] at hn
    exact ⟨hs, fun hz => (hn hz).elim⟩
  · obtain ⟨hs, _, hz⟩ := halfChain_zero h
    refine ⟨by simp [hs], ?_⟩
    intro _
    exact ⟨rfl, hz⟩
  · obtain ⟨hs, hn⟩ := one_free_coordinate_list_positive ha he h hclose
    exact ⟨hs, fun hz => (hn hz).elim⟩

/-- `I + (1/2) S`, with the predecessor wrapping only at coordinate zero. -/
def halfCycle {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases (x 0 + x (Fin.last n) / 2)
    (fun j => x j.succ + x j.castSucc / 2)

@[simp] theorem halfCycle_zero {n : ℕ} (x : Fin (n + 1) → ℝ) :
    halfCycle x 0 = x 0 + x (Fin.last n) / 2 := rfl

@[simp] theorem halfCycle_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin n) :
    halfCycle x j.succ = x j.succ + x j.castSucc / 2 := rfl

theorem halfChain_ofFn {n : ℕ} (x : Fin (n + 1) → ℝ) (z : Fin n → ℤ)
    (hz : ∀ j, x j.succ = (z j : ℝ))
    (h : ∀ j : Fin n, |x j.succ + x j.castSucc / 2| < 1) :
    HalfChain (x 0) (List.ofFn z) := by
  induction n with
  | zero => simp [HalfChain]
  | succ n ih =>
    rw [List.ofFn_succ]
    constructor
    · simpa only [← hz 0, Fin.castSucc_zero] using h 0
    · rw [← hz 0]
      exact ih (fun j => x j.succ) (fun j => z j.succ)
        (fun j => hz j.succ) (fun j => h j.succ)

theorem terminal_ofFn {n : ℕ} (x : Fin (n + 1) → ℝ) (z : Fin n → ℤ)
    (hz : ∀ j, x j.succ = (z j : ℝ)) :
    terminal (x 0) (List.ofFn z) = x (Fin.last n) := by
  induction n with
  | zero => simp [terminal]
  | succ n ih =>
    rw [List.ofFn_succ, terminal_cons, ← hz 0]
    exact ih (fun j => x j.succ) (fun j => z j.succ) (fun j => hz j.succ)

/-- Finite-coordinate form of the local lemma, including uniqueness at zero block sum. -/
theorem one_free_coordinate {n : ℕ} (hn : Even n) (x : Fin (n + 1) → ℝ)
    (hz : ∀ j : Fin n, ∃ z : ℤ, x j.succ = z)
    (h : ∀ j, |halfCycle x j| < 1) :
    |∑ j, x j| < 1 ∧ ((∑ j, x j) = 0 → ∀ j, x j = 0) := by
  choose z hz using hz
  have hc := halfChain_ofFn x z hz (fun j => h j.succ)
  have ht := terminal_ofFn x z hz
  have he : Even (List.ofFn z).length := by simpa using hn
  have hclose : |x 0 + terminal (x 0) (List.ofFn z) / 2| < 1 := by
    rw [ht]
    exact h 0
  have hs : x 0 + ((List.ofFn z).sum : ℝ) = ∑ j, x j := by
    rw [Fin.sum_univ_succ, List.sum_ofFn, Int.cast_sum]
    simp only [← hz]
  obtain ⟨hb, hzero⟩ := one_free_coordinate_list he hc hclose
  rw [hs] at hb hzero
  refine ⟨hb, ?_⟩
  intro hzsum
  obtain ⟨hz0, hzt⟩ := hzero hzsum
  intro j
  refine Fin.cases hz0 (fun i => ?_) j
  rw [hz i, hzt (z i) (List.mem_ofFn.mpr ⟨i, rfl⟩)]
  simp

/-- Predecessor on a nonempty cycle, written without modular arithmetic. -/
def cyclePred (n : ℕ) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases (Fin.last n) Fin.castSucc

@[simp] theorem cyclePred_zero (n : ℕ) : cyclePred n 0 = Fin.last n := rfl
@[simp] theorem cyclePred_succ {n : ℕ} (i : Fin n) : cyclePred n i.succ = i.castSucc := rfl

/-- Rational row-action matrix for the half-cycle. -/
def cycleMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => (if i = j then 1 else 0) + (if i = cyclePred n j then 1 / 2 else 0)

/-- Exact determinant, including the length-one convention. -/
theorem det_cycleMatrix (n : ℕ) :
    (cycleMatrix n).det = 1 + (-1 : ℚ) ^ n * (1 / 2 : ℚ) ^ (n + 1) := by
  let A := (cycleMatrix n).transpose
  have hzero : (A.submatrix Fin.succ (0 : Fin (n + 1)).succAbove).det = 1 := by
    rw [Fin.succAbove_zero]
    have htri : (A.submatrix Fin.succ Fin.succ).IsLowerTriangular := by
      intro i j hij
      have h1 : j.succ ≠ i.succ := by intro h; have := Fin.succ_inj.mp h; subst j; exact lt_irrefl _ hij
      have h2 : j.succ ≠ i.castSucc := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at hv
        change i < j at hij
        omega
      simp [A, cycleMatrix, h1, h2]
    rw [Matrix.det_of_isLowerTriangular _ htri]
    have hdiag : ∀ i : Fin n, (A.submatrix Fin.succ Fin.succ) i i = 1 := by
      intro i
      have hi : i.succ ≠ i.castSucc := by
        intro h; have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at hv
        omega
      simp [A, cycleMatrix, hi]
    simp only [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow]
  have hlast : (A.submatrix Fin.succ (Fin.last n).succAbove).det = (1 / 2 : ℚ) ^ n := by
    rw [Fin.succAbove_last]
    have htri : (A.submatrix Fin.succ Fin.castSucc).IsUpperTriangular := by
      intro i j hij
      have h1 : j.castSucc ≠ i.succ := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at hv
        change j < i at hij
        omega
      have h2 : j.castSucc ≠ i.castSucc := by
        intro h; have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc] at hv
        change j < i at hij
        omega
      simp [A, cycleMatrix, h1, h2]
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ i : Fin n, (A.submatrix Fin.succ Fin.castSucc) i i = 1 / 2 := by
      intro i
      have hi : i.castSucc ≠ i.succ := by
        intro h; have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at hv
        omega
      simp [A, cycleMatrix, hi]
    simp only [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrow : ∀ j, A 0 j = (if j = 0 then 1 else 0) +
      (if j = Fin.last n then (1 / 2 : ℚ) else 0) := by
    intro j
    simp [A, cycleMatrix]
  rw [← Matrix.det_transpose, Matrix.det_succ_row_zero]
  change (∑ j : Fin (n + 1), (-1 : ℚ) ^ (j : ℕ) * A 0 j *
    (A.submatrix Fin.succ j.succAbove).det) = _
  simp_rw [hrow, mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.val_zero, pow_zero,
    mul_one, hzero, hlast, Fin.val_last]
  rw [pow_succ]
  ring

/-- Odd cycles have the positive determinant used by the substitution. -/
theorem det_cycleMatrix_even {n : ℕ} (hn : Even n) :
    (cycleMatrix n).det = 1 + (1 / 2 : ℚ) ^ (n + 1) := by
  rw [det_cycleMatrix, hn.neg_one_pow, one_mul]

theorem vecMul_cycleMatrix {n : ℕ} (x : Fin (n + 1) → ℚ) (j : Fin (n + 1)) :
    Matrix.vecMul x (cycleMatrix n) j = x j + x (cyclePred n j) / 2 := by
  simp [Matrix.vecMul, dotProduct, cycleMatrix, mul_add, Finset.sum_add_distrib,
    mul_ite, div_eq_mul_inv]

/-- Rational specialization of the all-real local theorem, in matrix row-image form. -/
theorem one_free_coordinate_rat {n : ℕ} (hn : Even n) (x : Fin (n + 1) → ℚ)
    (hz : ∀ j : Fin n, ∃ z : ℤ, x j.succ = z)
    (h : ∀ j, |Matrix.vecMul x (cycleMatrix n) j| < 1) :
    |∑ j, x j| < 1 ∧ ((∑ j, x j) = 0 → ∀ j, x j = 0) := by
  have hr : ∀ j, |halfCycle (fun i => (x i : ℝ)) j| < 1 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using (show |(x 0 : ℝ) + (x (cyclePred n 0) : ℝ) / 2| < 1 by
        exact_mod_cast (by simpa [vecMul_cycleMatrix] using h 0 :
          |x 0 + x (cyclePred n 0) / 2| < 1))
    · have hi := h i.succ
      rw [vecMul_cycleMatrix] at hi
      simp only [halfCycle_succ]
      simp only [cyclePred_succ] at hi
      exact_mod_cast hi
  have hz' : ∀ j : Fin n, ∃ z : ℤ, (x j.succ : ℝ) = z := by
    intro j
    obtain ⟨z, hz⟩ := hz j
    exact ⟨z, by exact_mod_cast hz⟩
  obtain ⟨hs, hzero⟩ := one_free_coordinate hn (fun i => (x i : ℝ)) hz' hr
  refine ⟨by exact_mod_cast hs, ?_⟩
  intro hsum j
  have hzsum : (∑ i, (x i : ℝ)) = 0 := by exact_mod_cast hsum
  exact_mod_cast hzero hzsum j

/-- Root coordinates first, followed by each block's nonroot coordinates. -/
def blockEquiv (ι : Type*) (n : ℕ) : (ι ⊕ (Fin n × ι)) ≃ (Fin (n + 1) × ι) where
  toFun := Sum.elim (fun i => (0, i)) (fun p => (p.1.succ, p.2))
  invFun := fun p => Fin.cases (Sum.inl p.2) (fun j => Sum.inr (j, p.2)) p.1
  left_inv := by intro s; rcases s with i | ⟨j, i⟩ <;> rfl
  right_inv := by
    rintro ⟨j, i⟩
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

@[simp] theorem blockEquiv_inl (ι : Type*) (n : ℕ) (i : ι) :
    blockEquiv ι n (Sum.inl i) = (0, i) := rfl
@[simp] theorem blockEquiv_inr (ι : Type*) (n : ℕ) (j : Fin n) (i : ι) :
    blockEquiv ι n (Sum.inr (j, i)) = (j.succ, i) := rfl
@[simp] theorem blockEquiv_symm_zero (ι : Type*) (n : ℕ) (i : ι) :
    (blockEquiv ι n).symm (0, i) = Sum.inl i := rfl
@[simp] theorem blockEquiv_symm_succ (ι : Type*) (n : ℕ) (j : Fin n) (i : ι) :
    (blockEquiv ι n).symm (j.succ, i) = Sum.inr (j, i) := rfl

/-- The displayed input basis; this is the image lattice, not a saturation. -/
def blockInput {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℚ) (n : ℕ) :
    Matrix (ι ⊕ (Fin n × ι)) (ι ⊕ (Fin n × ι)) ℚ :=
  Matrix.fromBlocks G 0 (fun p i => if p.2 = i then -1 else 0) 1

/-- Block-diagonal cycle action in root-first coordinates. -/
def blockCycles (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Matrix (ι ⊕ (Fin n × ι)) (ι ⊕ (Fin n × ι)) ℚ :=
  (Matrix.blockDiagonal (fun _ : ι => cycleMatrix n)).submatrix
    (blockEquiv ι n) (blockEquiv ι n)

/-- The full square matrix of the substituted lattice. -/
def substitutedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℚ) (n : ℕ) := blockInput G n * blockCycles ι n

@[simp] theorem det_blockInput {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℚ) (n : ℕ) : (blockInput G n).det = G.det := by
  exact (Matrix.det_fromBlocks_zero₁₂ G
    (fun (p : Fin n × ι) i => if p.2 = i then (-1 : ℚ) else 0)
    (1 : Matrix (Fin n × ι) (Fin n × ι) ℚ)).trans (by simp)

theorem det_blockCycles {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : Even n) :
    (blockCycles ι n).det = (1 + (1 / 2 : ℚ) ^ (n + 1)) ^ Fintype.card ι := by
  simp [blockCycles, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal,
    det_cycleMatrix_even hn]

/-- The exact full-rank substitution determinant. -/
theorem det_substitutedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℚ) {n : ℕ} (hn : Even n) :
    (substitutedMatrix G n).det =
      G.det * (1 + (1 / 2 : ℚ) ^ (n + 1)) ^ Fintype.card ι := by
  rw [substitutedMatrix, Matrix.det_mul, det_blockInput, det_blockCycles hn]

theorem sum_cyclePred {n : ℕ} (f : Fin (n + 1) → ℚ) :
    (∑ j, f (cyclePred n j)) = ∑ j, f j := by
  calc
    (∑ j, f (cyclePred n j)) = f (Fin.last n) + ∑ j : Fin n, f j.castSucc := by
      rw [Fin.sum_univ_succ]
      rfl
    _ = ∑ j, f j := by rw [Fin.sum_univ_castSucc]; exact add_comm _ _

theorem cycleMatrix_row_sum (n : ℕ) (i : Fin (n + 1)) :
    (∑ j, cycleMatrix n i j) = 3 / 2 := by
  simp only [cycleMatrix, Finset.sum_add_distrib]
  rw [sum_cyclePred (fun j => if i = j then (1 / 2 : ℚ) else 0)]
  simp
  norm_num

theorem blockCycles_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (r : ι ⊕ (Fin n × ι)) : (∑ s, blockCycles ι n r s) = 3 / 2 := by
  unfold blockCycles
  change (∑ s, Matrix.blockDiagonal (fun _ : ι => cycleMatrix n)
    (blockEquiv ι n r) (blockEquiv ι n s)) = _
  rw [(blockEquiv ι n).sum_comp]
  simp only [Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact cycleMatrix_row_sum n _

theorem blockInput_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℚ) (n : ℕ) (r : ι ⊕ (Fin n × ι)) :
    (∑ s, blockInput G n r s) = Sum.elim (fun i => ∑ j, G i j) (fun _ => 0) r := by
  rcases r with i | ⟨j, i⟩
  · simp [blockInput, Fintype.sum_sum_type, Matrix.fromBlocks]
  · simp [blockInput, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]

theorem substitutedMatrix_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℚ) (n : ℕ) (r : ι ⊕ (Fin n × ι)) :
    (∑ s, substitutedMatrix G n r s) =
      Sum.elim (fun i => ∑ j, G i j) (fun _ => 0) r * (3 / 2) := by
  simp only [substitutedMatrix, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, blockCycles_row_sum]
  rw [← Finset.sum_mul, blockInput_row_sum]

theorem vecMul_blockInput_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℚ) (n : ℕ) (z : ι ⊕ (Fin n × ι) → ℚ) (p : Fin n × ι) :
    Matrix.vecMul z (blockInput G n) (Sum.inr p) = z (Sum.inr p) := by
  simp [Matrix.vecMul, dotProduct, blockInput, Fintype.sum_sum_type,
    Matrix.fromBlocks, Matrix.one_apply, mul_ite]

theorem vecMul_blockInput_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℚ) (n : ℕ) (z : ι ⊕ (Fin n × ι) → ℚ) (i : ι) :
    Matrix.vecMul z (blockInput G n) (Sum.inl i) =
      (∑ k, z (Sum.inl k) * G k i) - ∑ j, z (Sum.inr (j, i)) := by
  simp [Matrix.vecMul, dotProduct, blockInput, Fintype.sum_sum_type,
    Matrix.fromBlocks, Fintype.sum_prod_type, mul_ite, sub_eq_add_neg]

/-- Taking input block sums recovers exactly the old row image. -/
theorem vecMul_blockInput_block_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℚ) (n : ℕ) (z : ι ⊕ (Fin n × ι) → ℚ) (i : ι) :
    (∑ j : Fin (n + 1), Matrix.vecMul z (blockInput G n) ((blockEquiv ι n).symm (j, i))) =
      ∑ k, z (Sum.inl k) * G k i := by
  rw [Fin.sum_univ_succ]
  simp only [blockEquiv_symm_zero, blockEquiv_symm_succ, vecMul_blockInput_inl,
    vecMul_blockInput_inr]
  exact sub_add_cancel _ _

/-- The reindexed block-diagonal matrix acts independently on every block. -/
theorem vecMul_blockCycles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (x : ι ⊕ (Fin n × ι) → ℚ) (i : ι) (j : Fin (n + 1)) :
    Matrix.vecMul x (blockCycles ι n) ((blockEquiv ι n).symm (j, i)) =
      Matrix.vecMul (fun k => x ((blockEquiv ι n).symm (k, i))) (cycleMatrix n) j := by
  simp only [Matrix.vecMul, dotProduct, blockCycles, Matrix.submatrix_apply,
    Equiv.apply_symm_apply]
  rw [← (blockEquiv ι n).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- All-size admissibility of the displayed substituted square basis. -/
theorem substitutedMatrix_admissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : SquareCertificate ι) {n : ℕ} (hn : Even n)
    (z : ι ⊕ (Fin n × ι) → ℤ)
    (h : ∀ s, |∑ r, (z r : ℚ) * substitutedMatrix C.matrix n r s| < 1) :
    ∀ r, z r = 0 := by
  let x := Matrix.vecMul (fun r => (z r : ℚ)) (blockInput C.matrix n)
  have hx : ∀ i : ι, ∀ j : Fin n,
      x ((blockEquiv ι n).symm (j.succ, i)) = (z (Sum.inr (j, i)) : ℚ) := by
    intro i j
    exact vecMul_blockInput_inr C.matrix n _ (j, i)
  have hout : ∀ i : ι, ∀ j : Fin (n + 1),
      |Matrix.vecMul (fun k => x ((blockEquiv ι n).symm (k, i))) (cycleMatrix n) j| < 1 := by
    intro i j
    rw [← vecMul_blockCycles]
    have hh := h ((blockEquiv ι n).symm (j, i))
    change |Matrix.vecMul (fun r => (z r : ℚ))
      (blockInput C.matrix n * blockCycles ι n) _| < 1 at hh
    rw [← Matrix.vecMul_vecMul] at hh
    exact hh
  have hlocal := fun i : ι => one_free_coordinate_rat hn
    (fun k => x ((blockEquiv ι n).symm (k, i)))
    (fun j => ⟨z (Sum.inr (j, i)), hx i j⟩) (hout i)
  have hsum : ∀ i : ι, (∑ j : Fin (n + 1), x ((blockEquiv ι n).symm (j, i))) =
      ∑ k, (z (Sum.inl k) : ℚ) * C.matrix k i := by
    intro i
    exact vecMul_blockInput_block_sum C.matrix n _ i
  have hzold : ∀ i, z (Sum.inl i) = 0 := by
    apply C.admissible (fun i => z (Sum.inl i))
    intro i
    rw [← hsum i]
    exact (hlocal i).1
  have hxzero : ∀ i : ι, ∀ j : Fin (n + 1), x ((blockEquiv ι n).symm (j, i)) = 0 := by
    intro i
    apply (hlocal i).2
    rw [hsum i]
    simp [hzold]
  intro r
  rcases r with i | ⟨j, i⟩
  · exact hzold i
  · have hh := hxzero i j.succ
    rw [hx] at hh
    exact_mod_cast hh

/-- Substitution preserves the full square-certificate interface. -/
def SquareCertificate.substitute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : SquareCertificate ι) {n : ℕ} (hn : Even n) :
    SquareCertificate (ι ⊕ (Fin n × ι)) where
  matrix := substitutedMatrix C.matrix n
  root := Sum.inl C.root
  height := C.height * (3 / 2)
  height_pos := mul_pos C.height_pos (by norm_num)
  det_ne_zero := by
    rw [det_substitutedMatrix C.matrix hn]
    exact mul_ne_zero C.det_ne_zero (ne_of_gt (pow_pos (by positivity) _))
  row_sum := by
    intro r
    rw [substitutedMatrix_row_sum]
    rcases r with i | ⟨j, i⟩
    · simp only [Sum.elim_inl, C.row_sum, Sum.inl.injEq]
      split_ifs <;> simp
    · simp
  admissible := substitutedMatrix_admissible C hn

/-- The normalized section determinant is strictly positive. -/
theorem SquareCertificate.normalizedDet_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : SquareCertificate ι) : 0 < C.normalizedDet :=
  div_pos (abs_pos.mpr C.det_ne_zero) C.height_pos

/-- Exact normalized-determinant accounting for the substitution. -/
theorem SquareCertificate.substitute_normalizedDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : SquareCertificate ι) {n : ℕ} (hn : Even n) :
    (C.substitute hn).normalizedDet =
      (2 / 3 : ℚ) * (1 + (1 / 2 : ℚ) ^ (n + 1)) ^ Fintype.card ι * C.normalizedDet := by
  change |(substitutedMatrix C.matrix n).det| / (C.height * (3 / 2)) = _
  have hp : 0 < (1 + (1 / 2 : ℚ) ^ (n + 1)) ^ Fintype.card ι := by positivity
  rw [det_substitutedMatrix C.matrix hn, abs_mul, abs_of_pos hp]
  unfold SquareCertificate.normalizedDet
  field_simp

/-- A finite polynomial estimate, avoiding any appeal to an infinite binomial expansion. -/
theorem pow_mul_one_sub_mul_le_one (m : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    (1 + x) ^ m * (1 - (m : ℚ) * x) ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hp : 0 ≤ (1 + x) ^ m := pow_nonneg (by linarith) _
    have ht : 0 ≤ (1 + x) ^ m * ((m : ℚ) + 1) * x ^ 2 := by positivity
    rw [pow_succ, Nat.cast_succ]
    nlinarith

/-- The elementary `16/15` bound used at every hierarchy level. -/
theorem one_add_pow_le_sixteen_fifteenths (m : ℕ) (x : ℚ)
    (hx : 0 ≤ x) (hm : (m : ℚ) * x ≤ 1 / 16) :
    (1 + x) ^ m ≤ 16 / 15 := by
  have hp : 0 ≤ (1 + x) ^ m := pow_nonneg (by linarith) _
  have h := pow_mul_one_sub_mul_le_one m x hx
  have hh := mul_le_mul_of_nonneg_left (show (15 / 16 : ℚ) ≤ 1 - (m : ℚ) * x by linarith) hp
  linarith

/-- The uniform `32/45` contraction, with the exact size-dependent hypothesis. -/
theorem SquareCertificate.substitute_contracts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : SquareCertificate ι) {n : ℕ} (hn : Even n)
    (hsize : (Fintype.card ι : ℚ) * (1 / 2 : ℚ) ^ (n + 1) ≤ 1 / 16) :
    (C.substitute hn).normalizedDet ≤ (32 / 45 : ℚ) * C.normalizedDet := by
  rw [C.substitute_normalizedDet hn]
  have h := one_add_pow_le_sixteen_fifteenths (Fintype.card ι)
    ((1 / 2 : ℚ) ^ (n + 1)) (by positivity) hsize
  have hD := C.normalizedDet_pos
  nlinarith

/-- Arbitrarily long odd cycles can satisfy the size-dependent contraction condition. -/
theorem exists_even_cycle_size (m : ℕ) :
    ∃ n : ℕ, Even n ∧ 2 ≤ n ∧ (m : ℚ) * (1 / 2 : ℚ) ^ (n + 1) ≤ 1 / 16 := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℚ) < (1 / 16 : ℚ) / ((m : ℚ) + 1) by positivity)
    (show (1 / 2 : ℚ) < 1 by norm_num)
  refine ⟨2 * k + 2, ⟨k + 1, by omega⟩, by omega, ?_⟩
  have hp : (1 / 2 : ℚ) ^ (2 * k + 2 + 1) ≤ (1 / 2 : ℚ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hlt : ((m : ℚ) + 1) * (1 / 2 : ℚ) ^ k < 1 / 16 := by
    have hh := (lt_div_iff₀ (show (0 : ℚ) < (m : ℚ) + 1 by positivity)).mp hk
    simpa [mul_comm] using hh
  calc
    (m : ℚ) * (1 / 2 : ℚ) ^ (2 * k + 2 + 1) ≤ (m : ℚ) * (1 / 2 : ℚ) ^ k :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ ((m : ℚ) + 1) * (1 / 2 : ℚ) ^ k := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1 / 16 := hlt.le

/-- Relabeling preserves every part of a square certificate. -/
def SquareCertificate.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : SquareCertificate ι) (e : ι ≃ κ) :
    SquareCertificate κ where
  matrix := C.matrix.submatrix e.symm e.symm
  root := e C.root
  height := C.height
  height_pos := C.height_pos
  det_ne_zero := by simpa only [Matrix.det_submatrix_equiv_self] using C.det_ne_zero
  row_sum := by
    intro i
    change (∑ j, C.matrix (e.symm i) (e.symm j)) = _
    rw [e.symm.sum_comp, C.row_sum]
    simp only [e.symm_apply_eq]
  admissible := by
    intro z hz i
    have hold : ∀ j : ι, |∑ k, (z (e k) : ℚ) * C.matrix k j| < 1 := by
      intro j
      have hj := hz (e j)
      change |∑ k, (z k : ℚ) * C.matrix (e.symm k) (e.symm (e j))| < 1 at hj
      rw [← e.sum_comp] at hj
      simpa only [Equiv.symm_apply_apply] using hj
    have hzero := C.admissible (fun k => z (e k)) hold (e.symm i)
    simpa only [Equiv.apply_symm_apply] using hzero

@[simp] theorem SquareCertificate.reindex_normalizedDet {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : SquareCertificate ι) (e : ι ≃ κ) :
    (C.reindex e).normalizedDet = C.normalizedDet := by
  simp [SquareCertificate.normalizedDet, SquareCertificate.reindex,
    Matrix.det_submatrix_equiv_self]

/-- A nonempty certificate can always be expressed using `Fin (n+1)`. -/
def SquareCertificate.toFin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : SquareCertificate ι) : SquareCertificate (Fin (Fintype.card ι - 1 + 1)) :=
  C.reindex (Fintype.equivFinOfCardEq (by
    have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨C.root⟩
    omega))

@[simp] theorem SquareCertificate.toFin_normalizedDet {ι : Type*}
    [Fintype ι] [DecidableEq ι] (C : SquareCertificate ι) :
    C.toFin.normalizedDet = C.normalizedDet := by
  apply SquareCertificate.reindex_normalizedDet

/-- A contracting successor exists for every finite certificate, in standard finite indices. -/
theorem SquareCertificate.exists_contracting_successor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : SquareCertificate ι) :
    ∃ k : ℕ, ∃ C' : SquareCertificate (Fin (k + 1)),
      C'.normalizedDet ≤ (32 / 45 : ℚ) * C.normalizedDet := by
  obtain ⟨n, hn, _, hsize⟩ := exists_even_cycle_size (Fintype.card ι)
  refine ⟨Fintype.card (ι ⊕ (Fin n × ι)) - 1, (C.substitute hn).toFin, ?_⟩
  rw [SquareCertificate.toFin_normalizedDet]
  exact C.substitute_contracts hn hsize

/-- At every level there is a rational square certificate with the geometric determinant bound. -/
theorem exists_certificate_pow (r : ℕ) :
    ∃ n : ℕ, ∃ C : SquareCertificate (Fin (n + 1)),
      C.normalizedDet ≤ (32 / 45 : ℚ) ^ r := by
  induction r with
  | zero => exact ⟨0, baseCertificate, by simp⟩
  | succ r ih =>
    obtain ⟨n, C, hC⟩ := ih
    obtain ⟨k, C', hC'⟩ := C.exists_contracting_successor
    refine ⟨k, C', hC'.trans ?_⟩
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hC (by norm_num)

/-- Arbitrarily small normalized determinants, without any unproved bridge hypothesis. -/
theorem arbitrarilySmallCertificates : ArbitrarilySmallCertificates := by
  intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (show (32 / 45 : ℚ) < 1 by norm_num)
  obtain ⟨n, C, hC⟩ := exists_certificate_pow r
  exact ⟨n, C, hC.trans_lt hr⟩

/-- Real-epsilon version of the rational certificate interface. -/
theorem arbitrarily_small_certificates_real (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ C : SquareCertificate (Fin (n + 1)),
      (C.normalizedDet : ℝ) < ε := by
  obtain ⟨q, hq, hqε⟩ := exists_pos_rat_lt hε
  obtain ⟨n, C, hC⟩ := arbitrarilySmallCertificates q hq
  refine ⟨n, C, lt_trans ?_ hqε⟩
  exact_mod_cast hC

/-- The distinguished height row may be taken to be coordinate zero. -/
theorem arbitrarily_small_certificates_root_zero (ε : ℚ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ C : SquareCertificate (Fin (n + 1)),
      C.root = 0 ∧ C.normalizedDet < ε := by
  obtain ⟨n, C, hC⟩ := arbitrarilySmallCertificates ε hε
  refine ⟨n, C.reindex (Equiv.swap C.root 0), ?_, ?_⟩
  · exact Equiv.swap_apply_left C.root 0
  · simpa using hC

/-- Adding all columns into column zero identifies the projected flat determinant. -/
theorem SquareCertificate.det_eq_height_mul_minor {n : ℕ}
    (C : SquareCertificate (Fin (n + 1))) (hr : C.root = 0) :
    C.matrix.det = C.height * (C.matrix.submatrix Fin.succ Fin.succ).det := by
  let A := C.matrix.updateCol 0 (fun i => ∑ j, C.matrix i j)
  have hdet : A.det = C.matrix.det := by
    simpa [A] using Matrix.det_updateCol_sum C.matrix 0 (fun _ => (1 : ℚ))
  have hcol : ∀ i, A i 0 = if i = 0 then C.height else 0 := by
    intro i
    simp only [A, Matrix.updateCol_apply, if_true, C.row_sum, hr]
  have hminor : A.submatrix Fin.succ Fin.succ = C.matrix.submatrix Fin.succ Fin.succ := by
    ext i j
    simp only [A, Matrix.submatrix_apply, Matrix.updateCol_apply, Fin.succ_ne_zero, if_false]
  rw [← hdet, Matrix.det_succ_column_zero]
  simp_rw [hcol, mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero, hminor]

/-- The square-certificate normalization equals an actual projected minor determinant. -/
theorem SquareCertificate.normalizedDet_eq_minor {n : ℕ}
    (C : SquareCertificate (Fin (n + 1))) (hr : C.root = 0) :
    C.normalizedDet = |(C.matrix.submatrix Fin.succ Fin.succ).det| := by
  unfold SquareCertificate.normalizedDet
  rw [C.det_eq_height_mul_minor hr, abs_mul, abs_of_pos C.height_pos]
  exact mul_div_cancel_left₀ _ (ne_of_gt C.height_pos)

/-- A rectangular rational basis in the flat hyperplane, with its actual projected determinant. -/
structure FlatCertificate (n : ℕ) where
  basis : Matrix (Fin n) (Fin (n + 1)) ℚ
  row_sum : ∀ i, ∑ j, basis i j = 0
  projected_det_ne_zero : (basis.submatrix id Fin.succ).det ≠ 0
  admissible : ∀ z : Fin n → ℤ,
    (∀ j, |∑ i, (z i : ℚ) * basis i j| < 1) → ∀ i, z i = 0

def FlatCertificate.projectedDet {n : ℕ} (C : FlatCertificate n) : ℚ :=
  |(C.basis.submatrix id Fin.succ).det|

/-- Delete the height row, obtaining a basis of the flat section itself. -/
def SquareCertificate.toFlat {n : ℕ} (C : SquareCertificate (Fin (n + 1)))
    (hr : C.root = 0) : FlatCertificate n where
  basis := C.matrix.submatrix Fin.succ id
  row_sum := by
    intro i
    simpa [hr, Fin.succ_ne_zero] using C.row_sum i.succ
  projected_det_ne_zero := by
    change (C.matrix.submatrix Fin.succ Fin.succ).det ≠ 0
    intro h
    apply C.det_ne_zero
    rw [C.det_eq_height_mul_minor hr, h, mul_zero]
  admissible := by
    intro z hz i
    let z' : Fin (n + 1) → ℤ := Fin.cases 0 z
    have hz' : ∀ j, |∑ k, (z' k : ℚ) * C.matrix k j| < 1 := by
      intro j
      rw [Fin.sum_univ_succ]
      simpa [z'] using hz j
    exact C.admissible z' hz' i.succ

@[simp] theorem SquareCertificate.toFlat_projectedDet {n : ℕ}
    (C : SquareCertificate (Fin (n + 1))) (hr : C.root = 0) :
    (C.toFlat hr).projectedDet = C.normalizedDet := by
  exact (C.normalizedDet_eq_minor hr).symm

/-- The requested rational flat-section interface, with no square-certificate normalization left over. -/
theorem arbitrarily_small_flat_certificates (ε : ℚ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ C : FlatCertificate n, C.projectedDet < ε := by
  obtain ⟨n, C, hr, hC⟩ := arbitrarily_small_certificates_root_zero ε hε
  exact ⟨n, C.toFlat hr, by simpa using hC⟩

/-- Real-epsilon form of the flat rational-basis theorem. -/
theorem arbitrarily_small_flat_certificates_real (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ C : FlatCertificate n, (C.projectedDet : ℝ) < ε := by
  obtain ⟨q, hq, hqε⟩ := exists_pos_rat_lt hε
  obtain ⟨n, C, hC⟩ := arbitrarily_small_flat_certificates q hq
  refine ⟨n, C, lt_trans ?_ hqε⟩
  exact_mod_cast hC

end Erdos1OddCycle
