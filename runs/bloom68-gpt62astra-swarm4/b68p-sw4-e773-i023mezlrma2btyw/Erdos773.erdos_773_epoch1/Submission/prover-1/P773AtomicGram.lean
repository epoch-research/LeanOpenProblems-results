import Submission.P773PairSymbol
import Submission.P773KernelBounds

/-!
# Weighted chirp atoms from independent free-pivot panels

The entry and scalar approximation errors are kept separate. A uniform error costs
only the square of the coefficient ℓ¹ norm, regardless of the number of atoms.
The witness is exactly `P773PairSymbol.scalar_witness` on a linear combination.
-/

namespace P773AtomicGram
open Finset P773Kernel P773PairSymbol P773PivotGrid
open scoped ComplexConjugate
noncomputable section

variable {ι : Type*} {N P : ℕ}

/-- The kernel normalization, not division by the cardinality of the pivot box. -/
def avg (N : ℕ) (f : G → ℂ) : ℂ := (∑ Y ∈ box (2*(N:ℝ)), f Y)/(N:ℂ)^2

def gram (N : ℕ) (f g : G → ℂ) : ℂ := avg N (fun Y => f Y * conj (g Y))

/-- Uniform entry and mean matches for the *same* choice of all panels. -/
structure Fits (N : ℕ) (F : ι → ι → ℂ) (z : ι → ℂ) (B : ι → G → ℂ) (δ η : ℝ) : Prop where
  entry : ∀ i j, ‖F i j - gram N (B i) (B j)‖ ≤ δ
  mean : ∀ i, ‖z i - avg N (B i)‖ ≤ η

section Weighted
variable [Fintype ι]

abbrev l1 (a : ι → ℂ) : ℝ := ∑ i, ‖a i‖
abbrev weighted (a z : ι → ℂ) : ℂ := ∑ i, a i * z i
abbrev quad (a : ι → ℂ) (F : ι → ι → ℂ) : ℂ := ∑ i, ∑ j, a i * conj (a j) * F i j

lemma weighted_avg (N : ℕ) (a : ι → ℂ) (B : ι → G → ℂ) :
    weighted a (fun i => avg N (B i)) = avg N (fun Y => ∑ i, a i * B i Y) := by
  simp only [weighted, avg, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]

/-- A common finite sample of two independent linear combinations is the double
sum of their pairings. The sample weights and normalization can be arbitrary. -/
theorem quad_sample {κ : Type*} (a : ι → ℂ) (S : Finset κ) (w : κ → ℂ) (c : ℂ) (x y : κ → ι → ℂ) :
    quad a (fun i j => (∑ r ∈ S, w r * (x r i * conj (y r j)))/c) =
      (∑ r ∈ S, w r * (weighted a (x r) * conj (weighted a (y r))))/c := by
  have h (r : κ) : (∑ i, ∑ j, a i * conj (a j) * (w r * (x r i * conj (y r j)))) =
      w r * (weighted a (x r) * conj (weighted a (y r))) := by
    simp only [weighted, map_sum, map_mul, sum_mul_sum]
    simp only [mul_sum]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  simp only [quad, ← mul_div_assoc, ← sum_div, mul_sum, ← h]
  congr 1
  calc
    _ = ∑ i, ∑ r ∈ S, ∑ j, a i * conj (a j) * (w r * (x r i * conj (y r j))) :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_comm

/-- Gram expansion, with the kernel's conjugation on the second atom. -/
theorem quad_gram (N : ℕ) (a : ι → ℂ) (B : ι → G → ℂ) :
    (quad a (fun i j => gram N (B i) (B j))).re =
      (∑ Y ∈ box (2*(N:ℝ)), ‖∑ i, a i * B i Y‖^2)/(N:ℝ)^2 := by
  have he := quad_sample a (box (2*(N:ℝ))) (fun _ => 1) ((N:ℂ)^2) (fun Y i => B i Y) (fun Y i => B i Y)
  simp only [one_mul] at he
  simp only [gram, avg]
  rw [he]
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re, weighted]

lemma norm_weighted_le (a z : ι → ℂ) {r : ℝ} (hz : ∀ i, ‖z i‖ ≤ r) :
    ‖weighted a z‖ ≤ r*l1 a := by
  calc
    _ ≤ ∑ i, ‖a i‖ * r := norm_sum_le_of_le _ (fun i _ => by rw [norm_mul]; gcongr; exact hz i)
    _ = _ := by rw [← sum_mul, mul_comm]

/-- Perturbing every entry by `δ` perturbs the complex quadratic form by `δ*‖a‖₁²`. -/
lemma norm_quad_sub_le (a : ι → ℂ) {F H : ι → ι → ℂ} {δ : ℝ}
    (h : ∀ i j, ‖F i j - H i j‖ ≤ δ) : ‖quad a F - quad a H‖ ≤ δ*(l1 a)^2 := by
  calc
    _ = ‖∑ i, ∑ j, a i * conj (a j) * (F i j - H i j)‖ := by simp only [quad, mul_sub, sum_sub_distrib]
    _ ≤ ∑ i, ∑ j, ‖a i‖ * (‖a j‖ * δ) := norm_sum_le_of_le _ (fun i _ =>
      norm_sum_le_of_le _ (fun j _ => by rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]; gcongr; exact h i j))
    _ = _ := by simp only [← mul_sum, ← sum_mul, l1]; ring

private lemma perturb_sq {x y : ℂ} {R ε : ℝ} (hx : ‖x‖ ≤ R) (he : ‖x-y‖ ≤ ε) :
    ‖x‖^2 ≤ ‖y‖^2 + 2*R*ε := by
  have h₁ := mul_le_mul_of_nonneg_left ((norm_sub_norm_le x y).trans he) (norm_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hx ((norm_nonneg _).trans he)
  nlinarith only [h₁, h₂, sq_nonneg (‖x‖ - ‖y‖)]

/-- Weighted scalar witness with separate native-entry and native-mean errors.
No smallness assumption on the errors or pointwise bound on `B` is needed. -/
theorem Fits.weighted_le {F : ι → ι → ℂ} {z : ι → ℂ} {B : ι → G → ℂ} {δ η : ℝ}
    (H : Fits N F z B δ η) (hN : 0 < N) (hz : ∀ i, ‖z i‖ ≤ 9) (a : ι → ℂ) :
    (1/25:ℝ)*‖weighted a z‖^2 - (δ + (18/25:ℝ)*η)*(l1 a)^2 ≤ (quad a F).re := by
  let b i := avg N (B i)
  let M i j := gram N (B i) (B j)
  have hw : ‖weighted a b‖^2 ≤ 25*(quad a M).re := by
    rw [quad_gram, weighted_avg]; exact scalar_witness hN _
  have he : ‖weighted a z - weighted a b‖ ≤ η*l1 a := by
    simpa only [weighted, mul_sub, sum_sub_distrib] using
      norm_weighted_le a (fun i => z i - b i) H.mean
  have hs := perturb_sq (norm_weighted_le a z hz) he
  have hd : (quad a M).re - (quad a F).re ≤ δ*(l1 a)^2 := by
    rw [← Complex.sub_re]
    apply (Complex.re_le_norm _).trans; rw [norm_sub_rev]; exact norm_quad_sub_le a H.entry
  linarith only [hw, hs, hd]
end Weighted

/-- Two chirps belonging to a single tensor atom. -/
structure Param where
  t : ℝ
  h : ℝ
  u : ℝ
  k : ℝ

def native (P N : ℕ) (U : Finset G) (trunc : Bool) (p q : Param) : ℂ :=
  form P N U trunc (chirp p.t p.h) (chirp p.u p.k) (chirp q.t q.h) (chirp q.u q.k)

def muPair (N : ℕ) (p : Param) : ℂ := mu N (chirp p.t p.h) * mu N (chirp p.u p.k)

lemma norm_mu_chirp_le (hN : 0 < N) (t h : ℝ) : ‖mu N (chirp t h)‖ ≤ 3 := by
  have hc : ((rootI N).card:ℝ) = (N:ℝ)+1-(-(N:ℝ)) := by
    exact_mod_cast Int.card_Icc_of_le (a := -(N:ℤ)) (b := (N:ℤ)) (by omega)
  rw [mu, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hN)]
  refine (norm_sum_le ..).trans ?_
  simp only [chirp, P773Osc1D.norm_e, sum_const, nsmul_eq_mul, mul_one, hc]
  linarith [show (1:ℝ) ≤ N by exact_mod_cast hN]

lemma norm_muPair_le (hN : 0 < N) (p : Param) : ‖muPair N p‖ ≤ 9 := by
  rw [muPair, norm_mul]
  exact (mul_le_mul (norm_mu_chirp_le hN ..) (norm_mu_chirp_le hN ..) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

/-- Literal untruncated weighted chirp matrix. Each row may have its own panel. -/
theorem weighted_form {m : ℕ} (hN : 0 < N) (U : Finset G) (a : Fin m → ℂ) (t h u k : Fin m → ℝ)
    (B : Fin m → G → ℂ) {e : ℝ}
    (hF : ∀ i j, ‖form P N U false (chirp (t i) (h i)) (chirp (u i) (k i))
      (chirp (t j) (h j)) (chirp (u j) (k j)) - gram N (B i) (B j)‖ ≤ e)
    (hz : ∀ i, ‖mu N (chirp (t i) (h i)) * mu N (chirp (u i) (k i)) - avg N (B i)‖ ≤ e) :
    (1/25:ℝ)*‖∑ i, a i * (mu N (chirp (t i) (h i)) * mu N (chirp (u i) (k i)))‖^2 -
      (43/25:ℝ)*e*(∑ i, ‖a i‖)^2 ≤
        (∑ i, ∑ j, a i * conj (a j) * form P N U false (chirp (t i) (h i)) (chirp (u i) (k i))
          (chirp (t j) (h j)) (chirp (u j) (k j))).re := by
  let p (i : Fin m) : Param := ⟨t i, h i, u i, k i⟩
  have H : Fits N (fun i j => native P N U false (p i) (p j)) (fun i => muPair N (p i)) B e e := ⟨hF,hz⟩
  rw [show (43/25:ℝ)*e = e+(18/25:ℝ)*e by ring]
  exact H.weighted_le hN (fun i => norm_muPair_le hN (p i)) a

/-! ### Selection: one split per marked atom, never a split per matrix entry -/

@[simp] lemma avg_zero (N : ℕ) : avg N 0 = 0 := by simp [avg]
@[simp] lemma gram_zero_left (N : ℕ) (g : G → ℂ) : gram N 0 g = 0 := by simp [gram, avg]
@[simp] lemma gram_zero_right (N : ℕ) (f : G → ℂ) : gram N f 0 = 0 := by simp [gram, avg]

/-- For arbitrary panels masked by a predicate: compare entries touching the marked
set; on its complement only a pure bound on the native entry/mean is required. -/
theorem Fits.of_mask {F : ι → ι → ℂ} {z : ι → ℂ} {B : ι → G → ℂ} {δ η : ℝ}
    (marked : ι → Prop) (zero_off : ∀ i, ¬marked i → B i = 0)
    (onF : ∀ i j, marked i ∨ marked j → ‖F i j - gram N (B i) (B j)‖ ≤ δ)
    (offF : ∀ i j, ¬marked i → ¬marked j → ‖F i j‖ ≤ δ)
    (onZ : ∀ i, marked i → ‖z i - avg N (B i)‖ ≤ η)
    (offZ : ∀ i, ¬marked i → ‖z i‖ ≤ η) : Fits N F z B δ η where
  entry i j := by
    by_cases h : marked i ∨ marked j
    · exact onF i j h
    · obtain ⟨hi,hj⟩ := not_or.mp h
      simpa [zero_off i hi] using offF i j hi hj
  mean i := by
    by_cases hi : marked i
    · exact onZ i hi
    · simpa [zero_off i hi] using offZ i hi

/-- The denominator and the residual budget belong to the atom, not the list. -/
structure Marker (N : ℕ) (p : Param) where
  d : ℕ
  A : ℝ
  split : Split d N A p.t p.h p.u p.k

structure Selection (N : ℕ) (p : ι → Param) where
  marked : ι → Prop
  pick : ∀ i, marked i → Marker N (p i)

variable {p : ι → Param}

/-- Classical selection preserving any per-atom bounds required by the caller. -/
def Selection.choose (marked : ι → Prop) {Good : ∀ i, Marker N (p i) → Prop}
    (ex : ∀ i, marked i → ∃ c, Good i c) : Selection N p :=
  ⟨marked, fun i hi => Classical.choose (ex i hi)⟩

lemma Selection.choose_spec (marked : ι → Prop) {Good : ∀ i, Marker N (p i) → Prop}
    (ex : ∀ i, marked i → ∃ c, Good i c) (i : ι) (hi : marked i) :
    Good i ((Selection.choose marked ex).pick i hi) := Classical.choose_spec (ex i hi)

/-- Different atoms may even use different prime sets; use `fun _ => U` for the
original major-panel comparison. The unmarked case needs no dummy split. -/
def Selection.panel (s : Selection N p) (V : ι → Finset G) (i : ι) : G → ℂ := by
  classical exact if hi : s.marked i then Panel (s.pick i hi).split (V i) else 0

lemma Selection.panel_on (s : Selection N p) (V : ι → Finset G) (i : ι) (hi : s.marked i) :
    s.panel V i = Panel (s.pick i hi).split (V i) := dif_pos hi

lemma Selection.panel_off (s : Selection N p) (V : ι → Finset G) (i : ι) (hi : ¬s.marked i) :
    s.panel V i = 0 := dif_neg hi

lemma Selection.norm_panel_le (s : Selection N p) (V : ι → Finset G) (i : ι) (Y : G) :
    ‖s.panel V i Y‖ ≤ 1 := by
  by_cases hi : s.marked i
  · rw [s.panel_on V i hi]; exact norm_Panel_le ..
  · simp [s.panel_off V i hi]

/-- The marked-marked and marked-mean hypotheses use *literally* the orientations
and types of f109's `major_panel_form_shell` and `major_panel_mean_shell`. -/
theorem Selection.fits (s : Selection N p) (V : ι → Finset G) {F : ι → ι → ℂ} {z : ι → ℂ} {δ η : ℝ}
    (onF : ∀ i j (hi : s.marked i) (hj : s.marked j),
      ‖F i j - panelEntry (s.pick i hi).split (s.pick j hj).split (V i) (V j)‖ ≤ δ)
    (offF : ∀ i j, ¬s.marked i ∨ ¬s.marked j → ‖F i j‖ ≤ δ)
    (onZ : ∀ i (hi : s.marked i), ‖panelMean (s.pick i hi).split (V i) - z i‖ ≤ η)
    (offZ : ∀ i, ¬s.marked i → ‖z i‖ ≤ η) : Fits N F z (s.panel V) δ η := by
  constructor
  · intro i j
    by_cases hi : s.marked i
    · by_cases hj : s.marked j
      · rw [s.panel_on V i hi, s.panel_on V j hj]; exact onF i j hi hj
      · simpa [s.panel_off V j hj] using offF i j (Or.inr hj)
    · simpa [s.panel_off V i hi] using offF i j (Or.inl hi)
  · intro i
    by_cases hi : s.marked i
    · rw [s.panel_on V i hi, norm_sub_rev]; exact onZ i hi
    · simpa [s.panel_off V i hi] using offZ i hi

/-- A scalar or either end of a large native entry marks the atom. No symmetry
assumption on `F` is needed. -/
def Signal (F : ι → ι → ℂ) (z : ι → ℂ) (w : ℝ) (i : ι) : Prop :=
  w ≤ ‖z i‖ ∨ ∃ j, w ≤ ‖F i j‖ ∨ w ≤ ‖F j i‖

/-- If both terms are small, triangle inequality suffices; only high signal on
*either* side requires an actual comparison. -/
lemma sub_le_of_signal {x y : ℂ} {w ε : ℝ} (hε : 2*w ≤ ε)
    (h : w ≤ ‖x‖ ∨ w ≤ ‖y‖ → ‖x-y‖ ≤ ε) : ‖x-y‖ ≤ ε := by
  by_cases hxy : w ≤ ‖x‖ ∨ w ≤ ‖y‖
  · exact h hxy
  · obtain ⟨hx,hy⟩ := not_or.mp hxy
    exact (norm_sub_le ..).trans (by linarith [lt_of_not_ge hx, lt_of_not_ge hy])

/-- High-signal interface. The caller picks one admissible split for each mark
and proves the two conditional major comparisons, e.g. by near-carrier splits.
No comparison of small native and small free entries/means is assumed. -/
theorem Selection.fits_of_signal (s : Selection N p) (V : ι → Finset G)
    {F : ι → ι → ℂ} {z : ι → ℂ} {w δ η : ℝ} (hδ : 2*w ≤ δ) (hη : 2*w ≤ η)
    (mark : ∀ i, Signal F z w i → s.marked i)
    (onF : ∀ i j (hi : s.marked i) (hj : s.marked j),
      let g := panelEntry (s.pick i hi).split (s.pick j hj).split (V i) (V j)
      w ≤ ‖F i j‖ ∨ w ≤ ‖g‖ → ‖F i j - g‖ ≤ δ)
    (onZ : ∀ i (hi : s.marked i), let b := panelMean (s.pick i hi).split (V i)
      w ≤ ‖z i‖ ∨ w ≤ ‖b‖ → ‖b - z i‖ ≤ η) : Fits N F z (s.panel V) δ η := by
  apply s.fits V
  · intro i j hi hj; exact sub_le_of_signal hδ (onF i j hi hj)
  · intro i j hij
    have h : ¬w ≤ ‖F i j‖ := fun h => hij.elim (fun hi => hi (mark i (.inr ⟨j,.inl h⟩)))
      (fun hj => hj (mark j (.inr ⟨i,.inr h⟩)))
    linarith [lt_of_not_ge h, norm_nonneg (F i j)]
  · intro i hi; exact sub_le_of_signal hη (fun h => onZ i hi h.symm)
  · intro i hi
    have h : ¬w ≤ ‖z i‖ := fun h => hi (mark i (.inl h))
    linarith [lt_of_not_ge h, norm_nonneg (z i)]

/-- Precisely the f109 arithmetic input: a carrier piece and a *local* common
multiple for this comparison only. For a scalar comparison use `s = 1, B = 0`. -/
def Near (P N r s : ℕ) (A B x : ℝ) : Prop := ∃ (c D : ℕ) (E : ℝ),
  Nonempty (Piece c ((N:ℝ)^2) E x) ∧ r ∣ D ∧ s ∣ D ∧ c ∣ D ∧ 0 < D ∧ D < P ∧ 1+cost A B E ≤ P

lemma Near.of_piece {r s c : ℕ} {A B E x : ℝ} (C : Piece c ((N:ℝ)^2) E x)
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hsize : r*s*c < P) (hcost : 1+cost A B E ≤ P) :
    Near P N r s A B x := by
  obtain ⟨hD,hr',hs',hc',hprod⟩ := period_data hr hs hc
  exact ⟨c, period r s c, E, ⟨C⟩, hr', hs', hc', hD, hprod.trans_lt hsize, hcost⟩

/-- Shell version of the selection interface: it suffices to supply carrier
pieces for large native **or** free comparisons. The actual comparisons are
proved here by f109, including the prime-diagonal deletion in the entry error. -/
theorem Selection.fits_shell (s : Selection N p) {U : Finset G} {w : ℝ}
    (hP : 2 ≤ P) (hN : N = P^32) (hU : U.Nonempty) (hu : ∀ π ∈ U, InShell P π)
    (mark : ∀ i, Signal (fun i j => native P N U false (p i) (p j)) (fun i => muPair N (p i)) w i → s.marked i)
    (nearF : ∀ i j (hi : s.marked i) (hj : s.marked j), let L := s.pick i hi; let R := s.pick j hj
      w ≤ ‖native P N U false (p i) (p j)‖ ∨ w ≤ ‖panelEntry L.split R.split U U‖ →
        Near P N L.d R.d L.A R.A ((p i).t - (p j).t))
    (nearZ : ∀ i (hi : s.marked i), let L := s.pick i hi
      w ≤ ‖muPair N (p i)‖ ∨ w ≤ ‖panelMean L.split U‖ → Near P N L.d 1 L.A 0 (p i).t) :
    Fits N (fun i j => native P N U false (p i) (p j)) (fun i => muPair N (p i)) (s.panel (fun _ => U))
      (max (2*w) (1120/(P:ℝ)^29 + 25/U.card)) (max (2*w) (1120/(P:ℝ)^29)) := by
  apply s.fits_of_signal _ (le_max_left ..) (le_max_left ..) mark
  · intro i j hi hj _ sig
    obtain ⟨c,D,E,⟨C⟩,hl,hr,hc,hD,hDP,hcost⟩ := nearF i j hi hj sig
    exact (major_panel_form_shell (s.pick i hi).split (s.pick j hj).split C hl hr hc hD hP hN hDP hcost U hU hu).trans
      (le_max_right ..)
  · intro i hi _ sig
    obtain ⟨c,D,E,⟨C⟩,hl,_,hc,hD,hDP,hcost⟩ := nearZ i hi sig
    exact (major_panel_mean_shell (s.pick i hi).split C hl hc hD hP hN hDP hcost U hU hu).trans (le_max_right ..)

/-! ### Move from the pure untruncated matrix to the actual four-good law -/

lemma native_truncation_le {U : Finset G} (hU : P773KernelBounds.Shell P U) (hP : 0 < P)
    (hPN : P ≤ N) (x y : Param) :
    ‖native P N U true x y - native P N U false x y‖ ≤ 2880*((P:ℝ)/N) := by
  have hb (t h : ℝ) : P773KernelBounds.BoundedOnRoots N (chirp t h) 1 := fun _ _ => (P773Osc1D.norm_e _).le
  simpa only [native, mul_one] using P773KernelBounds.form_truncation_le hU hP hPN
    (hb x.t x.h) (hb x.u x.k) (hb y.t y.h) (hb y.u y.k)

/-- Uniform perturbation only changes the entry error, not the mean error. -/
theorem Fits.changeEntry {F F' : ι → ι → ℂ} {z : ι → ℂ} {B : ι → G → ℂ} {δ η r : ℝ}
    (H : Fits N F z B δ η) (h : ∀ i j, ‖F' i j - F i j‖ ≤ r) : Fits N F' z B (r+δ) η :=
  ⟨fun i j => (norm_sub_le_norm_sub_add_norm_sub _ (F i j) _).trans (add_le_add (h i j) (H.entry i j)), H.mean⟩

theorem Fits.truncate {U : Finset G} {B : ι → G → ℂ} {δ η : ℝ}
    (H : Fits N (fun i j => native P N U false (p i) (p j)) (fun i => muPair N (p i)) B δ η)
    (hU : P773KernelBounds.Shell P U) (hP : 0 < P) (hPN : P ≤ N) :
    Fits N (fun i j => native P N U true (p i) (p j)) (fun i => muPair N (p i)) B (2880*((P:ℝ)/N)+δ) η :=
  H.changeEntry (fun i j => native_truncation_le hU hP hPN (p i) (p j))

/-- Final bound for the actual `true` matrix. The truncation price is paid only once. -/
theorem Fits.weighted_true [Fintype ι] {U : Finset G} {B : ι → G → ℂ} {δ η : ℝ}
    (H : Fits N (fun i j => native P N U false (p i) (p j)) (fun i => muPair N (p i)) B δ η)
    (hU : P773KernelBounds.Shell P U) (hP : 0 < P) (hPN : P ≤ N) (a : ι → ℂ) :
    (1/25:ℝ)*‖weighted a (fun i => muPair N (p i))‖^2 -
      (δ+(18/25:ℝ)*η+2880*((P:ℝ)/N))*(l1 a)^2 ≤ (quad a (fun i j => native P N U true (p i) (p j))).re := by
  rw [show δ+(18/25:ℝ)*η+2880*((P:ℝ)/N) = 2880*((P:ℝ)/N)+δ+(18/25:ℝ)*η by ring]
  exact (H.truncate hU hP hPN).weighted_le (hP.trans_le hPN) (fun i => norm_muPair_le (hP.trans_le hPN) (p i)) a

/-- Expansion for the actual gated law, not just the free Gram model. -/
theorem law_true_eq_quad [Fintype ι] (P N : ℕ) (U : Finset G) (a : ι → ℂ) (T : ι → PFn) :
    law P N U true (fun v => ∑ i, a i * T i v) (fun v => ∑ i, a i * T i v) =
      quad a (fun i j => law P N U true (T i) (T j)) := by
  simp only [P773KernelBounds.law_true_eq_records]
  exact (quad_sample a _ _ _ (fun r i => T i (P773KernelBounds.point false r))
    (fun r i => T i (P773KernelBounds.point true r))).symm

/-- The finite superposition of the *cropped native* chirp tensors. -/
def synth [Fintype ι] (N : ℕ) (a : ι → ℂ) (p : ι → Param) : PFn :=
  fun v => ∑ i, a i * tensor N (chirp (p i).t (p i).h) (chirp (p i).u (p i).k) v

theorem Fits.law_true [Fintype ι] {U : Finset G} {B : ι → G → ℂ} {δ η : ℝ}
    (H : Fits N (fun i j => native P N U false (p i) (p j)) (fun i => muPair N (p i)) B δ η)
    (hU : P773KernelBounds.Shell P U) (hP : 0 < P) (hPN : P ≤ N) (a : ι → ℂ) :
    (1/25:ℝ)*‖weighted a (fun i => muPair N (p i))‖^2 -
      (δ+(18/25:ℝ)*η+2880*((P:ℝ)/N))*(l1 a)^2 ≤ (law P N U true (synth N a p) (synth N a p)).re := by
  unfold synth
  rw [law_true_eq_quad P N U a (fun i => tensor N (chirp (p i).t (p i).h) (chirp (p i).u (p i).k))]
  exact H.weighted_true hU hP hPN a

end
end P773AtomicGram
