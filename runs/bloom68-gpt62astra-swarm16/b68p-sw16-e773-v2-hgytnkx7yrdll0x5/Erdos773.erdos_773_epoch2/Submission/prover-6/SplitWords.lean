import Submission.SplitMixture
import Submission.ChirpWindow773
import Submission.SplitBoxParity773
import Submission.Interfaces

/-! # Actual terminal words in the split-phase dictionary

We multiply the `+` and `−` endpoint chirps, with **no conjugation inside the
pair**. Their coefficients are in positive turns. Only the cutoff is periodic:
all claims identifying the result with the compact word are local to the
observation box. `rect_parity` uses compact support after that identification.
-/

namespace Erdos773.SplitWords
open Finset ChirpWindow SplitPhase SplitPSD
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One chirp at `u+v` and one at `u-v`, using radians-to-turns on each mode. -/
def pairCoeff (s t : Chirp) : Coeff :=
  let a := s.A/(2*Real.pi); let b := t.A/(2*Real.pi)
  let x := s.B/(2*Real.pi); let y := t.B/(2*Real.pi)
  ⟨a+b, 2*(a-b), x+y, x-y⟩

theorem pair_eval (s t : Chirp) (u v : ℤ) :
    (s.coeff*t.coeff) * (pairCoeff s t).atom u v = s.eval (u+v) * t.eval (u-v) := by
  rw [Chirp.eval_turns, Chirp.eval_turns]
  have he : (pairCoeff s t).eval u v =
      (s.A/(2*Real.pi) * ((u+v : ℤ):ℝ)^2 + s.B/(2*Real.pi) * ((u+v : ℤ):ℝ)) +
      (t.A/(2*Real.pi) * ((u-v : ℤ):ℝ)^2 + t.B/(2*Real.pi) * ((u-v : ℤ):ℝ)) := by
    dsimp [pairCoeff,Coeff.eval]; push_cast; ring
  rw [Coeff.atom,he,AddChar.map_add_eq_mul,Circle.coe_mul]; ring

def pairWeight (g : ι → Chirp) (h : κ → Chirp) (i : ι × κ) : ℂ :=
  (g i.1).coeff * (h i.2).coeff

theorem mix_pairs (g : ι → Chirp) (h : κ → Chirp) (u v : ℤ) :
    mix (pairWeight g h) (fun i ↦ (pairCoeff (g i.1) (h i.2)).atom) u v =
      synth g (u+v) * synth h (u-v) := by
  simp only [mix, pairWeight, Fintype.sum_prod_type, pair_eval, synth, Fintype.sum_mul_sum]

theorem mass_pairs (g : ι → Chirp) (h : κ → Chirp) :
    mass (pairWeight g h) = variation g * variation h := by
  simp only [mass, pairWeight, Fintype.sum_prod_type, norm_mul, variation, Fintype.sum_mul_sum]

/-- A bound on the TV of one scalar extension with compact radius `10*N`. -/
def tv (N : ℕ) (B : ℝ) : ℝ := 10 * Real.log (20*(N:ℝ)+2) * B

theorem tv_nonneg {N : ℕ} {B : ℝ} (hB : 0 ≤ B) : 0 ≤ tv N B := by
  unfold tv
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N]))) hB

abbrev WordModes {N : ℕ} (l : Terminal.Model N) := Mode (Fin l.length) (10*N)

/-- Invoke the list extension on the *actual* dictionary and preserve its coefficient budget. -/
theorem exists_word {N : ℕ} (l : Terminal.Model N) {B : ℝ} (hl : Clip.coeffMass l ≤ B) :
    ∃ g : WordModes l → Chirp, variation g ≤ tv N B ∧
      (∀ x : ℤ, |x| ≤ (10*N:ℕ) → synth g x = (DenseRoots.evenExt (Clip.synthesis l) x : ℂ)) ∧
      ∀ x, (synth g x).im = 0 ∧ synth g (-x) = synth g x := by
  obtain ⟨g,hg,hbox,hsym⟩ := exists_list_extension (K:=10*N) (by omega : N ≤ 10*N)
    (D:=Clip.terminalAtoms N) (fun _ h ↦ h) l
  refine ⟨g, ?_, fun x hx ↦ hbox x (Bias.mem_box.mpr (abs_le.mp hx)), hsym⟩
  have h : ((period (10*N) : ℝ)+1) = 20*(N:ℝ)+2 := by push_cast [period]; ring
  rw [h] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N]))))

/-- A local statement about the two endpoints, not a periodicity claim about true words. -/
def Represents {N : ℕ} (K : ℕ) (f g : Fin N → ℝ) (F : Side) : Prop :=
  ∀ u v : ℤ, |u+v| ≤ (K:ℤ) → |u-v| ≤ (K:ℤ) →
    F u v = ((DenseRoots.evenExt f (u+v) * DenseRoots.evenExt g (u-v) : ℝ) : ℂ)

/-- The concrete indexing type counts repeated list positions, Fourier modes and cosine signs. -/
abbrev PairModes {N : ℕ} (l m : Terminal.Model N) := WordModes l × WordModes m

theorem exists_pair {N : ℕ} (l m : Terminal.Model N) {B : ℝ}
    (hl : Clip.coeffMass l ≤ B) (hm : Clip.coeffMass m ≤ B) :
    ∃ (w : PairModes l m → ℂ) (c : PairModes l m → Coeff),
      mass w ≤ (tv N B)^2 ∧ Represents (10*N) (Clip.synthesis l) (Clip.synthesis m)
        (mix w fun i ↦ (c i).atom) := by
  obtain ⟨g,hg,eg,_⟩ := exists_word l hl
  obtain ⟨h,hh,eh,_⟩ := exists_word m hm
  refine ⟨pairWeight g h, fun i ↦ pairCoeff (g i.1) (h i.2), ?_, ?_⟩
  · rw [mass_pairs, sq]
    have hn (s : WordModes l → Chirp) : 0 ≤ variation s := sum_nonneg fun _ _ ↦ norm_nonneg _
    exact mul_le_mul hg hh (sum_nonneg fun _ _ ↦ norm_nonneg _) ((hn g).trans hg)
  · intro u v hu hv
    rw [mix_pairs, eg _ hu, eh _ hv, Complex.ofReal_mul]

/-- The absolute bound on observed words uses the **original list** mass, with no logarithm. -/
theorem abs_compact_le {N : ℕ} (l : Terminal.Model N) (x : ℤ) :
    |DenseRoots.evenExt (Clip.synthesis l) x| ≤ Clip.coeffMass l := by
  rw [Clip.coeffMass_eq_fin_sum]
  unfold DenseRoots.evenExt
  split
  · rw [Clip.synthesis_eq_fin_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Clip.terminalAtoms_bounded _ (l.get j).2.property _)
  · simpa only [abs_zero] using sum_nonneg (s:=univ) (fun (j : Fin l.length) _ ↦ abs_nonneg (l.get j).1)

/-- Unnormalized parity identity with the terminal module's two signed residue sums. -/
theorem sum_parity {N U W : ℕ} (hU : N ≤ U) (hW : N ≤ W) (f g : Fin N → ℝ) :
    (∑ u ∈ SplitMajor.box U, ∑ v ∈ SplitMajor.box W,
      DenseRoots.evenExt f (u+v) * DenseRoots.evenExt g (u-v)) = Terminal.parityScore f g := by
  have off (a : Fin N → ℝ) (x : ℤ) (hx : x ∉ SplitMajor.box N) : DenseRoots.evenExt a x = 0 :=
    Bias.evenExt_off a hx
  exact (SplitBox.box_to_parity (Int.ofNat_le.mpr hU) (Int.ofNat_le.mpr hW)
    (DenseRoots.evenExt f) (DenseRoots.evenExt g) (off f) (off g)).trans
    (SplitBox.parity_products _ _ _ _)

/-- Inclusive one-side denominator; the hole at zero belongs to the word, not the measure. -/
def volume (U W : ℕ) : ℝ := (2*(U:ℝ)+1) * (2*(W:ℝ)+1)

theorem rect_parity {N U W K : ℕ} {f g : Fin N → ℝ} {F : Side}
    (hF : Represents K f g F) (hU : N ≤ U) (hW : N ≤ W) (hK : U+W ≤ K) :
    rect U W F = ((Terminal.parityScore f g / volume U W : ℝ) : ℂ) := by
  have eqsum : (∑ u ∈ SplitMajor.box U, ∑ v ∈ SplitMajor.box W, F u v) =
      (Terminal.parityScore f g : ℂ) := by
    rw [← sum_parity hU hW, Complex.ofReal_sum]; simp only [Complex.ofReal_sum]
    refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
    have hUV : (U:ℤ) + W ≤ K := by exact_mod_cast hK
    have he := (add_le_add (SplitMajor.mem_box_iff.mp hu) (SplitMajor.mem_box_iff.mp hv)).trans hUV
    exact hF u v ((abs_add_le ..).trans he) ((abs_sub ..).trans he)
  simp only [rect, SplitMajor.boxMean_boxMean, eqsum, SplitMajor.card_box,
    volume, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- All one-side integer radii in the flat law lie in `[N,2N]`, including the floors. -/
theorem one_ranges {M L p : ℕ} (hM : 0 < M) (hp : M ≤ p) (hp' : p ≤ 2*M) :
    let N := M*L; let U := (2*M*N)/p; let W := p*L
    (N ≤ U ∧ U ≤ 2*N) ∧ (N ≤ W ∧ W ≤ 2*N) := by
  dsimp only
  constructor
  · constructor
    · apply (Nat.le_div_iff_mul_le (hM.trans_le hp)).mpr
      simpa only [mul_comm] using Nat.mul_le_mul_left (M*L) hp'
    · apply Nat.div_le_of_le_mul
      calc 2*M*(M*L) = M*(2*(M*L)) := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ hp
  · exact ⟨Nat.mul_le_mul_right _ hp, (Nat.mul_le_mul_right L hp').trans_eq (by ring)⟩

theorem trueOne_parity {M L p : ℕ} {f g : Fin (M*L) → ℝ} {F : Side}
    (hM : 0 < M) (hp : M ≤ p) (hp' : p ≤ 2*M) (hF : Represents (10*(M*L)) f g F) :
    trueOne (2*M*(M*L)) L p F =
      ((Terminal.parityScore f g / volume (2*M*(M*L)/p) (p*L) : ℝ) : ℂ) := by
  obtain ⟨⟨hu,hu'⟩,hw,hw'⟩ := one_ranges (L:=L) hM hp hp'
  exact rect_parity hF hu hw (by omega)

/-- Uniform loss in the scalar normalization: each integer box has at most `5*N` points. -/
theorem trueOne_lower {M L p : ℕ} {f g : Fin (M*L) → ℝ} {F : Side} {A : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hp : M ≤ p) (hp' : p ≤ 2*M)
    (hF : Represents (10*(M*L)) f g F) (hA : 0 < A)
    (hscore : (((M*L:ℕ):ℝ)/A)^2 ≤ Terminal.parityScore f g) :
    1/(25*A^2) ≤ (trueOne (2*M*(M*L)) L p F).re := by
  let N := M*L
  let U := 2*M*N/p
  let W := p*L
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hM hL)
  obtain ⟨⟨_,hu⟩,_,hw⟩ := one_ranges (L:=L) hM hp hp'
  have hvol : volume U W ≤ (5*(N:ℝ))^2 := by
    have up (r : ℕ) (hr : r ≤ 2*N) : 2*(r:ℝ)+1 ≤ 5*N := by
      have hr' : (r:ℝ) ≤ 2*N := by exact_mod_cast hr
      linarith
    rw [volume,sq]; exact mul_le_mul (up U hu) (up W hw) (by positivity) (by positivity)
  have hn' : (N:ℝ) ≠ 0 := by linarith
  rw [trueOne_parity hM hp hp' hF, Complex.ofReal_re]
  calc
    _ = ((N:ℝ)/A)^2 / (5*N)^2 := by field_simp; norm_num
    _ ≤ _ := div_le_div₀ ((sq_nonneg _).trans hscore) hscore (by unfold volume; positivity) hvol

end
end Erdos773.SplitWords
