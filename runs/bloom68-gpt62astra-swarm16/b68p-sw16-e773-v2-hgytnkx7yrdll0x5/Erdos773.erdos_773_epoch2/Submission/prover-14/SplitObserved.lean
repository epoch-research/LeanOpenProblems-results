import Submission.SplitWords
import Submission.FlatDegenerate773

/-! # Canonical finite structured lower bound on the actual prime-pair frame

`AtomComparison` is the only analytic input: per-atom errors on the two
normalized tests, with the first lifted side indexed by `n` and the conjugate
side by `m`. The remainder of the argument is exact finite assembly. There is
no renormalization after the genuine mask and no global compactness hypothesis
on a finite Fourier sum. See `lower_pow` for the physical terminal form.
-/
namespace Erdos773.SplitObserved
open Finset SplitPSD SplitWords SplitPhase
open scoped ComplexConjugate
noncomputable section

/-- The canonical law, in `FrameForm.form` argument order. -/
abbrev Kernel (N : ℕ) (P : Finset ℕ) (S V : ℕ) : Clip.FourForm (Fin N) :=
  FrameForm.form N (FlatLaw.support P S V) (FlatLaw.weight P S V) FlatLaw.z

/-- The physical words, in physical order `f,g,g,f`, on one original row. -/
def observed {N : ℕ} (f g : Fin N → ℝ) (u : FlatLaw.Row) : ℝ :=
  DenseRoots.evenExt f (FlatLaw.z u 0) * DenseRoots.evenExt g (FlatLaw.z u 1) *
  DenseRoots.evenExt g (FlatLaw.z u 2) * DenseRoots.evenExt f (FlatLaw.z u 3)

def unmasked {N : ℕ} (P : Finset ℕ) (S V : ℕ) (f g : Fin N → ℝ) : ℝ :=
  ∑ u ∈ FlatLaw.support P S V, FlatLaw.weight P S V u * observed f g u

/-- Literal translation of the two short averages and two row-dependent long
averages to `FlatLaw.weight`, including rows on the short diagonal. -/
theorem poolPair_eq_weighted (P : Finset ℕ) (S V : ℕ) (F G : Side) :
    poolPair P S V F G = ∑ u ∈ FlatLaw.support P S V, (FlatLaw.weight P S V u : ℂ) *
      (F ((u.1.1:ℤ)*u.2.1) ((u.1.2:ℤ)*u.2.2) * conj (G ((u.1.2:ℤ)*u.2.1) ((u.1.1:ℤ)*u.2.2))) := by
  rw [poolPair, FlatLaw.sum_support]
  simp only [expect_eq_sum_div_card, rect, SplitMajor.boxMean_boxMean, SplitMajor.card_box]
  simp_rw [sum_div]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ sum_congr rfl fun t _ ↦ sum_congr rfl fun h _ ↦ ?_
  simp only [FlatLaw.weight]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

/-- `F(mt,nh)` reads slots `(0,2)` and `F(nt,mh)` reads `(3,1)`.
Both products are real at those particular endpoints, so the conjugation in
the true pair does not change its physical second factor. -/
theorem poolPair_observed {N K S V : ℕ} {f g : Fin N → ℝ} {F : Side} {P : Finset ℕ}
    (hF : Represents K f g F) (hbox : ∀ u ∈ FlatLaw.support P S V, ∀ i, |FlatLaw.z u i| ≤ (K:ℤ)) :
    poolPair P S V F F = (unmasked P S V f g : ℂ) := by
  rw [poolPair_eq_weighted,unmasked,Complex.ofReal_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [Complex.ofReal_mul]
  congr 1
  rw [hF _ _ (hbox u hu 0) (hbox u hu 2), hF _ _ (hbox u hu 3) (hbox u hu 1),
    Complex.conj_ofReal, ←Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  dsimp [observed,FlatLaw.z]; ring

/-- Removing nongenuine rows costs original coefficient mass, not the Fourier TV.
`FrameForm.genuine` allows a distinct zero; the word itself is zero there. -/
theorem removal {M L : ℕ} {P : Finset ℕ} (hL : 0 < L)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) {N : ℕ} (f g : Fin N → ℝ) {B : ℝ}
    (hf : ∀ x, |DenseRoots.evenExt f x| ≤ B) (hg : ∀ x, |DenseRoots.evenExt g x| ≤ B) :
    let S := (2*M)*(M*L)
    |Kernel N P S L f g f g - unmasked P S L f g| ≤ B^4 * (1/(P.card:ℝ)+16/L) := by
  let S := (2*M)*(M*L)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf 0)
  have bound (u : FlatLaw.Row) : ‖observed f g u‖ ≤ B^4 := by
    simp only [Real.norm_eq_abs,observed,abs_mul]
    calc
      _ ≤ B*B*B*B := by gcongr <;> first | apply hf | apply hg
      _ = _ := by ring
  have he := FlatDegenerate.norm_mask_error P S L FlatDegenerate.DistinctAbs (observed f g) (B^4)
    (fun u _ _ ↦ bound u)
  dsimp only
  rw [FrameForm.form_apply]
  apply le_trans _ (mul_le_mul_of_nonneg_left (FlatDegenerate.mass_not_distinctAbs_le hL hp) (by positivity : 0 ≤ B^4))
  exact he

/-- Raw atom comparisons. Dropped atoms may map to the zero `LiftSide`.
The *same* map is used for every instance of a given coefficient tuple. -/
abbrev AtomComparison (P : Finset ℕ) (S V : ℕ) (E : ℝ) : Prop :=
  ∃ H : Coeff → LiftSide,
    (∀ c d : Coeff, ‖poolPair P S V c.atom d.atom - relPair P S V (H c) (H d)‖ ≤ E) ∧
    (∀ p ∈ P, ∀ c : Coeff, ‖rect S V (H c p) - trueOne S V p c.atom‖ ≤ E)

/-- Error version of the signed Jensen bound. No smallness of either error is
required: if the linear error exceeds the main term, use just Gram positivity. -/
theorem mixture_lower_loss {ι : Type*} [Fintype ι] {P : Finset ℕ} (hP : P.Nonempty)
    (S V : ℕ) (w : ι → ℂ) (F : ι → Side) (H : ι → LiftSide) {E₁ E₄ q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hE₁ : 0 ≤ E₁)
    (h4 : ∀ i j, ‖poolPair P S V (F i) (F j) - relPair P S V (H i) (H j)‖ ≤ E₄)
    (h1 : ∀ p∈P, ∀ i, ‖rect S V (H i p) - trueOne S V p (F i)‖ ≤ E₁)
    (htrue : ∀ p∈P, q ≤ (trueOne S V p (mix w F)).re) :
    q^2 - 2*(mass w)*E₁ - (mass w)^2*E₄ ≤ (poolPair P S V (mix w F) (mix w F)).re := by
  have hz := mul_nonneg (show 0 ≤ mass w from sum_nonneg fun _ _ ↦ norm_nonneg _) hE₁
  by_cases h : mass w*E₁ ≤ q
  · have hpos := mixture_lower P hP S V w F H (sub_nonneg.mpr h) h4 h1
      (fun p hp ↦ by simpa only [sub_add_cancel] using htrue p hp)
    nlinarith only [hpos, mul_nonneg (sub_nonneg.mpr hq') hz, sq_nonneg (mass w*E₁)]
  · have hn := (sq_nonneg _).trans (relPair_psd P S V (mixLift w H))
    have herr := pair_mix_err P S V w w h4
    have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans herr)).1
    rw [Complex.sub_re] at hr
    nlinarith only [hr, hn, not_le.mp h, hz, mul_nonneg hq (sub_nonneg.mpr hq')]

/-- Finite lower bound before genuine removal. The two analytic errors pay
`2*R²*E` and `R⁴*E`; no restriction relating the approximation error and `A`.
The dyadic short pool need not be the entire interval or even consist of primes. -/
theorem unmasked_lower {M L : ℕ} {P : Finset ℕ} (hM : 0 < M) (hL : 0 < L) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, M ≤ p ∧ p ≤ 2*M) {A B E : ℝ} (hA : 1 ≤ A)
    (cmp : AtomComparison P (2*M*(M*L)) L E) (l m : Terminal.Model (M*L))
    (hl : Clip.coeffMass l ≤ B) (hm : Clip.coeffMass m ≤ B)
    (hs : (((M*L:ℕ):ℝ)/A)^2 ≤ Terminal.parityScore (Clip.synthesis l) (Clip.synthesis m)) :
    let N := M*L; let R := tv N B
    1/(625*A^4) - 2*R^2*E - R^4*E ≤ unmasked P (2*M*N) L (Clip.synthesis l) (Clip.synthesis m) := by
  let N := M*L
  let S := 2*M*N
  let R := tv N B
  obtain ⟨w,c,hmass,hF⟩ := exists_pair l m hl hm
  obtain ⟨H,h4,h1⟩ := cmp
  let c₀ : Coeff := ⟨0,0,0,0⟩
  have hE := (norm_nonneg _).trans (h4 c₀ c₀)
  have hA' : 0 < A := by linarith
  have hq : 1/(25*A^2) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith [one_le_pow₀ hA (n:=2)]
  have hmix := mixture_lower_loss hP S L w (fun i ↦ (c i).atom) (fun i ↦ H (c i))
    (q:=1/(25*A^2)) (by positivity) hq hE (fun i j ↦ h4 _ _) (fun p hp i ↦ h1 p hp _)
    (fun p h ↦ trueOne_lower hM hL (hp p h).1 (hp p h).2 hF hA' hs)
  have hbox (u : FlatLaw.Row) (hu : u ∈ FlatLaw.support P S L) (i : Fin 4) :
      |FlatLaw.z u i| ≤ (10*N:ℕ) := (FlatLaw.z_bound hM hp hu i).trans (by exact_mod_cast Nat.mul_le_mul_right N (by decide : 6 ≤ 10))
  rw [poolPair_observed hF hbox, Complex.ofReal_re] at hmix
  have heq : (1/(25*A^2))^2 = 1/(625*A^4) := by field_simp; ring
  rw [heq] at hmix
  have hR : mass w ≤ R^2 := hmass
  have hR' : (mass w)^2 ≤ R^4 := (pow_le_pow_left₀
    (show 0 ≤ mass w from sum_nonneg fun _ _ ↦ norm_nonneg _) hR 2).trans_eq (by ring)
  dsimp only
  change 1/(625*A^4) - 2*R^2*E - R^4*E ≤ _
  linarith only [hmix, mul_le_mul_of_nonneg_right hR hE, mul_le_mul_of_nonneg_right hR' hE]

/-- Matching finite scales `N=M*L`. The `B^4` cost uses the signed compact words. -/
theorem lower {M L : ℕ} {P : Finset ℕ} (hM : 0 < M) (hL : 0 < L) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, M ≤ p ∧ p ≤ 2*M) {A B E : ℝ} (hA : 1 ≤ A)
    (cmp : AtomComparison P (2*M*(M*L)) L E) (l m : Terminal.Model (M*L))
    (hl : Clip.coeffMass l ≤ B) (hm : Clip.coeffMass m ≤ B)
    (hs : (((M*L:ℕ):ℝ)/A)^2 ≤ Terminal.parityScore (Clip.synthesis l) (Clip.synthesis m)) :
    let N := M*L; let R := tv N B
    1/(625*A^4) - 2*R^2*E - R^4*E - B^4*(1/(P.card:ℝ)+16/L) ≤
      Kernel N P (2*M*N) L (Clip.synthesis l) (Clip.synthesis m) (Clip.synthesis l) (Clip.synthesis m) := by
  have hu := unmasked_lower hM hL hP hp hA cmp l m hl hm hs
  have hr := (abs_le.mp (removal hL (fun p h ↦ ⟨hM.trans_le (hp p h).1, (hp p h).2⟩)
    (Clip.synthesis l) (Clip.synthesis m) (fun x ↦ (abs_compact_le l x).trans hl)
    (fun x ↦ (abs_compact_le m x).trans hm))).1
  dsimp only at hu hr ⊢
  linarith only [hu, hr]

/-- The canonical `M^1000` terminal law. The principal term is stronger than
`1/(100000*A^4)`. No sequence, `Slow`, major selection, or inverse assumption. -/
theorem lower_pow {M : ℕ} {P : Finset ℕ} (hM : 2 ≤ M) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, M ≤ p ∧ p ≤ 2*M) {A B E : ℝ} (hA : 1 ≤ A)
    (cmp : AtomComparison P (2*M*M^1000) (M^999) E) (l m : Terminal.Model (M^1000))
    (hl : Clip.coeffMass l ≤ B) (hm : Clip.coeffMass m ≤ B)
    (hs : (((M^1000:ℕ):ℝ)/A)^2 ≤ Terminal.parityScore (Clip.synthesis l) (Clip.synthesis m)) :
    let N := M^1000; let L := M^999; let R := tv N B
    1/(625*A^4) - 2*R^2*E - R^4*E - B^4*(1/(P.card:ℝ)+16/L) ≤
      Kernel N P (2*M*N) L (Clip.synthesis l) (Clip.synthesis m) (Clip.synthesis l) (Clip.synthesis m) := by
  have h : 0 < M := lt_of_lt_of_le (by decide : 0 < 2) hM
  have e : M^1000 = M*(M^999) := by rw [show 1000 = 999+1 by rfl, pow_succ']
  revert l m
  rw [e] at cmp ⊢
  exact fun l m hl hm hs ↦ lower h (pow_pos h _) hP hp hA cmp l m hl hm hs

end
end Erdos773.SplitObserved
