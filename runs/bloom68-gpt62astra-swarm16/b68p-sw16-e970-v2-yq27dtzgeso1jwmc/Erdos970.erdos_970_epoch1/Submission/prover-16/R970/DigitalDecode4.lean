import Submission.R970.GridScales4
import Submission.R970.RankAgreement4
import Submission.R970.RadialFreeze4
import Submission.R970.Bilinear9

/-!
# Digital inverse on a genuine full prime rectangle

The decoder sees only a word of sampled short-prime vertices and their sampled
values, the frequency and one rank. The full true row data are supplied solely
to the coverage theorem; neither they nor the terminal modulus are arguments of
the dictionary. Its output is an integer word on primes usable as a congruence
slope in the terminal-point geometry.
-/

namespace Erdos970.DigitalDecode4

open Erdos970.Grid4 Erdos970.RadialFreeze4 Erdos970.DigitalCRT4 Finset Function Filter
open scoped BigOperators Classical

noncomputable section

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] (D : PrimeBox ι)

local instance rowPrime (r : D.R) : Fact (Nat.Prime r.val) := ⟨D.row_prime _ r.property⟩
local instance axisNZ (a : ι) (p : D.S a) : NeZero p.val := ⟨(D.axis_prime a _ p.property).ne_zero⟩
local instance axisNE (a : ι) : Nonempty ↥(D.S a) := (D.axis_ne a).to_subtype
local instance rowNE : Nonempty ↥D.R := D.row_ne.to_subtype

/-- Row prime and its nonzero test coefficient. -/
abbrev Tests := Σ r : ↥D.R, {c : ZMod r.val // c ≠ 0}

/-- On all or sampled vertices this test is independent of *every* CRT label. -/
def probe (t : Tests D) (x : D.Vertex) : ℂ :=
  ZMod.stdAddChar (t.2.val / ∏ a, ((x a).val : ZMod t.1.val))

/-- The true-axis trial at a point, with its short-axis digits given explicitly. -/
def atVertex (x : D.Vertex) (c : ∀ a, ZMod (x a).val) (k : ℤ) (r : D.R) (t : ZMod r.val) : ℂ :=
  (D.axes x).kernel (D.rowCoprime x r) c k t

omit [DecidableEq ι] in
/-- One bounded column regardless of the encoded digits. -/
@[simp] theorem norm_atVertex (x : D.Vertex) (c : ∀ a, ZMod (x a).val) (k : ℤ)
    (r : D.R) (t : ZMod r.val) : ‖atVertex D x c k r t‖ = 1 := Axes.norm_kernel ..

/-- All possible samples with independent residue labels, not just the chosen sample. -/
abbrev Word (n : ℕ) := DescriptionWord n (fun a ↦ ↥(D.S a)) (fun _ p ↦ ZMod p.val)

/-- Actual trial entries computable from the short word and one fictitious row digit. -/
def onWord {n : ℕ} (z : Word D n) (k : ℤ) (r : D.R) (t : ZMod r.val) (i : ι → Fin n) : ℂ :=
  atVertex D (fun a ↦ (z a (i a)).1) (fun a ↦ (z a (i a)).2) k r t

/-- List capacity, including its actual integer floor. -/
def rankCap (δ : ℝ) : ℕ := ⌊1 / ((δ / 8)^2 - δ^2/10000)⌋₊

/-- Deterministic decoder; in particular no dependent row label is supplied.
Outside the prime row cell the congruence slope may be padded by zero. -/
def decode {n : ℕ} (δ : ℝ) (k : ℤ) (code : Word D n × Fin (rankCap δ)) (q : ℕ) : ℤ :=
  if h : q ∈ D.R then ((rankPrediction (onWord D code.1 k) (δ / 8) code.2.val ⟨q,h⟩).val : ℤ) else 0

/-- The complete prediction dictionary (before seeing a biased terminal column). -/
def templates (n : ℕ) (δ : ℝ) (k : ℤ) : Finset (ℕ → ℤ) := descriptionDictionary (decode D (n := n) δ k)

/-- The true values on the sampled axes, encoded one at a time. -/
def record {n : ℕ} (c : (a : ι) → (p : D.S a) → ZMod p.val) (draw : ∀ a, Fin n → ↥(D.S a)) : Word D n :=
  fun a j ↦ ⟨draw a j, c a (draw a j)⟩

omit [DecidableEq ι] in
/-- Norm-one version convenient with `GridGuarantee.run`. -/
@[simp] theorem norm_probe (t : Tests D) (x : D.Vertex) : ‖probe D t x‖ = 1 := Circle.norm_coe _

/-- Simultaneous conditional input supplied by two complete short-prime axes, even
if the retained cells occupy a very sparse fraction of the residues modulo `r`. -/
theorem pair_probe (t : Tests D) {i j : ι} (hij : i ≠ j) (x : D.Vertex) :
    ‖𝔼 a : ↥(D.S i), 𝔼 b : ↥(D.S j), probe D t (update (update x i a) j b)‖ ≤
      Real.sqrt ((t.1.val : ℝ) / ((D.S i).card * ((D.S j).card : ℝ))) :=
  Erdos970.MesoBilinear.pair_mean_inv_cell D.S
    (fun i p hp ↦ ⟨(D.axis_prime i p hp).pos, D.below i p hp _ t.1.property⟩) t.2.property hij x

/-- Gram of distinct trial digits on the sampled word is a genuine grid probe. -/
theorem gram_on_record {n : ℕ} (c : (a : ι) → (p : D.S a) → ZMod p.val)
    (draw : ∀ a, Fin n → ↥(D.S a)) (k : ℤ) (r : D.R) (hk : (k : ZMod r.val) ≠ 0)
    (t w : ZMod r.val) (ht : t ≠ w) :
    (𝔼 i : ι → Fin n, onWord D (record D c draw) k r t i * star (onWord D (record D c draw) k r w i)) =
      gridAverage (probe D ⟨r, ⟨k * (t - w), mul_ne_zero hk (sub_ne_zero.mpr ht)⟩⟩) draw := by
  apply expect_congr rfl
  intro i _
  exact (D.axes (fun a ↦ draw a (i a))).kernel_mul_star _ _ k t w

/-- Summing over the true row digit labels over the *entire* prime row cell, while
retaining ALL axes as the observable's arguments. -/
def signal (c : (a : ι) → (p : D.S a) → ZMod p.val) (t : (r : D.R) → ZMod r.val)
    (k : ℤ) (x : D.Vertex) : ℂ :=
  𝔼 r : ↥D.R, atVertex D x (fun a ↦ c a (x a)) k r (t r)

/-- Coverage on the genuine finite spectrum. The offered code works on a dense
set of rows, with one rank in common. No conditional-approximation claim is
made for an arbitrary prescribed sample. -/
theorem exists_code_of_bias {n s : ℕ} [NeZero n] {A η δ : ℝ}
    (G : GridGuarantee.{u,0,0} s n A η (δ / 2) (δ^2 / 10000)) (hs : s ≤ Fintype.card ι)
    (hN : (Fintype.card (Tests D) : ℝ) ≤ A)
    (hη : ∀ r : D.R, ∀ i j : ι, i ≠ j → Real.sqrt ((r.val : ℝ) / ((D.S i).card * ((D.S j).card : ℝ))) ≤ η)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℤ) (hk : ∀ r : D.R, (k : ZMod r.val) ≠ 0)
    (c : (a : ι) → (p : D.S a) → ZMod p.val) (t : (r : D.R) → ZMod r.val)
    (hb : δ/2 ≤ ‖𝔼 x, signal D c t k x‖) :
    ∃ code : Word D n × Fin (rankCap δ), (δ^3 / 1000) * D.R.card ≤
      ((univ.filter fun r : D.R ↦ rankPrediction (onWord D code.1 k) (δ / 8) code.2.val r = t r).card : ℝ) := by
  obtain ⟨draw, hd, hdg⟩ := G.run hs hN (probe D) (signal D c t k)
    (fun i y ↦ (norm_probe D i y).le)
    (fun y ↦ (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun r _ ↦ (norm_atVertex ..).le))
    (fun q i j hij y ↦ (pair_probe D q hij y).trans (hη q.1 i j hij)) hb
  obtain ⟨j, hj⟩ := exists_agreeing_rank (onWord D (record D c draw) k) t hδ hδ₁
    (fun r u i ↦ (norm_atVertex D _ _ _ r u).le) (fun r u w huw ↦ by rw [gram_on_record D c draw k r (hk r) u w huw]; apply hd)
    (show δ / 4 ≤ ‖gridAverage (signal D c t k) draw‖ by linarith only [hb, hdg])
  refine ⟨⟨record D c draw, j⟩, ?_⟩
  rw [Fintype.card_coe] at hj
  apply hj.trans_eq
  congr 2
  ext r
  simp only [mem_filter, mem_univ, true_and]

/-- The geometric sample set, in the integer ModEq format of `Det14.Matches`.
It does not require compositeness/true-data conventions outside `R`. -/
def matchSet (R : Finset ℕ) (pre θ : ℕ → ℤ) (P : ℕ) (tp : ℤ) : Finset ℕ :=
  R.filter fun r ↦ pre r ≡ tp + P * θ r [ZMOD (r : ℤ)]

/-- Turning agreement of residue-valued digits in the row cell into congruences
for the single coded integer word (charges each *prime*, not each occurrence). -/
theorem card_agree_le_matches {n : ℕ} {δ : ℝ} (code : Word D n × Fin (rankCap δ)) (k : ℤ)
    (t : (r : D.R) → ZMod r.val) (pre : ℕ → ℤ) (P : ℕ) (tp : ℤ)
    (ht : ∀ r : D.R, (pre r.val : ZMod r.val) = tp + (P : ZMod r.val) * t r) :
    (univ.filter fun r : D.R ↦ rankPrediction (onWord D code.1 k) (δ/8) code.2.val r = t r).card ≤
      (matchSet D.R pre (decode D δ k code) P tp).card := by
  let S := univ.filter fun r : D.R ↦ rankPrediction (onWord D code.1 k) (δ/8) code.2.val r = t r
  have hsub : S.image Subtype.val ⊆ matchSet D.R pre (decode D δ k code) P tp := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
    have hr' : rankPrediction (onWord D code.1 k) (δ/8) code.2.val r = t r := (mem_filter.mp hr).2
    refine mem_filter.mpr ⟨r.property, (ZMod.intCast_eq_intCast_iff ..).mp ?_⟩
    simp only [decode, dif_pos r.property, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, hr', ht r]
  exact (card_image_of_injective S Subtype.val_injective).symm.le.trans (card_le_card hsub)

/-- The fixed prefix-adjusted physical label, as a bounded integer at each prime.
These `pre` values remain the same for all terminal columns at the given prefix. -/
def pre {v : ℕ} (rv : ZMod v) (label : (q : ℕ) → ZMod q) (p : ℕ) : ℤ :=
  (switchDigit v rv.val (label p)).val

/-- If the actual physical digital mean (with switched data at *all* primes)
is large, the terminal point densely matchSet a template independent of it. -/
theorem of_digital {n s : ℕ} [NeZero n] {A η δ : ℝ}
    (G : GridGuarantee.{u,0,0} s n A η (δ / 2) (δ^2 / 10000)) (hs : s ≤ Fintype.card ι)
    (hN : (Fintype.card (Tests D) : ℝ) ≤ A)
    (hη : ∀ r : D.R, ∀ i j : ι, i ≠ j → Real.sqrt ((r.val : ℝ) / ((D.S i).card * ((D.S j).card : ℝ))) ≤ η)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℤ) (hk : ∀ r : D.R, (k : ZMod r.val) ≠ 0)
    {v P : ℕ} (hP : ∀ r : D.R, P.Coprime r.val)
    (rv : ZMod v) (label : (q : ℕ) → ZMod q)
    (hb : δ/2 ≤ ‖D.digitalMean (P := P) rv label k‖) :
    ∃ θ ∈ templates D n δ k, (δ^3 / 1000) * D.R.card ≤
      ((matchSet D.R (pre rv label) θ P (pre rv label P)).card : ℝ) := by
  let tP := switchDigit v rv.val (label P)
  let c (a : ι) (p : D.S a) := switchedDigit v P rv.val tP.val (label p.val)
  let t (r : D.R) := switchedDigit v P rv.val tP.val (label r.val)
  obtain ⟨z, hz⟩ := exists_code_of_bias D G hs hN hη hδ hδ₁ k hk c t hb
  refine ⟨decode D δ k z, mem_image.mpr ⟨z, mem_univ _, rfl⟩, hz.trans ?_⟩
  apply Nat.cast_le.mpr (card_agree_le_matches D z k t (pre rv label) P (pre rv label P) ?_)
  intro r
  have h := switchDigit_spec (hP r) tP.val (switchDigit v rv.val (label r.val))
  simpa only [pre, tP, t, switchedDigit, Int.cast_natCast, ZMod.natCast_zmod_val] using h.symm

end
end Erdos970.DigitalDecode4
