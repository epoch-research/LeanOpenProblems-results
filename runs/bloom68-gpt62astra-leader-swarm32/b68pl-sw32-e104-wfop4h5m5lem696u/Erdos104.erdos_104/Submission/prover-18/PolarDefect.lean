import Submission.SidonScores
import Submission.PolarScoreCells

/-! # The nontangent remainder of a genuine line/parabola split

Nontangents are counted in the whole parent. A positive quadratic population
among them would give either an unbounded, relatively dense single-position
submask or a scalar roster of bounded control multiplicity at positive density.
The loss bounds below choose the high cutoff first, independently of widths,
label types and marks. In particular, the high submask need not be large relative
to the ambient parent.
-/
noncomputable section
open scoped Classical
namespace Erdos104.PolarDefect
open Finset PolarScores ParabolicCells
variable {F I B C E : Type*} [Field F] [CharZero F]

private lemma cap_sub {S M : Finset E} (sub : S⊆M) {f : E→I} {g : E→B} {d : ℕ} (c : Cap M f g d) :
    Cap S f g d := fun i j ↦ (card_le_card (filter_subset_filter _ sub)).trans (c i j)

private lemma cap_rev {M : Finset E} {f : E→I} {g : E→B} {d : ℕ} (c : Cap M f g d) :
    Cap M g f d := fun i j ↦ by simpa only [and_comm] using c j i

private lemma width_sub {S M : Finset E} (sub : S⊆M) (a : E→I) (b : E→B) (c : E→C) :
    width S a b c ≤ width M a b c := max_le_max (card_le_card (image_subset_image sub))
      (max_le_max (card_le_card (image_subset_image sub)) (card_le_card (image_subset_image sub)))

private lemma width_rot (S : Finset E) (a : E→I) (b : E→B) (c : E→C) :
    width S b c a = width S a b c := by simp only [width,max_left_comm,max_comm]

/-- The packed positive-density alternative on any actual submask, preserving
both true marks and the original nominal control map `ξ`. -/
theorem alternatives (D : Scores F I B C E) (S : Finset E) (sub : S⊆D.M)
    {n d j : ℕ} (h : ℕ) (w : width D.M D.a D.b D.c ≤ n) (rich : n^2≤j*S.card)
    (ab : Cap D.M D.a D.b d) (cb : Cap D.M D.c D.b d) (ac : Cap D.M D.a D.c d) :
    ∃ U⊆S, (h^2<U.card ∧ (width U D.a D.b D.c)^2 ≤ peakDensity j d*U.card ∧
        ∃p:F×F, ∀e∈U,(D.x e,D.y e)=p) ∨
      (n^2≤8*j*U.card ∧ Nonempty (ScalarRoster U D.b D.c D.a D.ξ (testBound j d h))) := by
  let κ := 2/D.r^3
  let l (i : B) := Record.poly (D.h i) (κ*D.u i) 0
  let r (i : C) := Record.poly (D.k i) (-(κ*D.v i)) κ
  have hk : κ≠0 := div_ne_zero (by norm_num) (pow_ne_zero _ D.ne)
  have hits (e) (he : e∈S) : (l (D.b e)).value (D.ξ (D.a e))=D.y e ∧
      (r (D.c e)).value (D.ξ (D.a e))=D.y e ∧ l (D.b e) ≠ r (D.c e) := by
    rw [D.owns e (sub he)]
    refine ⟨?_,?_,by simp [l,r,hk.symm]⟩
    · rw [D.line e (sub he)]; dsimp [l,κ,Record.value]; ring
    · rw [D.quad e (sub he)]; dsimp [r,κ,Record.value]; ring
  obtain ⟨U,hU,H | H⟩ := roster_or_peak S D.b D.c D.a l r D.ξ D.y h
    ((width_rot S D.a D.b D.c) ▸ (width_sub sub D.a D.b D.c).trans w) rich
    (cap_sub sub (cap_rev cb)) (cap_sub sub (cap_rev ac)) (cap_sub sub (cap_rev ab))
    hits (fun _ _ ↦ ⟨trivial,trivial⟩)
  · obtain ⟨ht,hv,p,hp⟩ := H
    refine ⟨U,hU,Or.inl ⟨ht,?_,p,fun e he => ?_⟩⟩
    · simpa only [width_rot U D.a D.b D.c] using hv
    · rw [← D.owns e (sub (hU he))]; exact hp e he
  · exact ⟨U,hU,Or.inr H⟩

/-- Positive width threshold determined solely by the two source quotas. `tV q`
is the minimal required width bound for a fixed-position family; `tS T q`
is the threshold for the rational quota at control multiplicity `T`. -/
def threshold (j d : ℕ) (tV : ℕ→ℕ) (tS : ℕ→ℕ→ℕ) : ℕ :=
  tS (testBound j d (tV (peakDensity j d+1))) (8*j+1) + 1

/-- Uniform nontangent upper bound in ambient width `n`. At a single raw
`(x,y)` position, the transverse quota is invoked at an independent bound
`m = max (tV (peakDensity j d+1)) (width U)`, *not* at the larger parent width.
The scalar test has the smaller family and the original role labels. -/
theorem defect (D : Scores F I B C E) (d j : ℕ) (tV : ℕ→ℕ) (tS : ℕ→ℕ→ℕ)
    (pos : ∀ q U, U⊆D.M → (∀e∈U, ¬D.Tangent e) → (∃p:F×F, ∀e∈U,(D.x e,D.y e)=p) →
      ∀ m : ℕ, tV q ≤ m → width U D.a D.b D.c ≤ m → q*U.card ≤ m^2)
    (scal : ∀ T q U, U⊆D.M → Nonempty (ScalarRoster U D.b D.c D.a D.ξ T) →
      ∀ m : ℕ, tS T q ≤ m → width U D.a D.b D.c ≤ m → q*U.card ≤ m^2)
    (n : ℕ) (hn : threshold j d tV tS≤n) (w : width D.M D.a D.b D.c ≤ n)
    (ab : Cap D.M D.a D.b d) (cb : Cap D.M D.c D.b d) (ac : Cap D.M D.a D.c d) :
    j*(D.M.filter (fun e => ¬ D.Tangent e)).card ≤ n^2 := by
  let S := D.M.filter fun e => ¬ D.Tangent e
  let p := peakDensity j d
  let h := tV (p+1)
  let T := testBound j d h
  have hn' : tS T (8*j+1) < n := hn
  by_contra! H
  have hS : S⊆D.M := filter_subset ..
  obtain ⟨U,hU,⟨hu,hw,xy⟩ | ⟨den,R⟩⟩ := alternatives D S hS h w (le_of_lt H) ab cb ac
  · let u := width U D.a D.b D.c
    have Hq := pos (p+1) U (hU.trans hS) (fun e he => (mem_filter.mp (hU he)).2) xy
      (max h u) (le_max_left ..) (le_max_right ..)
    by_cases hle : h≤u
    · rw [max_eq_right hle] at Hq
      have hh : p*U.card < (p+1)*U.card := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.zero_lt_of_lt hu)
      exact hh.not_ge (Hq.trans hw)
    · rw [max_eq_left (Nat.le_of_not_ge hle)] at Hq
      exact hu.not_ge ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans Hq)
  · have Hq := scal T (8*j+1) U (hU.trans hS) R n hn'.le ((width_sub (hU.trans hS) ..).trans w)
    have hpos : U.card≠0 := by
      intro h0
      have hnpos := Nat.zero_lt_of_lt hn'
      exact (show 0 < n^2 by positivity).not_ge (by simpa only [h0,mul_zero] using den)
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pos_of_ne_zero hpos)).not_ge (Hq.trans den)

end Erdos104.PolarDefect
