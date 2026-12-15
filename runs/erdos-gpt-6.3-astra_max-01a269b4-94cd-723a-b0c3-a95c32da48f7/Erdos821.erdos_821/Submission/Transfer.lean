import Submission.Amplify
import Submission.Reach
import Submission.Vacuum
import Submission.Expand
import Submission.Gap

/-! Finite local transference by alternating powers. -/
noncomputable section
namespace E821.Band
open Finset
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Cost after amplifying to `j` hops and truncating expansions at order `w`.
`S` bounds the number of labels, `A` the individual arc weights. -/
def cost (L S A T c Y : ℝ) (R D j w : ℕ) : ℝ :=
  let H := 2*(R+j*D)+1
  (S*(2*j*D+1))^2 * T^2 * ((H:ℝ) * ((2*c)^j)^2 +
    S * (((S*D*A)^j)^2 * error L (4*j) Y H w))

lemma transfer (C : b.Coef ι) (D R r w Y : ℕ) (hY : 1 ≤ Y) (hm : ∀ p ∈ b.P, p ≤ Y)
    (S A T c F a : ℝ) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hs : Fintype.card (b.Labels ι) ≤ S)
    (hC : ∀ s z d, ‖C s z d‖ ≤ A)
    (hv : ∀ (θ : ℝ) (rev : Bool) (z : b.Labels ι),
      (∑ s, b.q.ms (b.walk C D θ (2^r) rev (b.vac z) s)) ≤ ((2*c)^(2^r))^2)
    (f g : b.Labels ι → ℤ → ℂ) (hf : b.sq R f ≤ F) (hg : b.sq R g ≤ F)
    (hbox : b.boxed R g) (ht : ∀ s t, ‖g s t‖ ≤ T)
    (hn : cost b.L S A T c Y R D (2^r) w ≤ (a^(2^r))^2 * F) :
    ‖b.test C D R f g‖ ≤ a*F := by
  apply b.amplify C D R r f g F a ha hf hg hbox
  intro rev
  apply le_trans _ hn
  let j : ℕ := 2^r
  let W := R+j*D
  let H := 2*W+1
  let E := error b.L (4*j) Y H w
  let M := (H:ℝ) * ((2*c)^j)^2 + S * (((S*D*A)^j)^2 * E)
  have hs0 : 0 ≤ S := (Nat.cast_nonneg _).trans hs
  have he : 0 ≤ E := by have := b.Lpos; unfold E error; positivity
  have hm0 : 0 ≤ M := by unfold M; positivity
  refine (b.reach C D W j rev g T M ht ?_).trans ?_
  · intro θ z
    let f := b.walk C D θ j rev (b.vac z)
    have h1 (s : b.Labels ι) :
        (∑ t ∈ Icc (-(W:ℤ)) W, ‖f s t‖^2) ≤ (H:ℝ) * b.q.ms (f s) + ((S*D*A)^j)^2 * E := by
      have h := b.walk_discrep C D j θ rev s z (-(W:ℤ)) H A E hA he hC
        (b.atom_bound _ _ _ _ hY hm _ (by positivity))
      rw [b.gap_real _ _ (fun x => ‖f s x‖^2)] at h
      rw [Int.Icc_eq_finset_map, show ((W:ℤ)+1 - -(W:ℤ)).toNat = H by dsimp [H]; omega,
        sum_map, add_comm, ← sub_le_iff_le_add]
      exact ((le_abs_self _).trans h).trans (by gcongr)
    refine (sum_le_sum (fun s _ => h1 s)).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hv θ rev z) (by positivity))
      (mul_le_mul_of_nonneg_right hs (by positivity))
  · change _ ≤ (S*(2*j*D+1))^2 * T^2 * M
    gcongr

/-- Graph estimate for integer tests, with prescribed average and supremum bounds. -/
theorem graph_bound (l m B h n d D R r w Y : ℕ) (t J K : ℝ)
    (hD : ∀ (s : b.Labels ι) (T I : Finset ι) (w : ℕ), w ∈ b.shifts B I s → b.move h T I s w < D)
    (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (hl : 0 < l) (hm : 0 < m) (hc : l + m ≤ Fintype.card ι) (hd : l + m ≤ d) (hh : 0 < h)
    (hhB : h ≤ B) (hok : b.RangeOK B n d) (hY : 1 ≤ Y) (hp : ∀ p ∈ b.P, p ≤ Y)
    (S A T c F a : ℝ) (ha : 0 ≤ a) (hA : 2^m * ((B:ℝ)^40 + 1) ≤ A)
    (hs : (Y:ℝ)^(Fintype.card ι) ≤ S) (hc0 : 0 < c)
    (hc1 : residueBound b.L J K l m B n d (Fintype.card ι) ≤ c)
    (hJj : (1+1/J)^(2*2^r*(Fintype.card ι + 1)) ≤ 2)
    (f g : b.Labels ι → ℤ → ℂ) (hf : b.sq R f ≤ F) (hg : b.sq R g ≤ F)
    (hbox : b.boxed R g) (ht : ∀ s t, ‖g s t‖ ≤ T)
    (hn : cost b.L S A T c Y R D (2^r) w ≤ (a^(2^r))^2 * F) :
    ‖b.test (b.arc l m B h t) D R f g‖ ≤ a*F := by
  have hcard : Fintype.card (b.Labels ι) ≤ Y ^ (Fintype.card ι) := by
    change Fintype.card (ι → ↥b.P) ≤ _
    rw [Fintype.card_fun, Fintype.card_coe]
    apply Nat.pow_le_pow_left
    have hy : b.P ⊆ Icc 1 Y := fun p h => mem_Icc.mpr ⟨(b.prime p h).pos, hp p h⟩
    simpa using card_le_card hy
  exact b.transfer _ D R r w Y hY hp S A T c F a ha (le_trans (by positivity) hA)
    (le_trans (by exact_mod_cast hcard) hs) (fun s z a => (b.arc_bound _ _ _ _ _ s z a).trans hA)
    (fun θ rev z => b.vacuum_bound l m B h n d D θ t J K hD hJ hK hl hm hc hd hh hhB hok _ rev z c hc0 hc1 hJj)
    f g hf hg hbox ht hn
end E821.Band
