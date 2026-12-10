import Submission.TokenCoarse
import Submission.TokenLex
import Submission.TokenLabels
import Submission.TokenScales
import Submission.TokenFlagSum
import Submission.TokenProduct

/-! # Leading moment data for the six-stage perturbation -/

noncomputable section
namespace TokenMoments
open TokenLabels Filter Set
open scoped BigOperators Topology

def low (l : Color) : Prop := l = 0 ∨ l = 3
instance (l : Color) : Decidable (low l) := by unfold low; infer_instance

def curv (k : ℝ) (l : Color) : ℝ := if low l then k else (1-k)/2

def corr (k D : ℝ) (l : Color) : ℝ := if low l then k*D/2 else 0

def height (k D : ℝ) (d : Token → Color → ℝ) (j : Token) (l : Color) : ℝ :=
  curv k l * (d j l)^2 - corr k D l

/-- After choosing the two scales and four flags per token, the leading moment
requirements of all labels are simultaneous strict inequalities. -/
structure Data where
  k : ℝ
  D : ℝ
  k_pos : 0 < k
  k_lt : k < 1
  D_pos : 0 < D
  d : Token → Color → ℝ
  sum_d : ∀ j, ∑ l, d j l = 0
  sum_h : ∀ j, ∑ l, height k D d j l = 0
  simple : ∀ j, d j 3 < d j 0
  sep : ∀ x y : Label, x ≠ y →
    TokenProduct.jet (assign y) (height k D d) - TokenProduct.jet (assign x) (height k D d) <
      (TokenProduct.jet (assign y) d - TokenProduct.jet (assign x) d)^2

lemma sum_corr (k D : ℝ) : ∑ l : Color, corr k D l = k*D := by
  simp (config := {decide := true}) [corr, low, Fin.sum_univ_six]

lemma Data.sum_energy (p : Data) (j : Token) :
    ∑ l, curv p.k l * (p.d j l)^2 = p.k * p.D := by
  simpa only [height, Finset.sum_sub_distrib, sum_corr, sub_eq_zero] using p.sum_h j

private abbrev Rank := Fin 4
private abbrev Slot := Token × Rank
private def rk (q : Slot) : ℕ := 4*q.1.val+q.2.val
private def B (j : Token) (k : Rank) : ℝ := TokenCoarse.flag 16 j k
private def w (q : Slot) : ℝ := B q.1 q.2
private def d (D t : ℝ) (j : Token) := TokenScales.delta D (B j) t
private def h (D t : ℝ) := height (t^2) D (d D t)
private def c (t : ℝ) (k : Rank) : ℝ := if k.val < 2 then (1-t^2)/2 else -((1-t^2)/2)

private def fine (x : Label) := ∑ q ∈ flag x, w q
private def fineH (t : ℝ) (x : Label) := ∑ q ∈ flag x, c t q.2 * (w q)^2
private def T (D t : ℝ) (x : Label) := ∑ j ∈ half x, TokenScales.low D (B j) t + t * fine x
private def H (D t : ℝ) (x : Label) :=
  ∑ j ∈ half x, (t^2 * (TokenScales.low D (B j) t)^2 - t^2*D/2) + t^2 * fineH t x
private def coarse (D : ℝ) (s : Finset Token) :=
  ∑ j ∈ s, Real.sqrt ((D - TokenCoarse.energy 16 j/2)/2)

private lemma rk_inj : Function.Injective rk := by
  rintro ⟨i,a⟩ ⟨j,b⟩ hij
  change 4*i.val+a.val=4*j.val+b.val at hij
  have ha := a.isLt
  have hb := b.isLt
  exact Prod.ext (Fin.ext (by change i.val=j.val; omega)) (Fin.ext (by change a.val=b.val; omega))

private lemma cap_eq (t : ℝ) (l : Color) : curv (t^2) l = TokenScales.kap t l := by
  fin_cases l <;> rfl

private lemma dsum (D t : ℝ) (j : Token) : ∑ l, d D t j l = 0 :=
  TokenScales.sum_delta _ _ _
private lemma hsum (D t : ℝ) (j : Token) (hj : 0 ≤ TokenScales.rad D (B j) t) :
    ∑ l, h D t j l = 0 := by
  simp only [h, height, cap_eq, Finset.sum_sub_distrib, d, TokenScales.sum_energy hj]
  simp (config := {decide := true}) [corr, low, Fin.sum_univ_six]

private lemma chart (D t : ℝ) (x : Label) (hr : ∀ j, 0 ≤ TokenScales.rad D (B j) t) :
    TokenProduct.jet (assign x) (d D t) = T D t x ∧
    TokenProduct.jet (assign x) (h D t) = H D t x := by
  have heq (v : Token → Color → ℝ) : TokenProduct.jet (assign x) v =
      TokenFlagSum.moment (assign x) v := by
    simp [TokenProduct.jet, TokenFlagSum.moment, TokenFlagSum.pre_eq_sum_Iio]
  rw [heq, heq]
  apply TokenFlagSum.moment_chart (assign x) (d D t) (h D t) (half x) (flag x) t w (c t)
  · intro j
    simp [half, pos, TokenFlagSum.positive, or_assoc]
  · intro q
    simp [flag, marked, TokenFlagSum.marked, or_assoc]
  · exact dsum D t
  · exact fun j ↦ hsum D t j (hr j)
  · intro j; rfl
  · intro j; rfl
  · intro j; rfl
  · intro j; rfl
  · intro j
    change (1-t^2)/2 * (t * B j 0)^2 - 0 = t^2 * ((1-t^2)/2 * (B j 0)^2)
    ring
  · intro j
    change (1-t^2)/2 * (t * B j 1)^2 - 0 = t^2 * ((1-t^2)/2 * (B j 1)^2)
    ring
  · intro j
    change (1-t^2)/2 * (-(t * B j 2))^2 - 0 = -(t^2 * (-((1-t^2)/2) * (B j 2)^2))
    ring
  · intro j
    change (1-t^2)/2 * (-(t * B j 3))^2 - 0 = -(t^2 * (-((1-t^2)/2) * (B j 3)^2))
    ring

attribute [local fun_prop] TokenScales.continuous_low

private lemma tlimit (D : ℝ) (x : Label) : Tendsto (fun t ↦ T D t x) (𝓝[>] 0)
    (𝓝 (coarse D (half x))) := by
  have hu : Continuous (fun t ↦ T D t x) := by
    unfold T
    fun_prop (disch := exact TokenScales.continuous_low _ _)
  have hf : T D 0 x = coarse D (half x) := by simp [T, coarse, TokenScales.E, B, TokenCoarse.energy]
  simpa only [hf] using (hu.continuousAt.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto

private lemma hlimit (D : ℝ) (x : Label) : Tendsto (fun t ↦ H D t x) (𝓝[>] 0) (𝓝 0) := by
  have hu : Continuous (fun t ↦ H D t x) := by
    unfold H fineH
    have hcont (i : Rank) : Continuous (fun t ↦ c t i) := by
      unfold c; split <;> fun_prop
    fun_prop (disch := first | exact TokenScales.continuous_low _ _ | exact hcont _)
  have hf : H D 0 x = 0 := by simp [H]
  simpa only [hf] using (hu.continuousAt.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto

private lemma fine_sep (x y : Label) (hxy : flag x ≠ flag y) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    |fineH t x - fineH t y| < (fine x - fine y)^2 := by
  apply TokenLex.subset_sq (flag x) (flag y) hxy rk rk_inj (R:=16) (by norm_num)
    (fun q ↦ c t q.2)
  intro q _
  have ht2 : t^2 < 1 := by nlinarith [mul_pos ht (sub_pos.mpr ht')]
  unfold c
  split <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg t]

/-- All leading data admitting the required exact circle lifts and the strict
second-order separation of the corresponding products. -/
theorem exists_data : Nonempty Data := by
  classical
  obtain ⟨D,hD,_,hE,hinj⟩ := TokenCoarse.flags_exists_D (R:=16) (N:=19) (by decide) 0
  have hr := TokenScales.finite_rad_pos D B (by
    intro j; change TokenCoarse.energy 16 j < 2*D; linarith [hE j])
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y : Label, x ≠ y → (() = ()) →
      |H D t y - H D t x| < (T D t y - T D t x)^2 := by
    apply TokenScales.eventually_separated (fun _ : Label ↦ ()) half (coarse D) fine
      (T D) (H D) fineH (tlimit D) (hlimit D)
    · exact fun _ _ _ hne hcon ↦ hne (hinj hcon)
    intro x y hxy _ hhalf
    have hflag : flag y ≠ flag x := fun hf ↦ hxy (half_flag_injective hhalf hf.symm)
    filter_upwards [self_mem_nhdsWithin (α := ℝ) (a := 0) (s := Ioi 0),
      nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with t h0 h1
    refine ⟨?_, ?_, fine_sep y x hflag h0 h1⟩
    · simp only [T, hhalf]; ring
    · simp only [H, hhalf]; ring
  have epos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have elt : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨t, h0,h1,hr,hs⟩ := (epos.and (elt.and (hr.and hs))).exists
  refine ⟨{ k := t^2, D := D, k_pos := sq_pos_of_pos h0, k_lt := ?_, D_pos := hD, d := d D t,
            sum_d := dsum D t, sum_h := fun j ↦ hsum D t j (hr j).le,
            simple := fun j ↦ TokenScales.low'_lt_low (hr j), sep := ?_ }⟩
  · nlinarith [mul_pos h0 (sub_pos.mpr h1)]
  · intro x y hxy
    obtain ⟨Tx,Hx⟩ := chart D t x fun j ↦ (hr j).le
    obtain ⟨Ty,Hy⟩ := chart D t y fun j ↦ (hr j).le
    change TokenProduct.jet (assign y) (h D t) - TokenProduct.jet (assign x) (h D t) < _
    rw [Hx,Hy,Tx,Ty]
    exact (le_abs_self _).trans_lt (hs x y hxy rfl)

end TokenMoments
