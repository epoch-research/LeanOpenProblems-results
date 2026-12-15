import Submission.Sweep
import Submission.Aggregate
import Submission.Tune
import Submission.Probability

/-! Concentration for the families of pair graphs, conditional on both tables. -/
namespace Erdos66.Book
open Finset Real Filter

/-- Deleting the loops loses at most their total weight. -/
private lemma strip_bounds {s : Finset Key} {g : Key → Key → ℕ} {G : ℕ} {x : Key → ℝ}
    (hl : ∑ i ∈ s, g i i ≤ G) (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 1) :
    quadSum s s g x - quadSum s s (strip g) x ∈ Set.Icc 0 (G : ℝ) := by
  have diag : quadSum s s g x - quadSum s s (strip g) x =
      ∑ i ∈ s, (g i i : ℝ) * x i * x i := by
    unfold quadSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← sum_sub_distrib, sum_eq_single_of_mem i hi]
    · simp [strip]
    · intro j _ hji
      simp [strip, hji.symm]
  rw [diag]
  constructor
  · exact sum_nonneg fun i hi ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx i hi).1) (hx i hi).1
  calc
    _ ≤ ∑ i ∈ s, (g i i : ℝ) := by
      refine sum_le_sum fun i hi ↦ ?_
      obtain ⟨h0, h1⟩ := hx i hi
      rw [mul_assoc]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (mul_le_one₀ h1 h0 h1)
    _ ≤ G := by exact_mod_cast hl

/-- The failure of `Accurate` depends on the target only through the graph. -/
private def failure (B : Book) (q : Params) (b : ℕ) (g : Key → Key → ℕ) (ω : Key → Bool) : Prop :=
  ¬ |quadSum (B.verts q b) (B.verts q b) g (draw ω) -
    quadSum (B.verts q b) (B.verts q b) g B.prob| ≤ 2 * q.ε * b

/-- Use the loop-free tail with half the error budget. The two loop contributions
lie in the same interval of length `G`, eventually at most `ε*b`. -/
private lemma single_graph_tail (q : Params) {Z U lam : ℝ} {K W : ℕ}
    (h : TailSetup q.β q.ε Z U lam K W) :
    ∀ᶠ b : ℕ in atTop, ∀ (B : Book) (μ : Law (Key → Bool)) (g : Key → Key → ℕ),
      B.Sites q b → μ.Indep (B.verts q b) (Law.bern B.prob) →
      GraphOK b q.β W (B.verts q b) (B.verts q b) B.prob (strip g) →
      (∑ i ∈ B.verts q b, g i i ≤ q.G) → quadSum (B.verts q b) (B.verts q b) g B.prob ≤ U*b →
      μ.prob (failure B q b g) ≤ exp (-(Z*b)) := by
  have ht := Tendsto.const_mul_atTop q.he (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [graph_tail h, ht.eventually (eventually_ge_atTop (q.G : ℝ))] with b hb hG
  intro B μ g hs hi hg hl hm
  have hcap : exp (-(q.β*b)/3) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg q.hb.le (Nat.cast_nonneg _))) (by norm_num))
  obtain ⟨hp0, hp1⟩ := strip_bounds (x := B.prob) hl fun i hmem ↦
    ⟨(hs.bound i hmem).1, (hs.bound i hmem).2.trans hcap⟩
  refine (μ.prob_mono ?_).trans (hb μ _ _ _ hi hg (by simp [strip]) ((sub_nonneg.mp hp0).trans hm))
  intro ω hbad
  refine lt_of_not_ge fun hsmall ↦ hbad (abs_le.mpr ?_)
  obtain ⟨hx0, hx1⟩ := strip_bounds (x := draw ω) hl fun i _ ↦ by
    cases e : ω i <;> simp [draw, bit, e]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hsmall
  constructor <;> linarith only [hp0, hp1, hx0, hx1, hlo, hhi, hG]

open scoped Classical in
/-- Union bound over *distinct graphs*, since many targets can give the same test. -/
private lemma family_tail (q : Params) {C Z U lam : ℝ} {K W : ℕ}
    (h : TailSetup q.β q.ε Z U lam K W) (hc : C < Z) :
    ∀ᶠ b : ℕ in atTop, ∀ (B : Book) (τ u : Table) (μ : Law (Key → Bool)),
      B.Sites q b → B.WeightsOK q b → μ.Indep (B.verts q b) (Law.bern B.prob) →
      ∀ (p f : Option Bool) (I : Finset ℕ), I ⊆ neighborhood q b →
      (((targets b).image (B.graph τ u q p f I b)).card : ℝ) ≤ exp (C*b) →
      (∀ n ∈ targets b, Weight (B.graph τ u q p f I b n) W) →
      (∀ n, B.estimate τ u q p f I b n B.prob ≤ U*b) →
      μ.prob (fun ω ↦ ∃ n ∈ targets b, ¬ B.Accurate τ u ω q p f I b n) ≤ 1 / (b:ℝ)^3 := by
  filter_upwards [single_graph_tail q h, exp_error hc] with b htail herr
  intro B τ u μ hs hw hi p f I hI hcard hweight hmean
  let S := (targets b).image (B.graph τ u q p f I b)
  calc
    _ ≤ μ.prob (fun ω ↦ ∃ g ∈ S, failure B q b g ω) := by
      refine μ.prob_mono ?_
      rintro ω ⟨n, hn, hbad⟩
      exact ⟨_, mem_image_of_mem _ hn, hbad⟩
    _ ≤ ∑ g ∈ S, μ.prob (failure B q b g) := μ.prob_union_le S (failure B q b)
    _ ≤ ∑ _ ∈ S, exp (-(Z*b)) := by
      refine sum_le_sum fun g hg ↦ ?_
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hg
      exact htail B μ _ hs hi (hw.graph τ u p f I n hI W (hweight n hn))
        (hw.loops τ u p f I n hI) (hmean n)
    _ ≤ exp (C*b) * exp (-(Z*b)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (exp_pos _).le
    _ ≤ _ := herr

/-- Simultaneously prepare the four tail bounds before choosing the book and tables. -/
theorem test_ready (q : Params) (W : ℕ) (hW : 0 < W) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ b : ℕ in Filter.atTop, ∀ (B : Book) (τ u : Table) (μ : Law (Key → Bool)),
      B.Sites q b → B.WeightsOK q b → B.MeanOK q b A → B.Few q b → B.Thin τ u q b W →
      μ.Indep (B.verts q b) (Law.bern B.prob) → B.Tested τ u q b μ := by
  classical
  obtain ⟨_, _, hgood⟩ := q.mainTail
  obtain ⟨_, _, hbad⟩ := q.badTail
  obtain ⟨_, _, hmid⟩ := q.midTail
  obtain ⟨A, _, _, _, hout⟩ := Clock.small_setup q.β q.ε 5 q.hb q.he (by norm_num) (4*W)
    (by positivity)
  refine ⟨A, hout.u, ?_⟩
  have hnear : 50*q.β < 100*q.β := by linarith only [q.hb]
  have hfar : (2:ℝ) < 5 := by norm_num
  filter_upwards [family_tail q hgood hnear, family_tail q hbad hnear, family_tail q hmid hfar,
    family_tail q hout hfar, targets_le] with b good bad mid out hc
  intro B τ u μ hs hw hm hf ht hi
  have hsize (I : Finset ℕ) :
      (((targets b).image (B.graph τ u q none none I b)).card : ℝ) ≤ exp (2*b) :=
    (Nat.cast_le.mpr card_image_le).trans hc
  refine ⟨?_, ?_, ?_⟩
  · intro p f I hI
    cases f
    · exact good B τ u μ hs hw hi (some p) (some false) I hI.1 (hf τ u p false I hI)
        (fun n _ ↦ hw.good τ u (some p) I n hI) (fun n ↦ hm.good τ u (some p) I n hI)
    · exact bad B τ u μ hs hw hi (some p) (some true) I hI.1 (hf τ u p true I hI)
        (fun n _ ↦ hw.bad τ u (some p) I n hI) (fun n ↦ hm.bad τ u (some p) I n hI)
  · intro I hI
    exact mid B τ u μ hs hw hi none none I hI.1 (hsize I)
      (fun n _ ↦ hw.middle τ u I n hI) (fun n ↦ hm.middle τ u I n hI)
  · intro I hI
    exact out B τ u μ hs hw hi none none I hI.1 (hsize I)
      (fun n hn ↦ hw.outer τ u W I ht n hn hI) (fun n ↦ hm.outer τ u I n hI)

end Erdos66.Book
