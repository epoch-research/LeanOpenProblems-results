import Submission.E713.ShadowAverage
import Submission.E713.ShadowStatic

/-! # Charging a witness chosen after seeing a fresh root

For any prior state subdistribution the square of the mean worst charge is
bounded by a static overlap term and a degree term. The maximizer may depend
on the fresh root. No pointwise bound on backwards transition counts is used.
-/
namespace E713.Shadow
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {r : ℝ}

structure Law (V : Type*) [Fintype V] (r : ℝ) where
  f : V → ℝ
  nn : ∀ x, 0 ≤ f x
  mass : av f ≤ 1
  cap : ∀ x, f x ≤ size V / r

def Law.test (μ : Law V r) (p : V → Prop) := av fun x ↦ μ.f x * bit (p x)
lemma Law.small (μ : Law V r) (s : Finset V) : μ.test (· ∈ s) ≤ s.card / r := by
  calc _ ≤ av (fun x ↦ size V / r * bit (x ∈ s)) := av_mono fun x ↦ mul_le_mul_of_nonneg_right (μ.cap x) (bit_nn _)
       _ = _ := by rw [av_cmul,av_mem]; field_simp [(size_pos V).ne']

def charge (G : SimpleGraph V) (μ : Law V r) (h w : V) := μ.test fun x ↦ G.Adj w h ∧ G.Adj w x

def worst (G : SimpleGraph V) (μ : Law V r) (h : V) : V := (exists_max_image univ (charge G μ h) univ_nonempty).choose
def score (G : SimpleGraph V) (μ : Law V r) (h : V) := charge G μ h (worst G μ h)
lemma le_score (μ : Law V r) (h w : V) : charge G μ h w ≤ score G μ h :=
  (exists_max_image univ (charge G μ h) univ_nonempty).choose_spec.2 w (mem_univ _)
lemma score_nn (μ : Law V r) (h : V) : 0 ≤ score G μ h := av_nn fun x ↦ mul_nonneg (μ.nn x) (bit_nn _)

private lemma square_exchange (f : V → ℝ) (e : V → V → ℝ) :
    av (fun h ↦ (av fun x ↦ f x * e h x)^2) =
    av (fun x ↦ f x * av (fun z ↦ f z * av (fun h ↦ e h x * e h z))) := by
  conv_lhs => arg 1; ext h; rw [sq,← av_prod_mul,av_prod]
  rw [av_swap]; apply av_congr; intro x; rw [av_swap,← av_cmul]; apply av_congr; intro z
  rw [← av_cmul,← av_cmul]; apply av_congr; intro h; ring

lemma score_bound (μ : Law V r) (hr : 0 < r) {B D T : ℝ} (hD : ∀ x, (G.degree x : ℝ) ≤ D)
    (hT : 0 ≤ T) (cap : ∀ x, ((overlaps G T x).card : ℝ) ≤ B) :
    av (score G μ) ≤ Real.sqrt (B/r + T*D/size V) := by
  let w := worst G μ
  let e (h x : V) := bit (G.Adj (w h) h ∧ G.Adj (w h) x)
  have d0 : 0 ≤ D := (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V))
  have b0 : 0 ≤ B := (Nat.cast_nonneg _).trans (cap (Classical.arbitrary V))
  have c0 : 0 ≤ T*D/size V := by positivity
  have he (x z : V) : av (fun h ↦ e h x * e h z) ≤ bit (z ∈ overlaps G T x) + T*D/size V := by
    by_cases hz : z ∈ overlaps G T x
    · simp only [bit,if_pos hz]; apply (av_bound (a := 1) _).trans (by linarith)
      intro h; exact mul_le_one₀ (bit_le _) (bit_nn _) (bit_le _)
    · let s := mates G x z
      have hl : (s.card : ℝ) ≤ T := (lt_of_not_ge fun hh ↦ hz (mem_filter.mpr ⟨mem_univ _,hh⟩)).le
      simp only [bit,if_neg hz,zero_add]
      calc
        _ ≤ av (fun h ↦ bit (h ∈ s.biUnion (fun w ↦ G.neighborFinset w))) := by
          apply av_mono; intro h; dsimp only [e]; rw [← bit_and]; apply bit_mono; rintro ⟨⟨hh,hx⟩,_,hz'⟩
          exact mem_biUnion.mpr ⟨w h,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hx.symm,(G.mem_neighborFinset ..).mpr hz'.symm⟩,(G.mem_neighborFinset ..).mpr hh⟩
        _ = _ := av_mem _
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (size_pos V).le
          calc
            _ ≤ ((∑ y ∈ s, (G.neighborFinset y).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
            _ ≤ ∑ _ ∈ s, D := by push_cast; apply sum_le_sum; intro y _; simpa using hD y
            _ = (s.card : ℝ)*D := by simp [nsmul_eq_mul]
            _ ≤ _ := by gcongr
  have h2 (x) : av (fun z ↦ μ.f z * av (fun h ↦ e h x * e h z)) ≤ B/r + T*D/size V := by
    calc _ ≤ av (fun z ↦ μ.f z * (bit (z ∈ overlaps G T x) + T*D/size V)) := av_mono fun z ↦ mul_le_mul_of_nonneg_left (he x z) (μ.nn _)
         _ = μ.test (· ∈ overlaps G T x) + av μ.f * (T*D/size V) := by simp only [mul_add,av_add,av_mul,Law.test]
         _ ≤ _ := add_le_add ((μ.small _).trans (by gcongr; apply cap)) (mul_le_of_le_one_left c0 μ.mass)
  apply Real.le_sqrt_of_sq_le
  apply (av_sq _).trans
  change av (fun h ↦ (av fun x ↦ μ.f x * e h x)^2) ≤ _
  rw [square_exchange]
  calc _ ≤ av (fun x ↦ μ.f x * (B/r + T*D/size V)) := av_mono fun x ↦ mul_le_mul_of_nonneg_left (h2 x) (μ.nn _)
       _ = _ := av_mul ..
       _ ≤ _ := mul_le_of_le_one_left (by positivity) μ.mass

end
end E713.Shadow
