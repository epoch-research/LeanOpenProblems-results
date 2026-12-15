import Submission.WindowRows
import Submission.WindowForm
import Submission.SlidingLimit
import Submission.Grouping
import Submission.TrimLoss
import Submission.DilationIdentity

/-!
# The unweighted shift transfer

We compare a correlation at shift `1` and length `X` to a prime average of
correlations at shift `p` and length `pX`, **not** to an average of the
original correlation over different values of X.

After auxiliary dilation, an interval `(0,dX]` for `d = p r` is partitioned
into `d` blocks of length `X`. Each block in the slot `D ≤ d < 2D` uses
the graph with window length `4D`. Its mass, of order `D`, is balanced by
the row bound, of order `1/D`. No boundedness assumption on `d` independent
of the shift parameters is needed, since the estimates apply eventually in X
for *each fixed* choice of those parameters.
-/
noncomputable section
namespace ET.Transfer
open Pad Filter Real Finset

variable {P Q : Finset ℕ} {u : Cutoff} {J k : ℕ} {B δ : ℝ}

lemma vertex_periodic (Q : Finset ℕ) (j : ℕ) :
    Function.Periodic (vertexMass Q j) (period Q) := by
  intro x
  funext i
  exact (den_periodic Q).add_const (pos i) x

lemma weight_periodic (h : Ready P Q u J k B δ) (j l : ℕ) :
    Function.Periodic (weight Q u j l) (period Q) := by
  intro x
  funext i p t
  simp only [weight, Nat.add_right_comm x (period Q), post_periodic Q (x+pos i), h.per (x+pos i), h.per (x+pos t)]

lemma vertices_card (j : ℕ) : Fintype.card (Vertex j) = 8 * 2^j := by
  unfold Vertex
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, width]
  ring

lemma vertices_mean (h : Safe Q) (j : ℕ) :
    (avg (period Q) fun x ↦ ∑ i, vertexMass Q j x i) = 8 * (2:ℝ)^j := by
  have hm (i : Vertex j) : (avg (period Q) fun x ↦ vertexMass Q j x i) = 1 := by
    simp only [vertexMass, add_comm _ (pos i)]
    rw [avg_shift h.pos (den_periodic Q), avg_den h]
  simp only [avg_sum, hm, sum_const, nsmul_eq_mul, mul_one, card_univ, vertices_card]
  push_cast
  rfl

/-- Cost of one block after including the two boundary errors. -/
lemma block_bound (h : Ready P Q u J k B δ) (j : ℕ) (hj : j < J) (l : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (a : ℕ) (f g : ℕ → ℝ), OneBounded f → OneBounded g →
      |avg X (fun n ↦ grouped P Q u j l f g (a+n))| ≤ 200 * B * √(mass P) := by
  have hB := h.B_pos
  have hH := zero_lt_one.trans_le h.mass_ge
  have hcard : Fintype.card (Vertex j) ≤ 2^(2^k:ℕ) := (vertices_card j).le.trans (h.window j hj)
  have he : 0 < B * √(mass P) := by positivity
  have hμ (x : ℕ) (i : Vertex j) : 0 < vertexMass Q j x i := den_pos h.safe _
  have hw := Walk.estimate h.prime h.mass_ge h.k_pos h.label
    (by positivity : 0 < B/(2*2^j)) hcard h.safe.pos h.cop hμ (vertex_periodic Q j)
    (weight_periodic h j l) (window_rows h j l) (window_balance h j l) he
  filter_upwards [hw, sliding_limit h j l he] with X hwin hlim
  intro a f g hf hg
  have hb := hwin a (testL j f) (testR j g)
    (fun x i ↦ by unfold testL; split; exact hf _; simp)
    (fun x i ↦ by unfold testR; split; exact hg _; simp)
  simp only [window_form, vertices_mean h.safe] at hb
  have hcoef : 8*(2:ℝ)^j * (48 * (B / (2*2^j)) * √(mass P)) = 192 * B * √(mass P) := by
    field_simp
    ring
  rw [hcoef] at hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hlim a f g hf hg)
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [he, hb, h₁, h₂]

lemma trimmed_bound (h : Ready P Q u J k B δ) :
    ∀ᶠ X : ℕ in atTop, ∀ f g : ℕ → ℝ, OneBounded f → OneBounded g →
      |trimmed P Q u X f g| ≤ δ * mass P := by
  have hev : ∀ᶠ X : ℕ in atTop, ∀ j ∈ range J, ∀ l ∈ range (2*2^j),
      ∀ (a : ℕ) (f g : ℕ → ℝ), OneBounded f → OneBounded g →
        |avg X (fun n ↦ grouped P Q u j l f g (a+n))| ≤ 200 * B * √(mass P) :=
    (eventually_all_finset _).mpr fun j hj ↦ (eventually_all_finset _).mpr
      fun l _ ↦ block_bound h j (mem_range.mp hj) l
  filter_upwards [hev] with X hx
  intro f g hf hg
  rw [block_partition h]
  have hB := h.B_pos
  calc
    _ ≤ ∑ _j ∈ range J, 400 * B * √(mass P) := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj ↦ ?_)
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/2^j)]
      refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
        (sum_le_sum fun l hl ↦ hx j hj l hl (l*X) f g hf hg)) (by positivity)).trans_eq ?_
      rw [sum_const, nsmul_eq_mul, card_range]
      push_cast
      field_simp
      ring
    _ = 400 * J * B * √(mass P) := by rw [sum_const, nsmul_eq_mul, card_range]; ring
    _ ≤ 1000 * J * B * √(mass P) := by gcongr; norm_num
    _ ≤ δ * √(mass P) * √(mass P) := mul_le_mul_of_nonneg_right h.budget (by positivity)
    _ = _ := by rw [mul_assoc, mul_self_sqrt (zero_le_one.trans h.mass_ge)]

lemma unweighted (h : Ready P Q u J k B δ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ f g : ℕ → ℝ, OneBounded f → OneBounded g →
      Invariant P Q f → Invariant P Q g →
      |mass P * corr X f g 1 - ∑ p ∈ P, (1/(p:ℝ)) * corr (p*X) f g p| ≤ 6 * δ * mass P := by
  filter_upwards [eventually_gt_atTop (0:ℕ), trimmed_bound h, trim_loss h hd] with X hX ht hl
  intro f g hf hg hfi hgi
  rw [← dilation_identity h X hX hfi hgi]
  have h₁ := hl f g hf hg
  have h₂ := ht f g hf hg
  calc
    _ ≤ |full P Q X f g - trimmed P Q u X f g| + |trimmed P Q u X f g| := by
      simpa using abs_sub_le (full P Q X f g) (trimmed P Q u X f g) 0
    _ ≤ _ := by linarith only [h₁,h₂]

end ET.Transfer
