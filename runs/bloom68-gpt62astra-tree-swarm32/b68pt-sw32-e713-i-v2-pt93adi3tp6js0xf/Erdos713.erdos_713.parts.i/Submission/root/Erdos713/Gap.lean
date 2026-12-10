import Submission.Erdos713.Candidate

/-! # Separating the candidate orders from the powers of two -/
namespace Erdos713.BoolNet
open Filter SimpleGraph
open scoped Classical

/-- A window strictly between the squares of successive powers of two. -/
lemma no_near2 {j : ℕ} {x : ℝ} (hx : 0 ≤ x) (hl : (17/10:ℝ) * ((2:ℝ)^j)^2 ≤ x)
    (hu : x ≤ (23/10:ℝ) * ((2:ℝ)^j)^2) : ¬Near2 (Real.sqrt x) (1/10) := by
  rintro ⟨d,ha,hb⟩
  by_cases h : d ≤ j
  · have h₁ : (2:ℝ)^d ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) h
    have h₂ : Real.sqrt x ≤ (11/10:ℝ)*2^j := by linarith
    have h₃ := sq_le_sq' ((neg_nonpos.mpr (show 0≤(11/10:ℝ)*2^j by positivity)).trans (Real.sqrt_nonneg _)) h₂
    rw [Real.sq_sqrt hx] at h₃
    nlinarith [show 0 < ((2:ℝ)^j)^2 by positivity]
  · have h₁ : (2:ℝ)^(j+1) ≤ (2:ℝ)^d := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at h₁
    have h₂ : (18/10:ℝ)*2^j ≤ Real.sqrt x := by linarith
    have h₃ := sq_le_sq' ((neg_nonpos.mpr (Real.sqrt_nonneg x)).trans (show 0 ≤ (18/10:ℝ)*2^j by positivity)) h₂
    rw [Real.sq_sqrt hx] at h₃
    nlinarith [show 0 < ((2:ℝ)^j)^2 by positivity]

/-- A proposed converse need only recover the graph order to ten percent. -/
lemma gap_at_orders {t j u : ℕ} (ht : 0 < t) {n : ℕ} (hn : n=2*t*(2^j)^2)
    (hu : (9/10:ℝ)*n ≤ (u:ℝ)*t) (hl : (u:ℝ)*t ≤ (11/10:ℝ)*n) :
    ¬Near2 (Real.sqrt (u:ℝ)) (1/10) := by
  subst n
  push_cast at hu hl
  apply no_near2 (j:=j) (Nat.cast_nonneg u)
  · apply le_of_mul_le_mul_right (a:= (t:ℝ)) _ (by exact_mod_cast ht)
    nlinarith [show 0 ≤ (t:ℝ)*((2:ℝ)^j)^2 by positivity]
  · apply le_of_mul_le_mul_right (a:= (t:ℝ)) _ (by exact_mod_cast ht)
    nlinarith [show 0 ≤ (t:ℝ)*((2:ℝ)^j)^2 by positivity]

lemma bad_orders_tendsto (t : ℕ) (ht : 0<t) :
    Tendsto (fun j : ℕ => 2*t*(2^j)^2) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun j : ℕ => 2^j) _
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))
  intro j
  calc 2^j ≤ (2^j)^2 := Nat.le_self_pow (by decide) _
       _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*t)

/-- Under a positive-power equivalence the hypothesized dense graphs also exist on all sufficiently
large members of the sequence of orders on the far side of the gap. -/
lemma dense_bad_order (h : AllPure) (k t N : ℕ) (ht : 0<t) (ε : ℝ) (hε : 0<ε) :
    ∃ j n : ℕ, N ≤ n ∧ n=2*t*(2^j)^2 ∧ ∃ G : SimpleGraph (Fin n),
      (test.graph k t).Free G ∧ (1-ε)*(n:ℝ)*Real.sqrt ((t:ℝ)*n)<2*(G.edgeFinset.card:ℝ) := by
  have hL := bad_orders_tendsto t ht
  obtain ⟨j,hN,hd⟩ := ((hL.eventually (eventually_ge_atTop N)).and
    (hL.eventually (req_dense h k t ht ε hε))).exists
  exact ⟨j,_,hN,rfl,hd⟩

end Erdos713.BoolNet
