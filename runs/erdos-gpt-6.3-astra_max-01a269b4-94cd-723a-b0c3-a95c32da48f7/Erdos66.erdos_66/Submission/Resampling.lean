import Submission.Sparsity
import Submission.Trees

/-! Resampling the current block cannot change the earlier blocks. -/
namespace Erdos66.Book
open Finset Real

variable {B : Book} {a b : ℕ} {τ σ : Table}

lemma earlier_digit (hab : a < b) (he : ∀ i ∉ B.nodes b, τ i = σ i) (i : ℕ) (x : ℤ) :
    B.digit τ a i x = B.digit σ a i x := by
  have hn : B.node a i x ∉ B.nodes b := by
    intro hm
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hm
    obtain ⟨v, _, hv⟩ := mem_image.mp hj
    exact hab.ne' (congrArg Prod.fst hv)
  rw [digit, digit, shiftAt, shiftAt, he _ hn]

lemma earlier_eligible (hab : a < b) (he : ∀ i ∉ B.nodes b, τ i = σ i) (x : ℤ) :
    B.eligible τ a x ↔ B.eligible σ a x := by
  simp only [eligible, passes, earlier_digit hab he]

lemma earlier_shift (hab : a < b) (he : ∀ i ∉ B.nodes b, τ i = σ i)
    (u : Table) (ω : Key → Bool) : B.chosen τ u ω a = B.chosen σ u ω a := by
  ext x
  have ht : B.tags τ u a x = B.tags σ u a x := by
    funext i
    simp only [tags, tag, earlier_digit hab he]
  simp only [mem_chosen, earlier_eligible hab he, key, ht]

lemma earlier_coin {ω ω' : Key → Bool} (hab : a < b) (he : ∀ i ∉ B.vertices b, ω i = ω' i)
    (τ u : Table) : B.chosen τ u ω a = B.chosen τ u ω' a := by
  classical
  have hn (x : ℤ) : B.key τ u a x ∉ B.vertices b := by
    intro hm
    obtain ⟨v, _, hv⟩ := mem_image.mp hm
    exact hab.ne' (congrArg Key.level hv)
  ext x
  rw [mem_chosen, mem_chosen, he _ (hn x)]

lemma pool_congr {A A' : ℕ → Finset ℤ} (he : ∀ a < b, A a = A' a) (q : Params)
    (b₀ : ℕ) (n : ℤ) : pool A q b₀ b n = pool A' q b₀ b n := by
  ext y
  simp only [pool, mem_filter]
  refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_right fun ha ↦ ?_
  rw [he a (mem_farSet_lt ha)]

/-- Translate a bound on the cost of the next path into an exponential tail
strong enough to take crude union bounds in block `b`. -/
theorem tree_decay {μ : Law Table} {s : Finset ℤ} {t : ℕ} {A H r : ℝ}
    (hμ : μ.Indep (B.nodes b) B.shifts) (hs : B.StepOK b s t A)
    (ha : 0 ≤ A) (hh : 0 < H) (ht : 2*t ≤ H) (hr : 12 ≤ t*r)
    (h : 2*A ≤ exp (-(r*b)) * H) :
    μ.prob (fun τ ↦ H ≤ ((B.survivors τ b s).card : ℝ)) ≤ exp (-(12*b:ℝ)) := by
  refine (tree_tail hμ ha hh ht hs).trans ?_
  refine (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hh).mpr h) _).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  linear_combination (b:ℝ) * hr

end Erdos66.Book
