import Submission.ConstructionCore

/-!
# Labels on a two-jump cycle

For coprime positive parameters, the chosen successor's orbit closes after `N`
steps and contains every state, by modular injectivity and Bézout's identity.
No finiteness assumption on the state type is needed. Counting backward steps
reduces constancy on residue fibers to `cycle_residue_label` from
`ConstructionCore`.
-/

namespace Erdos1Construction

/-- If a successor changes `X` by either `T` or `T - N`, and preserves `F` on
steps of size `T`, then `F` is constant on each residue class of `X` modulo `T`.
The state type need not be assumed finite or nonempty. -/
theorem two_jump_labels {S α : Type*}
    (N T : ℕ) (X : S → ℤ) (F : S → α)
    (hN : 0 < N) (hT : 0 < T)
    (hcop : IsCoprime (T : ℤ) (N : ℤ))
    (hmod : ∀ u v, (N : ℤ) ∣ X u - X v → u = v)
    (hsucc : ∀ u, ∃ v,
      (X v = X u + T ∨ X v = X u + T - N) ∧
      (X v = X u + T → F v = F u)) :
    ∀ u v, (T : ℤ) ∣ X u - X v → F u = F v := by
  classical
  let step : S → S := fun u => Classical.choose (hsucc u)
  have hstep (u : S) :
      (X (step u) = X u + T ∨ X (step u) = X u + T - N) ∧
      (X (step u) = X u + T → F (step u) = F u) :=
    Classical.choose_spec (hsucc u)
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  intro u v hres
  let orbit : ℕ → S := fun i => step^[i] v
  have horbit_zero : orbit 0 = v := rfl
  have horbit_succ (i : ℕ) : orbit (i + 1) = step (orbit i) :=
    Function.iterate_succ_apply' step i v
  have horbit_step (i : ℕ) :
      (X (orbit (i + 1)) = X (orbit i) + T ∨
        X (orbit (i + 1)) = X (orbit i) + T - N) ∧
      (X (orbit (i + 1)) = X (orbit i) + T →
        F (orbit (i + 1)) = F (orbit i)) := by
    simpa only [horbit_succ] using hstep (orbit i)

  -- The counter increases by one precisely on a backward step.
  let b : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j,
    if X (orbit (i + 1)) = X (orbit i) + T then 0 else 1
  have hb_zero : b 0 = 0 := by simp [b]
  have hb_succ (i : ℕ) : b (i + 1) = b i +
      if X (orbit (i + 1)) = X (orbit i) + T then 0 else 1 := by
    simp only [b, Finset.sum_range_succ]
  have hcount (i : ℕ) :
      (X (orbit (i + 1)) = X (orbit i) + T ∧ b (i + 1) = b i) ∨
      (X (orbit (i + 1)) = X (orbit i) + T - N ∧ b (i + 1) = b i + 1) := by
    by_cases hf : X (orbit (i + 1)) = X (orbit i) + T
    · exact Or.inl ⟨hf, by rw [hb_succ, if_pos hf, Nat.add_zero]⟩
    · exact Or.inr ⟨(horbit_step i).1.resolve_left hf,
        by rw [hb_succ, if_neg hf]⟩
  have hb : Monotone b := by
    apply monotone_nat_of_le_succ
    intro i
    rcases hcount i with ⟨_, hi⟩ | ⟨_, hi⟩ <;> omega
  have hlabels : ∀ i, b (i + 1) = b i →
      F (orbit (i + 1)) = F (orbit i) := by
    intro i hi
    rcases hcount i with ⟨hf, _⟩ | ⟨_, hb'⟩
    · exact (horbit_step i).2 hf
    · omega
  have hX (j : ℕ) :
      X (orbit j) - X (orbit 0) = (j : ℤ) * T - (b j : ℤ) * N := by
    induction j with
    | zero => simp only [hb_zero, Nat.cast_zero, zero_mul, sub_self]
    | succ j ih =>
        rcases hcount j with ⟨hx, hj⟩ | ⟨hx, hj⟩ <;>
          simp only [hx, hj, Nat.cast_add, Nat.cast_one] <;>
          linear_combination ih

  -- After N steps the coordinate returns modulo N, hence the state returns.
  have hclosed : orbit N = orbit 0 := by
    apply hmod
    rw [hX N]
    exact ⟨(T : ℤ) - b N, by ring⟩
  have hb_N : b N = T := by
    have hx := hX N
    rw [hclosed, sub_self] at hx
    have heq : (N : ℤ) * (b N : ℤ) = (N : ℤ) * T := by
      linear_combination hx
    exact_mod_cast mul_left_cancel₀ (ne_of_gt hNz) heq

  -- Bézout gives a representative j < N for every coordinate difference.
  have hcover : ∀ w : S, ∃ j : ℕ, j < N ∧ orbit j = w := by
    intro w
    rcases hcop with ⟨a, c, hac⟩
    let d : ℤ := X w - X (orbit 0)
    let j : ℕ := (a * d % (N : ℤ)).toNat
    have hr_nonneg : 0 ≤ a * d % (N : ℤ) :=
      Int.emod_nonneg _ (ne_of_gt hNz)
    have hj_cast : (j : ℤ) = a * d % (N : ℤ) :=
      Int.toNat_of_nonneg hr_nonneg
    have hj_lt : j < N :=
      (Int.toNat_lt hr_nonneg).2 (Int.emod_lt_of_pos _ hNz)
    have hdiv : (N : ℤ) ∣ d - (j : ℤ) * T := by
      refine ⟨(a * d / (N : ℤ)) * T + c * d, ?_⟩
      rw [hj_cast]
      linear_combination -d * hac -
        (T : ℤ) * (Int.emod_add_ediv_mul (a * d) (N : ℤ))
    rcases hdiv with ⟨q, hq⟩
    refine ⟨j, hj_lt, hmod _ _ ?_⟩
    refine ⟨-q - (b j : ℤ), ?_⟩
    change X w - X (orbit 0) - (j : ℤ) * T = (N : ℤ) * q at hq
    linear_combination hX j - hq

  obtain ⟨j, hj, hju⟩ := hcover u
  have hlabel : F (orbit j) = F (orbit 0) :=
    cycle_residue_label b (fun i => F (orbit i)) (fun i => X (orbit i))
      N T j hT hcop hb hb_zero hb_N (congrArg F hclosed) hlabels hj.le (hX j)
      (by simpa only [hju, horbit_zero] using hres)
  simpa only [hju, horbit_zero] using hlabel

end Erdos1Construction
