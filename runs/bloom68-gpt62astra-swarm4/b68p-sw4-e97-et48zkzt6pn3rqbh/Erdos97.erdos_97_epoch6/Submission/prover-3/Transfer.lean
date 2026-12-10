import Submission.Core

/-!
# Cyclic state updates for the cubic construction

A word of spins is a polynomial in the companion endomorphism. This makes
the words commute and turns the closure hypothesis into the identity at a
full turn.
-/

namespace E97
noncomputable section

open Polynomial

/-- Advance one coordinate cyclically in `Fin 8`. -/
def step (s : State) (f : Fin 4) : State := Function.update s f (s f + 1)

private def D : Module.End ℂ Vect where
  toFun := shift
  map_add' := by
    intro v w
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [shift] <;> ring
  map_smul' := by
    intro c v
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [shift, smul_eq_mul] <;> ring

private lemma D_apply (v : Vect) : D v = shift v := rfl

/-- The companion endomorphism satisfies the defining cubic. -/
private lemma companion_relation : aeval D H = 0 := by
  simp only [H, map_add, map_mul, map_pow, aeval_X, aeval_C]
  apply LinearMap.ext
  intro v
  simp only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
    Module.algebraMap_end_apply, LinearMap.zero_apply, D_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [shift, smul_eq_mul] <;> ring

private def factor (u : ℂ) : Polynomial ℂ := 1 + C u * X

private lemma eval_factor (u : ℂ) (v : Vect) : aeval D (factor u) v = spin u v := by
  simp [factor, spin, D_apply]

private def word (u : Fin 8 → ℂ) (n : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range n, factor (u (Fin.ofNat 8 j))

private lemma word_succ (u : Fin 8 → ℂ) (n : ℕ) :
    word u (n + 1) = factor (u (Fin.ofNat 8 n)) * word u n := by
  unfold word
  rw [Finset.prod_range_succ, mul_comm]

private lemma pref_succ (u : Fin 8 → ℂ) (v : Vect) (n : ℕ) :
    pref u v (n + 1) = spin (u (Fin.ofNat 8 n)) (pref u v n) := rfl

/-- Polynomial evaluation recovers the spins in exactly the order used in `pref`. -/
private lemma eval_word (u : Fin 8 → ℂ) (v : Vect) (n : ℕ) :
    aeval D (word u n) v = pref u v n := by
  induction n with
  | zero => simp [word, pref]
  | succ n ih =>
    rw [word_succ, map_mul, Module.End.mul_apply, ih, eval_factor, pref_succ]

/-- Closure of a full word in the polynomial quotient gives the identity on all vectors. -/
private lemma full_word (u : Fin 8 → ℂ) (cl : H ∣ (∏ j : Fin 8, factor (u j)) - 1) :
    aeval D (word u 8) = 1 := by
  have hw : word u 8 = ∏ j : Fin 8, factor (u j) := by
    simpa only [word, Fin.ofNat_val_eq_self] using
      (Fin.prod_univ_eq_prod_range (fun j => factor (u (Fin.ofNat 8 j))) 8).symm
  obtain ⟨q, hq⟩ := cl
  have hz : aeval D (word u 8 - 1) = 0 := by
    rw [hw, hq, map_mul, companion_relation, zero_mul]
  simpa only [map_sub, map_one, sub_eq_zero] using hz

private lemma pref_next (u : Fin 8 → ℂ) (cl : H ∣ (∏ j : Fin 8, factor (u j)) - 1)
    (v : Vect) (k : Fin 8) :
    pref u v (k + 1).val = spin (u k) (pref u v k.val) := by
  have hs : pref u v (k.val + 1) = spin (u k) (pref u v k.val) := by
    rw [pref_succ, Fin.ofNat_val_eq_self]
  rw [← hs]
  change pref u v ((k.val + 1) % 8) = pref u v (k.val + 1)
  by_cases hk : k.val + 1 < 8
  · rw [Nat.mod_eq_of_lt hk]
  · have hk8 : k.val + 1 = 8 := by have := k.isLt; omega
    rw [hk8, Nat.mod_self]
    change v = pref u v 8
    rw [← eval_word, full_word u cl, Module.End.one_apply]

private lemma pref_spin (u : Fin 8 → ℂ) (c : ℂ) (v : Vect) (n : ℕ) :
    pref u (spin c v) n = spin c (pref u v n) := by
  simpa only [map_mul, Module.End.mul_apply, eval_word, eval_factor] using
    congrArg (fun p : Polynomial ℂ => aeval D p v) (mul_comm (word u n) (factor c))

/-- Advancing a state applies the selected spin, independently of the order of the four words. -/
theorem vec_step (U : Fin 4 → Fin 8 → ℂ)
    (cl : ∀ f, H ∣ (∏ j : Fin 8, (1 + C (U f j) * X)) - 1) (s : State) (f : Fin 4) :
    vec U (step s f) = spin (U f (s f)) (vec U s) := by
  have go (i : Fin 4) (v : Vect) : pref (U i) v (s i + 1).val =
      spin (U i (s i)) (pref (U i) v (s i).val) := pref_next (U i) (cl i) v (s i)
  fin_cases f <;> simp [vec, step, Function.update, go, pref_spin]

private lemma weight_spin (c : ℂ) (v : Vect) :
    weight (spin c v) - weight v = c * weight (shift v) := by
  simp [spin, weight, smul_eq_mul]
  ring

/-- The displacement at each site factors into the chosen symbol and a common state weight. -/
theorem site_step (U : Fin 4 → Fin 8 → ℂ)
    (cl : ∀ f, H ∣ (∏ j : Fin 8, (1 + C (U f j) * X)) - 1) :
    ∀ (s : State) (f : Fin 4),
      site U (step s f) - site U s = U f (s f) * weight (shift (vec U s)) := by
  intro s f
  simpa only [site, vec_step U cl] using weight_spin (U f (s f)) (vec U s)

end
end E97
