import FormalConjecturesUtil

/-! Splitting circuits of a transition system with a controlled cost. -/

open Finset Equiv Equiv.Perm
namespace Erdos184

variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- If the cost of switching the two transitions at `a` and `b` increases by at most one,
so does the sum of all transition costs. -/
private lemma cost_mul_swap (c : E → E → ℕ) (σ : Perm E) {a b : E} (h : a ≠ b)
    (hc : c a (σ b) + c b (σ a) ≤ c a (σ a) + c b (σ b) + 1) :
    ∑ e, c e ((σ * swap a b) e) ≤ (∑ e, c e (σ e)) + 1 := by
  classical
  let s : Finset E := {a, b}
  let f := fun e ↦ c e ((σ * swap a b) e)
  let g := fun e ↦ c e (σ e)
  change ∑ e, f e ≤ (∑ e, g e) + 1
  rw [← s.sum_add_sum_compl f, ← s.sum_add_sum_compl g]
  have hcompl : ∑ e ∈ sᶜ, f e = ∑ e ∈ sᶜ, g e := by
    apply sum_congr rfl
    intro e he
    simp only [s, mem_compl, mem_insert, mem_singleton, not_or] at he
    simp [f, g, swap_apply_of_ne_of_ne he.1 he.2]
  have hs : ∑ e ∈ s, f e ≤ (∑ e ∈ s, g e) + 1 := by
    simpa [s, Finset.sum_pair h, f, g] using hc
  omega

/-- Switching two entries of a matching increases the number of descents by at most one. -/
private lemma desc_exchange (x y u v : ℕ) :
    (if v < x then 1 else 0) + (if u < y then 1 else 0) ≤
     (if u < x then 1 else 0) + (if v < y then 1 else 0) + 1 := by
  split_ifs <;> omega

omit [DecidableEq E] in
/-- If all steps of `τ` stay in their old `σ`-cycle, the new cycles refine the old ones. -/
private lemma sameCycle_of_steps {σ τ : Perm E} (h : ∀ x, σ.SameCycle x (τ x))
    {x y : E} (hc : τ.SameCycle x y) : σ.SameCycle x y := by
  obtain ⟨n, rfl⟩ := hc.exists_nat_pow_eq
  clear hc
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih => exact (by simpa [pow_succ', mul_apply] using ih.trans (h ((τ ^ n) x)))

/-- More refined cycles can only increase the cycle count (when there are no fixed points). -/
private lemma card_cycleFactors_le_of_refines {σ τ : Perm E}
    (hτ : ∀ e, τ e ≠ e) (href : ∀ x y, τ.SameCycle x y → σ.SameCycle x y) :
    σ.cycleFactorsFinset.card ≤ τ.cycleFactorsFinset.card := by
  classical
  choose pt hpt using fun s : σ.cycleFactorsFinset ↦
    (mem_cycleFactorsFinset_iff.mp s.prop).1.nonempty_support
  let f (s : σ.cycleFactorsFinset) : τ.cycleFactorsFinset :=
    ⟨τ.cycleOf (pt s), cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hτ _))⟩
  have hf : Function.Injective f := by
    intro s t hst
    have he : τ.cycleOf (pt s) = τ.cycleOf (pt t) := congrArg Subtype.val hst
    have hsc := (sameCycle_iff_cycleOf_eq_of_mem_support
      (mem_support.mpr (hτ _)) (mem_support.mpr (hτ _))).2 he
    apply Subtype.ext
    rw [cycle_is_cycleOf (hpt s) s.prop, cycle_is_cycleOf (hpt t) t.prop]
    exact (href _ _ hsc).cycleOf_eq
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- The sign detects any possible equality in the monotonicity estimate. -/
private lemma cycleFactors_lt_mul_swap (σ : Perm E) {a b : E} (hab : a ≠ b)
    (hsame : σ.SameCycle a b) (hn : ∀ e, σ e ≠ e) (hn' : ∀ e, (σ * swap a b) e ≠ e) :
    σ.cycleFactorsFinset.card < (σ * swap a b).cycleFactorsFinset.card := by
  classical
  have hs : ∀ e, σ.SameCycle e ((σ * swap a b) e) := by
    intro e
    rw [mul_apply, sameCycle_apply_right]
    by_cases h : e = a
    · simpa [h] using hsame
    by_cases h' : e = b
    · simpa [h'] using hsame.symm
    · simp [swap_apply_of_ne_of_ne h h', SameCycle.rfl]
  have hle := card_cycleFactors_le_of_refines hn' fun _ _ ↦ sameCycle_of_steps hs
  apply lt_of_le_of_ne hle
  intro h
  have hsign (π : Perm E) (hnπ : ∀ e, π e ≠ e) :
      sign π = (-1 : ℤˣ) ^ (Fintype.card E + π.cycleFactorsFinset.card) := by
    have hsup : π.support = univ := eq_univ_of_forall (fun e ↦ mem_support.mpr (hnπ e))
    rw [sign_of_cycleType, sum_cycleType, hsup]
    simp [cycleType_def]
  have heq : sign σ = sign (σ * swap a b) := by
    rw [hsign _ hn, hsign _ hn', h]
  rw [Perm.sign_mul, sign_swap hab] at heq
  have himp : (1 : ℤˣ) = -1 := mul_left_cancel (a := sign σ) (by rw [mul_one]; exact heq)
  exact (by decide : (1 : ℤˣ) ≠ -1) himp

/-- Split closed transition-system circuits at repeated vertices. The cost hypothesis is the
exchange condition for the four directed edges incident at a split. -/
theorem split_to_simple_cost (tail head : E → V) (c : E → E → ℕ)
    (hdist : ∀ e, tail e ≠ head e)
    (hexch : ∀ a b u v, head a = tail u → head b = tail v → tail u = tail v →
      c a v + c b u ≤ c a u + c b v + 1)
    (σ : Perm E) (hσ : ∀ e, tail (σ e) = head e) :
    ∃ τ : Perm E, (∀ e, tail (τ e) = head e) ∧
      (∀ i j, τ.SameCycle i j → tail i = tail j → i = j) ∧
      (∑ e, c e (τ e)) + σ.cycleFactorsFinset.card ≤
        (∑ e, c e (σ e)) + τ.cycleFactorsFinset.card := by
  classical
  let cost (π : Perm E) := ∑ e, c e (π e)
  let count (π : Perm E) := π.cycleFactorsFinset.card
  let configs := univ.filter fun π : Perm E ↦
    (∀ e, tail (π e) = head e) ∧ cost π + count σ ≤ cost σ + count π
  have hmem (π : Perm E) : π ∈ configs ↔
      (∀ e, tail (π e) = head e) ∧ cost π + count σ ≤ cost σ + count π := by simp [configs]
  have hn : configs.Nonempty := ⟨σ, (hmem σ).2 ⟨hσ, le_rfl⟩⟩
  obtain ⟨τ, hc, hmax⟩ := exists_max_image configs count hn
  obtain ⟨hτ, hτcost⟩ := (hmem τ).1 hc
  refine ⟨τ, hτ, ?_, hτcost⟩
  intro i j hcij htij
  by_contra hne
  let a := τ.symm i
  let b := τ.symm j
  have ha : τ a = i := τ.apply_symm_apply i
  have hb : τ b = j := τ.apply_symm_apply j
  have hab : a ≠ b := τ.symm.injective.ne hne
  have hsc : τ.SameCycle a b := by simpa [a, b] using hcij
  have hsame : tail (τ a) = tail (τ b) := by rwa [ha, hb]
  let π := τ * swap a b
  have hπ : ∀ e, tail (π e) = head e := by
    intro e
    by_cases h : e = a
    · simpa [π, h, ← hτ a] using hsame.symm
    by_cases h' : e = b
    · simpa [π, h', ← hτ b] using hsame
    simpa [π, swap_apply_of_ne_of_ne h h'] using hτ e
  have hnonfixed (ρ : Perm E) (hρ : ∀ e, tail (ρ e) = head e) (e : E) : ρ e ≠ e := by
    intro he
    exact hdist e (by simpa only [he] using hρ e)
  have hlt : count τ < count π :=
    cycleFactors_lt_mul_swap τ hab hsc (hnonfixed τ hτ) (hnonfixed π hπ)
  have hcost : cost π ≤ cost τ + 1 := cost_mul_swap c τ hab
    (hexch a b (τ a) (τ b) (hτ a).symm (hτ b).symm hsame)
  exact (not_lt_of_ge (hmax π ((hmem π).2 ⟨hπ, by omega⟩))) hlt

/-- The descent-minus-factor-count budget can only decrease when splitting to vertex-simple
circuits.  Used with a lower bound for descents in each of the resulting circuits. -/
theorem split_to_simple (tail head : E → V) (rank : V → ℕ)
    (hdist : ∀ e, tail e ≠ head e) (σ : Perm E) (hσ : ∀ e, tail (σ e) = head e) :
    ∃ τ : Perm E, (∀ e, tail (τ e) = head e) ∧
      (∀ i j, τ.SameCycle i j → tail i = tail j → i = j) ∧
      (univ.filter (fun e ↦ rank (tail (τ (τ e))) < rank (tail e))).card +
        σ.cycleFactorsFinset.card ≤
      (univ.filter (fun e ↦ rank (tail (σ (σ e))) < rank (tail e))).card +
        τ.cycleFactorsFinset.card := by
  classical
  let c (e f : E) : ℕ := if rank (head f) < rank (tail e) then 1 else 0
  obtain ⟨τ, hτ, hc, hcost⟩ := split_to_simple_cost tail head c hdist
    (fun a b u v _ _ _ ↦ desc_exchange (rank (tail a)) (rank (tail b))
      (rank (head u)) (rank (head v))) σ hσ
  refine ⟨τ, hτ, hc, ?_⟩
  simpa only [c, sum_boole, Nat.cast_id, hτ, hσ] using hcost

/-- A transition system with a two-descent lower bound on simple circuits admits a
simple-circuit system bounded by the initial number of descents. -/
theorem split_to_simple_bound (tail head : E → V) (rank : V → ℕ)
    (hdist : ∀ e, tail e ≠ head e) (σ : Perm E) (hσ : ∀ e, tail (σ e) = head e)
    (hbound : ∀ τ : Perm E, (∀ e, tail (τ e) = head e) →
      (∀ i j, τ.SameCycle i j → tail i = tail j → i = j) →
      2 * τ.cycleFactorsFinset.card ≤
        (univ.filter (fun e ↦ rank (tail (τ (τ e))) < rank (tail e))).card) :
    ∃ τ : Perm E, (∀ e, tail (τ e) = head e) ∧
      (∀ i j, τ.SameCycle i j → tail i = tail j → i = j) ∧
      τ.cycleFactorsFinset.card ≤
        (univ.filter (fun e ↦ rank (tail (σ (σ e))) < rank (tail e))).card := by
  obtain ⟨τ, hτ, hi, hm⟩ := split_to_simple tail head rank hdist σ hσ
  exact ⟨τ, hτ, hi, by have := hbound τ hτ hi; omega⟩

end Erdos184

