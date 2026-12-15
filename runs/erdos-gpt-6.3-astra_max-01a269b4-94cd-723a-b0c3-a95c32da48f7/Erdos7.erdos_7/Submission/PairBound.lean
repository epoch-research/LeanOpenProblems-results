import Submission.Prefix

/-!
# A second-moment obstruction to a covering

We price every ordered pair of exponent vectors. The price of a pair can be
positive only when the largest nonzero index of the two vectors is the same.
The proof removes the least index first. A pair surviving at a letter costs an
increase at that letter only if at least one member used the removed coordinate.
-/

namespace Erdos7.Pairs

open Finset Prefix

variable {I : Type} [LinearOrder I]

/-- A positive depth fixes at most the given fraction of a coordinate. -/
def mass (p k : ℕ) : ℚ := if k = 0 then 0 else 1 / (p : ℚ) ^ k

/-- The factor for an index strictly before the common last index. -/
def gain (p k l : ℕ) : ℚ :=
  if k = 0 ∧ l = 0 then 1 else 5/4 / (p : ℚ) ^ max k l

def stop (k : ℕ) : ℚ := if k = 0 then 1 else 0

variable (p : I → ℕ)

def factor (i j : I) (k l : ℕ) : ℚ :=
  if j < i then gain (p j) k l
  else if j = i then mass (p j) k * mass (p j) l else stop k * stop l

def fee (S : Finset I) (u v : I → ℕ) : ℚ :=
  25/16 * ∑ i ∈ S, ∏ j ∈ S, factor p i j (u j) (v j)

def single (S : Finset I) (i : I) (u : I → ℕ) : ℚ :=
  mass (p i) (u i) * ∏ j ∈ S, stop (u j)

lemma factor_nn (i j : I) (k l : ℕ) : 0 ≤ factor p i j k l := by
  unfold factor gain mass stop
  split_ifs <;> positivity

lemma fee_nn (S : Finset I) (u v : I → ℕ) : 0 ≤ fee p S u v :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ factor_nn _ _ _ _ _)

omit [LinearOrder I] in
lemma single_nn (S : Finset I) (i : I) (u : I → ℕ) : 0 ≤ single p S i u := by
  apply mul_nonneg
  · unfold mass; split <;> positivity
  · apply prod_nonneg; intro j _; unfold stop; split <;> positivity

lemma fee_step {S : Finset I} {i : I} (hi : ∀ j ∈ S, i < j) (u v : I → ℕ) :
    fee p (insert i S) u v =
      25/16 * (single p S i u * single p S i v) + gain (p i) (u i) (v i) * fee p S u v := by
  have hn : i ∉ S := fun h ↦ (lt_irrefl i) (hi i h)
  have h1 : (∏ j ∈ S, factor p i j (u j) (v j)) =
      (∏ j ∈ S, stop (u j)) * ∏ j ∈ S, stop (v j) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j hj ↦ by simp [factor, (hi j hj).not_gt, (hi j hj).ne']
  have h2 : (∑ k ∈ S, ∏ j ∈ insert i S, factor p k j (u j) (v j)) =
      gain (p i) (u i) (v i) * ∑ k ∈ S, ∏ j ∈ S, factor p k j (u j) (v j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [prod_insert hn]
    simp [factor, hi k hk]
  unfold fee single
  rw [sum_insert hn, prod_insert hn, h1, h2, show factor p i i (u i) (v i) = _ from
    (by simp [factor] : factor p i i (u i) (v i) = mass (p i) (u i) * mass (p i) (v i))]
  ring

lemma cell_bnd {p K k : ℕ} (hp : 0 < p) (hk : k ≤ K) (a : ℤ) :
    ((cell (range (p ^ K)) p k a).card : ℚ) ≤ (p : ℚ) ^ K / (p : ℚ) ^ k := by
  rw [le_div_iff₀ (by positivity)]
  have h := Nat.mul_le_mul_right (p ^ k) (cell_card hp hk (Subset.refl _) a)
  rw [← pow_add, Nat.sub_add_cancel hk] at h
  exact_mod_cast h

/-- One-dimensional loss estimate. `U` is the old price of pairs unchanged
by this coordinate. `V` is the expected price of the remaining pairs. -/
lemma estimate {U V x : ℚ} (hu : 0 ≤ U) (hv : 0 ≤ V) (hx : 0 ≤ x)
    (h : (1 - x) * (1 - U) ≤ V) :
    1 ≤ 25/16 * x ^ 2 + U + 5/4 * V := by
  by_cases hx' : x ≤ 1/5
  · nlinarith [sq_nonneg x, mul_nonneg (sub_nonneg.mpr hx') hu]
  by_cases hu' : U ≤ 1
  · nlinarith [sq_nonneg (5*x - 2), mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx')) hu]
  nlinarith [sq_nonneg x]

variable (a : (I → ℕ) → ℤ) (K : ℕ) (i : I) (S : Finset I) (A : Finset (I → ℕ))

/-- Coverage by shapes in `A` using only the coordinates in `S`, ignoring
shapes that would have no coordinates left. -/
def Covers : Prop := ∀ x : I → ℕ, ∃ u ∈ A,
  (∃ j ∈ S, u j ≠ 0) ∧ ∀ j ∈ S, ((p j ^ u j : ℕ) : ℤ) ∣ (x j : ℤ) - a u

def budget : ℚ := ∑ u ∈ A, ∑ v ∈ A, fee p S u v

def charge : ℚ := ∑ u ∈ A, single p S i u

def basePair (u v : I → ℕ) : ℚ := if u i = 0 ∧ v i = 0 then fee p S u v else 0

def extraPair (u v : I → ℕ) : ℚ := if u i = 0 ∧ v i = 0 then 0 else
  fee p S u v / (p i : ℚ) ^ max (u i) (v i)

def base : ℚ := ∑ u ∈ A, ∑ v ∈ A, basePair p i S u v

def extra : ℚ := ∑ u ∈ A, ∑ v ∈ A, extraPair p i S u v

lemma budget_step (hi : ∀ j ∈ S, i < j) :
    budget p (insert i S) A =
      25/16 * (charge p i S A) ^ 2 + base p i S A + 5/4 * extra p i S A := by
  unfold budget charge base extra
  rw [sq, sum_mul_sum]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  rw [fee_step p hi]
  unfold gain basePair extraPair
  split <;> ring

/-- Values of the new digit string covered outright by a pure power. -/
def lost (u : I → ℕ) : Finset ℕ :=
  if (∀ j ∈ S, u j = 0) ∧ u i ≠ 0 then cell (range (p i ^ K)) (p i) (u i) (a u) else ∅

def deleted := A.biUnion (lost p a K i S)

omit [LinearOrder I] in
lemma deleted_le (hp : 0 < p i) (hA : ∀ u ∈ A, u i ≤ K) :
    ((deleted p a K i S A).card : ℚ) ≤ (p i : ℚ) ^ K * charge p i S A := by
  have h : ((deleted p a K i S A).card : ℚ) ≤ ∑ u ∈ A, ((lost p a K i S u).card : ℚ) := by
    unfold deleted
    exact_mod_cast card_biUnion_le
  unfold charge
  rw [mul_sum]
  apply h.trans
  apply sum_le_sum
  intro u hu
  unfold lost
  split
  · next h =>
      have h1 : ∏ j ∈ S, stop (u j) = 1 := prod_eq_one fun j hj ↦ by simp [stop, h.1 j hj]
      unfold single mass
      rw [h1, if_neg h.2, mul_one, ← mul_div_assoc, mul_one]
      exact cell_bnd hp (hA u hu) _
  · simpa using mul_nonneg (show 0 ≤ (p i : ℚ) ^ K from by positivity) (single_nn p S i u)

def active (y : ℕ) (u : I → ℕ) : Prop :=
  ((p i ^ u i : ℕ) : ℤ) ∣ (y : ℤ) - a u

instance (y : ℕ) (u : I → ℕ) : Decidable (active p a i y u) := by
  unfold active
  infer_instance

/-- Only use the increment, not the full price, in the average. -/
def increment (y : ℕ) (u v : I → ℕ) : ℚ :=
  if u i = 0 ∧ v i = 0 then 0 else
  if active p a i y u ∧ active p a i y v then fee p S u v else 0

def stepTotal (y : ℕ) := ∑ u ∈ A, ∑ v ∈ A, increment p a i S y u v

lemma next_budget (y : ℕ) :
    budget p S (A.filter (active p a i y)) = base p i S A + stepTotal p a i S A y := by
  unfold budget base stepTotal
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_filter, ← sum_add_distrib]
  by_cases hu : active p a i y u
  · rw [if_pos hu]
    refine sum_congr rfl fun v _ ↦ ?_
    have hv (h : v i = 0) : active p a i y v := by simp [active, h]
    unfold basePair increment
    split_ifs <;> simp_all
  · rw [if_neg hu]
    symm
    refine sum_eq_zero fun v _ ↦ ?_
    have hne : u i ≠ 0 := by intro h; exact hu (by simp [active, h])
    simp [basePair, increment, hu, hne]

lemma sum_incr (hp : 0 < p i) (u v : I → ℕ) (hu : u i ≤ K) (hv : v i ≤ K) :
    ∑ y ∈ range (p i ^ K), increment p a i S y u v ≤
      (p i : ℚ)^K * extraPair p i S u v := by
  by_cases h : u i = 0 ∧ v i = 0
  · simp [increment, extraPair, h]
  simp only [increment, extraPair, if_neg h, ← sum_filter, sum_const, nsmul_eq_mul]
  have h1 : ↑(#{y ∈ range (p i ^ K) | active p a i y u ∧ active p a i y v}) ≤
      (p i : ℚ)^K / (p i : ℚ) ^ max (u i) (v i) := by
    rcases le_total (u i) (v i) with h|h
    · rw [max_eq_right h]
      refine le_trans ?_ (cell_bnd hp hv (a v))
      exact Nat.cast_le.mpr <| card_le_card <| fun _ hh ↦ mem_filter.mpr ⟨(mem_filter.mp hh).1, (mem_filter.mp hh).2.2⟩
    · rw [max_eq_left h]
      refine le_trans ?_ (cell_bnd hp hu (a u))
      exact Nat.cast_le.mpr <| card_le_card <| fun _ hh ↦ mem_filter.mpr ⟨(mem_filter.mp hh).1, (mem_filter.mp hh).2.1⟩
  exact (mul_le_mul_of_nonneg_right h1 (fee_nn p S u v)).trans_eq (by ring)

lemma sum_step (hp : 0 < p i) (hA : ∀ u ∈ A, u i ≤ K) :
    ∑ y ∈ range (p i ^ K), stepTotal p a i S A y ≤ (p i : ℚ)^K * extra p i S A := by
  unfold stepTotal extra
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun u hu ↦ ?_
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun v hv ↦ sum_incr p a K i S hp u v (hA u hu) (hA v hv)

lemma next_cover (hi : i ∉ S) (h : Covers p a (insert i S) A) {y : ℕ}
    (hy : y ∈ range (p i^K)) (hdy : y ∉ deleted p a K i S A) :
    Covers p a S (A.filter (active p a i y)) := by
  intro x
  obtain ⟨u, hu, ⟨j, hj, hj'⟩, hm⟩ := h (Function.update x i y)
  have hit : active p a i y u := by
    simpa [active] using hm i (mem_insert_self _ _)
  refine ⟨u, mem_filter.mpr ⟨hu, hit⟩, ?_, ?_⟩
  · by_contra! hn
    have he : u i ≠ 0 := by
      rcases mem_insert.mp hj with hji|hjS
      · exact hji ▸ hj'
      · exact False.elim (hj' (hn _ hjS))
    apply hdy
    apply mem_biUnion.mpr
    refine ⟨u, hu, ?_⟩
    rw [lost, if_pos ⟨hn, he⟩]
    exact mem_filter.mpr ⟨hy, hit⟩
  · intro k hk
    have hki : k ≠ i := by rintro rfl; exact hi hk
    simpa [Function.update_of_ne hki] using hm k (mem_insert_of_mem hk)

/-- Fundamental pair inequality for any set of remaining coordinates. -/
theorem one_le_budget (hp : ∀ j, 0 < p j) (hA : ∀ u ∈ A, ∀ j, u j ≤ K)
    (h : Covers p a S A) : 1 ≤ budget p S A := by
  induction S using Finset.induction_on_min generalizing A with
  | empty =>
    obtain ⟨u, _, ⟨j, hj, _⟩, _⟩ := h 0
    simp at hj
  | @insert i S hi ih =>
    have hn : i ∉ S := fun h ↦ (lt_irrefl i) (hi i h)
    rw [budget_step _ _ _ _ hi]
    have hu : 0 ≤ base p i S A := by
      unfold base
      refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
      unfold basePair; split <;> simp [fee_nn]
    have hv : 0 ≤ extra p i S A := by
      unfold extra
      refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
      unfold extraPair; split; exacts [le_rfl, div_nonneg (fee_nn _ _ _ _) (by positivity)]
    have hx : 0 ≤ charge p i S A := sum_nonneg fun _ _ ↦ single_nn _ _ _ _
    by_cases hb : base p i S A ≤ 1
    · apply estimate hu hv hx
      let D := deleted p a K i S A
      have hd : (D.card : ℚ) ≤ (p i : ℚ)^K * charge p i S A :=
        deleted_le p a K i S A (hp i) (fun u hu ↦ hA u hu i)
      have hd' : (∑ y ∈ range (p i ^ K), if y ∈ D then (1 : ℚ) else 0) ≤
          (p i : ℚ)^K * charge p i S A := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact le_trans (Nat.cast_le.mpr <| card_le_card
          (show (range (p i ^ K)).filter (· ∈ D) ⊆ D from fun _ he ↦ (mem_filter.mp he).2)) hd
      have he : ∀ y ∈ range (p i ^ K), (1 - (if y ∈ D then (1 : ℚ) else 0)) *
          (1 - base p i S A) ≤ stepTotal p a i S A y := by
        intro y hy
        split
        · rw [sub_self, zero_mul]
          exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ by
            unfold increment; split_ifs <;> simp [fee_nn]
        · next hnd =>
            have hs := ih _ (fun u hu ↦ hA u (mem_filter.mp hu).1)
              (next_cover p a K i S A hn h hy hnd)
            rw [next_budget] at hs
            linarith
      have hs := (sum_le_sum he).trans (sum_step p a K i S A (hp i) (fun u hu ↦ hA u hu i))
      rw [← sum_mul, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
        Nat.cast_pow] at hs
      have hpi : 0 < (p i : ℚ)^K := by exact_mod_cast pow_pos (hp i) K
      apply (mul_le_mul_iff_right₀ hpi).mp
      rw [← mul_assoc, mul_sub _ 1 (charge p i S A), mul_one]
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hd' _) (sub_nonneg.mpr hb)).trans hs
    · nlinarith [sq_nonneg (charge p i S A)]

end Erdos7.Pairs
