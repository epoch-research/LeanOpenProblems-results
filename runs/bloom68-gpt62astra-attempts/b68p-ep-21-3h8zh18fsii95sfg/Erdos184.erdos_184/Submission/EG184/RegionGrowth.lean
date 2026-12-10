import Submission.EG184.RegionLayer

/-!
# Selecting the slow-growth layer

Before the stopping time every step multiplies the set size by more than `B`.
All vertices satisfying the next neighbor threshold are included, whether or
not they were in the old set; no previously selected vertex is dropped.
-/

namespace EG184.Region

variable {V : Type*}

private theorem slow_index (a : ℕ → ℕ) {n B : ℕ} (hB : 1 ≤ B) (hn : ∀ j, a j ≤ n) :
    ∃ i, B^i * a 0 ≤ a i ∧ a (i+1) ≤ B * a i := by
  have hex : ∃ i, a (i+1) ≤ B*a i := by
    by_contra! h
    have hinc (j : ℕ) : a j < a (j+1) := (Nat.le_mul_of_pos_left _ hB).trans_lt (h j)
    have hg (j : ℕ) : j ≤ a j := by
      induction j with
      | zero => omega
      | succ j ih => exact ih.trans_lt (hinc j)
    exact (Nat.not_succ_le_self n) ((hg (n+1)).trans (hn _))
  let i := Nat.find hex
  have hg (j : ℕ) (hj : j ≤ i) : B^j * a 0 ≤ a j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : j < i := hj
      have hstep := lt_of_not_ge (Nat.find_min hex hlt)
      calc
        _ = B * (B^j * a 0) := by rw [pow_succ', mul_assoc]
        _ ≤ B * a j := Nat.mul_le_mul_left _ (ih hlt.le)
        _ ≤ a (j+1) := hstep.le
  exact ⟨i, hg i le_rfl, Nat.find_spec hex⟩

/-- One layer at scale `q^100` dilutes the old expansion by less than the
slack between exponents 100 and 200. -/
private theorem next_rate {n q : ℝ} (hn : 0 < n) (hq : 2 ≤ q) :
    n/(q^100)^2 ≤ (n/q^2) * (n/q^100) / (2*n) := by
  have hq0 : 0 < q := by linarith
  have h100 : 2*q^2 ≤ q^100 := by
    calc _ ≤ q*q^2 := by gcongr
         _ = q^3 := (pow_succ' q 2).symm
         _ ≤ q^100 := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ = n/(q^100*q^100) := by rw [pow_two]
    _ ≤ n/((2*q^2)*q^100) := div_le_div_of_nonneg_left hn.le (by positivity)
      (mul_le_mul_of_nonneg_right h100 (by positivity))
    _ = _ := by field_simp

open Classical in
/-- Abstract selection at scales `Q (i+1) = (Q i)^100`. The returned `i`
certifies a bound on earlier growth, independently of the final layer's size. -/
theorem select_layers [Fintype V] (G : SimpleGraph V) (K : Finset V) {n B : ℕ}
    (hV : Fintype.card V = n) (hn : 0 < n) (hB : 1 ≤ B) (Q : ℕ → ℝ)
    (hQ : ∀ i, 2 ≤ Q i) (hnext : ∀ i, Q (i+1) = (Q i)^100)
    (he : ExpOn G K ((n:ℝ) / Q 0)) :
    ∃ (i : ℕ) (S P : Finset V), B^i * K.card ≤ n ∧ K ⊆ S ∧ S ⊆ P ∧ P.card ≤ B*S.card ∧
      ExpOn G S ((n:ℝ)/(Q i)^2) ∧
      (∀ x ∈ P \ S, (n:ℝ)/(Q i)^100 ≤ (nb G x S).card) ∧
      (∀ y ∉ P, ((nb G y S).card:ℝ) < n/(Q i)^100) := by
  classical
  let d (i : ℕ) := (n:ℝ)/Q i
  let A : ℕ → Finset V := Nat.rec K fun j a ↦
    a ∪ Finset.univ.filter (fun x ↦ d (j+1) ≤ (nb G x a).card)
  have hA (j : ℕ) : A j ⊆ A (j+1) := Finset.subset_union_left
  have hmem (j : ℕ) (x : V) : x ∈ A (j+1) ↔ x ∈ A j ∨ d (j+1) ≤ (nb G x (A j)).card := by
    change x ∈ A j ∪ Finset.univ.filter (fun v ↦ d (j+1) ≤ (nb G v (A j)).card) ↔ _
    simp
  have hadd (j : ℕ) (x : V) (hx : x ∈ A (j+1) \ A j) : d (j+1) ≤ (nb G x (A j)).card :=
    ((hmem j x).mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2
  have hK (j : ℕ) : K ⊆ A j := by
    induction j with
    | zero => exact fun _ h ↦ h
    | succ j ih => exact ih.trans (hA j)
  have hsize (j : ℕ) : (A j).card ≤ n := (Finset.card_le_univ _).trans_eq hV
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hQ1 (j : ℕ) : 1 ≤ Q j := le_trans (by norm_num) (hQ j)
  have hQ0 (j : ℕ) : 0 < Q j := zero_lt_one.trans_le (hQ1 j)
  have hexp (j : ℕ) : ExpOn G (A j) ((n:ℝ)/(Q j)^2) := by
    induction j with
    | zero =>
      exact he.mono_rate (div_le_div_of_nonneg_left hn'.le (hQ0 0)
        (le_self_pow₀ (hQ1 0) (by decide : 2 ≠ 0)))
    | succ j ih =>
      have h := expOn_layer (hA j) hn' (by exact_mod_cast hsize (j+1))
        (div_nonneg hn'.le (sq_nonneg _)) (div_le_self hn'.le (one_le_pow₀ (hQ1 j)))
        (div_nonneg hn'.le (hQ0 (j+1)).le) (div_le_self hn'.le (hQ1 (j+1))) ih (hadd j)
      apply h.mono_rate
      rw [hnext]
      exact next_rate hn' (hQ j)
  obtain ⟨i,hgrowth,hstop⟩ := slow_index (fun j ↦ (A j).card) hB hsize
  refine ⟨i, A i, A (i+1), hgrowth.trans (hsize i), hK i, hA i, hstop, hexp i, ?_, ?_⟩
  · intro x hx
    rw [← hnext]
    exact hadd i x hx
  · intro y hy
    rw [← hnext]
    exact lt_of_not_ge fun h ↦ hy ((hmem i y).mpr (Or.inr h))

end EG184.Region
