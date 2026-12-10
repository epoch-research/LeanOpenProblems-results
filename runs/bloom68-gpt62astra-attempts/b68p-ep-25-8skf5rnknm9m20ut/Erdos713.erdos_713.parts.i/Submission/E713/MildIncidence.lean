import Submission.E713.MixedLink

/-! # Finite two-sided incidence calculus

Codegrees here include the diagonal; `univ.offDiag` indexes physical pairs with
both orientations. The diagonal correction in `first_mass_cs` is exactly the edge
count. `select_band` is a weighted dyadic selection lemma, allowing zero slots. -/
namespace E713.MildProof
open Finset SimpleGraph MixedLink
open scoped Classical
noncomputable section
variable {X Y : Type*}

def band (k m : ℕ) : Prop := k ≤ m ∧ m < 2*k

def levels (N : ℕ) := Nat.log 2 N + 1

/-- Selection by slot size, exposing the exponent of the chosen power of two. -/
theorem select_dyadic_index {α : Type*} (s : Finset α) (size w : α → ℕ) {N : ℕ}
    (cap : ∀ a ∈ s, size a ≤ N) (hz : ∀ a ∈ s, size a = 0 → w a = 0) :
    ∃ i < levels N, ∑ a ∈ s, w a ≤ levels N * ∑ a ∈ s with band (2^i) (size a), w a := by
  let f := fun i ↦ ∑ a ∈ s with band (2^i) (size a), w a
  have hB : 0 < levels N := Nat.zero_lt_succ _
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (levels N)) f (nonempty_range_iff.mpr hB.ne')
  refine ⟨i,mem_range.mp hi,?_⟩
  calc
    _ ≤ ∑ a ∈ s, ∑ j ∈ range (levels N), if band (2^j) (size a) then w a else 0 := by
      apply sum_le_sum; intro a ha
      by_cases h : size a = 0
      · rw [hz a ha h]; exact Nat.zero_le _
      · have hb : band (2 ^ Nat.log 2 (size a)) (size a) := ⟨Nat.pow_log_le_self 2 h,
          by simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (b := 2) (by decide) (size a)⟩
        have hj : Nat.log 2 (size a) ∈ range (levels N) := mem_range.mpr <| Nat.lt_succ_of_le (Nat.log_mono_right (cap a ha))
        simpa only [if_pos hb] using single_le_sum (f := fun j ↦ if band (2^j) (size a) then w a else 0)
          (fun _ _ ↦ Nat.zero_le _) hj
    _ = ∑ j ∈ range (levels N), f j := by rw [sum_comm]; simp only [f,sum_filter]
    _ ≤ _ := by simpa [f] using sum_le_sum (s := range (levels N)) hm

/-- Positive endpoint version of `select_dyadic_index`. -/
theorem select_band {α : Type*} (s : Finset α) (size w : α → ℕ) {N : ℕ} (hN : 0 < N)
    (cap : ∀ a ∈ s, size a ≤ N) (hz : ∀ a ∈ s, size a = 0 → w a = 0) :
    ∃ k, 0 < k ∧ k ≤ N ∧ ∑ a ∈ s, w a ≤ levels N * ∑ a ∈ s with band k (size a), w a := by
  obtain ⟨i,hi,hm⟩ := select_dyadic_index s size w cap hz
  have hi' : i ≤ Nat.log 2 N := Nat.le_of_lt_succ hi
  exact ⟨2^i,by positivity,(Nat.pow_le_pow_right (by decide) hi').trans (Nat.pow_log_le_self 2 hN.ne'),hm⟩

abbrev tr (R : X → Y → Prop) : Y → X → Prop := fun y x ↦ R x y
variable [Fintype X] [Fintype Y]

def nbr (R : X → Y → Prop) (x : X) : Finset Y := univ.filter (R x)
def both (R : X → Y → Prop) (a b : X) : Finset Y := univ.filter fun y ↦ R a y ∧ R b y
abbrev deg (R : X → Y → Prop) (x : X) := (nbr R x).card
abbrev code (R : X → Y → Prop) (A : X × X) := (both R A.1 A.2).card
def edges (R : X → Y → Prop) := ∑ x, deg R x

lemma edges_tr (R : X → Y → Prop) : edges (tr R) = edges R := by
  unfold edges deg nbr; simp only [card_filter]; exact sum_comm

omit [Fintype X] in
lemma code_le_deg (R : X → Y → Prop) (A : X × X) : code R A ≤ deg R A.1 :=
  card_le_card fun _ h ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩

omit [Fintype X] in
lemma code_symm (R : X → Y → Prop) (a b : X) : code R (a,b) = code R (b,a) := by
  simp only [code, both, and_comm]

/-- Count length-two walks (including backtracking) from the middle vertex. -/
lemma sum_code (R : X → Y → Prop) : ∑ A, code R A = ∑ y, deg (tr R) y ^ 2 := by
  unfold code both; simp only [card_filter]; rw [sum_comm]
  apply sum_congr rfl; intro y _
  rw [← card_filter, sq, ← card_product]
  congr 1; ext A; simp [nbr,tr]

/-- Ordered *distinct* pair mass, with the linear diagonal error. -/
theorem first_mass_cs (R : X → Y → Prop) : edges R ^ 2 ≤ Fintype.card Y *
    (edges R + ∑ A ∈ (univ : Finset X).offDiag, code R A) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Y ↦ (1:ℕ)) (deg (tr R))
  simp only [one_mul, one_pow, sum_const, card_univ, Nat.smul_one_eq_cast, Nat.cast_id] at h
  change edges (tr R) ^ 2 ≤ _ at h
  rw [edges_tr, ← sum_code, ← univ_product_univ, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag] at h
  simpa [edges,code,both,deg,nbr] using h

def pool (R : X → Y → Prop) (k : ℕ) : Finset (X × X) :=
  univ.offDiag.filter fun A ↦ band k (code R A)

def layer (R : X → Y → Prop) (k : ℕ) : SimpleGraph X where
  Adj a b := (a,b) ∈ pool R k
  symm.symm a b := by simp only [pool,mem_filter,mem_offDiag,mem_univ,true_and]; rw [ne_comm, code_symm R a b]; exact id
  loopless.irrefl a := by simp [pool]

lemma mem_pool {R : X → Y → Prop} {k : ℕ} {A : X × X} :
    A ∈ pool R k ↔ A.1 ≠ A.2 ∧ band k (code R A) := by simp [pool]

def mass (R : X → Y → Prop) (k : ℕ) := ∑ A ∈ pool R k, code R A

lemma mass_cap (R : X → Y → Prop) (k : ℕ) : mass R k ≤ 2*k*Fintype.card X^2 := by
  have h := sum_le_sum (s := pool R k) fun A hA ↦ (mem_pool.mp hA).2.2.le
  calc
    _ ≤ (pool R k).card * (2*k) := by simpa [mass] using h
    _ ≤ _ := by
      rw [mul_comm (2*k)]; apply Nat.mul_le_mul_right
      simpa [sq] using card_le_univ (pool R k)

/-- A first-mass layer on the point side of a cut. -/
theorem first_layer (R : X → Y → Prop) {n : ℕ} (hn : 0 < n) (hy : Fintype.card Y ≤ n) :
    ∃ k, 0 < k ∧ k ≤ n ∧ edges R ^ 2 ≤ n * (edges R + levels n * mass R k) := by
  obtain ⟨k,hk,hkn,h⟩ := select_band univ.offDiag (code R) (code R) hn
    (fun A _ ↦ (card_le_univ _).trans hy) (fun _ _ ↦ id)
  exact ⟨k,hk,hkn,(first_mass_cs R).trans (Nat.mul_le_mul hy (Nat.add_le_add_left h _))⟩

/-- Generic incidence exchange, allowing an arbitrary subfamily on either side. -/
lemma sum_card_filter_swap {α β : Type*} (s : Finset α) (t : Finset β) (P : α → β → Prop) :
    (∑ a ∈ s, (t.filter (P a)).card) = ∑ b ∈ t, (s.filter fun a ↦ P a b).card := by
  simp only [card_filter]; exact sum_comm

end
end E713.MildProof
