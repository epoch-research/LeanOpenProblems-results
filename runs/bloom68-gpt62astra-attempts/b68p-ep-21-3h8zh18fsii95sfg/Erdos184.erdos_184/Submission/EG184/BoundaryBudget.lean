import Submission.EG184.Jobs

/-! # Crossing and floor budgets for the boundary decomposition -/

namespace EG184.Boundary

variable {V : Type*}

/-- Transpose the two counts of an undirected cut. -/
theorem transpose_nb (G : SimpleGraph V) (A B : Finset V) :
    ∑ x ∈ A, (nb G x B).card = ∑ y ∈ B, (nb G y A).card := by
  classical
  simp only [nb, Finset.card_filter]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _; rw [G.adj_comm x y]

theorem nb_card_mono (G : SimpleGraph V) (v : V) {A B : Finset V} (h : A ⊆ B) :
    (nb G v A).card ≤ (nb G v B).card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

open Classical in
/-- `E` charges *all* original edges from `S` to the outside, including those
at heavy vertices. There is no degree assumption on `P \ S`. -/
theorem crossing_bound [Fintype V] (G : SimpleGraph V) (S P : Finset V) (R : ℕ) (hR : 0 < R)
    (hout : ∀ y ∉ P, ((nb G y S).card : ℝ) ≤ (Fintype.card V : ℝ)/(R : ℝ)^80) :
    (∀ y ∉ P, (nb G y S).card * R^80 ≤ Fintype.card V) ∧
    (∑ y ∈ Pᶜ, (nb G y S).card) * R^80 ≤ (Fintype.card V)^2 := by
  classical
  let n := Fintype.card V
  have h (y) (hy : y ∉ P) : (nb G y S).card * R^80 ≤ n := by
    exact_mod_cast (le_div_iff₀ (by positivity : 0 < (R : ℝ)^80)).mp (hout y hy)
  refine ⟨h, ?_⟩
  calc _ = ∑ y ∈ Pᶜ, (nb G y S).card * R^80 := Finset.sum_mul ..
       _ ≤ ∑ _y ∈ Pᶜ, n := Finset.sum_le_sum fun y hy ↦ h y (Finset.mem_compl.mp hy)
       _ = Pᶜ.card * n := by simp
       _ ≤ n * n := Nat.mul_le_mul_right n (Finset.card_le_univ _)
       _ = _ := (pow_two n).symm

/-- Use the lower floor bound for both the heavy count and the number of full
jobs. Dividing by `T` just once is critical for the latter estimate. -/
theorem budget {R n s E d : ℕ} (hR : 100 ≤ R) (hn : R^200 ≤ n) (hnS : n ≤ R*s)
    (hE : E*R^80 ≤ n^2) (hd : d*(n/R^10) ≤ E) :
    let T := n/R^10
    0 < T ∧ d*R^70 ≤ 2*n ∧ 3*T + E/T + 1 ≤ 10*s := by
  let T := n/R^10
  have pos : 0 < R := by omega
  have powle {i j : ℕ} (h : i ≤ j) : R^i ≤ R^j := Nat.pow_le_pow_right pos h
  have h₁₀ : R^10 ≤ n := (powle (by decide : 10 ≤ 200)).trans hn
  have hnpos : 0 < n := lt_of_lt_of_le (pow_pos pos 10) h₁₀
  have hT : 0 < T := Nat.div_pos h₁₀ (pow_pos pos 10)
  have floor_lo : n ≤ 2*T*R^10 := calc
    n ≤ R^10*(T+1) := (Nat.lt_mul_div_succ n (pow_pos pos 10)).le
    _ ≤ R^10*(T+T) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have scaled (c : ℕ) (hc : c*T ≤ E) : c*R^70 ≤ 2*n := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hnpos
    calc c*R^70*n ≤ c*R^70*(2*T*R^10) := Nat.mul_le_mul_left _ floor_lo
         _ = 2*((c*T)*R^80) := by ring
         _ ≤ 2*(E*R^80) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
         _ ≤ 2*n^2 := Nat.mul_le_mul_left _ hE
         _ = _ := by ring
  have hTS : T ≤ s := by
    apply Nat.le_of_mul_le_mul_right (c := R) _ pos
    calc T*R ≤ T*R^10 := Nat.mul_le_mul_left _ (by simpa using powle (by decide : 1 ≤ 10))
         _ ≤ n := Nat.div_mul_le_self ..
         _ ≤ s*R := hnS.trans_eq (Nat.mul_comm ..)
  have hfull : E/T ≤ 2*s := by
    apply Nat.le_of_mul_le_mul_right (c := R^70) _ (pow_pos pos 70)
    calc E/T*R^70 ≤ 2*n := scaled _ (Nat.div_mul_le_self ..)
         _ ≤ 2*(R*s) := Nat.mul_le_mul_left _ hnS
         _ = (2*s)*R := by ring
         _ ≤ (2*s)*R^70 := Nat.mul_le_mul_left _ (by simpa using powle (by decide : 1 ≤ 70))
  exact ⟨hT, scaled d hd, show 3*T + E/T + 1 ≤ 10*s by omega⟩

end EG184.Boundary
