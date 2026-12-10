import Submission.E713.RoundCount
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup

/-!
# The characteristic and order gaps

Two proper additive subgroups cannot cover more than three quarters of a finite group.
This turns an element-order test on most inputs into an exact exponent statement. A
*single* subgroup with `2|K| < |H|² < 4|K|` then distinguishes the binary and ternary
cases and pins the ternary exponent of the cardinality to an odd integer.
-/

namespace E713.Round
noncomputable section
variable {K : Type*} [AddCommGroup K] [Fintype K]

lemma subgroup_top_of_majority (H : AddSubgroup K)
    (h : 2*loss (fun x => x ∈ H) < Fintype.card K) : H = ⊤ := by
  classical
  by_contra ne
  have := Nat.mul_le_mul_right (Nat.card H) (H.one_lt_index_of_ne_top ne)
  rw [H.index_mul_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  have ht := hits_add_loss (fun x => x ∈ H); rw [hits_eq_card] at ht; omega

/-- A translate by an element of `H \\ J` sends the points of `J \\ H` outside both
subgroups. In particular density strictly greater than `3/4` is impossible for the union
of two proper subgroups (there is no large-order exception). -/
theorem subgroup_union_gap (H J : AddSubgroup K)
    (h : 4*loss (fun x => x ∈ H ∨ x ∈ J) < Fintype.card K) : H = ⊤ ∨ J = ⊤ := by
  classical
  by_cases hj : H ≤ J
  · right; apply subgroup_top_of_majority
    have hh : loss (fun x => x ∈ J) ≤ loss (fun x => x ∈ H ∨ x ∈ J) :=
      loss_mono (fun x hx => hx.elim (@hj x) id)
    omega
  left
  obtain ⟨a,ha,ha'⟩ : ∃ a, a ∈ H ∧ a ∉ J := by simpa [SetLike.le_def] using hj
  let P (x : K) := x ∈ H ∨ x ∈ J
  have hh := loss_and_le P (fun x => P (x+a))
  have he : loss (fun x => P (x+a)) = loss P := loss_comp_equiv (Equiv.addRight a) P
  rw [he] at hh
  have h₁ : loss (fun x => x ∈ H) ≤ loss (fun x => P x ∧ P (x+a)) :=
    loss_mono (fun x (hx : P x ∧ P (x+a)) => show x ∈ H by
    by_contra hn
    have hxa : x+a ∉ H := fun he => hn (by simpa using H.sub_mem he ha)
    have haJ := J.sub_mem (hx.2.resolve_left hxa) (hx.1.resolve_left hn)
    exact ha' (by simpa using haJ))
  apply subgroup_top_of_majority; change 4*loss P < _ at h; omega

/-- Most elements of order at most three imply a uniform exponent, not a mixture. -/
theorem exponent_gap (h : 4*loss (fun x : K => (2:ℕ) • x = 0 ∨ (3:ℕ) • x = 0) < Fintype.card K) :
    (∀ x : K, (2:ℕ) • x = 0) ∨ (∀ x : K, (3:ℕ) • x = 0) := by
  let H (n : ℕ) := (nsmulAddMonoidHom (α := K) n).ker
  exact (subgroup_union_gap (H 2) (H 3) h).imp (AddSubgroup.eq_top_iff' (H 2)).mp
    (AddSubgroup.eq_top_iff' (H 3)).mp

/-- An elementary `p`-abelian finite group has prime-power cardinality. -/
lemma prime_power_card {A : Type*} [AddCommGroup A] [Finite A] {p : ℕ} [Fact p.Prime]
    (h : ∀ x : A, p • x = 0) : ∃ i : ℕ, Nat.card A = p^i := by
  have hg : IsPGroup p (Multiplicative A) := by
    intro x; refine ⟨1, ?_⟩
    rw [pow_one]; exact congrArg Multiplicative.ofAdd (h x.toAdd)
  rw [Nat.card_congr (Multiplicative.ofAdd : A ≃ Multiplicative A)]
  exact hg.exists_card_eq

/-- The open ratio window `(2,4)` already suffices for the §4 order argument. -/
theorem ternary_order (H : AddSubgroup K) (lo : 2*Nat.card K < (Nat.card H)^2)
    (hi : (Nat.card H)^2 < 4*Nat.card K)
    (hexp : (∀ x : K, (2:ℕ) • x = 0) ∨ (∀ x : K, (3:ℕ) • x = 0)) :
    (∀ x : K, (3:ℕ) • x = 0) ∧ ∃ i j : ℕ,
      Nat.card H = 3^i ∧ Nat.card K = 3^j ∧ j+1 = 2*i := by
  rcases hexp with h | h
  · have : Fact (Nat.Prime 2) := ⟨by decide⟩
    obtain ⟨j,hj⟩ := prime_power_card h
    obtain ⟨i,hi'⟩ := prime_power_card (p := 2) (fun x : H => Subtype.ext (h x.val))
    rw [hj,hi',← pow_mul] at lo hi
    have h₁ : (2:ℕ)^(j+1) < 2^(i*2) := by simpa only [pow_succ, mul_comm] using lo
    have h₂ : (2:ℕ)^(i*2) < 2^(j+2) := by simpa only [pow_add, Nat.reducePow, mul_comm] using hi
    rw [pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at h₁ h₂; omega
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨j,hj⟩ := prime_power_card h
    obtain ⟨i,hi'⟩ := prime_power_card (p := 3) (fun x : H => Subtype.ext (h x.val))
    refine ⟨h,i,j,hi',hj,?_⟩
    rw [hj,hi',← pow_mul] at lo hi
    have h₁ : (3:ℕ)^j < 3^(i*2) := by omega
    have h₂ : (3:ℕ)^(i*2) < 3^(j+2) := by rw [pow_add]; norm_num; omega
    rw [pow_lt_pow_iff_right₀ (by decide : 1 < (3:ℕ))] at h₁ h₂; omega

end
end E713.Round
