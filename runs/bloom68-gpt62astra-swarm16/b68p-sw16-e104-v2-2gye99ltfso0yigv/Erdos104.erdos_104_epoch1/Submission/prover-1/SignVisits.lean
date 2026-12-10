import Submission.SignPatterns
import Submission.SignRadical

/-! Counting ternary sign patterns of polynomial tests on a fixed radical graph or on
any subset of it. The exponent in the degree bound is the BASE dimension. -/
noncomputable section
open Finset MvPolynomial SignRadical
open scoped BigOperators

namespace SignVisits
variable {σ τ α ι : Type*} [Fintype σ] [Fintype ι] [Fintype α] {n d b : ℕ}

theorem card_le (t : Tower σ n) (hd : t.maxDegree ≤ d)
    (Y : τ → RPoly (Vars σ n)) (hY : ∀ i, (Y i).totalDegree ≤ b) (P : ι → RPoly τ)
    (x : α → σ → ℝ) (hsep : Function.Injective (fun u i => SignType.sign
      (eval (fun k => eval (t.point (x u)) (Y k)) (P i)))) :
    Fintype.card α ≤
      (4*((10*(1+d))^n*(Fintype.card ι + b*(∑ i, (P i).totalDegree))) + 2*Fintype.card σ + 3)^
        Fintype.card σ := by
  obtain ⟨Q, read, hq, hcost⟩ := t.encode_readout hd Y hY P
  have hse : Function.Injective fun u j => SignType.sign (eval (x u) (Q j)) := by
    intro u v he
    apply hsep
    simpa only [hq] using congrArg read he
  have hc := SignPatterns.card_le Q x hse
  have hcost' : (∑ j, (Q j).totalDegree) ≤
      (10*(1+d))^n*(Fintype.card ι + b*(∑ i, (P i).totalDegree)) :=
    (sum_le_sum fun j _ => Nat.le_add_left _ 1).trans hcost
  exact hc.trans (Nat.pow_le_pow_left (by omega) _)

/-- For any `r` whose scale dominates both the number of tests and their total degree,
a single sheet encounters `O(r^k)` different sign buckets. -/
theorem visits (t : Tower σ n) (hd : t.maxDegree ≤ d)
    (Y : τ → RPoly (Vars σ n)) (hY : ∀ i, (Y i).totalDegree ≤ b) (P : ι → RPoly τ)
    (V : Finset (σ → ℝ)) (r : ℕ) (hr : 1 ≤ r) (hcount : Fintype.card ι ≤ r)
    (hsum : ∑ i, (P i).totalDegree ≤ r) :
    (V.image (fun x i => SignType.sign (eval (fun k => eval (t.point x) (Y k)) (P i)))).card ≤
      (4*(10*(1+d))^n*(1+b) + 2*Fintype.card σ + 3)^Fintype.card σ * r^Fintype.card σ := by
  classical
  let f (x : σ → ℝ) (i : ι) := SignType.sign (eval (fun k => eval (t.point x) (Y k)) (P i))
  have h (u : V.image f) : ∃ a : σ → ℝ, f a = u.val := by
    obtain ⟨a, -, ha⟩ := mem_image.mp u.property
    exact ⟨a, ha⟩
  have hsep : Function.Injective fun (u : V.image f) => f (h u).choose := by
    intro u v h'; exact Subtype.ext (((h u).choose_spec.symm.trans h').trans (h v).choose_spec)
  have hcard := card_le t hd Y hY P (fun u => (h u).choose) hsep
  simp only [Fintype.card_coe] at hcard
  apply hcard.trans
  rw [← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  have h : Fintype.card ι + b*(∑ i, (P i).totalDegree) ≤ (1+b)*(1+s) := by
    rw [add_mul, one_mul]
    exact add_le_add hcount (Nat.mul_le_mul_left _ hsum)
  calc _ ≤ 4*((10*(1+d))^n*((1+b)*(1+s))) + 2*Fintype.card σ + 3 := by gcongr
       _ ≤ _ := by ring_nf; omega

end SignVisits
#print axioms SignVisits.card_le
#print axioms SignVisits.visits
