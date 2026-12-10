import Submission.Proof.Supply126Square

/-! # Read a designation from a column; insert the gain in a concrete square -/
namespace Erdos970.Research.Supply126
open Finset Real
noncomputable section

/-- Existence and uniqueness *within the actual included names*, not only a
bound on the multiplicity of names. -/
theorem unique_name {T D S Q P : Finset ℕ} (b : Banks T D S Q P) {r j : ℕ} {X W : ℝ} (hX : 0 ≤ X)
    (hj : j ∈ extra T D S Q P r X W) : ∃! a : Name, a ∈ names T D S Q P r X W ∧ column a = j := by
  obtain ⟨a,ha,e⟩ := mem_image.mp hj
  exact ⟨a,⟨ha,e⟩,fun a' h => column_inj b (eligible_name hX h.1) (eligible_name hX ha) (h.2.trans e.symm)⟩

/-- The tuple `(q,t,slots,f)` read off at a numerical extra column. The slot
list can be computed on `j` itself and is the descending prefix of the sorted
bank divisors. Includes the proof that no designated factor reappears in `f`. -/
theorem readout {T D S Q P : Finset ℕ} (b : Banks T D S Q P) {r j : ℕ} {X W : ℝ} (hX : 0 ≤ X)
    (hj : j ∈ extra T D S Q P r X W) :
    ∃ q ∈ Q, ∃ t ∈ P, ∃ f : ℕ,
      (∀ p ∈ T, p ∣ j ↔ p=q) ∧ (P ⊆ D → ∀ p ∈ D, p ∣ j ↔ p=t) ∧
      (slots S r j).length=r ∧ (slots S r j).Pairwise (· > ·) ∧
      (∀ p ∈ slots S r j, p ∈ S ∧ p ∣ j) ∧ j=q*(t*(f*(slots S r j).prod)) ∧
      f.Coprime (q*(t*(slots S r j).prod)) := by
  obtain ⟨a,⟨ha,rfl⟩,_⟩ := unique_name b hX hj
  have h := eligible_name hX ha
  have hs := slots_spec b.slotPrime h.many h.sf
  have same : slots S r (column a) = slots S r a.2.2 := by simp only [slots,marks_column b h]
  rw [same]; let f := remainder S r a.2.2; let s := (slots S r a.2.2).prod
  have fact : column a = a.1*(a.2.1*(f*s)) := column_factorization b h
  refine ⟨a.1,h.target,a.2.1,h.pole,f,fun _ hp => target_recovery b h hp,fun hP _ hp => defect_recovery b hP h hp,
    hs.1,hs.2.1,fun p hp => ⟨(hs.2.2.1 _ hp).1,(hs.2.2.1 _ hp).2.trans ((dvd_mul_left ..).trans (dvd_mul_left ..))⟩,fact,?_⟩
  apply Nat.coprime_of_squarefree_mul
  have he : f*(a.1*(a.2.1*s)) = column a := by rw [fact]; ring
  rw [he]; exact column_sf b h

/-- Counts the actual square on all sites before subtracting its main term.
`hit n p` is any installed physical digit test on this row. Only private
sites are used for the lower bound; no sign assumption on the mixed term. -/
theorem private_square {ι : Type*} [DecidableEq ι] {U E : Finset ι} {J : Finset ℕ}
    (sf : ∀ j ∈ J, Squarefree j) (sub : E ⊆ U) (hit : ι → ℕ → Prop) (ψ : ι → ℝ)
    (hn : ∀ i ∈ U, 0 ≤ ψ i) (maj : ∀ i ∈ E, 1 ≤ ψ i)
    (avoid : ∀ i ∈ E, ∀ j ∈ J, ∀ p ∈ j.primeFactors, ¬hit i p) :
    E.card*(phiMass J)^2 ≤ ∑ i ∈ U, ψ i * (∑ j ∈ J, Xterm (hit i) j)^2 := calc
  _ = ∑ _i ∈ E, (phiMass J)^2 := by simp
  _ ≤ ∑ i ∈ E, ψ i*(∑ j ∈ J, Xterm (hit i) j)^2 := by
    refine sum_le_sum fun i hi => ?_
    rw [score_at_private sf (avoid i hi)]
    exact le_mul_of_one_le_left (sq_nonneg _) (maj i hi)
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i hi _ => mul_nonneg (hn i hi) (sq_nonneg _)

/-- Explicit margin for converting (3) to a `t*ℓ` raw surplus. The input
`G ≥ log(t)/2+(K+2)ℓ` follows by first fixing `A` large enough; the
secondary error is allowed all the way up to `I ≤ 1+ℓ/log t`. -/
theorem raw_gain {t ℓ K G I E A₂ : ℝ} (ht : 1<t) (hℓ : 0 ≤ ℓ) (hK : 0 ≤ K)
    (lo : log t/2+(K+2)*ℓ ≤ G) (hi : G ≤ log t)
    (rich : 2*t/log t-K*ℓ*t/(log t)^2 ≤ E) (main : I ≤ 1+ℓ/log t)
    (sites : E*G^2 ≤ A₂) : t*ℓ ≤ A₂ - I*t*G := by
  let l := log t; have hl : 0<l := log_pos ht
  have ht₀ := zero_lt_one.trans ht
  have h₁ : l/2 ≤ G := by linarith only [lo,mul_nonneg (show 0 ≤ K+2 by linarith) hℓ]
  have hg : 0 ≤ G := by linarith only [h₁,hl]
  have e₁ := mul_le_mul_of_nonneg_left lo (show 0 ≤ 2*t/l by positivity)
  have c₁ : (2*t/l)*(l/2+(K+2)*ℓ) = t+(2*t/l)*(K+2)*ℓ := by field_simp
  change 2*t/l*(l/2+(K+2)*ℓ) ≤ _ at e₁
  rw [c₁] at e₁
  have c₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ K*ℓ*t/l^2 by positivity)
  have e₂ := mul_le_mul_of_nonneg_right rich hg
  have im := mul_le_mul_of_nonneg_right main ht₀.le
  have id₂ : K*ℓ*t/l^2*l = K*(t/l)*ℓ := by field_simp
  have id₃ : ℓ/l*t = t/l*ℓ := by ring
  have net : (2*t/l)*ℓ ≤ E*G-I*t := by
    change (K*ℓ*t/l^2)*G ≤ _ at c₂; rw [id₂] at c₂
    change (2*t/l-K*ℓ*t/l^2)*G ≤ _ at e₂
    change I*t ≤ (1+ℓ/l)*t at im
    rw [add_mul,one_mul,id₃] at im
    have hn : 0 ≤ (K+1)*(t/l)*ℓ := by positivity
    rw [sub_mul] at e₂
    change t+2*t/l*(K+2)*ℓ ≤ 2*t/l*G at e₁
    linear_combination (norm := ring_nf) e₂ + im + c₂ + e₁ + hn
    exact le_rfl
  have h := mul_le_mul_of_nonneg_right net hg
  have h' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*t/l*ℓ by positivity)
  have id₄ : 2*t/l*ℓ*(l/2) = t*ℓ := by field_simp
  linarith only [h,h',id₄,sites]

end
end Erdos970.Research.Supply126
