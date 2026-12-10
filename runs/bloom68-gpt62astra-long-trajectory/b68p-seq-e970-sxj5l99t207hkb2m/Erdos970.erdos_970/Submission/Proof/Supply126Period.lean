import Submission.Proof.Supply126Square
import Mathlib.Data.Nat.ChineseRemainder

/-! # Complete physical period of the unnormalised flat Selberg square

The CRT product step follows `RowSieveOrthogonality.sum_period_prod`'s proof;
we need exact local second moments rather than the incomplete-period upper bound.
-/
namespace Erdos970.Research.Supply126
open Finset Brun Brun.Sharp
noncomputable section

/-- Over a complete period, distinct prime coordinates are independent. -/
theorem sum_period_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (g : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (∏ p ∈ s, p), ∏ p ∈ s, g p (i % p)) =
      ∏ p ∈ s, ∑ j ∈ range p, g p j := by
  classical
  let D := ∏ p ∈ s, p
  let f (i : Fin D) (p : s) : Fin p.val := ⟨i.val % p.val, Nat.mod_lt _ (hs _ p.2).pos⟩
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card f).2
    constructor
    · intro a
      let b (p : ℕ) := if h : p ∈ s then (a ⟨p, h⟩).val else 0
      let u := Nat.chineseRemainderOfFinset b id s (fun p hp ↦ (hs p hp).ne_zero)
        (fun p hp q hq hpq ↦ (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
      refine ⟨⟨u.val, Nat.chineseRemainderOfFinset_lt_prod _ _ _ _⟩, ?_⟩
      funext p
      apply Fin.ext
      have hu : u.val % p.val = b p.val % p.val := u.property _ p.property
      simpa only [f, b, dif_pos p.property, Nat.mod_eq_of_lt (a p).isLt] using hu
    · simp only [Fintype.card_pi, Fintype.card_fin]
      exact (prod_coe_sort s id).symm
  calc
    _ = ∑ i : Fin D, ∏ p : s, g p.val (f i p).val := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ∏ p ∈ s, g p (i % p))]
      exact sum_congr rfl fun i _ ↦ (prod_coe_sort s (fun p ↦ g p (i.val % p))).symm
    _ = ∑ a : ((p : s) → Fin p.val), ∏ p : s, g p.val (a p).val :=
      Fintype.sum_bijective f hf _ _ (fun _ ↦ rfl)
    _ = ∏ p : s, ∑ j : Fin p.val, g p.val j.val :=
      (Fintype.prod_sum (fun (p : s) (j : Fin p.val) ↦ g p.val j.val)).symm
    _ = _ := by
      simp_rw [Fin.sum_univ_eq_sum_range]
      exact prod_coe_sort s (fun p ↦ ∑ j ∈ range p, g p j)

private def pole (a : ℕ → ℕ) (p v : ℕ) : ℝ :=
  (if v=a p%p then 1-(p:ℝ) else 1)*((p:ℝ)-1)⁻¹
private def padded (a : ℕ → ℕ) (A : Finset ℕ) (p v : ℕ) : ℝ := if p ∈ A then pole a p v else 1

private theorem pole_moments (a : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ v ∈ range p, pole a p v)=0 ∧
    (∑ v ∈ range p, (pole a p v)^2)=(p:ℝ)*((p:ℝ)-1)⁻¹ := by
  have h := Nat.mod_lt (a p) hp.pos
  have hh : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  let d := ((p:ℝ)-1)⁻¹
  have h₁ (v : ℕ) : pole a p v = d - (if v=a p%p then (p:ℝ)*d else 0) := by unfold pole; split_ifs <;> dsimp [d] <;> ring
  have h₂ (v : ℕ) : (pole a p v)^2 = d^2 + (if v=a p%p then ((p:ℝ)^2-2*p)*d^2 else 0) := by
    rw [h₁]; split_ifs <;> ring
  constructor
  · simp_rw [h₁]; simp [sum_sub_distrib,h]
  · simp_rw [h₂]; simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq',mem_range,h,if_true]
    dsimp only [d]; field_simp [(sub_pos.mpr hh).ne']; ring

private theorem padded_diag (a : ℕ → ℕ) {A U : Finset ℕ} (sub : A ⊆ U) (hU : ∀ p ∈ U, p.Prime) :
    (∏ p ∈ U, ∑ v ∈ range p, padded a A p v * padded a A p v) = (denom U:ℝ)*wt A := calc
  _ = ∏ p ∈ U, ((p:ℝ) * (if p ∈ A then ((p:ℝ)-1)⁻¹ else 1)) := by
    apply prod_congr rfl; intro p hp
    by_cases hh : p ∈ A
    · simpa [padded,hh,← sq] using (pole_moments a (hU p hp)).2
    · simp [padded,hh]
  _ = _ := by rw [prod_mul_distrib,prod_ite_mem,inter_eq_right.mpr sub,denom,Nat.cast_prod,wt]

private theorem padded_pair (a : ℕ → ℕ) {A B U : Finset ℕ} (ha : A ⊆ U) (hb : B ⊆ U) (hU : ∀ p ∈ U, p.Prime) :
    (∏ p ∈ U, ∑ v ∈ range p, padded a A p v * padded a B p v) =
      (denom U:ℝ)*(if A=B then wt A else 0) := by
  by_cases he : A=B
  · subst B; simpa only [if_true] using padded_diag a ha hU
  · rw [if_neg he,mul_zero]
    obtain ⟨p,h⟩ := not_forall.mp (Finset.ext_iff.not.mp he)
    by_cases hp : p ∈ A
    · have hn : p ∉ B := fun hh => h (iff_of_true hp hh)
      apply prod_eq_zero (ha hp); simpa only [padded,if_pos hp,if_neg hn,mul_one] using (pole_moments a (hU p (ha hp))).1
    · have hh : p ∈ B := by by_contra hn; exact h (iff_of_false hp hn)
      apply prod_eq_zero (hb hh); simpa only [padded,if_neg hp,if_pos hh,one_mul] using (pole_moments a (hU p (hb hh))).1

/-- Exact physical pair mean on any common prime period (arbitrary installed
digits, which may depend on the owner). -/
theorem period_pair (a : ℕ → ℕ) {j k : ℕ} {U : Finset ℕ} (hj : j.primeFactors ⊆ U)
    (hk : k.primeFactors ⊆ U) (hU : ∀ p ∈ U, p.Prime) :
    (∑ n ∈ range (denom U), Xterm (fun p => n%p=a p%p) j * Xterm (fun p => n%p=a p%p) k) =
      (denom U:ℝ)*(if j.primeFactors=k.primeFactors then wt j.primeFactors else 0) := by
  classical
  have repr {d : ℕ} (sub : d.primeFactors ⊆ U) (n : ℕ) :
      Xterm (fun p => n%p=a p%p) d = ∏ p ∈ U, padded a d.primeFactors p (n%p) := by
    simp only [padded,prod_ite_mem,inter_eq_right.mpr sub,Xterm,pole]
    refine prod_congr rfl fun p _ => ?_
    by_cases he : n%p=a p%p <;> simp only [he,if_true,if_false]
  simp_rw [repr hj,repr hk,← prod_mul_distrib]
  exact (sum_period_prod U hU _).trans (padded_pair a hj hk hU)

/-- Counting measure identity: dividing by `denom U` gives exactly `G`,
including ordinary-extra, extra-extra and shared-prime pairs. -/
theorem period_square (a : ℕ → ℕ) {J U : Finset ℕ} (sf : ∀ j ∈ J, Squarefree j)
    (sub : ∀ j ∈ J, j.primeFactors ⊆ U) (hU : ∀ p ∈ U, p.Prime) :
    (∑ n ∈ range (denom U), (∑ j ∈ J, Xterm (fun p => n%p=a p%p) j)^2) = (denom U:ℝ)*phiMass J := calc
  _ = ∑ j ∈ J, ∑ k ∈ J, ∑ n ∈ range (denom U), Xterm (fun p => n%p=a p%p) j * Xterm (fun p => n%p=a p%p) k := by
    simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]
  _ = (denom U:ℝ)*(∑ j ∈ J, ∑ k ∈ J, if j.primeFactors=k.primeFactors then wt j.primeFactors else 0) := by
    simp only [mul_sum]; exact sum_congr rfl fun j hj => sum_congr rfl fun k hk => period_pair a (sub _ hj) (sub _ hk) hU
  _ = _ := by rw [square_diagonal J sf]

end
end Erdos970.Research.Supply126
