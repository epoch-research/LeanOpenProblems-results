import Submission.Proof.Support20
import Submission.Proof.ArmSupport23

/-! Turn two harmonic shelves into a divisor support with an explicit orthogonal-model gain. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shell20
open Finset
noncomputable section

/-- Only the major shelf is retained in the support definition; the minor shelf
is used solely to prove the lower bound, not to impose any coefficient conditions.
All quantitative hypotheses on sector widths are ordinary integer product bounds.

If `A` and `Q` have fixed positive harmonic mass and consist of primes tending to
infinity, any fixed `r` admits a fixed sufficiently small `u > 0` in these tests.
Pick `V/R` equal to an arbitrary fixed log power; the last conclusion then gives
an arbitrarily large prescribed coefficient of `log log R` in the model mass. -/
theorem two_shelf_gain (A Q E : Finset ℕ) (r a₀ a₁ q₀ q₁ R U V : ℕ) (u : ℝ)
    (hR : 0<R) (hur : U≤R) (hu : 0≤u)
    (hgood : ∀ p ∈ A∪Q, Nat.Prime p ∧ p∉E ∧ p≤R ∧ (p:ℝ)⁻¹≤u)
    (hsep : Disjoint A Q) (ha : ∀ p∈A, a₀≤p ∧ p≤a₁) (hq : ∀ p∈Q, q₀≤p ∧ p≤q₁)
    (hA : u≤∑ p∈A, (p:ℝ)⁻¹) (hQ : (2*r)*u ≤ ∑ p∈Q, (p:ℝ)⁻¹)
    (hsmall : (r+1)*(2*u) ≤ 1/200)
    (hN : a₁*q₁^r ≤ R) (hU : 2*V ≤ U*(a₀*q₀^r)) :
    ∃ A' ⊆ A, u ≤ ∑ p∈A', (p:ℝ)⁻¹ ∧
      ∀ n : ℕ, 2^n*R ≤ V → n*(u^(r+1)/160) ≤ totMass (extra R V A' E U) := by
  classical
  let w := fun p : ℕ ↦ (p:ℝ)⁻¹
  obtain ⟨A',hA',hlo,hup⟩ := extract_band w hu hu hA (fun p hp ↦ (hgood p (mem_union_left Q hp)).2.2.2)
  obtain ⟨sectors,hqs,hqmass,hd⟩ := split_band Q w r hu hu (by linarith : (r:ℝ)*(u+u) ≤ ∑ i∈Q,w i)
    (fun p hp ↦ (hgood p (mem_union_right A hp)).2.2.2)
  let s := Fin.cons (α:=fun _ ↦ Finset ℕ) A' sectors
  have hsub (i : Fin (r+1)) : s i ⊆ A∪Q := Fin.cases (hA'.trans subset_union_left) (fun j ↦ (hqs j).trans subset_union_right) i
  have hd' : ∀ ⦃i j : Fin (r+1)⦄, i≠j → Disjoint (s i) (s j) := by
    intro i j hij
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (hij rfl).elim
    · exact hsep.mono hA' (hqs _)
    · exact hsep.symm.mono (hqs _) hA'
    · exact hd (fun e ↦ hij (congrArg Fin.succ e))
  let B : Bank (Fin (r+1)) := ⟨s,fun i p hp ↦ (hgood p (hsub i hp)).1,hd'⟩
  have hsm (i : Fin (r+1)) : u ≤ ∑p∈B.shelf i,w p ∧ ∑p∈B.shelf i,w p ≤ u+u :=
    Fin.cases ⟨hlo,hup⟩ hqmass i
  have htg : B.tags ⊆ A∪Q := by
    intro p hp; obtain ⟨i,_,h⟩ := mem_biUnion.mp hp; exact hsub i h
  have hund : ∑ p∈ B.tags, (p:ℝ)⁻¹ ≤ 1/200 := calc
    _ = ∑ i, ∑ p∈B.shelf i, w p := sum_biUnion (fun i _ j _ h ↦ B.disj h)
    _ ≤ ∑ _i : Fin (r+1), (u+u) := sum_le_sum (fun i _ ↦ (hsm i).2)
    _ ≤ _ := by simp; nlinarith
  have hmass : u^(r+1) ≤ B.mass := calc
    _ = ∏ _i : Fin (r+1), u := by simp
    _ ≤ _ := prod_le_prod (fun _ _ ↦ hu) (fun i _ ↦ (hsm i).1)
  have pr (f : B.Choice) : a₀*q₀^r ≤ B.prodTag f ∧ B.prodTag f ≤ a₁*q₁^r := by
    have hz := ha _ (hA' (f 0).property)
    have hq' (i : Fin r) := hq _ (hqs i (f i.succ).property)
    rw [Bank.prodTag, Fin.prod_univ_succ]
    constructor
    · apply Nat.mul_le_mul hz.1
      simpa using (prod_le_prod' (s:=univ) (fun i _ ↦ (hq' i).1))
    · apply Nat.mul_le_mul hz.2
      simpa using (prod_le_prod' (s:=univ) (fun i _ ↦ (hq' i).2))
  have eU (f : B.Choice) : 2*(V/B.prodTag f) ≤ U := by
    apply Nat.le_of_mul_le_mul_right _ (B.prodTag_pos f)
    calc
      _ = 2*((V/B.prodTag f)*B.prodTag f) := Nat.mul_assoc ..
      _ ≤ 2*V := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ ≤ _ := hU.trans (Nat.mul_le_mul_left _ (pr f).1)
  refine ⟨A',hA',hlo,?_⟩
  intro n hn
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmass (by norm_num)) n.cast_nonneg).trans
    (B.extension_gain 0 hR hn (disjoint_left.mpr (fun p hp he ↦ (hgood p (htg hp)).2.1 he))
      (fun p hp ↦ (hgood p (htg hp)).2.2.1) hur (fun f ↦ (pr f).2.trans hN) eU hund)

end
end Erdos970.Shell20
