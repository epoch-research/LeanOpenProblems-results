import Submission.BoseAlgebra

/-!
# Bose–Chowla in a finite cyclic group

For every finite field extension of degree `r ≥ 2`, the logarithms of the
`q` elements `g - a` form a modular B_r set of size `q`.  The proof uses a
multiplicative generator `g` and the full multiset polynomial lemma.
-/

open Polynomial
open scoped Polynomial

namespace BoseCyclic

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The generator is not in the base field when the extension has degree at
least two. -/
lemma generator_not_mem_base [Finite K] (g : Kˣ)
    (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (hdegree : 2 ≤ Module.finrank F K) :
    (g : K) ∉ (algebraMap F K).range := by
  intro h
  have hmin : (minpoly F (g : K)).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr h
  have hgen := BoseAlgebra.generator_minpoly_degree (F := F) g hg
  omega

/-- The affine line through a generator consists of nonzero field elements. -/
def shiftedUnit [Finite K] (g : Kˣ)
    (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (hdegree : 2 ≤ Module.finrank F K) (a : F) : Kˣ :=
  Units.mk0 ((g : K) - algebraMap F K a) (by
    intro h
    apply generator_not_mem_base (F := F) g hg hdegree
    exact ⟨a, (sub_eq_zero.mp h).symm⟩)

lemma shiftedUnit_injective [Finite K] (g : Kˣ)
    (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (hdegree : 2 ≤ Module.finrank F K) :
    Function.Injective (shiftedUnit (F := F) g hg hdegree) := by
  intro a b h
  have h' : (g : K) - algebraMap F K a = (g : K) - algebraMap F K b :=
    congrArg (fun u : Kˣ => (u : K)) h
  exact (algebraMap F K).injective (sub_right_inj.mp h')

/-- There is an injection `F ↪ ZMod (|K|-1)` whose `r`-term multiset sums are
injective.  The logarithm is taken with respect to the same multiplicative
generator used in the affine line. -/
theorem bose_embedding [Finite F] [Finite K] {r : ℕ} (hr : 2 ≤ r)
    (hdegree : Module.finrank F K = r) :
    ∃ e : F ↪ ZMod (Nat.card K - 1),
      ∀ s t : Multiset F, s.card = r → t.card = r →
        (s.map e).sum = (t.map e).sum → s = t := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hd : 2 ≤ Module.finrank F K := by omega
  have hgen : (minpoly F (g : K)).natDegree = r := by
    rw [BoseAlgebra.generator_minpoly_degree g hg, hdegree]
  have hc : Nat.card (Additive Kˣ) = Nat.card K - 1 := by
    rw [Nat.card_congr (Additive.toMul : Additive Kˣ ≃ Kˣ), Nat.card_units]
  let E : ZMod (Nat.card K - 1) ≃+ Additive Kˣ :=
    zmodAddEquivOfGenerator (G := Additive Kˣ) (g := Additive.ofMul g) hg hc
  let U : F → Kˣ := shiftedUnit g hg hd
  let L : F → ZMod (Nat.card K - 1) := fun a => E.symm (Additive.ofMul (U a))
  have hL : Function.Injective L := by
    intro a b hab
    have hu : U a = U b := Additive.ofMul.injective (E.symm.injective hab)
    exact shiftedUnit_injective g hg hd hu
  let e : F ↪ ZMod (Nat.card K - 1) := ⟨L, hL⟩
  refine ⟨e, ?_⟩
  intro s t hs ht heq
  have hsum : (s.map (fun a => Additive.ofMul (U a))).sum =
      (t.map (fun a => Additive.ofMul (U a))).sum := by
    apply E.symm.injective
    change (s.map L).sum = (t.map L).sum at heq
    simpa only [map_multiset_sum, Multiset.map_map, Function.comp_def, L] using heq
  have hsum_field (m : Multiset F) :
      ((Additive.toMul (m.map (fun a => Additive.ofMul (U a))).sum : Kˣ) : K) =
        (m.map (fun a => (g : K) - algebraMap F K a)).prod := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
          toMul_add, Equiv.symm_apply_apply, Units.val_mul]
        rw [ih]
        rfl
  have hprod : (s.map (fun a => (g : K) - algebraMap F K a)).prod =
      (t.map (fun a => (g : K) - algebraMap F K a)).prod := by
    rw [← hsum_field s, ← hsum_field t, hsum]
  exact BoseAlgebra.linear_product_injective (g : K) (by omega) (by omega) s t hs ht hprod

#print axioms generator_not_mem_base
#print axioms shiftedUnit
#print axioms shiftedUnit_injective
#print axioms bose_embedding

end BoseCyclic
