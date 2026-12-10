import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Split each neighbor list into consecutive blocks. Each old edge lifts once,
and no clone has two neighbors with the same old label. -/
namespace TuranTheta
open Finset SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Clones (D : ℕ) := (v : V) × Fin (G.degree v / D + 1)

noncomputable def serial (v : V) : G.neighborSet v ≃ Fin (G.degree v) :=
  Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree v)

noncomputable def block (D : ℕ) {v w : V} (h : G.Adj v w) : Fin (G.degree v / D + 1) :=
  ⟨(serial G v ⟨w,h⟩).val / D, Nat.lt_succ_of_le (Nat.div_le_div_right (serial G v ⟨w,h⟩).isLt.le)⟩

def splitGraph (D : ℕ) : SimpleGraph (Clones G D) where
  Adj a b := ∃ h : G.Adj a.1 b.1, a.2 = block G D h ∧ b.2 = block G D h.symm
  symm.symm _ _ := fun ⟨h,ha,hb⟩ ↦ ⟨h.symm,hb,ha⟩
  loopless.irrefl _ := fun ⟨h,_,_⟩ ↦ G.loopless.irrefl _ h

lemma split_local {D : ℕ} {a b c : Clones G D} (hb : (splitGraph G D).Adj a b)
    (hc : (splitGraph G D).Adj a c) (he : b.1 = c.1) : b = c := by
  obtain ⟨v,i⟩ := b; obtain ⟨w,j⟩ := c; change v = w at he; subst w
  obtain ⟨h,_,hi⟩ := hb; obtain ⟨g,_,hj⟩ := hc
  exact congrArg (Sigma.mk v) (hi.trans hj.symm)

open scoped Classical in
theorem split_degree (D : ℕ) (hD : 0 < D) (a : Clones G D) : (splitGraph G D).degree a ≤ D := by
  let code (b : (splitGraph G D).neighborSet a) : Fin (G.degree a.1) :=
    serial G a.1 ⟨b.val.1,b.property.choose⟩
  let f (b : (splitGraph G D).neighborSet a) : Fin D := ⟨(code b).val % D, Nat.mod_lt _ hD⟩
  have hdiv (b : (splitGraph G D).neighborSet a) : (code b).val / D = a.2.val :=
    congrArg Fin.val b.property.choose_spec.1.symm
  have hinj : Function.Injective f := by
    intro b c he
    have hmod := congrArg Fin.val he
    change (code b).val % D = (code c).val % D at hmod
    have hnum : code b = code c := by
      apply Fin.ext
      have h₁ := Nat.mod_add_div (code b).val D
      have h₂ := Nat.mod_add_div (code c).val D
      exact h₁.symm.trans (by rw [hmod, hdiv b, ← hdiv c, h₂])
    exact Subtype.ext (split_local G b.prop c.prop (congrArg Subtype.val ((serial G _).injective hnum)))
  rw [← (splitGraph G D).card_neighborSet_eq_degree]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

open scoped Classical in
theorem split_darts (D : ℕ) : ∑ v, G.degree v ≤ ∑ a, (splitGraph G D).degree a := by
  rw [← G.dart_card_eq_sum_degrees, ← (splitGraph G D).dart_card_eq_sum_degrees]
  let f (d : G.Dart) : (splitGraph G D).Dart :=
    ⟨(⟨d.fst,block G D d.adj⟩, ⟨d.snd,block G D d.adj.symm⟩), ⟨d.adj,rfl,rfl⟩⟩
  exact Fintype.card_le_of_injective f (fun a b he ↦ Dart.ext _ _
    (congrArg (fun d : (splitGraph G D).Dart ↦ (d.fst.1,d.snd.1)) he))

lemma card_clones (D : ℕ) (hD : 0 < D) : Fintype.card (Clones G D) ≤
    (∑ v, G.degree v) / D + Fintype.card V := by
  simp only [Clones, Fintype.card_sigma, Fintype.card_fin, sum_add_distrib, sum_const,
    card_univ, smul_eq_mul, mul_one, Nat.add_le_add_iff_right]
  apply (Nat.le_div_iff_mul_le hD).mpr
  rw [sum_mul]; exact sum_le_sum fun v _ ↦ Nat.div_mul_le_self _ _

end TuranTheta
