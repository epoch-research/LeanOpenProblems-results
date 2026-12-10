import Mathlib

/-! Mixed-degree elimination in `(z, conjugate z)`. Projection to `z` is
already injective on the physical base, even on different monotonicity arcs.
Separately, true coincidences of two rational graphs use a UNIVARIATE bill. -/
namespace Research104.FiberSweep
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate

abbrev Bi := Polynomial (Polynomial ℂ)
abbrev atBase (x : ℂ) : Bi →+* ℂ := (evalRingHom (conj x)).comp (mapRingHom (evalRingHom x))

def Box (D : ℕ) (F : Bi) := F.natDegree ≤ D ∧ ∀ i, (F.coeff i).natDegree ≤ D

theorem mixed_degree {d L : ℕ} {q F : Bi} (hq : Box d q) (hF : Box L F) :
    (q.resultant F).natDegree ≤ 2*d*L := by
  let m := q.natDegree; let n := F.natDegree
  let M := q.sylvester F m n
  have entry (i : Fin (m+n)) (j : Fin (m+n)) :
      (M i j).natDegree ≤ Fin.addCases (fun _ : Fin m => L) (fun _ : Fin n => d) j := by
    induction j using Fin.addCases with
    | left j => simp only [M,sylvester,Matrix.of_apply,Fin.addCases_left]; split <;> simp [hF.2]
    | right j => simp only [M,sylvester,Matrix.of_apply,Fin.addCases_right]; split <;> simp [hq.2]
  change M.det.natDegree ≤ _; rw [Matrix.det_apply]; apply natDegree_sum_le_of_forall_le
  intro σ _
  calc
    _ ≤ (∏ i, M (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    _ ≤ ∑ i, (M (σ i) i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i, Fin.addCases (fun _ : Fin m => L) (fun _ : Fin n => d) i := sum_le_sum fun _ _ => entry _ _
    _ = m*L+n*d := by rw [Fin.sum_univ_add]; simp
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right L hq.1,Nat.mul_le_mul_right d hF.1]

theorem base_eliminant {d L : ℕ} {q F : Bi} (hi : Irreducible q) (hd : 0 < q.natDegree)
    (hq : Box d q) (hF : Box L F) (hn : ¬q ∣ F) :
    ∃ E : Finset ℂ, E.card ≤ 2*d*L ∧ ∀ x, atBase x q = 0 → atBase x F = 0 → x ∈ E := by
  let φ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  have prim := hi.isPrimitive hd.ne'
  have ir : Irreducible (q.map φ) := prim.irreducible_iff_irreducible_map_fraction_map.mp hi
  have cop : IsCoprime (q.map φ) (F.map φ) := ir.coprime_iff_not_dvd.mpr
    (fun h => hn (prim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc ℂ) h))
  have nz := resultant_ne_zero _ _ cop
  rw [natDegree_map_eq_of_injective inj,natDegree_map_eq_of_injective inj,resultant_map_map] at nz
  have nz' : q.resultant F ≠ 0 := fun e => nz (by rw [e,map_zero])
  refine ⟨(q.resultant F).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (mixed_degree hq hF)),?_⟩
  obtain ⟨R,S,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant q F le_rfl le_rfl (Or.inl hd.ne')
  intro x hqx hfx; apply Multiset.mem_toFinset.mpr; apply (mem_roots nz').mpr
  have e := congrArg (atBase x) h
  simp only [map_add,map_mul,hqx,hfx,zero_mul,add_zero] at e
  simpa [atBase] using e.symm

structure Graph where
  num : Polynomial ℂ
  den : Polynomial ℂ

def Graph.val (f : Graph) (x : ℂ) := f.num.eval x / f.den.eval x

def Graph.Distinct (f g : Graph) : Prop := f.num*g.den ≠ g.num*f.den

def Graph.Hit (f g : Graph) (x : ℂ) : Prop :=
  f.den.eval x ≠ 0 ∧ g.den.eval x ≠ 0 ∧ f.val x = g.val x

theorem meeting_pool {f g : Graph} (h : f.Distinct g) {D : ℕ}
    (hf : f.num.natDegree ≤ D ∧ f.den.natDegree ≤ D)
    (hg : g.num.natDegree ≤ D ∧ g.den.natDegree ≤ D) :
    ∃ E : Finset ℂ, E.card ≤ 2*D ∧ ∀ x, f.Hit g x → x ∈ E := by
  let P := f.num*g.den-g.num*f.den
  have hp : P ≠ 0 := sub_ne_zero.mpr h
  have hd : P.natDegree ≤ 2*D := (natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (by linarith [hf.1,hg.2]))
    (natDegree_mul_le.trans (by linarith [hg.1,hf.2])))
  refine ⟨P.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd),?_⟩
  rintro x ⟨a,b,e⟩; apply Multiset.mem_toFinset.mpr; apply (mem_roots hp).mpr
  simpa [P,IsRoot,sub_eq_zero] using (div_eq_div_iff a b).mp e

/-- Counts *all* ordered pair participations over the requested base sets, not
one elimination bill per wall. Injectivity is on actual complex base points. -/
theorem global_meetings {G X : Type*} [Fintype G] [Fintype X] (f : G → Graph)
    (x : X → ℂ) (hx : Function.Injective x) (D : ℕ)
    (hd : ∀ i, (f i).num.natDegree ≤ D ∧ (f i).den.natDegree ≤ D)
    (ne : ∀ i j, i ≠ j → (f i).Distinct (f j)) :
    ∑ z, ((univ : Finset (G × G)).filter fun ij => ij.1 ≠ ij.2 ∧ (f ij.1).Hit (f ij.2) (x z)).card
      ≤ 2*D*Fintype.card G^2 := by
  simp_rw [card_filter]; rw [sum_comm]; calc
    _ ≤ ∑ _ : G × G, 2*D := by
      apply sum_le_sum; rintro ⟨i,j⟩ _; rw [←card_filter]
      by_cases e : i=j
      · simp [e]
      · obtain ⟨E,hE,h⟩ := meeting_pool (ne i j e) (hd i) (hd j)
        exact (card_le_card_of_injOn x (fun _ hz => h _ (mem_filter.mp hz).2.2) hx.injOn).trans hE
    _ = _ := by simp [pow_two]; ring

end
end Research104.FiberSweep
