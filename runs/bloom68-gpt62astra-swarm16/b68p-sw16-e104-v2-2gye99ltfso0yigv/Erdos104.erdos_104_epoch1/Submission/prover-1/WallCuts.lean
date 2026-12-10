import Submission.WallStrands
import Submission.WallFactors
import Submission.QuadStrands
noncomputable section
namespace WallCuts
open Polynomial Finset WallStrands QuadStrands RootStrands
open scoped Polynomial
attribute [local instance low] Classical.propDecidable
private theorem resNe {p q : Polynomial (Polynomial ℝ)} (hp : Irreducible p)
    (hy : p.natDegree ≠ 0) (hdiv : ¬ p ∣ q) : p.resultant q ≠ 0 := by
  let F := algebraMap (Polynomial ℝ) (RatFunc ℝ)
  have hf : Function.Injective F := IsFractionRing.injective _ _
  have hpr := hp.isPrimitive hy
  have hir := (hpr.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℝ)).mp hp
  have hnd : ¬ p.map F ∣ q.map F := fun h => hdiv ((hpr.dvd_iff_fraction_map_dvd_fraction_map _).mpr h)
  have hr := resultant_ne_zero _ _ ((hir.isCoprime_or_dvd (q.map F)).resolve_right hnd)
  intro h
  apply hr
  change (p.map F).resultant (q.map F) (p.map F).natDegree (q.map F).natDegree = 0
  rw [natDegree_map_eq_of_injective hf, natDegree_map_eq_of_injective hf, resultant_map_map, h, map_zero]
private theorem commonRoot {p q : Polynomial (Polynomial ℝ)} (hy : p.natDegree ≠ 0) {x y : ℝ}
    (hp : (fiber p x).IsRoot y) (hq : (fiber q x).IsRoot y) : (p.resultant q).IsRoot x := by
  obtain ⟨u, v, -, -, he⟩ := exists_mul_add_mul_eq_C_resultant p q le_rfl le_rfl (Or.inl hy)
  apply_fun (fun r => (r.map (evalRingHom x)).eval y) at he
  change (p.map (evalRingHom x)).eval y = 0 at hp
  change (q.map (evalRingHom x)).eval y = 0 at hq
  simpa only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hp, hq, zero_mul, add_zero,
    Polynomial.map_C, eval_C, coe_evalRingHom, IsRoot.def] using he.symm
abbrev Poly := MvPolynomial (Fin 2) ℝ
def read (p : Poly) (z : ℝ × ℝ) := MvPolynomial.eval ![z.1, z.2] p
def cutBound (D d : ℕ) : ℕ := (D+d)*(D+d)+d
def Controlled (c : Chart) (D : ℕ) := ∀ p : Poly, ∀ d : ℕ, p.totalDegree ≤ d →
  ZeroOrCuts c.I (cutBound D d) (fun t => read p (c.γ t))
private theorem controlGraph {c : Chart} {q : Polynomial (Polynomial ℝ)} {D : ℕ}
    (hc : c.IsGraph q) (hq : Irreducible q) (hy : q.natDegree ≠ 0)
    (hd : q.natDegree ≤ D) (hw : WallResultant.Width q D) : Controlled c D := by
  intro p d hpd
  let r := WallFactors.toIterated p
  have hval (t : ℝ) (ht : t ∈ c.I) : read p (c.γ t) = (fiber r t).eval (c.γ t).2 := by
    rw [read, ← WallFactors.eval_toIterated, (hc t ht).1]
  by_cases hdvd : q ∣ r
  · refine Or.inl fun t ht => ?_
    change read p (c.γ t) = 0
    rw [hval t ht]
    rcases hdvd with ⟨s, hs⟩
    have hh := (hc t ht).2
    change (q.map (evalRingHom t)).eval (c.γ t).2 = 0 at hh
    simp [hs, fiber, hh]
  · let f := q.resultant r
    have hne : f ≠ 0 := resNe hq hy hdvd
    have hy' := (WallFactors.natDegree_toIterated_le p).trans hpd
    have hw' := WallFactors.natDegree_coeff_toIterated_le p
    have hd' : f.natDegree ≤ (D+d)*(D+d) :=
      (WallResultant.natDegree_resultant_le _ _ _ _
        (fun i => (hw i).trans (Nat.le_add_right ..))
        (fun i => ((hw' i).trans hpd).trans (Nat.le_add_left ..))).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add hd hy'))
    refine Or.inr ⟨f.roots.toFinset, (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (hd'.trans (Nat.le_add_right ..))), fun t ht hh => ?_⟩
    change read p (c.γ t) = 0 at hh
    rw [hval t ht] at hh
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (commonRoot hy (hc t ht).2 hh))
private theorem controlVertical {c : Chart} {x : ℝ} (hc : c.IsVertical x) (D : ℕ) : Controlled c D := by
  intro p d hpd
  let r := fiber (WallFactors.toIterated p) x
  have hval (t : ℝ) : read p (c.γ t) = r.eval t := by
    rw [hc.2, read, ← WallFactors.eval_toIterated]
  by_cases h : r = 0
  · exact Or.inl fun t _ => (hval t).trans (by simp [h])
  · have hd : r.natDegree ≤ d := natDegree_map_le.trans ((WallFactors.natDegree_toIterated_le p).trans hpd)
    refine Or.inr ⟨r.roots.toFinset, (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (hd.trans (Nat.le_add_left ..))), fun t _ ht => ?_⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots h).mpr ((hval t).symm.trans ht))
theorem exists_controlled_cover (p : Poly) {D : ℕ} (hp : p ≠ 0) (hD : p.totalDegree ≤ D) :
    ∃ C : Finset Chart, C.card ≤ D*chartBound D ∧
      (∀ c ∈ C, Set.InjOn c.γ c.I ∧ Controlled c D) ∧
      ∀ x y, read p (x,y) = 0 → ∃ c ∈ C, c.Covers x y := by
  obtain ⟨S, hs, hr, haz⟩ := WallFactors.exists_irreducible_cover p hp hD
  have h (q : ↥S) := exists_chart_cover q.1 (hr _ q.2).1 (hr _ q.2).2.1 (hr _ q.2).2.2
  choose cs hcap hkind hcover using h
  refine ⟨univ.biUnion cs, (card_biUnion_le_card_mul _ _ _ fun i _ => hcap i).trans ?_, ?_, ?_⟩
  · simpa using Nat.mul_le_mul_right (chartBound D) hs
  · intro c hc
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
    rcases hkind i c hi with ⟨hdy, hg⟩ | ⟨x, hv⟩
    · refine ⟨fun u hu v hv hev => ((hg u hu).1.symm.trans (congrArg Prod.fst hev)).trans
          (hg v hv).1, controlGraph hg (hr _ i.2).1 hdy (hr _ i.2).2.1 (hr _ i.2).2.2⟩
    · exact ⟨fun u _ v _ hev => by simpa only [hv.2, Prod.mk.injEq, true_and] using hev,
        controlVertical hv D⟩
  · intro x y hh
    obtain ⟨q, hq, hxy⟩ := (haz x y).mp hh
    obtain ⟨c, hc, ha⟩ := hcover ⟨q,hq⟩ x y hxy
    exact ⟨c, mem_biUnion.mpr ⟨_, mem_univ _, hc⟩, ha⟩
end WallCuts
