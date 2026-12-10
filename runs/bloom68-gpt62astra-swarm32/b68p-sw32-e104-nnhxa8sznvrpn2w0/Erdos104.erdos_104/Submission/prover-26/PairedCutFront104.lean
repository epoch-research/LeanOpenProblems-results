import Submission.PairedCutEnd104

/-! Transcendental endpoint coordinates for one and the same physical sampler.
No general-position assumption on either set of true primary labels. -/
namespace Erdos104.PairedCut
open Filter Finset Set PacketGerm DenseSampling TwinTransfer
open scoped EuclideanGeometry ComplexConjugate
noncomputable section

variable {I : Type*} {n : I → ℕ} {U : Ultrafilter I} {V : Ultrafilter (I × ℝ²)}
  {w : I → Finset ℝ²} {hN : ∀ᶠ i in U, 0 < (n i)^2}

private lemma unit_fiber_cap {S : Finset ℝ²} {f g : ℝ²→ℝ²} {n : ℕ}
    (hc : (S.image g).card ≤ n) (hd : ∀q∈S, f q ≠ g q)
    (hu : ∀ q∈S, dist q (f q) = 1) (hv : ∀ q∈S,dist q (g q) = 1) (v : ℂ) :
    (S.filter fun q => cd (f q)=v).card ≤ 2*n := by
  let e := toPlane.symm
  have hcap := CircleCollisions8.geometric_pair_cap S e (e ∘ f) (e ∘ g) e.injective.injOn
    (fun q hq => e.injective.ne (hd q hq)) (fun q hq => (inc_coords_iff _ _).2 (hu q hq))
    (fun q hq => (inc_coords_iff _ _).2 (hv q hq))
  apply (card_le_mul_card_image_of_maps_to (s:=S.filter (fun q => cd (f q)=v)) (t:=S.image g)
    (f:=g) (fun q hq => mem_image_of_mem g (mem_filter.mp hq).1) 2 ?_).trans (Nat.mul_le_mul_left _ hc)
  intro b _
  apply (card_le_card ?_).trans (hcap (v.re,v.im) (e b))
  intro q hq
  obtain ⟨hs,hb⟩ := mem_filter.mp hq
  obtain ⟨hs,he⟩ := mem_filter.mp hs
  exact CollisionPairs8.mem_pairFiber.mpr ⟨hs,congrArg (fun z : ℂ => (z.re,z.im)) he,congrArg e hb⟩

private theorem trans_of_fiber_cap (hV : ↑V ≤ coDense U (fun i => n i^2) w hN) (grow : Tendsto n U atTop)
    (p : I → ℝ² → ℝ²) (L : ℕ) (hc : ∀ᶠ i in U, ∀ v : ℂ, ((w i).filter (fun q => cd (p i q)=v)).card ≤ L*n i) :
    letI := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
    Transcendental (K U ℂ) (split V (zs p) 0) := by
  intro halg
  obtain ⟨k,hk⟩ := PacketCurve.heavy_scalar hV (zs p) halg
  obtain ⟨i,hp,hi,cap⟩ := ((grow.eventually (eventually_ge_atTop (k*L+1))).and (hk.and hc)).exists
  obtain ⟨v,hv⟩ := hi
  have h := hv.trans (Nat.mul_le_mul_left k (cap v))
  rw [sq,←mul_assoc] at h
  exact (Nat.not_le_of_gt (Nat.lt_of_succ_le hp)) (Nat.le_of_mul_le_mul_right h (by omega))

/-- Injectivity of actual marked centers and the two-circle bound give both
transcendental first split coordinates. The two-role center domains may overlap. -/
theorem endpoints_trans (m : I → CleanTwin.Marks) (hV : ↑V ≤ coDense U (fun i => n i^2) w hN) (grow : Tendsto n U atTop)
    (hs : ∀ᶠ i in U, w i ⊆ (m i).sites) (hn : ∀ᶠ i in U, (m i).Budget (n i)) :
    letI := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
    Transcendental (K U ℂ) (split V (zs (fun i => (m i).a)) 0) ∧
      Transcendental (K U ℂ) (split V (zs (fun i => (m i).b)) 0) := by
  constructor
  · apply trans_of_fiber_cap hV grow _ 2
    filter_upwards [hs,hn] with i hi hn
    exact fun v => unit_fiber_cap (hn.restrict hi).2.1 (fun q hq => (m i).ab_ne q (hi hq))
      (fun q hq => (m i).unit_a q (hi hq)) (fun q hq => (dist_comm ..).trans ((m i).unit_b q (hi hq))) v
  · apply trans_of_fiber_cap hV grow _ 2
    filter_upwards [hs,hn] with i hi hn
    exact fun v => unit_fiber_cap (hn.restrict hi).1 (fun q hq => Ne.symm ((m i).ab_ne q (hi hq)))
      (fun q hq => (dist_comm ..).trans ((m i).unit_b q (hi hq))) (fun q hq => (m i).unit_a q (hi hq)) v

open MvPolynomial

open scoped Classical in
/-- On the field of stage germs, bounded degree allows the entire varying
polynomial to be represented by a single polynomial over the base field.
`polyRep` need not be a ring section; finitely many coefficient equalities suffice. -/
private theorem bounded_rep {J : Type*} [Fintype J] {U : Ultrafilter I} {D : ℕ}
    (P : I → MvPolynomial J ℂ) (hp : ∀ᶠ i in U, P i ≠ 0) (hd : ∀ᶠ i in U, (P i).totalDegree ≤ D) :
    ∃ Q : MvPolynomial J (K U ℂ), Q≠0 ∧ ∀ᶠ i in U, polyRep Q i = P i := by
  let B : Finset (J →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ => D))
  let c (d : J →₀ ℕ) : K U ℂ := ((fun i => coeff d (P i)) : K U ℂ)
  let Q := ∑ d ∈ B, monomial d (c d)
  have coeffQ (m : J →₀ ℕ) : coeff m Q = if m∈B then c m else 0 := by
    simp [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  have subQ : Q.support ⊆ B := fun d hd => by
    by_contra hn; exact (mem_support_iff.mp hd) (by simp only [coeffQ,if_neg hn])
  have subP : ∀ᶠ i in U, (P i).support ⊆ B := by
    filter_upwards [hd] with i hi
    exact fun d hd => Finset.mem_Iic.mpr (fun t => (le_degreeOf_of_mem_support t hd).trans ((degreeOf_le_totalDegree (P i) t).trans hi))
  have coeffEq (d : ↑B) : ∀ᶠ i in U, coeff (d : J→₀ℕ) (polyRep Q i) = coeff d.val (P i) := by
    apply Germ.coe_eq.mp
    exact (germ_coeff_polyRep Q d.val).trans ((coeffQ d.val).trans (if_pos d.property))
  have hQ : ∀ᶠ i in U, polyRep Q i = P i := by
    filter_upwards [Filter.eventually_all.mpr coeffEq,subP] with i hi hpi
    ext d
    by_cases h : d∈B
    · exact hi ⟨d,h⟩
    · rw [notMem_support_iff.mp (fun hd => h (subQ (support_polyRep_subset Q i hd))),
        notMem_support_iff.mp (fun hd => h (hpi hd))]
  obtain ⟨i,hi,hPi⟩ := (hQ.and hp).exists
  refine ⟨Q,fun h => hPi ?_,hQ⟩
  have sub := support_polyRep_subset Q i
  rw [hi,h,support_zero] at sub
  exact support_eq_empty.mp (Finset.subset_empty.mp sub)

/-- A real Cartesian equation of bounded degree on the chosen role makes its
split coordinates algebraically dependent. Its coefficients are allowed to vary
arbitrarily with the stage. Its zero event need only hold in the chosen sample. -/
theorem not_dom_of_supported (hV : ↑V ≤ coDense U (fun i => n i^2) w hN)
    (p : I → ℝ²→ℝ²) {D : ℕ} (F : I → MvPolynomial (Fin 2) ℝ)
    (hd : ∀ᶠ i in U,F i ≠ 0 ∧ (F i).totalDegree ≤ D)
    (hz : ∀ᶠ j : I×ℝ² in V, let P := p j.1 j.2; eval ![P 0,P 1] (F j.1)=0) :
    letI := pullAlgebra (C:=ℂ) Prod.fst (tendsto_fst hV)
    ¬ AlgebraicIndependent (K U ℂ) (split V (zs p)) := by
  let := pullAlgebra (C:=ℂ) Prod.fst (tendsto_fst hV)
  let P := ScalarProjection8.equationZW ∘ F
  have hp := hd.mono (fun i hi => ScalarProjection8.equationZW_ne_zero hi.1)
  have hdeg : ∀ᶠ i in U, (P i).totalDegree ≤ D := hd.mono fun i hi => by simpa only [P,Function.comp_apply,ScalarProjection8.totalDegree_equationZW] using hi.2
  obtain ⟨Q,hne,hQ⟩ := bounded_rep P hp hdeg
  have test (e : ℝ²) : ScalarProjection8.z (e 0,e 1) = cd e := by apply Complex.ext <;> simp [cd]
  rw [algebraicIndependent_iff]; intro ai
  apply hne; apply ai Q
  rw [show split V (zs p) = fun t => ((fun j => ![zs p j,conj (zs p j)] t) : K V ℂ) by funext t; fin_cases t <;> rfl]
  apply (aeval_eq_zero_iff Prod.fst (tendsto_fst hV) Q (fun j => ![zs p j,conj (zs p j)])).mpr
  filter_upwards [(tendsto_fst hV) hQ,hz] with j hj he
  change polyRep Q j.1 = P j.1 at hj
  rw [hj]; simp only [zs,←test,←ScalarProjection8.w_eq_conj_z,P,Function.comp_apply]
  rw [ScalarProjection8.eval_equationZW,he,Complex.ofReal_zero]

end
end Erdos104.PairedCut
