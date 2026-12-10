import Mathlib
/-! Paired circumcircles. -/
namespace Erdos104.TwinGenericRow
open Filter MvPolynomial
def pull {ι κ F : Type*} [CommSemiring F] (v : Ultrafilter ι) (f : ι → κ) :
    Germ (v.map f : Filter κ) F →+* Germ (v : Filter ι) F where
  toFun x := x.compTendsto f (show Tendsto f (v : Filter ι) (v.map f) from le_rfl)
  map_one' := rfl
  map_zero' := rfl
  map_mul' x y := Germ.inductionOn₂ x y (fun _ _ => rfl)
  map_add' x y := Germ.inductionOn₂ x y (fun _ _ => rfl)
abbrev Base {X : ℕ → Type*} (v : Ultrafilter (Sigma X)) (F : Type*) :=
  Germ (v.map Sigma.fst : Filter ℕ) F
abbrev Ambient {X : ℕ → Type*} (v : Ultrafilter (Sigma X)) (F : Type*) :=
  Germ (v : Filter (Sigma X)) F
@[instance_reducible] def baseAlgebra {X : ℕ → Type*} (v : Ultrafilter (Sigma X)) (F : Type*) [Field F] :
    Algebra (Base v F) (Ambient v F) := (pull v Sigma.fst).toAlgebra
abbrev row {X : ℕ → Type*} {σ F : Type*} (v : Ultrafilter (Sigma X)) (x : (n : ℕ) → X n → σ → F)
    (j : σ) : Ambient v F := Germ.ofFun (fun t => x t.1 t.2 j)
private noncomputable def spec {σ F : Type*} [Field F] (p : MvPolynomial σ (ℕ → F)) (n : ℕ) : MvPolynomial σ F :=
  MvPolynomial.map (Pi.evalRingHom (fun _ : ℕ => F) n) p
private lemma spec_degree {σ F : Type*} [Field F] (p : MvPolynomial σ (ℕ → F)) (n : ℕ) :
    (spec p n).totalDegree ≤ p.totalDegree := Finset.sup_mono (support_map_subset _ _)
private lemma eval_lift {X : ℕ → Type*} {σ F : Type*} [Field F]
    (v : Ultrafilter (Sigma X)) (x : (n : ℕ) → X n → σ → F) (p : MvPolynomial σ (ℕ → F)) :
    letI := baseAlgebra v F
    aeval (row v x) (MvPolynomial.map (Germ.coeRingHom (v.map Sigma.fst : Filter ℕ)) p) =
      (Germ.ofFun (fun t : Sigma X => eval (x t.1 t.2) (spec p t.1)) : Ambient v F) := by
  let := baseAlgebra v F
  induction p using MvPolynomial.induction_on with
  | C a => simp only [map_C,aeval_C,spec,eval_C]; rfl
  | add p q hp hq =>
    change _ = _ at hp hq ⊢
    simp only [spec,map_add] at hp hq ⊢
    rw [hp,hq]
    rfl
  | mul_X p j hp =>
    change _ = _ at hp ⊢
    simp only [spec,map_mul,map_X,aeval_X,eval_X] at hp ⊢
    rw [hp]
    rfl
private lemma ultra_all {I T : Type*} [Nonempty T] (evt : T → Set I)
    (h : ∀ s : Finset T, ∃ a, ∀ t ∈ s, a ∈ evt t) :
    ∃ v : Ultrafilter I, ∀ t, evt t ∈ v := by
  classical
  obtain ⟨v,hv⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (Set.range evt) (by
    intro s hs
    let g (U : Set I) := if e : U ∈ Set.range evt then e.choose else Classical.arbitrary T
    obtain ⟨a,ha⟩ := h (s.image g)
    refine ⟨a, Set.mem_sInter.mpr (fun U hU => ?_)⟩
    have hg : evt (g U) = U := by simpa only [g,dif_pos (hs hU)] using (hs hU).choose_spec
    exact hg ▸ ha (g U) (Finset.mem_image_of_mem g hU))
  exact ⟨v, fun t => hv ⟨t,rfl⟩⟩
theorem exists_generic {X : ℕ → Type*} {σ F : Type*} [Field F] (x : (n : ℕ) → X n → σ → F)
    (hx : ∀ n (q : MvPolynomial σ F), q ≠ 0 → q.totalDegree ≤ n → ∃ i, eval (x n i) q ≠ 0) :
    ∃ v : Ultrafilter (Sigma X), letI := baseAlgebra v F; AlgebraicIndependent (Base v F) (row v x) := by
  classical
  let evt (p : MvPolynomial σ (ℕ → F)) : Set (Sigma X) :=
    {t | spec p t.1 ≠ 0 → eval (x t.1 t.2) (spec p t.1) ≠ 0}
  obtain ⟨v,hv⟩ := ultra_all evt (by
    intro s
    let n := ∑ p ∈ s, p.totalDegree
    let S := s.filter (fun p => spec p n ≠ 0)
    have hne : (∏ p ∈ S, spec p n) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (Finset.mem_filter.mp hp).2)
    have hle : (∏ p ∈ S, spec p n).totalDegree ≤ n :=
      (totalDegree_finsetProd ..).trans <| (Finset.sum_le_sum fun p _ => spec_degree p n).trans <|
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    obtain ⟨i,hi⟩ := hx n _ hne hle
    rw [map_prod] at hi
    exact ⟨⟨n,i⟩, fun p hp he => Finset.prod_ne_zero_iff.mp hi p (Finset.mem_filter.mpr ⟨hp,he⟩)⟩)
  refine ⟨v,?_⟩
  let := baseAlgebra v F
  apply algebraicIndependent_iff.mpr
  intro q he
  by_contra hn
  let π := Germ.coeRingHom (R := F) (v.map Sigma.fst : Filter ℕ)
  obtain ⟨p,rfl⟩ := MvPolynomial.map_surjective π (fun u => Quotient.exists_rep u) q
  have hsome : ∃ m, coeff m (MvPolynomial.map π p) ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.ext _ _ (fun m => (h m).trans (MvPolynomial.coeff_zero m).symm))
  obtain ⟨m,hm⟩ := hsome
  rw [coeff_map] at hm
  have hfreq : ∀ᶠ n in v.map Sigma.fst, (coeff m p) n ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun h => hm (Germ.coe_eq.mpr h)
  have hf : ∀ᶠ t : Sigma X in v, spec p t.1 ≠ 0 := by
    have h' : ∀ᶠ t : Sigma X in v, (coeff m p) t.1 ≠ 0 := hfreq
    filter_upwards [h'] with t ht e
    exact ht (show coeff m (spec p t.1) = 0 by simp [e])
  have hz : ∀ᶠ t : Sigma X in v, eval (x t.1 t.2) (spec p t.1) = 0 := Germ.coe_eq.mp ((eval_lift v x p).symm.trans he)
  have hgood : ∀ᶠ t : Sigma X in v, spec p t.1 ≠ 0 → eval (x t.1 t.2) (spec p t.1) ≠ 0 := hv p
  exact (hgood.and (hf.and hz)).exists.elim fun t h => h.1 h.2.1 h.2.2
theorem uniform_cover {I σ F : Type*} [Field F] (T : I → Type*) (x : (i : I) → T i → σ → F)
    (bad : ∀ f : ℕ → I, ∀ v : Ultrafilter (Sigma (fun n => T (f n))), letI := baseAlgebra v F;
      ¬AlgebraicIndependent (Base v F) (row v (fun n => x (f n)))) :
    ∃ H : ℕ, ∀ i : I, ∃ q : MvPolynomial σ F, q ≠ 0 ∧ q.totalDegree ≤ H ∧
      ∀ t : T i, eval (x i t) q = 0 := by
  classical
  by_contra! nh
  choose f hf using nh
  obtain ⟨v,hv⟩ := exists_generic (fun n => x (f n)) hf
  exact bad f v hv
end Erdos104.TwinGenericRow
