import FormalConjecturesUtil

/-! .                                                         

                                                                            
                                                                           
                                                                             
                                                                           
                                                                          
-/

namespace Erdos1083.FlatDivisor
open Module Submodule
open scoped Polynomial
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem normalized {b : V} (H : Submodule K V) [FiniteDimensional K V]
    (hr : finrank K H + 1 = finrank K V) (hb : b ∉ H) :
    ∃ l : Dual K V, l b = 1 ∧ l.ker = H := by
  obtain ⟨a, hab, ha⟩ := H.exists_dual_map_eq_bot_of_notMem hb inferInstance
  let l := (a b)⁻¹ • a
  have hlb : l b = 1 := by simp [l, hab]
  have hl : l ≠ 0 := fun h ↦ by simp [h] at hlb
  refine ⟨l, hlb, Eq.symm <| Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · intro z hz
    have hz' : a z ∈ H.map a := Submodule.mem_map_of_mem hz
    rw [ha, Submodule.mem_bot] at hz'
    simp [LinearMap.mem_ker, l, hz']
  · have := l.finrank_ker_add_one_of_ne_zero hl
    omega

/-- .                                                                           
                                                                                   -/
theorem exists_injective_evaluation {ι : Type*} [Finite ι] [Infinite K]
    (l : ι → Dual K V) (hl : Function.Injective l) :
    ∃ v : V, Function.Injective fun i ↦ l i v := by
  classical
  let S := {p : ι × ι // p.1 ≠ p.2}
  let a (p : S) := l p.val.1 - l p.val.2
  obtain ⟨v, hv⟩ := Dual.exists_forall_ne_zero_of_forall_exists a (by
    intro p
    by_contra! h
    apply p.property
    apply hl
    ext z
    exact sub_eq_zero.mp (h z))
  exact ⟨v, fun {i j} he ↦ by
    by_contra h
    exact hv ⟨(i,j), h⟩ (sub_eq_zero.mpr he)⟩

/-- .                                                                               
                                                                       -/
theorem hyperplanes_le_of_line_degree [FiniteDimensional K V] [Infinite K]
    {ι : Type*} [Fintype ι] (D : ℕ) (F : V → K)
    (hline : ∀ b v, ∃ p : K[X], p.natDegree ≤ D ∧ ∀ t, p.eval t = F (b + t • v))
    (hproper : ∃ b, F b ≠ 0) (H : ι → Submodule K V) (hH : Function.Injective H)
    (hr : ∀ i, finrank K (H i) + 1 = finrank K V)
    (hz : ∀ i, ∀ x ∈ H i, F x = 0) : Fintype.card ι ≤ D := by
  classical
  obtain ⟨b, hb⟩ := hproper
  choose l hl hlH using fun i ↦ normalized (H i) (hr i) (fun hm ↦ hb (hz i b hm))
  have hsep : Function.Injective l := fun i j he ↦ hH (by rw [← hlH i, ← hlH j, he])
  let g := fun (i : Option ι) ↦ i.elim (0 : Dual K V) l
  have hg : Function.Injective g := by
    rintro (_|i) (_|j) he
    · rfl
    · have ha := DFunLike.congr_fun he b; simp [g, hl] at ha
    · have ha := DFunLike.congr_fun he b; simp [g, hl] at ha
    · exact congrArg some (hsep he)
  obtain ⟨v, hv⟩ := exists_injective_evaluation g hg
  have hne (i : ι) : l i v ≠ 0 := fun h ↦ by
    have he := hv (a₁ := some i) (a₂ := none) (by simpa [g] using h)
    cases he
  let a i := -(l i v)⁻¹
  have hinj : Function.Injective a := fun i j he ↦ Option.some.inj <|
    hv (a₁ := some i) (a₂ := some j) (by simpa [a, g] using he)
  obtain ⟨p, hp, hep⟩ := hline b v
  by_contra! h
  have he : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj (by
    intro i
    rw [hep]
    apply hz i
    rw [← hlH, LinearMap.mem_ker, map_add, map_smul, hl]
    simp [a, hne i]) (lt_of_le_of_lt hp h)
  apply hb
  simpa [he] using (hep 0).symm

section Along
variable {σ : Type*}

/-- .                                                                     -/
def along (x v : σ → K) : MvPolynomial σ K →ₐ[K] K[X] :=
  MvPolynomial.aeval (fun j ↦ Polynomial.C (x j) + Polynomial.C (v j) * Polynomial.X)

theorem eval_along (p : MvPolynomial σ K) (x v : σ → K) (t : K) :
    ((along x v) p).eval t = MvPolynomial.eval (x + t • v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [along]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    simp [along, mul_comm (v i) t]

theorem natDegree_along_le (p : MvPolynomial σ K) (x v : σ → K) :
    ((along x v) p).natDegree ≤ p.totalDegree := by
  have hdeg (i : σ) : (Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (by simp) <|
      (Polynomial.natDegree_mul_le ..).trans (by simp))
  simpa [along] using MvPolynomial.aeval_natDegree_le p le_rfl _ hdeg

/-- .                                                                                 
                                                                                -/
theorem hyperplanes_le [Infinite K] {ι : Type*} [Fintype ι]
    (p : MvPolynomial σ K) (T : Submodule K (σ → K)) [FiniteDimensional K T]
    (hproper : ∃ x ∈ T, MvPolynomial.eval x p ≠ 0) (L : ι → Submodule K (σ → K))
    (hdis : Function.Injective L) (hle : ∀ i, L i ≤ T)
    (hr : ∀ i, finrank K (L i) + 1 = finrank K T)
    (hz : ∀ i, ∀ z ∈ L i, MvPolynomial.eval z p = 0) : Fintype.card ι ≤ p.totalDegree := by
  let H (i : ι) := (L i).submoduleOf T
  apply hyperplanes_le_of_line_degree p.totalDegree (fun x : T ↦ MvPolynomial.eval x.val p)
    (fun b v ↦ ⟨along b.val v.val p, natDegree_along_le .., fun t ↦ eval_along p b.val v.val t⟩)
    (by obtain ⟨b,hb,h⟩ := hproper; exact ⟨⟨b,hb⟩,h⟩) H
  · intro i j h
    apply hdis
    ext z
    constructor
    · intro hz
      have : (⟨z,hle i hz⟩ : T) ∈ H i := hz
      exact (h ▸ this : _ ∈ H j)
    · intro hz
      have : (⟨z,hle j hz⟩ : T) ∈ H j := hz
      exact (h.symm ▸ this : _ ∈ H i)
  · intro i
    rw [(Submodule.submoduleOfEquivOfLe (hle i)).finrank_eq]; exact hr i
  · exact fun i z hm ↦ hz i z hm

section Tangent
variable [Fintype σ]

/-- .                                                                            -/
def grad (p : MvPolynomial σ K) (x : σ → K) : Dual K (σ → K) :=
  ∑ i, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) • LinearMap.proj i

@[simp] theorem grad_apply (p : MvPolynomial σ K) (x v : σ → K) :
    grad p x v = ∑ i, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) * v i := by
  simp [grad, LinearMap.sum_apply]

/-- .                                                                                        -/
theorem derivative_along (p : MvPolynomial σ K) (x v : σ → K) :
    ((along x v p).derivative.eval 0) = grad p x v := by
  classical
  rw [grad_apply]
  induction p using MvPolynomial.induction_on with
  | C a => simp [along]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, eval_along p, eval_along (MvPolynomial.X k)]
    have term (i : σ) :
        (MvPolynomial.eval x) ((MvPolynomial.pderiv i) (p * MvPolynomial.X k)) * v i =
        ((MvPolynomial.eval x) ((MvPolynomial.pderiv i) p) * v i) * x k +
          (if k = i then (MvPolynomial.eval x) p * v i else 0) := by
      by_cases h : k = i <;> simp [MvPolynomial.pderiv_X, h] <;> ring
    simp_rw [term]
    simp [along, Finset.sum_add_distrib, Finset.sum_mul]

/-- .                                                                                 -/
def tangent (S : Set (MvPolynomial σ K)) (x : σ → K) :=
  ⨅ p : S, (grad p.val x).ker

theorem le_tangent [Infinite K] (L : Submodule K (σ → K)) {S : Set (MvPolynomial σ K)}
    (hL : ∀ z ∈ L, ∀ p ∈ S, MvPolynomial.eval z p = 0) {x : σ → K} (hx : x ∈ L) :
    L ≤ tangent S x := by
  refine le_iInf fun p v hv ↦ ?_
  rw [LinearMap.mem_ker, ← derivative_along]
  have h : along x v p.val = 0 := Polynomial.zero_of_eval_zero _ (fun t ↦
    (eval_along ..).trans (hL _ (L.add_mem hx (L.smul_mem t hv)) _ p.property))
  simp [h]

/-- .                                                                                    
                                                                                           
                                                                                       -/
theorem flat_divisors_or_tangent [Infinite K] {ι : Type*} [Fintype ι]
    (D t : ℕ) (S : Set (MvPolynomial σ K)) (deg : ∀ p ∈ S, p.totalDegree ≤ D)
    (x : σ → K) (L : ι → Submodule K (σ → K)) (hinj : Function.Injective L)
    (hx : ∀ i, x ∈ L i) (hL : ∀ i, ∀ z ∈ L i, ∀ p ∈ S, MvPolynomial.eval z p = 0)
    (hr : ∀ i, finrank K (L i) = t) (ht : finrank K (tangent S x) ≤ t+1) :
    Fintype.card ι ≤ D ∨ (∀ y ∈ tangent S x, ∀ p ∈ S, MvPolynomial.eval y p = 0) := by
  classical
  by_cases proper : ∀ y ∈ tangent S x, ∀ p ∈ S, MvPolynomial.eval y p = 0
  · exact Or.inr proper
  left
  push Not at proper
  obtain ⟨y, hy, p, hp, hyp⟩ := proper
  have hle i := le_tangent (L i) (hL i) (hx i)
  have hlt i : L i < tangent S x := lt_of_le_of_ne (hle i) fun he ↦
    hyp (hL i y (he.symm ▸ hy) p hp)
  exact (hyperplanes_le p (tangent S x) ⟨y, hy, hyp⟩ L hinj hle (fun i ↦ by
    have := finrank_lt_finrank_of_lt (hlt i); rw [hr i] at *; omega) (fun i z hz ↦ hL i z hz p hp)).trans
    (deg p hp)

end Tangent
end Along
end
end Erdos1083.FlatDivisor
