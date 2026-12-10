import Mathlib

/-!
# A quantitative relation on a rational chart, by elementary linear algebra

`chart_relation` gives a bounded relation among `h` rational functions in
`n` parameters with a common denominator. Its equation specializes to points
in *any* extension field where the denominator is nonzero. `box_inequality`
supplies a concrete input to this lemma for `h = n+1`. See
`Erdos571EngelLower.md` for its use in the single-graph construction.
-/

namespace Erdos571Chart

open Finset Fintype MvPolynomial
universe v

abbrev Box (n k : ℕ) := Fin n → Fin (k+1)

noncomputable def multiIndex {n k : ℕ} (e : Box n k) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i).val

@[simp] theorem multiIndex_apply {n k : ℕ} (e : Box n k) (i : Fin n) :
    multiIndex e i = (e i).val := Finsupp.equivFunOnFinite_symm_apply_apply ..

theorem multiIndex_injective {n k : ℕ} : Function.Injective (@multiIndex n k) := by
  intro e f h
  ext i
  simpa using congrArg (fun v : Fin n →₀ ℕ => v i) h

noncomputable def boxEquiv (n k : ℕ) : Box n k ≃ {e : Fin n →₀ ℕ // ∀ i, e i ≤ k} where
  toFun e := ⟨multiIndex e, fun i => by simpa using (e i).isLt⟩
  invFun e i := ⟨e.val i, Nat.lt_succ_of_le (e.property _)⟩
  left_inv e := funext fun i => Fin.ext (multiIndex_apply ..)
  right_inv e := Subtype.ext <| Finsupp.ext fun i => by simp

theorem box_rank (F : Type*) [Field F] (n k : ℕ) :
    Module.finrank F (restrictDegree (Fin n) F k) = (k+1)^n := by
  classical
  let s : Set (Fin n →₀ ℕ) := {e | ∀ i, e i ≤ k}
  let e : Box n k ≃ s := boxEquiv n k
  let _ : Fintype s := Fintype.ofEquiv _ e
  rw [restrictDegree, Module.finrank_eq_card_basis (basisRestrictSupport F s), ← Fintype.card_congr e]
  simp [Box]

/-- A convenient, not optimized, bound on the individual degrees needed. -/
theorem box_inequality (n D : ℕ) :
    let h := n+1
    let k := (h*D+1)^n
    (h*(k*D)+1)^n < (k+1)^h := by
  dsimp only
  let h := n+1
  let k := (h*D+1)^n
  have hk : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  calc
    (h*(k*D)+1)^n ≤ (k*(h*D+1))^n := by
      apply Nat.pow_le_pow_left
      nlinarith
    _ = k^(n+1) := by rw [mul_pow, pow_succ k]
    _ < (k+1)^(n+1) := Nat.pow_lt_pow_left (by omega) (by omega)

/-- Finite-box proof of algebraic dependence with no appeal to geometry.
The coefficient field may be finite. `K` is the bound on the degree of
**each** variable of the returned nonzero polynomial. -/
theorem chart_relation {F : Type*} [Field F] {n h D K : ℕ}
    (den : MvPolynomial (Fin n) F) (num : Fin h → MvPolynomial (Fin n) F)
    (hden : den.totalDegree ≤ D) (hnum : ∀ j, (num j).totalDegree ≤ D)
    (hlt : (h*(K*D)+1)^n < (K+1)^h) :
    ∃ Q : MvPolynomial (Fin h) F, Q ≠ 0 ∧ Q ∈ restrictDegree (Fin h) F K ∧
      ∀ (E : Type v) [Field E] (emb : F →+* E) (x : Fin n → E),
        eval₂Hom emb x den ≠ 0 →
        eval₂Hom emb (fun j => eval₂Hom emb x (num j) / eval₂Hom emb x den) Q = 0 := by
  classical
  let pulled (e : Box h K) := ∏ i, num i ^ (e i).val * den ^ (K-(e i).val)
  have hmem (e : Box h K) : pulled e ∈ restrictDegree (Fin n) F (h*(K*D)) := by
    apply restrictTotalDegree_le_restrictDegree
    apply (mem_restrictTotalDegree ..).mpr
    refine (totalDegree_finsetProd ..).trans ?_
    calc
      _ ≤ ∑ _i : Fin h, K*D := by
        refine sum_le_sum fun i _ => (totalDegree_mul ..).trans ?_
        have hd₁ := (totalDegree_pow (num i) (e i).val).trans (Nat.mul_le_mul_left _ (hnum i))
        have hd₂ := (totalDegree_pow den (K-(e i).val)).trans (Nat.mul_le_mul_left _ hden)
        refine (add_le_add hd₁ hd₂).trans_eq ?_
        rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ (e i).isLt)]
      _ = _ := by simp
  let v (e : Box h K) : restrictDegree (Fin n) F (h*(K*D)) := ⟨pulled e,hmem e⟩
  have hn : ¬LinearIndependent F v := by
    intro hh
    have := hh.fintype_card_le_finrank
    rw [box_rank] at this
    exact hlt.not_ge (by simpa [Box, Fintype.card_fun] using this)
  obtain ⟨c,hc,e₀,he₀⟩ := Fintype.not_linearIndependent_iff.mp hn
  have hc' : ∑ e, c e • pulled e = 0 := by
    simpa [v, Submodule.coe_sum] using congrArg Subtype.val hc
  let Q : MvPolynomial (Fin h) F := ∑ e, monomial (multiIndex e) (c e)
  refine ⟨Q,?_,?_,?_⟩
  · intro hQ
    have hz := congrArg (coeff (multiIndex e₀)) hQ
    simp [Q, coeff_sum, coeff_monomial, multiIndex_injective.eq_iff] at hz
    exact he₀ hz
  · apply Submodule.sum_mem
    intro e _
    apply (monomial_mem_restrictSupport F).mpr (Or.inl ?_)
    exact fun i => by simpa using (e i).isLt
  · intro E _ emb x hd
    let φ := eval₂Hom emb x
    change φ den ≠ 0 at hd
    have hfactor (i : Fin h) (u : Fin (K+1)) :
        φ (num i) ^ u.val * φ den ^ (K-u.val) = (φ (num i) / φ den) ^ u.val * φ den ^ K := by
      have he := Nat.add_sub_of_le (Nat.le_of_lt_succ u.isLt)
      calc
        _ = (φ (num i) / φ den) ^ u.val * (φ den ^ u.val * φ den ^ (K-u.val)) := by
          rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hd)]
        _ = _ := by rw [← pow_add, he]
    have hprod (e : Box h K) : φ (pulled e) =
        (∏ i, (φ (num i) / φ den) ^ (e i).val) * (φ den ^ K)^h := by
      simp only [pulled, map_prod, map_mul, map_pow]
      simp_rw [hfactor]
      rw [prod_mul_distrib]; simp
    have hz := congrArg φ hc'
    simp only [map_sum, smul_eq_C_mul, map_mul, show ∀ a, φ (C a) = emb a from eval₂Hom_C emb x,
      hprod, ← mul_assoc, ← sum_mul, map_zero] at hz
    have hh := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero h (pow_ne_zero K hd))
    simpa only [Q, map_sum, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), multiIndex_apply] using hh

/-! ### Explicit specialization of a bounded box -/

private def encode {n : ℕ} (b : ℕ) (e : Fin n → ℕ) := ∑ i, b^i.val * e i

private theorem encode_succ {n b : ℕ} (e : Fin (n+1) → ℕ) :
    encode b e = e 0 + b * encode b (fun i => e i.succ) := by
  simp [encode, Fin.sum_univ_succ, pow_succ', Finset.mul_sum, Nat.mul_assoc]

private theorem encode_lt {n b : ℕ} (e : Fin n → ℕ) (he : ∀ i, e i < b) : encode b e < b^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    let f (i : Fin n) := e i.succ
    have ht := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (ih f (fun i => he i.succ)))
    have hz := he 0
    rw [encode_succ, pow_succ']
    change e 0 + b * encode b f < b * b^n
    nlinarith

private theorem encode_inj {n b : ℕ} (e f : Fin n → ℕ) (he : ∀ i, e i < b)
    (hf : ∀ i, f i < b) (h : encode b e = encode b f) : e = f := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [encode_succ, encode_succ] at h
    have hz := congrArg (· % b) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (he 0), Nat.mod_eq_of_lt (hf 0)] at hz
    rw [hz] at h
    have ht := Nat.mul_left_cancel (Nat.zero_lt_of_lt (he 0)) (Nat.add_left_cancel h)
    have hh := ih _ _ (fun i => he i.succ) (fun i => hf i.succ) ht
    exact funext <| Fin.cases hz (fun i => congrFun hh i)

/-- Kronecker specialization without choosing the chart relations: one tuple
avoids *every* nonzero bounded polynomial over the smaller field. -/
theorem kronecker_nonzero {F E : Type*} [Field F] [Field E] [Algebra F E] {L K : ℕ}
    (ξ : E) (hk : (K+1)^L ≤ (minpoly F ξ).natDegree) (H : MvPolynomial (Fin L) F)
    (hH : H ≠ 0) (hbox : H ∈ restrictDegree (Fin L) F K) :
    aeval (fun i : Fin L => ξ ^ ((K+1)^i.val)) H ≠ 0 := by
  classical
  have he (e : H.support) : ∀ i, e.val i < K+1 := fun i =>
    Nat.lt_succ_of_le ((mem_restrictDegree _ _ _).mp hbox e.val e.property i)
  let code (e : H.support) : Fin (minpoly F ξ).natDegree :=
    ⟨encode (K+1) e.val, (encode_lt _ (he e)).trans_le hk⟩
  have hi : Function.Injective code := by
    intro e f h
    exact Subtype.ext <| Finsupp.ext <| congrFun (encode_inj _ _ (he e) (he f) (congrArg Fin.val h))
  have hl := (linearIndependent_pow (K := F) ξ).comp code hi
  intro hz
  change eval₂ (algebraMap F E) _ H = 0 at hz
  rw [eval₂_eq'] at hz
  simp only [← pow_mul, prod_pow_eq_pow_sum] at hz
  have hsum : ∑ e : H.support, H.coeff e.val • ((fun i : Fin (minpoly F ξ).natDegree => ξ ^ i.val) ∘ code) e = 0 := by
    simp only [Function.comp_apply, code, Algebra.smul_def]
    exact (Finset.sum_coe_sort H.support (fun e => algebraMap F E (H.coeff e) * ξ ^ (encode (K+1) e))).trans hz
  obtain ⟨m,hm⟩ := support_nonempty.mpr hH
  exact (mem_support_iff.mp hm) (Fintype.linearIndependent_iff.mp hl _ hsum ⟨m,hm⟩)

end Erdos571Chart
