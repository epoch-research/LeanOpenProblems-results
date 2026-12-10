import Submission.Proof.PacketBlockDiagonal

/-! Weighted, unequal-power version of PacketBlock's box reduction. In a
monic base chart the hidden base coordinate has weight two. This lets its
own degree, not the fiber cut degree, enter the product bound. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Finset MvPolynomial Submodule
open scoped Classical Pointwise
variable {V I : Type*} [Fintype V] [Fintype I]
abbrev Pol (V : Type*) := MvPolynomial V ℝ
abbrev Pt (V : Type*) := V → ℝ

def Cap (w : V → ℕ) (n : ℕ) (P : Pol V) := ∀ e ∈ P.support, Finsupp.weight w e ≤ n

omit [Fintype V] in
theorem Cap.mono {w : V → ℕ} {m n : ℕ} {P : Pol V} (h : Cap w m P) (e : m≤n) : Cap w n P := fun a ha => (h a ha).trans e

omit [Fintype V] in
theorem Cap.add {w : V → ℕ} {n : ℕ} {P Q : Pol V} (h : Cap w n P) (k : Cap w n Q) : Cap w n (P+Q) := by
  intro e he; rcases mem_union.mp (support_add he) with he|he; exact h e he; exact k e he

omit [Fintype V] in
theorem Cap.mul {w : V → ℕ} {m n : ℕ} {P Q : Pol V} (h : Cap w m P) (k : Cap w n Q) : Cap w (m+n) (P*Q) := by
  intro e he; obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ he); rw [map_add]; exact Nat.add_le_add (h _ ha) (k _ hb)

omit [Fintype V] in
theorem capC (w : V → ℕ) (r : ℝ) : Cap w 0 (C r) := by
  intro e he; have : e=0 := mem_singleton.mp (support_monomial_subset he); simp [this]

omit [Fintype V] in
theorem Cap.scale {w : V → ℕ} {n : ℕ} {P : Pol V} (h : Cap w n P) (r : ℝ) : Cap w n (C r*P) := by simpa using (capC w r).mul h

omit [Fintype V] in
theorem capXp (w : V → ℕ) (i : V) (m : ℕ) : Cap w (m*w i) (X i^m) := by
  rw [X_pow_eq_monomial]; intro e he; obtain rfl := mem_singleton.mp (support_monomial_subset he); exact Finsupp.weight_single .. |>.le

omit [Fintype V] in
theorem Cap.der {w : V → ℕ} {m : ℕ} {P : Pol V} (h : Cap w m P) (i : V) : Cap w m (pderiv i P) := by
  intro e he; have ne := mem_support_iff.mp he; rw [coeff_pderiv] at ne
  have hn := h _ (mem_support_iff.mpr (left_ne_zero_of_mul ne)); rw [map_add] at hn; omega

theorem cap_of_total {w : V → ℕ} (hw : ∀ i, w i ≤ 2) {P : Pol V} {n : ℕ} (hp : P.totalDegree≤n) : Cap w (2*n) P := by
  intro e he; have lim := (le_totalDegree he).trans hp
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  rw [Finsupp.sum_fintype _ _ (by simp)] at lim
  calc
    _ ≤ ∑ i, e i * 2 := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ _ := by rw [←sum_mul]; omega

/-- Each coordinate has a reduction into monomials STRICTLY lower in
weighted degree, on just the points being tested. -/
structure Rule (w : V → ℕ) (z : I → Pt V) (i : V) (m : ℕ) where
  rhs : Pol V
  lower : ∀ e ∈ rhs.support, Finsupp.weight w e < m*w i
  eqn : ∀ j, z j i ^ m = eval (z j) rhs

omit [Fintype V] [Fintype I] in
def leading {w : V → ℕ} {z : I → Pt V} {i : V} {m n : ℕ} (P : Pol V) (c : ℝ) (nc : c≠0)
    (low : Cap w n P) (h : n < m*w i) (eq : ∀ j, c*(z j i)^m+eval (z j) P=0) : Rule w z i m where
  rhs := C (-c⁻¹)*P
  lower := fun e he => (low.scale _ e he).trans_lt h
  eqn := by intro j; simp only [map_mul,eval_C]; field_simp; linarith [eq j]

/-- No transversality or squarefreeness in this count. This is a weighted
normal-form argument, using the actual polynomial delta functions on a sample. -/
theorem mixed_count (w m : V → ℕ) (z : I → Pt V) (inj : Function.Injective z) (rules : ∀ i, Rule w z i (m i)) :
    Fintype.card I ≤ ∏ i, m i := by
  let ev : Pol V →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun j => (aeval (z j)).toLinearMap
  have app (p : Pol V) (j : I) : ev p j=eval (z j) p := rfl
  let g (b : ∀ i, Fin (m i)) := ev (monomial (Finsupp.equivFunOnFinite.symm (fun i => (b i).val)) 1)
  let S := span ℝ (Set.range g)
  have red (n : ℕ) (e : V →₀ ℕ) (r : ℝ) (hn : Finsupp.weight w e = n) : ev (monomial e r) ∈ S := by
    induction n using Nat.strong_induction_on generalizing e r with
    | h n ih =>
      by_cases hb : ∀ i, e i < m i
      · let b (i : V) : Fin (m i) := ⟨e i,hb i⟩
        have H : g b ∈ S := subset_span ⟨b,rfl⟩
        have hh : Finsupp.equivFunOnFinite.symm (fun i => (b i).val)=e := Finsupp.ext fun _ => rfl
        simpa [g,hh,←map_smul,smul_monomial] using S.smul_mem r H
      · push Not at hb; obtain ⟨i,hi⟩ := hb
        let b := e-Finsupp.single i (m i)
        have hbe : b+Finsupp.single i (m i)=e := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
        have wt := congrArg (Finsupp.weight w) hbe; simp only [map_add,Finsupp.weight_single,nsmul_eq_mul,hn] at wt
        let R := rules i
        have replace : ev (monomial e r) = ev (monomial b r * R.rhs) := by
          rw [show monomial e r = monomial b r * (X i : Pol V)^(m i) by simp [X_pow_eq_monomial,monomial_mul,hbe]]
          funext j; simp only [app,map_mul,map_pow,eval_X,R.eqn]
        rw [replace,R.rhs.as_sum,mul_sum,map_sum]; apply S.sum_mem; intro f hf
        rw [monomial_mul]; apply ih _ _ _ _ rfl
        rw [map_add]; exact (Nat.add_lt_add_left (R.lower _ hf) _).trans_eq wt
  have top : S=⊤ := by
    apply top_unique; rw [←(Pi.basisFun ℝ I).span_eq]; apply span_le.mpr; rintro _ ⟨a,rfl⟩
    obtain ⟨p,hp⟩ := PacketBlock.delta_poly z inj a
    have e : ev p = (Pi.basisFun ℝ I) a := by funext b; by_cases he : a=b <;> simp [app,hp,Pi.basisFun_apply,he,eq_comm]
    rw [←e,p.as_sum,map_sum]; exact S.sum_mem fun _ _ => red _ _ _ rfl
  simpa [Module.finrank_pi,Fintype.card_pi] using finrank_le_of_span_eq_top (v := g) top

end
end Research104.FiberSweep.Polar
