import Submission.DenseSampling104
import Submission.PacketGerm104

/-! # Descent from a non-dominant split-coordinate slot to an actual heavy real curve -/

namespace Erdos104.PacketCurve
open Filter Set MvPolynomial PacketGerm DenseSampling
open scoped ComplexConjugate Classical

noncomputable section

/-- A nonsingular split-coordinate change of variables preserves plane dominance. -/
theorem split_independent {k E : Type*} [Field k] [CharZero k] [Field E] [Algebra k E]
    {a b : E} (h : AlgebraicIndependent k ![a,b]) {s : k} (hs : s ≠ 0) :
    AlgebraicIndependent k ![a+algebraMap k E s * b, a-algebraMap k E s*b] := by
  let x := (X 0 : MvPolynomial (Fin 2) k)
  let y := (X 1 : MvPolynomial (Fin 2) k)
  let f := ![x+C s*y,x-C s*y]
  let g := ![C (2:k)⁻¹ * (x+y), C (2*s)⁻¹ * (x-y)]
  have hc : (aeval g).comp (aeval f) = AlgHom.id k (MvPolynomial (Fin 2) k) := by
    ext t
    fin_cases t <;> simp [f,g,x,y] <;> ring_nf <;> simp [coeff_sub,mul_assoc] <;> field_simp <;> ring
  have hi : AlgebraicIndependent k f := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    apply Function.Injective.of_comp (f := aeval g)
    change Function.Injective ((aeval g).comp (aeval f))
    rw [hc]; exact Function.injective_id
  convert! h.aeval_of_algebraicIndependent hi using 1
  funext t; fin_cases t <;> simp [f,x,y]

variable {σ : Type*}
/-- Apply a real-linear functional to every coefficient; no ring section is involved. -/
private def realPart (p : MvPolynomial σ ℂ) (l : ℂ →ₗ[ℝ] ℝ) : MvPolynomial σ ℝ :=
  ∑ d ∈ p.support, monomial d (l (coeff d p))

private theorem realPart_coeff (p : MvPolynomial σ ℂ) (l : ℂ →ₗ[ℝ] ℝ) (d : σ →₀ ℕ) :
    coeff d (realPart p l) = l (coeff d p) := by
  by_cases h : d ∈ p.support <;> simp [realPart, coeff_sum, coeff_monomial, Finset.sum_ite_eq', h,
    show d ∉ p.support → coeff d p = 0 from fun h' => notMem_support_iff.mp h']

private theorem realPart_eval (p : MvPolynomial σ ℂ) (l : ℂ →ₗ[ℝ] ℝ) (x : σ → ℝ) :
    eval x (realPart p l) = l (eval (fun i => (x i : ℂ)) p) := by
  conv_rhs => rw [p.as_sum]
  simp only [realPart,map_sum,eval_monomial]
  apply Finset.sum_congr rfl
  intro d _
  let m := d.prod fun i j => x i ^ j
  have eq : d.prod (fun i j => (x i : ℂ)^j) = (m : ℂ) := by simp [m,Finsupp.prod]
  rw [eq,mul_comm (coeff d p), ← Complex.real_smul, map_smul, smul_eq_mul,mul_comm]

/-- A nonzero complex polynomial induces a nonzero real equation of no larger degree
on every one of its real zeros. -/
theorem real_equation {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ q : MvPolynomial σ ℝ, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ x : σ → ℝ, eval (fun i => (x i : ℂ)) p = 0 → eval x q = 0 := by
  obtain ⟨d,hd⟩ : ∃ d, coeff d p ≠ 0 := by
    by_contra! h; exact hp (by ext i; simp [h])
  obtain ⟨l,hl⟩ : ∃ l : ℂ →ₗ[ℝ] ℝ, l (coeff d p) ≠ 0 := by
    by_cases hr : (coeff d p).re = 0
    · exact ⟨Complex.imLm, fun hi => hd (Complex.ext hr hi)⟩
    · exact ⟨Complex.reLm,hr⟩
  refine ⟨realPart p l,fun h => hl ?_, Finset.sup_mono ?_, fun x h => by rw [realPart_eval, h, map_zero]⟩
  · rw [← realPart_coeff p l d,h,coeff_zero]
  · intro e he
    contrapose! he
    simp [mem_support_iff,realPart_coeff,notMem_support_iff.mp he]


variable {I M : Type*} {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset M}
  {hN : ∀ᶠ i in U, 0 < N i} {V : Ultrafilter (I × M)}

/-- Failure of dominance for one split-coordinate slot of an actual sample produces a
bounded-degree, nonzero ordinary real equation on a positive fraction of its true marks.
The equation may depend on the stage, but its degree and density bounds do not. The
mark-to-coordinate map `z` need not be injective or surjective. -/
theorem heavy_curve (hV : ↑V ≤ coDense U N w hN) (z : I × M → ℂ) :
    letI := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
    ¬ AlgebraicIndependent (K U ℂ) ![(z : K V ℂ), ((fun j => conj (z j)) : K V ℂ)] →
      ∃ D q : ℕ, ∀ᶠ i in U, ∃ P : MvPolynomial (Fin 2) ℝ,
        P ≠ 0 ∧ P.totalDegree ≤ D ∧
        N i ≤ q * ((w i).filter (fun m => eval ![(z (i,m)).re,(z (i,m)).im] P = 0)).card := by
  intro h
  let := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
  let x (j : I × M) (t : Fin 2) : ℂ := (![↑(z j).re, ↑(z j).im] : Fin 2 → ℂ) t
  let v (t : Fin 2) : K V ℂ := ((fun j => x j t) : K V ℂ)
  have hg : ¬ AlgebraicIndependent (K U ℂ) v := by
    intro hi; apply h
    have hv : ![v 0, v 1] = v := by funext t; fin_cases t <;> rfl
    let s : K U ℂ := (Complex.I : ℂ)
    have hs : s ≠ 0 := fun hz => Complex.I_ne_zero (Germ.const_inj.mp hz)
    have hind := split_independent (hv ▸ hi) hs
    convert! hind using 1
    funext t
    fin_cases t
    · apply Germ.coe_eq.mpr; filter_upwards [] with j
      change z j = (z j).re + Complex.I * ↑(z j).im
      simpa [mul_comm] using (Complex.re_add_im (z j)).symm
    · apply Germ.coe_eq.mpr; filter_upwards [] with j
      change conj (z j) = (z j).re - Complex.I * ↑(z j).im
      apply Complex.ext <;> simp
  rw [algebraicIndependent_iff] at hg
  push Not at hg
  obtain ⟨p, hp, hne⟩ := hg
  let S : Set (I × M) := {j | eval (x j) (polyRep p j.1) = 0}
  have hS : S ∈ V := (aeval_eq_zero_iff Prod.fst (tendsto_fst hV) p x).mp hp
  obtain ⟨q,hq⟩ := dense_of_mem hV hS
  refine ⟨p.totalDegree,q,?_⟩
  filter_upwards [hq,eventually_polyRep_ne_zero hne] with i hqi hpi
  obtain ⟨P,hP,hD,hzero⟩ := real_equation hpi
  refine ⟨P,hP,hD.trans (totalDegree_polyRep_le ..), hqi.trans (Nat.mul_le_mul_left q
    (Finset.card_le_card ?_))⟩
  intro m hm
  have H : m ∈ w i ∧ (i,m) ∈ S := Finset.mem_filter.mp hm
  apply Finset.mem_filter.mpr
  refine ⟨H.1, hzero _ ?_⟩
  have eq : (fun t => (( ![(z (i,m)).re,(z (i,m)).im] t : ℝ) : ℂ)) = x (i,m) := by
    funext t; fin_cases t <;> rfl
  exact eq ▸ H.2


/-- If the individual coordinate is algebraic, the alternative is a single equal-coordinate
fiber of positive density instead of just a bounded-degree curve. -/
theorem heavy_scalar {C : Type*} [Field C] [IsAlgClosed C] (hV : ↑V ≤ coDense U N w hN)
    (z : I × M → C) :
    letI := pullAlgebra (C := C) Prod.fst (tendsto_fst hV)
    IsAlgebraic (K U C) (z : K V C) → ∃ q : ℕ, ∀ᶠ i in U, ∃ c : C,
      N i ≤ q * ((w i).filter fun m => z (i,m) = c).card := by
  intro hz
  let := pullAlgebra (C := C) Prod.fst (tendsto_fst hV)
  have hm := mem_algebraicClosure_iff.mpr hz
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure (K U C) (K V C)), IntermediateField.mem_bot] at hm
  obtain ⟨b,hb⟩ := hm
  obtain ⟨c,rfl⟩ : ∃ c : I → C, (c : K U C) = b := Germ.inductionOn b (fun c => ⟨c,rfl⟩)
  let S : Set (I × M) := {j | z j = c j.1}
  have hS : S ∈ V := Germ.coe_eq.mp hb.symm
  obtain ⟨q,hq⟩ := dense_of_mem hV hS
  exact ⟨q,hq.mono fun i hi => ⟨c i,hi⟩⟩

end
end Erdos104.PacketCurve
