import Submission.Proof.MixedMinor

/-! # Physical witnesses and the evaluation matrix

Adapters from unit incidences and full monomial evaluation rank to the
hypotheses of `mixed_height`. No separation of the two lists beyond the
nonisotropic anchor differences is used.
-/
namespace MixedMinor
noncomputable section
variable {K I : Type*} [Field K]

def spokeTurn (P A W : Pt K) : K := (P.1 - W.1) / (A.1 - W.1)

theorem trace_of_unit {P A W : Pt K} (hp : distSq P W = 1) (ha : distSq A W = 1) :
    spokeTurn P A W ≠ 0 ∧ distSq P A = 2 - spokeTurn P A W - (spokeTurn P A W)⁻¹ := by
  have p := left_ne_zero_of_mul (hp.trans_ne one_ne_zero)
  have a := left_ne_zero_of_mul (ha.trans_ne one_ne_zero)
  refine ⟨div_ne_zero p a,?_⟩
  have p' := ((mul_eq_one_iff_inv_eq₀ p).mp hp).symm
  have a' := ((mul_eq_one_iff_inv_eq₀ a).mp ha).symm
  unfold distSq spokeTurn
  rw [show P.1-A.1 = (P.1-W.1)-(A.1-W.1) by ring,show P.2-A.2 = (P.2-W.2)-(A.2-W.2) by ring,p',a']
  field_simp; ring

abbrev Mono (d : ℕ) := {m : Fin 2 →₀ ℕ // m.sum (fun _ e ↦ e) ≤ d}

/-- Monomials are columns and pins are rows. -/
def monomialColumn (P : I → Pt K) {d : ℕ} (m : Mono d) (i : I) : K :=
  atPt (P i) (MvPolynomial.monomial m.val 1)

theorem rank_of_columns (P : I → Pt K) (h : LinearIndependent K (monomialColumn P (d := 96))) : RowRank P := by
  classical
  intro p hd hp
  let lift (m : p.support) : Mono 96 := ⟨m.val,(MvPolynomial.le_totalDegree m.prop).trans hd⟩
  have hi := h.comp lift (fun i j he ↦ Subtype.ext (congrArg (fun x : Mono 96 ↦ x.val) he))
  let c := fun m : p.support ↦ MvPolynomial.coeff m.val p
  have hc : ∑ m : p.support, c m • (monomialColumn P (lift m)) = 0 := by
    funext i
    have he := congrArg (atPt (P i)) p.as_sum
    rw [hp,map_sum,← Finset.sum_attach,← Finset.univ_eq_attach] at he
    simpa only [c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,monomialColumn,lift,atPt,
      MvPolynomial.eval_monomial,one_mul,Pi.zero_apply] using he.symm
  have hz := Fintype.linearIndependent_iff.mp hi c hc
  ext m
  by_cases hm : m ∈ p.support
  · exact (hz ⟨m,hm⟩).trans (MvPolynomial.coeff_zero _).symm
  · simpa using (not_iff_not.mpr MvPolynomial.mem_support_iff).mp hm

/-- Construct the finite block entirely from unit witnesses, the two stated
rank conditions and nonisotropy of the anchor chords. -/
theorem good_of_witness (P : I → Pt K) (A : Fin 4 → Pt K) (W : I → Fin 4 → Pt K)
    (hp : ∀ i j, distSq (P i) (W i j) = 1) (ha : ∀ i j, distSq (A j) (W i j) = 1)
    (hn : ∀ i j, i ≠ j → distSq (A i) (A j) ≠ 0)
    (hr : LinearIndependent K (monomialColumn P (d := 96)))
    (hi : ∀ i, triple (fun j ↦ (P i).1-(A j).1) (fun j ↦ (P i).2-(A j).2)
      (fun j ↦ gamma (spokeTurn (P i) (A j) (W i j))) 0 1 2 ≠ 0) :
    Good P A (fun i j ↦ spokeTurn (P i) (A j) (W i j)) where
  nonzero i j := (trace_of_unit (hp i j) (ha i j)).1
  trace i j := (trace_of_unit (hp i j) (ha i j)).2
  noniso := hn
  rank := rank_of_columns P hr
  three := three_of_det P A _ hi

end
end MixedMinor
