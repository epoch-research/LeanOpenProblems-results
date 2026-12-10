import Submission.Proof.PacketStrataCompact

/-! # Specializable certificates of failure of a rank test
All coefficients are rational expressions in the displayed inputs. A
nonzero-coefficient guard is retained after anchoring. In particular no
vanishing leading coefficient is interpreted as a finite fiber. -/
namespace PacketStrata
noncomputable section
open MvPolynomial Finset Set IntermediateField Audit104.RectangleIncidence
open scoped Classical
variable {b v i : Type}

abbrev Code (b i : Type) := Σ s : Finset (i →₀ ℕ), s → Term b

namespace Code

def poly (C : Code b i) (p : b → ℝ) : MvPolynomial i ℝ :=
  ∑ j : C.1, monomial j.val ((C.2 j).val p)

def Hit (C : Code b i) (p : b → ℝ) (z : i → ℝ) := C.poly p ≠ 0 ∧ eval z (C.poly p) = 0

def degree (C : Code b i) := C.1.sup fun m ↦ m.sum (fun _ n ↦ n)

theorem deg (C : Code b i) (p : b → ℝ) : (C.poly p).totalDegree ≤ C.degree :=
  totalDegree_finsetSum_le fun j _ ↦ (totalDegree_monomial_le ..).trans (Finset.le_sup (f := fun m : i →₀ ℕ ↦ m.sum (fun _ n ↦ n)) j.2)

private theorem coeff_at (C : Code b i) (p : b → ℝ) (j : C.1) :
    coeff j.val (C.poly p) = (C.2 j).val p := by
  simp only [poly,coeff_sum,coeff_monomial,Subtype.val_inj]; simp

theorem nonzero_iff (C : Code b i) (p : b → ℝ) : C.poly p ≠ 0 ↔ ¬ ∀ j, (C.2 j).val p = 0 := by
  constructor
  · intro hn h; exact hn (by simp [poly,h])
  · intro h he; exact h fun j ↦ by rw [← C.coeff_at p j,he,coeff_zero]

theorem regular (C : Code b i) {p : (v → ℝ) → b → ℝ} {z : (v → ℝ) → i → ℝ}
    (hp : ∀ j, Read (fun x ↦ p x j)) (hz : ∀ j, Read (fun x ↦ z x j)) : Regular (fun x ↦ C.Hit (p x) (z x)) := by
  simp only [Hit,nonzero_iff]
  apply Regular.and ((Regular.all fun j ↦ (Read.term hp (C.2 j)).eq Read.zero).not)
  simp only [poly,map_sum,eval_monomial]; apply Read.eq _ Read.zero; apply Read.sum; intro j; apply (Read.term hp _).mul
  unfold Finsupp.prod; generalize (j.val.support) = S; induction S using Finset.induction_on with
  | empty => simpa using (Read.one (v := v))
  | insert a S h ih => simpa [h] using ((hz a).pow (j.val a)).mul ih

theorem of_dependent (p : b → ℝ) (z : i → ℝ) (h : ¬AlgebraicIndependent (Base p) z) : ∃ C : Code b i, C.Hit p z := by
  rw [algebraicIndependent_iff] at h; push Not at h
  obtain ⟨q,he,hn⟩ := h
  choose t ht using fun j : q.support ↦ Term.rep p (coeff j.val q)
  let C : Code b i := ⟨q.support,t⟩
  have eq : C.poly p = q.map (algebraMap (Base p) ℝ) := by
    conv_rhs => rw [q.as_sum,map_sum]
    simp only [C,poly,ht,map_monomial]
    exact Finset.sum_attach q.support (fun j ↦ monomial j ((coeff j q : Base p) : ℝ))
  refine ⟨C,?_,?_⟩
  · rw [eq]; exact (map_injective _ (algebraMap (Base p) ℝ).injective).ne (by simpa using hn : q ≠ 0) |>.trans_eq (map_zero _)
  · rw [eq,eval_map]; exact he

theorem dependent {p : b → ℝ} {z : i → ℝ} {C : Code b i} (h : C.Hit p z) : ¬AlgebraicIndependent (Base p) z := by
  let q : MvPolynomial i (Base p) := ∑ j : C.1, monomial j.val ⟨(C.2 j).val p,(C.2 j).mem p⟩
  have eq : q.map (algebraMap (Base p) ℝ) = C.poly p := by simp [q,poly,map_monomial]
  intro hi; have he := (algebraicIndependent_iff.mp hi) q (by rw [aeval_def,← eval_map,eq]; exact h.2)
  exact h.1 (eq ▸ he ▸ map_zero _)

theorem of_alg {p : b → ℝ} {y : ℝ} (h : IsAlgebraic (Base p) y) : ∃ C : Code b Unit, C.Hit p (fun _ ↦ y) :=
  of_dependent _ _ fun H ↦ H.transcendental () h

theorem algebraic {C : Code b Unit} {p : b → ℝ} {y : ℝ} (h : C.Hit p (fun _ ↦ y)) : IsAlgebraic (Base p) y := by
  by_contra hn; exact dependent h ((algebraicIndependent_singleton_iff ()).mpr hn)

private abbrev uni := MvPolynomial.uniqueAlgEquiv ℝ Unit

def roots (C : Code b Unit) (p : b → ℝ) := (uni (C.poly p)).roots.toFinset

theorem mem_roots {C : Code b Unit} {p : b → ℝ} {y : ℝ} (h : C.Hit p (fun _ ↦ y)) : y ∈ C.roots p := by
  apply Multiset.mem_toFinset.mpr; apply (Polynomial.mem_roots (uni.injective.ne h.1 |>.trans_eq (map_zero _))).mpr
  exact (eval₂_const_uniqueAlgEquiv (φ := RingHom.id ℝ)).trans h.2

theorem roots_card (C : Code b Unit) (p : b → ℝ) : (C.roots p).card ≤ C.degree := by
  apply (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' _).trans ?_
  apply le_trans _ (C.deg p); apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn; rw [coeff_uniqueAlgEquiv]; by_contra hz
  have H := le_totalDegree (mem_support_iff.mpr hz); simp at H; omega

end Code

/-- Move a field algebraicity assertion to the rational parameter-plus-clock
hull. This version only asks for inclusions of generators. -/
theorem alg_into {p : b → ℝ} {z : v → ℝ} {s : Set ℝ} {y : ℝ}
    (hp : Set.range p ⊆ Base z) (hs : s ⊆ Base z) (h : IsAlgebraic (adjoin (Base p) s) y) : IsAlgebraic (Base z) y := by
  let A := (adjoin (Base p) s).restrictScalars ℚ
  have le : A ≤ Base z := by rw [show A = adjoin ℚ (Set.range p ∪ s) from adjoin_adjoin_left ..]; exact adjoin_le_iff.mpr (Set.union_subset hp hs)
  exact IsAlgebraic.tower_top_of_subalgebra_le (A := A.toSubalgebra) (B := (Base z).toSubalgebra) le h

theorem hull_coord (x : i → ℝ) (j : i) : x j ∈ Hull x := subset_acl _ ⟨j,rfl⟩
theorem base_coord (x : i → ℝ) (j : i) : x j ∈ Base x := subset_adjoin _ _ ⟨j,rfl⟩

theorem hull_le {x : i → ℝ} {y : b → ℝ} (h : ∀ j, x j ∈ Hull y) : Hull x ≤ Hull y :=
  acl_le (Set.range_subset_iff.mpr h)

end
end PacketStrata
