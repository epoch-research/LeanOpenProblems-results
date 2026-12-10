import Submission.Proof.VelocityReflectBase

/-! # Reducing arbitrary nonzero walls, including their vertical part -/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped Classical

/-- The two coordinate degree caps can also be read as outer degrees after swapping. -/
theorem swap_bound {P : Plane} {d : ℕ} :
    (Bivariate.swap P).natDegree ≤ d ↔ ∀ i, (P.coeff i).natDegree ≤ d := by
  have tr (G : Plane) (i j : ℕ) : ((Bivariate.swap G).coeff j).coeff i = (G.coeff i).coeff j := by
    induction G using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add, coeff_add, hP, hQ]
    | monomial n a =>
      rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
      by_cases h : i = n
      · subst i; simp
      · simp [h, Ne.symm h]
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h i j hj; rw [← tr, h j hj, coeff_zero]
  · intro h j hj; ext i; rw [tr, h i j hj, coeff_zero]

theorem bounded_of_dvd {D : ℕ} {G F : Plane} (h : G ∣ F) (hne : F ≠ 0) (hb : Bounded D F) :
    Bounded D G := ⟨(natDegree_le_of_dvd h hne).trans hb.1, swap_bound.mp
      ((natDegree_le_of_dvd (_root_.map_dvd Bivariate.swap h) (EmbeddingLike.map_ne_zero_iff.mpr hne)).trans
        (swap_bound.mpr hb.2))⟩

/-- A covering by irreducible nonvertical components plus isolated exceptional
abscissas. Repeated factors need not be recorded with multiplicity. -/
structure Factors (F : Plane) where
  vertical : Finset ℂ
  curves : Finset Plane
  card_vert : vertical.card ≤ (Bivariate.swap F).natDegree
  card_curves : curves.card ≤ F.natDegree
  component : ∀ G ∈ curves, Irreducible G ∧ 0 < G.natDegree ∧ G ∣ F
  covers : ∀ z v, value F z v = 0 → z ∈ vertical ∨ ∃ G ∈ curves, value G z v = 0

private def verticalFactors {F : Plane} (hn : F ≠ 0) (hd : F.natDegree = 0) : Factors F := by
  generalize hq : F.coeff 0 = q
  have he := eq_C_of_natDegree_eq_zero hd
  rw [hq] at he; subst F
  exact { vertical := q.roots.toFinset, curves := ∅
          card_vert := by rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]; exact q.roots.toFinset_card_le.trans q.card_roots'
          card_curves := by simp
          component := by simp
          covers := fun z v hv ↦ Or.inl (Multiset.mem_toFinset.mpr ((mem_roots (C_ne_zero.mp hn)).mpr
            (by simpa only [IsRoot, value, LineSweep.value, map_C, eval_C, coe_evalRingHom] using hv))) }

private def singleFactors {G : Plane} (h : Irreducible G) : Factors G := by
  by_cases hd : G.natDegree = 0
  · exact verticalFactors h.ne_zero hd
  · exact { vertical := ∅, curves := {G}, card_vert := by simp, card_curves := by simp only [card_singleton]; omega
            component := by simpa using And.intro h (Nat.pos_of_ne_zero hd)
            covers := fun z v hg ↦ Or.inr ⟨G,mem_singleton_self _,hg⟩ }

private def Factors.mul {F H : Plane} (u : Factors F) (v : Factors H) (hf : F ≠ 0) (hh : H ≠ 0) : Factors (F*H) where
  vertical := u.vertical ∪ v.vertical
  curves := u.curves ∪ v.curves
  card_vert := by rw [map_mul, natDegree_mul (EmbeddingLike.map_ne_zero_iff.mpr hf) (EmbeddingLike.map_ne_zero_iff.mpr hh)]; exact (card_union_le ..).trans (Nat.add_le_add u.card_vert v.card_vert)
  card_curves := by rw [natDegree_mul hf hh]; exact (card_union_le ..).trans (Nat.add_le_add u.card_curves v.card_curves)
  component G hg := by
    rcases mem_union.mp hg with h | h
    · obtain ⟨hi,hp,hd⟩ := u.component _ h; exact ⟨hi,hp,hd.trans (dvd_mul_right ..)⟩
    · obtain ⟨hi,hp,hd⟩ := v.component _ h; exact ⟨hi,hp,hd.trans (dvd_mul_left ..)⟩
  covers z w h := by
    unfold value at h; rw [LineSweep.CommonProof.value_mul] at h
    rcases mul_eq_zero.mp h with h | h
    · rcases u.covers _ _ h with h | ⟨G,hG,h⟩
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inr ⟨G,mem_union_left _ hG,h⟩
    · rcases v.covers _ _ h with h | ⟨G,hG,h⟩
      · exact Or.inl (mem_union_right _ h)
      · exact Or.inr ⟨G,mem_union_right _ hG,h⟩

/-- Existence, not an input factorization hypothesis. -/
theorem factors_exist (F : Plane) (hf : F ≠ 0) : Nonempty (Factors F) := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit u hu => exact ⟨verticalFactors hf (natDegree_eq_zero_of_isUnit hu)⟩
  | mul a i ha hi ih => exact ⟨(singleFactors hi).mul (ih ha).some hi.ne_zero ha⟩

/-- At *every* abscissa the velocity polynomial is nonzero: if it vanished,
`z-x` would divide every coefficient, contradicting primitivity. -/
theorem fiber_ne {G : Plane} (hi : Irreducible G) (hp : 0 < G.natDegree) (x : ℂ) :
    G.map (evalRingHom x) ≠ 0 := by
  intro he
  have hu := hi.isPrimitive hp.ne' (X - C x) (by
    apply (C_dvd_iff_dvd_coeff ..).mpr; intro i; apply dvd_iff_isRoot.mpr
    simpa only [IsRoot, coeff_map, coe_evalRingHom, coeff_zero] using congrArg (fun p : ℂ[X] ↦ p.coeff i) he)
  have hz := natDegree_eq_zero_of_isUnit hu; simp at hz

end
end Audit104.VelocityReflect
