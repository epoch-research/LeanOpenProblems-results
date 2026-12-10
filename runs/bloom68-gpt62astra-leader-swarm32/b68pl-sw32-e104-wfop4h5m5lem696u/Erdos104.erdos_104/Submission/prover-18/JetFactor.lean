import Submission.JetWitness

/-! # Passing to one mixed irreducible implicit equation

After the global estimates it is safe to factor, without bounding any coefficient
heights of the new equation. The left endpoints of at least `1/b` of the true
records are simple roots of one irreducible factor of outer degree at most `b`.
At those sites its implicit Euler slope agrees with that of the previous equation.
-/

open Polynomial Finset
open scoped Polynomial.Bivariate WithZero

namespace Erdos104.JetInterpolation

variable {F k J : Type*} [Field F] [Field k] [Algebra k F]

/-- Swap to the inner-coordinate degree. -/
theorem coeff_swap (Q : F[X][Y]) (i j : ℕ) : ((Bivariate.swap Q).coeff i).coeff j = (Q.coeff j).coeff i := by
  induction Q using Polynomial.induction_on' with
  | add P Q ih ih' => simp [ih,ih']
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add a b ih ih' => simpa [map_add,coeff_add] using congrArg₂ (·+·) ih ih'
    | monomial m r => rw [Bivariate.swap_monomial_monomial]; simp [coeff_monomial]; split_ifs <;> simp [coeff_monomial, *]

theorem swap_deg_iff {Q : F[X][Y]} {a : ℕ} :
    (Bivariate.swap Q).natDegree ≤ a ↔ ∀ j, (Q.coeff j).natDegree ≤ a := by
  simp only [natDegree_le_iff_coeff_eq_zero]; constructor
  · intro hh j n hn; rw [← coeff_swap, hh n hn, coeff_zero]
  · intro hh n hn; ext j; rw [coeff_swap,hh j n hn,coeff_zero]

theorem swap_deg_pos {Q : F[X][Y]} {x y : F} (hne : dxEval Q x y ≠ 0) :
    0 < (Bivariate.swap Q).natDegree := by
  by_contra! hf; apply hne
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
  rw [← Bivariate.swap_swap_apply Q, he,Bivariate.swap_C]; simp [dxEval]

private theorem dxEval_mul (Q P : F[X][Y]) (x y : F) :
    dxEval (Q*P) x y = dxEval Q x y*P.evalEval x y + Q.evalEval x y*dxEval P x y := by
  simp [dxEval,evalEval,derivative_mul,eval_mul]

namespace Simple
private theorem mul_left {Q P : F[X][Y]} {x y : F} (h : Simple (Q*P) x y) (hQ : Q.evalEval x y = 0) :
    Simple Q x y ∧ ∀ l : F, slope (Q*P) l x y = slope Q l x y := by
  have hd := h.2
  rw [derivative_mul,evalEval_add,evalEval_mul,evalEval_mul,hQ,zero_mul,add_zero] at hd
  have hw := (mul_ne_zero_iff.mp hd)
  refine ⟨⟨hQ,hw.1⟩,fun l => ?_⟩
  rw [slope, slope, dxEval_mul,derivative_mul,evalEval_add,evalEval_mul,evalEval_mul,hQ,zero_mul,zero_mul,add_zero,add_zero]
  field_simp [hw.1,hw.2]
private theorem positive_degree {Q : F[X][Y]} {x y : F} (h : Simple Q x y) : 0 < Q.natDegree := by
  by_contra! hn; have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
  apply h.2; rw [he]; simp
end Simple

open scoped Classical in
/-- A common list of possible simple factors of a non-squarefree equation. -/
theorem factor_cover (Q : F[X][Y]) : ∃ L : Finset (F[X][Y]), L.card ≤ Q.natDegree ∧
    (∀ G ∈ L, Irreducible G ∧ G ∣ Q ∧ 0 < G.natDegree) ∧
    ∀ x y, Simple Q x y → ∃ G ∈ L, Simple G x y ∧ ∀ l : F, slope Q l x y = slope G l x y := by
  classical
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact ⟨∅,by simp, by simp,fun _ _ h => (h.2 (by simp)).elim⟩
  | unit Q hQ =>
    refine ⟨∅,by simp,by simp,fun x y h => ?_⟩
    exact ((hQ.map (evalEvalRingHom x y)).ne_zero h.1).elim
  | mul Q P hQ hP ih =>
    obtain ⟨L,hL,hfac,hroot⟩ := ih
    let A := ({P} : Finset (F[X][Y])).filter fun P => 0 < P.natDegree
    refine ⟨A∪L, ?_, ?_, ?_⟩
    · have hc : A.card ≤ P.natDegree := by
        by_cases h : P.natDegree = 0
        · simp [A,h]
        · exact (card_filter_le ..).trans (by rw [card_singleton]; omega)
      rw [natDegree_mul hP.ne_zero hQ]; exact (card_union_le ..).trans (Nat.add_le_add hc hL)
    · intro G hG; rcases mem_union.mp hG with hh | hh
      · obtain ⟨hi,hp⟩ := mem_filter.mp hh; rcases mem_singleton.mp hi with rfl
        exact ⟨hP,dvd_mul_right ..,hp⟩
      · obtain ⟨hp,hd,hdeg⟩ := hfac G hh; exact ⟨hp, dvd_mul_of_dvd_right hd _,hdeg⟩
    · intro x y hh
      obtain he | he := mul_eq_zero.mp ((evalEval_mul ..).symm.trans hh.1)
      · obtain ⟨h,h'⟩ := hh.mul_left he
        exact ⟨P,mem_union_left _ (mem_filter.mpr ⟨mem_singleton_self _,h.positive_degree⟩),h,h'⟩
      · have h' : Simple (Q*P) x y := by rw [mul_comm Q P]; exact hh
        obtain ⟨hs,hs'⟩ := h'.mul_left he
        obtain ⟨G,hG,hsg,hg⟩ := hroot x y hs
        exact ⟨G,mem_union_right _ hG,hsg, fun l => by rw [mul_comm P Q]; exact (hs' l).trans (hg l)⟩

open scoped Classical in
/-- One factor and many actual input indices, rather than just a list of factors
which cover the possible sites. Heights are no longer needed at this stage. -/
theorem common_factor {Q : F[X][Y]} {B : Finset J} (hb : B.Nonempty) (x y : J → F)
    (hs : ∀ j ∈ B, Simple Q (x j) (y j)) :
    ∃ G : F[X][Y], ∃ T ⊆ B, B.card ≤ Q.natDegree*T.card ∧ Irreducible G ∧ G ∣ Q ∧ 0 < G.natDegree ∧
      ∀ j ∈ T, Simple G (x j) (y j) ∧ ∀ l : F, slope Q l (x j) (y j) = slope G l (x j) (y j) := by
  classical
  obtain ⟨L,hL,hfac,hroot⟩ := factor_cover Q
  choose f hf hf' using fun j : B => hroot (x j) (y j) (hs j j.2)
  let fiber (G : F[X][Y]) := B.attach.filter fun j => f j = G
  obtain ⟨i,hi⟩ := hb
  obtain ⟨G,hG,hmax⟩ := exists_max_image L (fun G => (fiber G).card) ⟨_,hf ⟨i,hi⟩⟩
  let T := (fiber G).image Subtype.val
  refine ⟨G,T,fun j hj => ?_, ?_, (hfac _ hG).1,(hfac _ hG).2.1, (hfac _ hG).2.2, ?_⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hj; exact j.prop
  · have hh := card_le_mul_card_image_of_maps_to (s := B.attach) (t := L) (f := f) (fun j _ => hf j) _ hmax
    rw [card_attach] at hh
    change B.card ≤ Q.natDegree*(fiber G |>.image Subtype.val).card
    rw [card_image_of_injective _ Subtype.val_injective,mul_comm]
    exact hh.trans (Nat.mul_le_mul_left _ hL)
  · intro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2 ▸ hf' i

end Erdos104.JetInterpolation
