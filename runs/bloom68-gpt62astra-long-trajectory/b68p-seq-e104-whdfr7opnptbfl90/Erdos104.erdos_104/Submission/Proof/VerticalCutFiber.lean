import Submission.Proof.VerticalCutComponents

/-! A nonzero class modulo the cylinder gives a genuine nonzero real fiber
on every infinite subset of the physical base. No assumption of a real
Nullstellensatz or of absolute irreducibility. -/
namespace Research104.VerticalCut
noncomputable section
open MvPolynomial Set Finset
open scoped Classical
private abbrev Biv := MvPolynomial (Fin 2) PP
private def collect : P4 →+* Biv := eval₂Hom (C.comp C) ![C (X 0),C (X 1),X 0,X 1]
private def expand : Biv →+* P4 := eval₂Hom (rename baseIx).toRingHom ![X 2,X 3]
private theorem expand_collect (p : P4) : expand (collect p)=p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [expand,collect]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => rw [map_mul,map_mul,hp]; congr 1; fin_cases j <;> simp [collect,expand,baseIx]

/-- Some actual fiber coefficient escapes the base ideal. -/
theorem fiber_coefficient (q : PP) (p : P4) (proper : ¬cylinder q ∣ p) : ∃ f : PP, ¬q∣f ∧ ∀ x : ℂ,
    eval (xy x) f≠0 → ∃ y : ℂ, eval (point x y) p ≠ 0 := by
  let a := collect p
  have ex : ∃ s, ¬q ∣ a.coeff s := by
    by_contra! h; apply proper; rw [←expand_collect p]; change cylinder q ∣ expand a
    conv_rhs => rw [a.as_sum,map_sum]
    apply Finset.dvd_sum; intro s _
    rw [monomial_eq,map_mul]; obtain ⟨c,eq⟩ := h s
    apply dvd_mul_of_dvd_left; simp [eq,expand,cylinder]
  obtain ⟨s,hs⟩ := ex
  refine ⟨a.coeff s,hs,?_⟩; intro x hx
  let P := map (eval (xy x)) a
  have nz : P≠0 := fun z ↦ hx (by simpa [P,coeff_map] using congrArg (coeff s) z)
  obtain ⟨w,hw⟩ : ∃ w : XY, eval w P≠0 := by by_contra! h; exact nz (MvPolynomial.funext fun w ↦ (h w).trans (map_zero _).symm)
  let y : ℂ := ⟨w 0,w 1⟩
  suffices ev : ∀ f : P4, eval w (map (eval (xy x)) (collect f))=eval (point x y) f by exact ⟨y,ev p ▸ hw⟩
  intro f; induction f using MvPolynomial.induction_on with
  | C c => simp [collect]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp only [map_mul,hp]; congr 1; fin_cases i <;> simp [collect,point,xy,MesoPack.coord,y]

theorem fiber_witness (q : PP) (ir : Irreducible q) (p : P4) (proper : ¬cylinder q ∣ p) {S : Set ℂ}
    (inf : S.Infinite) (onQ : ∀ x∈S, eval (xy x) q=0) : ∃ x∈S, ∃ y : ℂ, eval (point x y) p ≠ 0 := by
  obtain ⟨f,nd,w⟩ := fiber_coefficient q p proper
  obtain ⟨X,sub,sz⟩ := inf.exists_subset_card_eq (2*q.totalDegree*f.totalDegree+1)
  by_contra! empty
  have H := Bezout.degree ir nd (fun u : X ↦ xy u.val) (fun a b e ↦ Subtype.ext (Complex.ext (congrFun e 0) (congrFun e 1)))
    (fun u ↦ ⟨onQ _ (sub u.property),by by_contra ne; obtain ⟨y,hy⟩ := w _ ne; exact hy (empty _ (sub u.property) y)⟩)
  simp only [Fintype.card_coe,sz] at H; omega
end
end Research104.VerticalCut
