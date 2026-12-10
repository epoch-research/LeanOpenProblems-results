import FormalConjecturesUtil

/-! Arrays of dense marks with scalar pair multiplicity bounded: finite root budget and
extraction of independent parameters over the field of changing row-coefficients. -/

noncomputable section
namespace Erdos104.MarkGeneric
open MvPolynomial Finset Filter

variable {K : Type*} [Field K]

/-- Only `MN d` actual pairs can satisfy a nonzero degree-`d` polynomial when each scalar
pair has at most `M` marks and the union of their coordinate lists has at most `N` entries. -/
theorem zeros_card {J : Type*} [Fintype J] (p : MvPolynomial (Fin 2) K) (hp : p ≠ 0)
    (S : Finset K) (x : J → Fin 2 → K) (hS : ∀ j i, x j i ∈ S) (M : ℕ)
    [DecidableEq K] (hm : ∀ q, (univ.filter (fun j ↦ x j=q)).card ≤ M) :
    (univ.filter (fun j ↦ eval (x j) p=0)).card ≤ M*(p.totalDegree*S.card) := by
  classical
  let T := univ.filter fun j ↦ eval (x j) p=0
  let Y := (Fintype.piFinset (fun _ : Fin 2 ↦ S)).filter fun v ↦ eval v p=0
  have hT : T.image x ⊆ Y := by
    intro v h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (hS j),(mem_filter.mp hj).2⟩
  have cyc : T.card ≤ M*(T.image x).card := card_le_mul_card_image _ _ fun v _ ↦
    (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (hm v)
  refine cyc.trans (Nat.mul_le_mul_left _ ((card_le_card hT).trans ?_))
  by_cases h : S.card = 0
  · have es := card_eq_zero.mp h
    simp [Y,es]
  have pos : (0:ℚ≥0)<S.card := by exact_mod_cast Nat.pos_of_ne_zero h
  have sz := schwartz_zippel_totalDegree hp S
  change (Y.card : ℚ≥0) / (S.card:ℚ≥0)^2 ≤ p.totalDegree / (S.card:ℚ≥0) at sz
  rw [div_le_div_iff₀ (sq_pos_of_pos pos) pos,sq,←mul_assoc,mul_le_mul_iff_left₀ pos] at sz
  exact_mod_cast sz

section Rows
variable (J : ℕ → Type*) [∀ n, Fintype (J n)]

open scoped Classical in
def sectionCount (s : Set (Sigma J)) (n : ℕ) := (univ.filter (fun x : J n ↦ (⟨n,x⟩ : Sigma J) ∈ s)).card

private theorem count_mono {s t : Set (Sigma J)} (h : s ⊆ t) (n : ℕ) :
    sectionCount J s n ≤ sectionCount J t n := by
  classical
  exact card_le_card (monotone_filter_right _ (fun _ _ hx ↦ h hx))

private theorem count_union (s t : Set (Sigma J)) (n : ℕ) :
    sectionCount J (s ∪ t) n ≤ sectionCount J s n + sectionCount J t n := by
  classical
  simpa [sectionCount,filter_or] using card_union_le
    (univ.filter (fun x : J n ↦ (⟨n,x⟩ : Sigma J) ∈ s))
    (univ.filter (fun x : J n ↦ (⟨n,x⟩ : Sigma J) ∈ t))

/-- A set of marks has density one if its complement has vanishing relative size along rows.
Integer thresholds avoid any division by a possibly empty row. -/
def densityFilter : Filter (Sigma J) where
  sets := {s | ∀ m : ℕ, ∀ᶠ n in atTop, m * sectionCount J sᶜ n ≤ Fintype.card (J n)}
  univ_sets := fun _ ↦ Eventually.of_forall (fun _ ↦ by simp [sectionCount])
  sets_of_superset := fun hs h m ↦ (hs m).mono (fun n hn ↦ (Nat.mul_le_mul_left _
    (count_mono J (Set.compl_subset_compl.mpr h) n)).trans hn)
  inter_sets := fun {s t} hs ht m ↦ by
    filter_upwards [hs (2*m), ht (2*m)] with n hn hm
    rw [Set.compl_inter]
    apply (Nat.mul_le_mul_left m (count_union J _ _ n)).trans
    rw [Nat.mul_add]; rw [Nat.mul_assoc] at hn hm; omega

lemma density_neBot_scale {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) {D : ℕ} (hd : ∀ᶠ n in atTop, w n*w n ≤ D * Fintype.card (J n)) : NeBot (densityFilter J) := by
  rw [neBot_iff]
  change ¬ (densityFilter J = ⊥)
  rw [← empty_mem_iff_bot]
  intro h
  have he := h 2
  have hh := ((he.and hd).and (hw.eventually_ge_atTop 1)).exists
  obtain ⟨n,⟨hn,hm⟩,hp⟩ := hh
  simp [sectionCount] at hn
  have hn0 : Fintype.card (J n)=0 := by omega
  rw [hn0,mul_zero] at hm; simp at hm; omega

/-- Any set with only linearly many marks per row is negligible on a genuinely quadratically
dense family. -/
lemma notin_linear_scale {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) {s : Set (Sigma J)} {C D : ℕ}
    (hd : ∀ᶠ n in atTop, w n*w n ≤ D * Fintype.card (J n))
    (hs : ∀ᶠ n in atTop, sectionCount J s n ≤ C*w n) : sᶜ ∈ densityFilter J := by
  change ∀ m : ℕ, ∀ᶠ n in atTop, m * sectionCount J sᶜᶜ n ≤ Fintype.card (J n)
  intro m; filter_upwards [hs,hd,hw.eventually_ge_atTop (D*m*C+1)] with n hn hm hp
  rw [compl_compl]
  by_cases hz : D=0
  · simp [hz] at hm; omega
  apply Nat.le_of_mul_le_mul_left (c:=D) ?_ (by omega)
  calc D*(m*sectionCount J s n) ≤ (D*m*C)*w n := by rw [show D*m*C*w n=D*(m*(C*w n)) by ring]; gcongr
       _ ≤ w n*w n := Nat.mul_le_mul_right _ (by omega)
       _ ≤ D*Fintype.card (J n) := hm

/-- Select a mark ultrafilter which ignores all negligible subsets. -/
theorem choose_marks_scale {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) {D : ℕ} (hd : ∀ᶠ n in atTop, w n*w n ≤ D * Fintype.card (J n)) :
    ∃ V : Ultrafilter (Sigma J), (V : Filter _) ≤ densityFilter J := by
  have := density_neBot_scale J hw hd
  exact exists_ultrafilter_le _

lemma density_neBot {D : ℕ} (hd : ∀ᶠ n in atTop, n*n ≤ D * Fintype.card (J n)) : NeBot (densityFilter J) := by
  rw [neBot_iff]
  change ¬ (densityFilter J = ⊥)
  rw [← empty_mem_iff_bot]
  intro h
  have he := h 2
  have hh := ((he.and hd).and (eventually_ge_atTop 1)).exists
  obtain ⟨n,⟨hn,hm⟩,hp⟩ := hh
  simp [sectionCount] at hn
  have hn0 : Fintype.card (J n)=0 := by omega
  rw [hn0,mul_zero] at hm; simp at hm; omega

/-- Any set with only linearly many marks per row is negligible on a genuinely quadratically
dense family. -/
lemma notin_linear {s : Set (Sigma J)} {C D : ℕ}
    (hd : ∀ᶠ n in atTop, n*n ≤ D * Fintype.card (J n))
    (hs : ∀ᶠ n in atTop, sectionCount J s n ≤ C*n) : sᶜ ∈ densityFilter J := by
  change ∀ m : ℕ, ∀ᶠ n in atTop, m * sectionCount J sᶜᶜ n ≤ Fintype.card (J n)
  intro m; filter_upwards [hs,hd,eventually_ge_atTop (D*m*C+1)] with n hn hm hp
  rw [compl_compl]
  by_cases hz : D=0
  · simp [hz] at hm; omega
  apply Nat.le_of_mul_le_mul_left (c:=D) ?_ (by omega)
  calc D*(m*sectionCount J s n) ≤ (D*m*C)*n := by rw [show D*m*C*n=D*(m*(C*n)) by ring]; gcongr
       _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
       _ ≤ D*Fintype.card (J n) := hm

/-- Select a mark ultrafilter which ignores all negligible subsets. -/
theorem choose_marks {D : ℕ} (hd : ∀ᶠ n in atTop, n*n ≤ D * Fintype.card (J n)) :
    ∃ V : Ultrafilter (Sigma J), (V : Filter _) ≤ densityFilter J := by
  have := density_neBot J hd
  exact exists_ultrafilter_le _

end Rows

section Pull
open Germ

variable {ι I : Type*} (V : Ultrafilter I) (π : I → ι)

abbrev BaseGerm (K : Type*) := Germ ((V.map π : Ultrafilter ι) : Filter ι) K
abbrev MarkGerm (V : Ultrafilter I) (K : Type*) := Germ (V : Filter I) K

/-- Embed row parameter germs into mark parameter germs. This also allows parameters which
change arbitrarily with the row, provided they do not depend on which mark is tested. -/
def pull : BaseGerm V π K →+* MarkGerm V K where
  toFun f := f.compTendsto π (by rw [Ultrafilter.coe_map]; exact le_rfl)
  map_zero' := rfl
  map_one' := rfl
  map_add' f g := Germ.inductionOn₂ f g (fun _ _ ↦ rfl)
  map_mul' f g := Germ.inductionOn₂ f g (fun _ _ ↦ rfl)

@[simp] theorem pull_coe (f : ι → K) : pull V π (f : BaseGerm V π K) = (f ∘ π : I → K) := rfl

/-- Evaluation commutes with simultaneous specialization of the polynomial coefficients by
*row* and of the variables by *mark*. -/
theorem eval_transfer {σ : Type*} (z : σ → I → K) (p : MvPolynomial σ (ι → K)) :
    let : Algebra (BaseGerm V π K) (MarkGerm V K) := (pull V π).toAlgebra
    aeval (fun j ↦ (z j : MarkGerm V K)) (MvPolynomial.map (Germ.coeRingHom (R:=K) (V.map π : Filter ι)) p) =
      ((fun i ↦ eval (fun j ↦ z j i) (MvPolynomial.map (Pi.evalRingHom (fun _ : ι ↦ K) (π i)) p)) : I → K) := by
  let : Algebra (BaseGerm V π K) (MarkGerm V K) := (pull V π).toAlgebra
  let rows : MvPolynomial σ (ι → K) →+* (I → K) := RingHom.pi fun i ↦
    (eval (fun j ↦ z j i)).comp (MvPolynomial.map (Pi.evalRingHom _ (π i)))
  let A := (aeval (fun j ↦ (z j : MarkGerm V K)) (R:=BaseGerm V π K)).toRingHom.comp
      (MvPolynomial.map (Germ.coeRingHom (R:=K) (V.map π : Filter ι)))
  let B := (Germ.coeRingHom (R:=K) (V : Filter I)).comp rows
  have h : A=B := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change aeval _ (MvPolynomial.map _ (C r)) = _
      rw [map_C,aeval_C]
      change (Germ.ofFun (r ∘ π) : MarkGerm V K) = Germ.ofFun (rows (C r))
      apply Germ.coe_eq.mpr <| Eventually.of_forall ?_
      intro i; simp [rows]
    · intro j
      change aeval _ (MvPolynomial.map _ (X j)) = _
      rw [map_X,aeval_X]
      change (Germ.ofFun (z j) : MarkGerm V K) = Germ.ofFun (rows (X j))
      apply Germ.coe_eq.mpr <| Eventually.of_forall ?_
      intro i; simp [rows]
  exact DFunLike.congr_fun h p

end Pull

section Generic

variable {J : ℕ → Type*} [∀ n, Fintype (J n)]
open Germ

/-- Scalar tags on dense arrays with bounded multiplicity per pair are algebraically
independent over the full ultraproduct of row-wise coefficient fields. No fixed-polynomial
or generic-position hypothesis is made and the scalar sets may vary arbitrarily by row. -/
theorem independent_tags_scale {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) (V : Ultrafilter (Sigma J)) (hV : (V : Filter _) ≤ densityFilter J)
    (x : ∀ n, J n → Fin 2 → K) (S : ℕ → Finset K) (hS : ∀ n j i, x n j i ∈ S n)
    [DecidableEq K] {M D C : ℕ} (hm : ∀ n q, (univ.filter (fun j ↦ x n j=q)).card ≤ M)
    (hcard : ∀ᶠ n in atTop, (S n).card ≤ C*w n)
    (hd : ∀ᶠ n in atTop, w n*w n ≤ D * Fintype.card (J n)) :
    let : Algebra (BaseGerm V Sigma.fst K) (MarkGerm V K) := (pull V Sigma.fst).toAlgebra
    AlgebraicIndependent (BaseGerm V Sigma.fst K)
      (fun i : Fin 2 ↦ Germ.ofFun (l:=(V:Filter _)) (fun m : Sigma J ↦ x m.1 m.2 i)) := by
  classical
  let U := V.map Sigma.fst
  let : Algebra (BaseGerm V Sigma.fst K) (MarkGerm V K) := (pull V Sigma.fst).toAlgebra
  let F := Germ.coeRingHom (R:=K) (U : Filter ℕ)
  let z (i : Fin 2) (v : Sigma J) := x v.1 v.2 i
  apply algebraicIndependent_iff.mpr
  intro p hp
  obtain ⟨Q, rfl⟩ := MvPolynomial.map_surjective F (fun g ↦ Germ.inductionOn g (fun f ↦ ⟨f,rfl⟩)) p
  by_contra! hz
  obtain ⟨m, hmNZ⟩ := MvPolynomial.ne_zero_iff.mp hz
  rw [coeff_map] at hmNZ
  let pn (n : ℕ) := MvPolynomial.map (Pi.evalRingHom (fun _ : ℕ ↦ K) n) Q
  have hdg (n) : (pn n).totalDegree ≤ Q.totalDegree := sup_mono (support_map_subset _ _)
  have hNZ : ∀ᶠ n in (U : Filter _), pn n ≠ 0 := by
    have hl : ∀ᶠ n in (U : Filter _), Q.coeff m n ≠ 0 := Ultrafilter.eventually_not.mpr (fun hi ↦ hmNZ (Germ.coe_eq.mpr hi))
    filter_upwards [hl] with n h0
    apply MvPolynomial.ne_zero_iff.mpr; refine ⟨m,?_⟩; simpa only [pn,coeff_map,Pi.evalRingHom_apply] using h0
  let Z : Set (Sigma J) := {v | pn v.1 ≠ 0 ∧ eval (x v.1 v.2) (pn v.1)=0}
  have hcount : ∀ᶠ n in atTop, sectionCount J Z n ≤ (M*Q.totalDegree*C)*w n := by
    filter_upwards [hcard] with n hn
    by_cases hz : pn n=0
    · simp [sectionCount,Z,hz]
    · calc sectionCount J Z n = (univ.filter (fun j ↦ eval (x n j) (pn n)=0)).card := by simp [sectionCount,Z,hz]
           _ ≤ M*((pn n).totalDegree*(S n).card) := zeros_card _ hz (S n) (x n) (hS n) M (hm n)
           _ ≤ M*(Q.totalDegree*(C*w n)) := by gcongr; exact hdg n
           _ = _ := by ring
  have notZ : Zᶜ ∈ (V : Filter _) := hV (notin_linear_scale J hw hd hcount)
  have key := eval_transfer V Sigma.fst z Q
  have zeroes : ∀ᶠ v : Sigma J in (V : Filter (Sigma J)), eval (x v.1 v.2) (pn v.1)=0 := by
    apply Germ.coe_eq.mp
    exact key.symm.trans hp
  have nonzeroes : ∀ᶠ v : Sigma J in (V : Filter (Sigma J)), pn v.1 ≠ 0 := hNZ
  exact ((nonzeroes.and zeroes).and notZ).exists.elim (fun v h ↦ h.2 h.1)

theorem independent_tags (V : Ultrafilter (Sigma J)) (hV : (V : Filter _) ≤ densityFilter J)
    (x : ∀ n, J n → Fin 2 → K) (S : ℕ → Finset K) (hS : ∀ n j i, x n j i ∈ S n)
    [DecidableEq K] {M D C : ℕ} (hm : ∀ n q, (univ.filter (fun j ↦ x n j=q)).card ≤ M)
    (hcard : ∀ᶠ n in atTop, (S n).card ≤ C*n)
    (hd : ∀ᶠ n in atTop, n*n ≤ D * Fintype.card (J n)) :
    let : Algebra (BaseGerm V Sigma.fst K) (MarkGerm V K) := (pull V Sigma.fst).toAlgebra
    AlgebraicIndependent (BaseGerm V Sigma.fst K)
      (fun i : Fin 2 ↦ Germ.ofFun (l:=(V:Filter _)) (fun m : Sigma J ↦ x m.1 m.2 i)) :=
  independent_tags_scale (w:=id) tendsto_id V hV x S hS hm hcard hd

end Generic
section Closed

variable {I : Type*} (V : Ultrafilter I)
open Polynomial

/-- Characteristic zero passes to the mark or row ultraproduct. -/
theorem germ_charZero [CharZero K] : CharZero (MarkGerm V K) where
  cast_injective _ _ h := Nat.cast_injective (R:=K) (Germ.const_inj.mp h)

/-- Polynomial evaluation after specialization at every index. This version is univariate
and does not require an algebraic structure of germs over germs. -/
theorem eval_germ (p : Polynomial (I→K)) (x : I → K) :
    (p.map (Germ.coeRingHom (V:Filter I))).eval (Germ.ofFun x) =
    (Germ.ofFun (fun i ↦ (p.map (Pi.evalRingHom _ i)).eval (x i)) : MarkGerm V K) := by
  let A := (evalRingHom (Germ.ofFun x : MarkGerm V K)).comp (mapRingHom (Germ.coeRingHom (R:=K) (V:Filter I)))
  let rows := RingHom.pi (fun i ↦ (evalRingHom (x i)).comp (mapRingHom (Pi.evalRingHom (fun _ : I ↦ K) i)))
  let B := (Germ.coeRingHom (R:=K) (V:Filter I)).comp rows
  have eqn : A=B := by
    apply Polynomial.ringHom_ext
    · intro r
      change ((Polynomial.C r).map _).eval _ = _
      rw [Polynomial.map_C, Polynomial.eval_C]
      apply Germ.coe_eq.mpr <| Eventually.of_forall ?_
      intro i
      change r i = rows (Polynomial.C r) i
      simp [rows]
    · change (((Polynomial.X : Polynomial (I→K)).map _).eval _) = _
      rw [Polynomial.map_X, Polynomial.eval_X]
      apply Germ.coe_eq.mpr <| Eventually.of_forall ?_
      intro i
      change x i = rows Polynomial.X i
      simp [rows]
  exact DFunLike.congr_fun eqn p

/-- Algebraic closure passes to the mark and row fields; the coefficient representatives
of a polynomial over an ultrapower always have uniformly bounded degree. -/
theorem germ_isAlgClosed [IsAlgClosed K] : IsAlgClosed (MarkGerm V K) := by
  classical
  let F := Germ.coeRingHom (R:=K) (V:Filter I)
  apply IsAlgClosed.of_exists_root
  intro p mon ir
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective F (fun g ↦ Germ.inductionOn g (fun f ↦ ⟨f,rfl⟩)) p
  let d := (Q.map F).natDegree
  have hd : 0<d := ir.natDegree_pos
  have hn : F (Q.coeff d) ≠ 0 := by
    rw [←Polynomial.coeff_map]; exact Polynomial.leadingCoeff_ne_zero.mpr ir.ne_zero
  let pn (i : I) := Q.map (Pi.evalRingHom (fun _ : I ↦ K) i)
  have hg : ∀ᶠ i : I in (V:Filter I), (pn i).degree ≠ 0 := by
    have hN : ∀ᶠ i : I in (V : Filter I), Q.coeff d i ≠ 0 := Ultrafilter.eventually_not.mpr (fun hi ↦ hn (Germ.coe_eq.mpr hi))
    filter_upwards [hN] with i hc
    apply ne_of_gt <| Polynomial.natDegree_pos_iff_degree_pos.mp (hd.trans_le (Polynomial.le_natDegree_of_ne_zero ?_))
    simpa only [pn, Polynomial.coeff_map,Pi.evalRingHom_apply] using hc
  let root (i : I) := if h : (pn i).degree ≠ 0 then (IsAlgClosed.exists_root _ h).choose else 0
  refine ⟨Germ.ofFun root, (eval_germ V Q root).trans (Germ.coe_eq.mpr ?_)⟩
  filter_upwards [hg] with i hi
  change (pn i).eval (root i)=0
  simp only [root,dif_pos hi]
  exact (IsAlgClosed.exists_root _ hi).choose_spec

end Closed
end Erdos104.MarkGeneric
