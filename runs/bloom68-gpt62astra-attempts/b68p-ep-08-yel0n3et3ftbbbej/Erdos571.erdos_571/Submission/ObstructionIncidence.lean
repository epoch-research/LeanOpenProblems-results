import Submission.AlgebraicModel

/-!
# Finite marked incidence systems for the algebraic graph model

`Z` indexes the scalar coordinates of the sample's vertices. For an ordered edge `j`,
`node j` specifies where to read its `2b` coordinates in `Z`. Auxiliary variables that
certify distinctness of nodes are *not* in `Z`.
-/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Erdos571.Incidence
open Model

/-- One evaluation row in the monomial box, defined also over the incidence ring. -/
def entry {b d : ℕ} {S : Type} [CommSemiring S] (x : Vars b → S) (m : Mono b d) : S :=
  m.val.prod fun q e => x q ^ e

private theorem map_entry {b d : ℕ} {S L : Type} [CommSemiring S] [CommSemiring L]
    (g : S →+* L) (x : Vars b → S) (m : Mono b d) :
    g (entry x m) = entry (g ∘ x) m := by simp [entry, Finsupp.prod]

/-- The equation for one coefficient block at the indicated node. -/
def block {a b d : ℕ} {S : Type} [CommSemiring S] (c : Coeff a b d → S) (x : Vars b → S)
    (i : Fin a) : S := ∑ m : Mono b d, entry x m * c (i, m)

private theorem map_block {a b d : ℕ} {S L : Type} [CommSemiring S] [CommSemiring L]
    (g : S →+* L) (c : Coeff a b d → S) (x : Vars b → S) (i : Fin a) :
    g (block c x i) = block (g ∘ c) (g ∘ x) i := by simp [block, map_entry]

theorem block_zeroAt {a b d : ℕ} {K : Type} [Field K] (c : Fin (Ncoeff a b d) → K)
    (x y : Point b K) (h : zeroAt c x y) (i : Fin a) :
    block (expand c) (Sum.elim x y) i = 0 := by
  simpa [zeroAt, block, entry, row, eval_monomial] using h i

/-- A placement needs only distinct *ordered edge tuples* and the block equations. -/
def Realizes {a b d : ℕ} {J Z K : Type} [Field K] (node : J → Vars b → Z)
    (z : Z → K) (c : Fin (Ncoeff a b d) → K) : Prop :=
  Function.Injective (fun j => z ∘ node j) ∧ ∀ j i, block (expand c) (z ∘ node j) i = 0

private theorem not_generic {a b d s : ℕ} {k L J Z : Type} [Field k] [Field L] [Algebra k L]
    [Fintype J] [Fintype Z] (hd : Fintype.card J - 1 ≤ d)
    (hsize : Fintype.card Z < s + a * Fintype.card J) (node : J → Vars b → Z)
    (mark : Fin s → Z) (z : Z → L) (c : Fin (Ncoeff a b d) → L) (hr : Realizes node z c) :
    ¬ AlgebraicIndependent k (Sum.elim c (z ∘ mark)) := by
  classical
  intro hind
  let F := IntermediateField.adjoin k (Set.range z)
  let z' (w : Z) : F := ⟨z w, IntermediateField.subset_adjoin k _ ⟨w, rfl⟩⟩
  let r (j : J) (m : Mono b d) : F := entry (z' ∘ node j) m
  have hinj : Function.Injective (fun j => z' ∘ node j) := by
    intro j j' h
    exact hr.1 (funext fun q => congrArg Subtype.val (congrFun h q))
  have hli : LinearIndependent F r := by
    simpa only [eval_monomial, one_mul, r, entry] using
      BukhConlonCore.evaluation_rows_independent (fun j => z' ∘ node j) hinj d hd
  let rows (ij : Fin a × J) (im : Coeff a b d) : F :=
    if ij.1 = im.1 then r ij.2 im.2 else 0
  have hrows : LinearIndependent F rows := BukhConlonCore.independent_blocks r hli
  have hcoeff : AlgebraicIndependent k (Sum.elim (expand c) (z ∘ mark)) := by
    let e := Sum.map (Fintype.equivFin (Coeff a b d)) (id : Fin s → Fin s)
    have he : Function.Injective e := (Fintype.equivFin _).injective.sumMap Function.injective_id
    convert hind.comp e he using 1
    funext v
    cases v <;> rfl
  have hz (ij : Fin a × J) : Fintype.linearCombination F (expand c) (rows ij) = 0 := by
    obtain ⟨i,j⟩ := ij
    rw [Fintype.linearCombination_apply, Fintype.sum_prod_type]
    simp only [rows, ite_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have he (m : Mono b d) : (r j m : L) = entry (z ∘ node j) m :=
      map_entry F.val.toRingHom (z' ∘ node j) m
    change ∑ m : Mono b d, (r j m : L) * expand c (i,m) = 0
    simpa only [he, block] using (hr.2 j i)
  have h := BukhConlonCore.incidence_budget z (expand c) (z ∘ mark)
    (fun i => IntermediateField.subset_adjoin k _ ⟨mark i,rfl⟩) hcoeff rows hrows hz
  exact (Nat.not_le_of_lt hsize) (by simpa only [Fintype.card_fin, Fintype.card_prod] using h)

/-- A vector inequality, with scalar witnesses. -/
private def sepEq {b : ℕ} {S : Type} [CommRing S] (x x' w : Vars b → S) : S :=
  (∑ q, w q * (x q - x' q)) - 1

private theorem map_sepEq {b : ℕ} {S L : Type} [CommRing S] [CommRing L] (g : S →+* L)
    (x x' w : Vars b → S) : g (sepEq x x' w) = sepEq (g ∘ x) (g ∘ x') (g ∘ w) := by
  simp [sepEq]

private theorem exists_sepEq {b : ℕ} {L : Type} [Field L] {x x' : Vars b → L} (hn : x ≠ x') :
    ∃ w, sepEq x x' w = 0 := by
  classical
  obtain ⟨q,hq⟩ : ∃ q, x q ≠ x' q := Function.ne_iff.mp hn
  refine ⟨fun i => if i = q then (x q - x' q)⁻¹ else 0, ?_⟩
  simp [sepEq, ite_mul, sub_ne_zero.mpr hq]

private abbrev DistPair (J : Type) := {p : J × J // p.1 ≠ p.2}

set_option maxHeartbeats 1200000 in
/-- For one fixed ordering of the edges there is a nonzero joint relation. The
parameter inclusion sends each marker directly to its vertex-coordinate variable. -/
private theorem joint_relation {a b d s : ℕ} (k : Type) [Field k] {Z J : Type}
    [Fintype Z] [Fintype J] (hd : Fintype.card J - 1 ≤ d)
    (hsize : Fintype.card Z < s + a * Fintype.card J) (node : J → Vars b → Z)
    (mark : Fin s → Z) :
    ∃ Q : MvPolynomial (Fin s) (MvPolynomial (Fin (Ncoeff a b d)) k), Q ≠ 0 ∧
      ∀ (L : Type) [Field L] [Algebra k L] (c : Fin (Ncoeff a b d) → L) (z : Z → L),
        Realizes node z c → eval₂Hom (aeval c).toRingHom (z ∘ mark) Q = 0 := by
  classical
  let A := MvPolynomial (Fin (Ncoeff a b d)) k
  let W := DistPair J × Vars b
  let B := MvPolynomial (Z ⊕ W) A
  let coord (v : Z) : B := X (.inl v)
  let witness (p : DistPair J) (q : Vars b) : B := X (.inr (p,q))
  let coeffVar (l : Fin (Ncoeff a b d)) : B := C (X l)
  let edge (ji : J × Fin a) : B := block (expand coeffVar) (coord ∘ node ji.1) ji.2
  let sep (p : DistPair J) : B := sepEq (coord ∘ node p.1.1) (coord ∘ node p.1.2) (witness p)
  let I : Ideal B := Ideal.span (Set.range edge ∪ Set.range sep)
  let f : MvPolynomial (Fin s) A →+* B := (rename (fun i => Sum.inl (mark i))).toRingHom
  have ge {L : Type} [Field L] (g : B →+* L) (j : J) (i : Fin a) :
      g (edge (j,i)) = block (expand (g ∘ coeffVar)) ((g ∘ coord) ∘ node j) i :=
    map_block g _ _ _
  have gs {L : Type} [Field L] (g : B →+* L) (p : DistPair J) : g (sep p) =
      sepEq ((g ∘ coord) ∘ node p.1.1) ((g ∘ coord) ∘ node p.1.2) (g ∘ witness p) :=
    map_sepEq g _ _ _
  have bad (L : Type) [Field L] (g : B →+* L) (hg : I ≤ RingHom.ker g) :
      ¬ Function.Injective (g.comp f) := by
    intro hi
    let φ := g.comp f
    let : Algebra k L := (φ.comp (algebraMap k (MvPolynomial (Fin s) A))).toAlgebra
    let G : MvPolynomial (Fin s) A →ₐ[k] L := { φ with commutes' := fun _ => rfl }
    have hr : Realizes node (g ∘ coord) (g ∘ coeffVar) := by
      constructor
      · intro j j' heq
        by_contra hn
        let p : DistPair J := ⟨(j,j'), hn⟩
        have h : g (sep p) = 0 := hg (Ideal.subset_span (Or.inr ⟨p,rfl⟩))
        rw [gs] at h
        change sepEq ((g ∘ coord) ∘ node j) ((g ∘ coord) ∘ node j') _ = 0 at h
        change (g ∘ coord) ∘ node j = (g ∘ coord) ∘ node j' at heq
        rw [heq] at h
        simp [sepEq] at h
      · intro j i
        rw [← ge]
        exact hg (Ideal.subset_span (Or.inl ⟨(j,i),rfl⟩))
    apply not_generic hd hsize node mark (g ∘ coord) (g ∘ coeffVar) hr (k := k)
    have h := BukhConlonCore.generic_joint G hi
    convert h using 1
    funext v
    cases v with
    | inl l => change g (C (X l)) = g (rename _ (C (X l))); rw [rename_C]
    | inr i => change g (X (.inl (mark i))) = g (rename _ (X i)); rw [rename_X]
  obtain ⟨Q,hQ,hmem⟩ := BukhConlonCore.parameter_obstruction f I bad
  refine ⟨Q,hQ,?_⟩
  intro L _ _ c z hr
  have hsep (p : DistPair J) : ∃ w, sepEq (z ∘ node p.1.1) (z ∘ node p.1.2) w = 0 :=
    exists_sepEq (fun h => p.2 (hr.1 h))
  choose w hw using hsep
  let assign : Z ⊕ W → L := Sum.elim z (fun p => w p.1 p.2)
  let g : B →+* L := eval₂Hom (aeval c).toRingHom assign
  have hz : g ∘ coord = z := funext fun v => eval₂Hom_X' _ assign (.inl v)
  have hc : g ∘ coeffVar = c := by
    funext l
    exact (eval₂Hom_C _ assign (X l)).trans (aeval_X c l)
  have hwr (p) : g ∘ witness p = w p := funext fun q => eval₂Hom_X' _ assign (.inr (p,q))
  have hI : I ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    rintro _ (⟨⟨j,i⟩,rfl⟩ | ⟨p,rfl⟩)
    · exact RingHom.mem_ker.mpr (by rw [ge, hz, hc]; exact hr.2 j i)
    · exact RingHom.mem_ker.mpr (by rw [gs, hz, hwr]; exact hw p)
  have h : g (f Q) = 0 := hI hmem
  exact (eval₂Hom_rename (aeval c).toRingHom (fun i => Sum.inl (mark i)) assign Q).symm.trans h

/-- Project a finite disjunction of ordered incidence systems to the values of a
marked scalar. Different tuples in the same Cartesian grid may use different
orderings. Multiply the specialized relations *before* applying the grid bound;
the product of one nonzero coefficient for each ordering keeps all factors nonzero. -/
theorem projection {a b d s : ℕ} (k : Type) [Field k] {Z J O : Type}
    [Fintype Z] [Fintype J] [Fintype O] (hd : Fintype.card J - 1 ≤ d)
    (hsize : Fintype.card Z < s + a * Fintype.card J) (node : O → J → Vars b → Z)
    (mark : Fin s → Z) :
    ∃ h : MvPolynomial (Fin (Ncoeff a b d)) k, h ≠ 0 ∧ ∃ D : ℕ,
      ∀ (K : Type) [Field K] [Algebra k K] (c : Fin (Ncoeff a b d) → K) (S : Finset K),
        aeval c h ≠ 0 →
        (∀ y : Fin s → K, (∀ i, y i ∈ S) → Function.Injective y →
          ∃ o z, Realizes (node o) z c ∧ z ∘ mark = y) → S.card ≤ D := by
  classical
  choose Q hQ rel using fun o => joint_relation k hd hsize (node o) mark
  choose m hm using fun o => exists_coeff_ne_zero (hQ o)
  refine ⟨∏ o, (Q o).coeff (m o), Finset.prod_ne_zero_iff.mpr (fun o _ => hm o),
    (∑ o, (Q o).totalDegree) + s*s, ?_⟩
  intro K _ _ c S hgood hlift
  rw [map_prod] at hgood
  let e := (aeval (R := k) c).toRingHom
  let R (o : O) := MvPolynomial.map e (Q o)
  have hn (o : O) : R o ≠ 0 := by
    intro heq
    apply Finset.prod_ne_zero_iff.mp hgood o (Finset.mem_univ o)
    change e ((Q o).coeff (m o)) = 0
    simpa only [R, coeff_map, coeff_zero] using congrArg (coeff (m o)) heq
  have hgrid : S.card ≤ (∏ o, R o).totalDegree + s*s := by
    apply BukhConlonCore.grid_card_le_distinct S (Finset.prod_ne_zero_iff.mpr (fun o _ => hn o))
    intro y hy hinj
    obtain ⟨o,z,hr,hm⟩ := hlift y hy hinj
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ o)
    change eval y (MvPolynomial.map e (Q o)) = 0
    rw [eval_map]
    change eval₂Hom e y (Q o) = 0
    rw [← hm]
    exact rel o K c z hr
  have hdeg : (∏ o, R o).totalDegree ≤ ∑ o, (Q o).totalDegree :=
    (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun o _ =>
      Finset.sup_mono (support_map_subset e (Q o)))
  exact hgrid.trans (Nat.add_le_add_right hdeg _)

end Erdos571.Incidence
