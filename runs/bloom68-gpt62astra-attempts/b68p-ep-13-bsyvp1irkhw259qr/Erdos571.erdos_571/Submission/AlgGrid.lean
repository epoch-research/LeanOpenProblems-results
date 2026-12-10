import Submission.AlgBase

/-! A single obstruction for all wirings, and its specialization over large fields. -/

namespace T571.Alg

open MvPolynomial

/-- Multiplying over the finite set of wirings makes the vanishing condition
independent of which wiring is used. -/
private theorem simultaneous_obstruction {a b r T : ℕ}
    (h : ∀ w : Wiring a b r T, ∃ P : Poly a b T, P ≠ 0 ∧ Constraint a b r T w P) :
    ∃ P : Poly a b T, P ≠ 0 ∧ ∀ w, Constraint a b r T w P := by
  classical
  let code (w : Wiring a b r T) := (w.inp, w.out, w.sel)
  have hcode : Function.Injective code := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ heq
    simpa [code] using heq
  let : Fintype (Wiring a b r T) := Fintype.ofInjective code hcode
  choose P hP hvanish using h
  refine ⟨∏ w, P w, Finset.prod_ne_zero_iff.mpr (fun w _ ↦ hP w), ?_⟩
  intro w K _ _ v c hinj hev
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ w) (hvanish w K v c hinj hev)

/-- Regard the right summands as variables and the left summands as parameters. -/
private noncomputable def inVariables (R U V : Type) [CommSemiring R] :
    MvPolynomial (U ⊕ V) R ≃+* MvPolynomial V (MvPolynomial U R) :=
  (renameEquiv R (Equiv.sumComm U V)).toRingEquiv.trans (sumRingEquiv R V U)

private theorem eval_inVariables {R U V K : Type} [CommSemiring R] [CommSemiring K] [Algebra R K]
    (P : MvPolynomial (U ⊕ V) R) (c : U → K) (s : V → K) :
    eval s (map (aeval c).toRingHom (inVariables R U V P)) = aeval (Sum.elim c s) P := by
  apply MvPolynomial.induction_on P
  · intro r
    simp [inVariables]
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro p i hp
    cases i <;> simp only [map_mul, hp] <;> simp [inVariables]

/-- Passing coefficients through a homomorphism can only remove terms. -/
private theorem map_degree_bound {R K U : Type} [CommSemiring R] [CommSemiring K]
    (φ : R →+* K) (p : MvPolynomial U R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

private theorem nonzero_on_grid {K U : Type} [Field K] [Finite U] (p : MvPolynomial U K)
    (hp : p ≠ 0) (G : U → Finset K) (hG : ∀ i, p.totalDegree < (G i).card) :
    ∃ s : U → K, (∀ i, s i ∈ G i) ∧ eval s p ≠ 0 := by
  by_contra! hall
  exact hp (eq_zero_of_eval_zero_at_prod_finset p G
    (fun i ↦ (degreeOf_le_totalDegree p i).trans_lt (hG i)) hall)

/-- One nonzero coefficient polynomial can be kept nonzero by a choice of
parameters in any sufficiently large field. -/
private theorem keep_coefficient {U : Type} [Finite U] (p : MvPolynomial U (ZMod 2))
    (hp : p ≠ 0) (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hK : p.totalDegree < Fintype.card K) : ∃ c : U → K, aeval c p ≠ 0 := by
  classical
  let φ := algebraMap (ZMod 2) K
  have hmap : map φ p ≠ 0 := by
    intro h
    apply hp
    exact map_injective φ φ.injective (by simpa using h : map φ p = map φ 0)
  obtain ⟨c, _, hc⟩ := nonzero_on_grid (map φ p) hmap (fun _ ↦ Finset.univ)
    (fun _ ↦ by simpa using (map_degree_bound φ p).trans_lt hK)
  exact ⟨c, by simpa only [eval_map, aeval_def, φ] using hc⟩

/-- Choose parameters once, before the value grids are known. Both the grid
width and the field-size threshold depend only on the original polynomial. -/
private theorem specialize_for_grids {U V : Type} [Finite U] [Finite V]
    (P : MvPolynomial (U ⊕ V) (ZMod 2)) (hP : P ≠ 0) :
    ∃ m Q : ℕ, 0 < m ∧ ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
      Q ≤ Fintype.card K → ∃ c : U → K, ∀ G : V → Finset K, (∀ i, m ≤ (G i).card) →
        ∃ s : V → K, (∀ i, s i ∈ G i) ∧ aeval (Sum.elim c s) P ≠ 0 := by
  classical
  let H := inVariables (ZMod 2) U V P
  have hH : H ≠ 0 := by simpa [H] using hP
  obtain ⟨d, hcoeff⟩ := exists_coeff_ne_zero hH
  refine ⟨H.totalDegree + 1, (H.coeff d).totalDegree + 1, Nat.succ_pos _, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c, hc⟩ := keep_coefficient (H.coeff d) hcoeff K hK
  let φ := (aeval (R := ZMod 2) c).toRingHom
  have hspec : map φ H ≠ 0 := by
    intro hzero
    apply hc
    have := congrArg (coeff d) hzero
    simpa only [coeff_map, coeff_zero, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using this
  refine ⟨c, fun G hG ↦ ?_⟩
  obtain ⟨s, hs, hval⟩ := nonzero_on_grid (map φ H) hspec G
    (fun i ↦ (map_degree_bound φ H).trans_lt (hG i))
  exact ⟨s, hs, by rwa [← eval_inVariables P c s]⟩

/-- Split the distinct scalar values into disjoint rows of width `m`. Picking
one entry from each row gives an embedding back into the packet indices. -/
private theorem pick_from_blocks {K : Type} {T m : ℕ} (y : Fin (T*m) ↪ K)
    (A : (Fin T → K) → Prop)
    (h : ∀ G : Fin T → Finset K, (∀ i, m ≤ (G i).card) →
      ∃ s : Fin T → K, (∀ i, s i ∈ G i) ∧ A s) :
    ∃ I : Fin T ↪ Fin (T*m), A (fun i ↦ y (I i)) := by
  classical
  let row (i : Fin T) : Fin m ↪ Fin (T*m) :=
    ⟨fun j ↦ finProdFinEquiv (i,j), fun _ _ hij ↦ congrArg Prod.snd (finProdFinEquiv.injective hij)⟩
  let G (i : Fin T) := Finset.univ.map ((row i).trans y)
  obtain ⟨s, hs, hA⟩ := h G (fun i ↦ by simp [G])
  have hrow (i : Fin T) : ∃ j : Fin m, y (row i j) = s i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (hs i)
    exact ⟨j, hj⟩
  choose j hj using hrow
  let I : Fin T ↪ Fin (T*m) := ⟨fun i ↦ row i (j i), fun _ _ hij ↦
    congrArg Prod.fst (finProdFinEquiv.injective hij)⟩
  refine ⟨I, ?_⟩
  change A (fun i ↦ y (row i (j i)))
  rwa [funext hj]

/-- All scalar entries in a proposed realization can be read from the same
bounded tuple. Thus the realization witnesses the equations of one wiring. -/
private theorem vanish_of_lists {a b r T : ℕ} {P : Poly a b T}
    (hP : ∀ w, Constraint a b r T w P) {K : Type} [Field K] [Algebra (ZMod 2) K]
    (c : Coeff a b (b*T) → K) (s : Fin T → K) (R : Finset K) (S : Fin T → Finset K)
    (hR : R.card ≤ r*b) (hS : ∀ i, (S i).card ≤ a*b) (hs : ∀ i, s i ∈ S i)
    (x : Fin (b*T) ↪ Inputs a b K)
    (hx : ∀ p j, x p j ∈ (R : Set K) ∪ ⋃ i, (S i : Set K))
    (hf : ∀ p i, peval c (x p) i ∈ (R : Set K) ∪ ⋃ i, (S i : Set K)) :
    aeval (Sum.elim c s) P = 0 := by
  classical
  let U := R ∪ Finset.univ.biUnion S
  have hcoe : (U : Set K) = (R : Set K) ∪ ⋃ i, (S i : Set K) := by ext; simp [U]
  have hU : U.card ≤ (r+T*a)*b := calc
    U.card ≤ R.card + (Finset.univ.biUnion S).card := Finset.card_union_le _ _
    _ ≤ r*b + T*(a*b) := Nat.add_le_add hR (by
      simpa using Finset.card_biUnion_le_card_mul Finset.univ S (a*b) (fun i _ ↦ hS i))
    _ = (r+T*a)*b := by ring
  obtain ⟨idx⟩ : Nonempty (↥U ↪ Fin ((r+T*a)*b)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hU)
  let v : Fin ((r+T*a)*b) → K := Function.extend idx Subtype.val (fun _ ↦ 0)
  have hv (z : U) : v (idx z) = z.val := idx.injective.extend_apply _ _ _
  rw [← hcoe] at hx hf
  have hsel (i : Fin T) : s i ∈ U := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hs i⟩)
  let w : Wiring a b r T :=
    ⟨fun p j ↦ idx ⟨_, hx p j⟩, fun p i ↦ idx ⟨_, hf p i⟩, fun i ↦ idx ⟨_, hsel i⟩⟩
  have hin (p : Fin (b*T)) : (fun j ↦ v (w.inp p j)) = x p := funext fun j ↦ hv ⟨_, hx p j⟩
  have hout (p i) : v (w.out p i) = peval c (x p) i := hv ⟨_, hf p i⟩
  have hselected : (fun i ↦ v (w.sel i)) = s := funext fun i ↦ hv ⟨_, hsel i⟩
  have hzero := hP w K v c (by rw [funext hin]; exact x.injective)
    (fun p i ↦ by rw [hin, hout])
  rwa [hselected] at hzero

set_option linter.unusedVariables false in
/-- Fixed pattern obstructions give hosts over all sufficiently large finite
extensions of the base field with a uniform bound on the forbidden lists. -/
theorem hosts_of_obstruct (a b r : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ w : Wiring a b r (r*b+1), ∃ P : Poly a b (r*b+1),
      P ≠ 0 ∧ Constraint a b r (r*b+1) w P) : AlgebraicHosts a b r := by
  classical
  obtain ⟨P, hP, hAll⟩ := simultaneous_obstruction h
  obtain ⟨m, Q, hm, hgrid⟩ := specialize_for_grids P hP
  refine ⟨(r*b+1)*m, Q, Nat.mul_pos (Nat.succ_pos _) hm, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c, hc⟩ := hgrid K hK
  refine ⟨peval c, ?_⟩
  rintro ⟨y, R, S, hR, hS, hy, hlist⟩
  obtain ⟨I, hI⟩ := pick_from_blocks y (fun s ↦ aeval (Sum.elim c s) P ≠ 0) hc
  obtain ⟨x, hx, hf⟩ := hlist I
  exact hI (vanish_of_lists hAll c _ R (fun i ↦ S (I i)) hR
    (fun i ↦ hS (I i)) (fun i ↦ hy (I i)) x hx hf)

end T571.Alg
