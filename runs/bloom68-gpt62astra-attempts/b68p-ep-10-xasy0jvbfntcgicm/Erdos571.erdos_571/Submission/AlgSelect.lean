import Submission.AlgDefs

/-!
# From disjoint groups in the algebraic host to an algebraic configuration

The forbidden scalars at each step are the roots of finitely many univariate
polynomials. Their number is bounded over the fixed prime field, independently
of the extension field in which the roots and the host vertices live.
-/

namespace Erdos571

/-- Left and right copies of the vector space; the left vector is always the
first half of the input of `hostEval`, even for adjacency in reverse order. -/
def algHostGraph {K : Type*} [CommSemiring K] {a H t : ℕ} (b : ℕ) (C : CoIdx a H t → K) :
    SimpleGraph ((Fin b → K) ⊕ (Fin b → K)) where
  Adj
    | .inl u, .inr v | .inr v, .inl u => ∀ i, hostEval C i (pairArg u v) = 0
    | _, _ => False
  symm.symm u v := by cases u <;> cases v <;> exact id
  loopless.irrefl u := by cases u <;> exact id

namespace AlgSelect

open Finset MvPolynomial

/-- Forgetting variables (or changing their names) preserves bounded-degree independence. -/
private theorem indep_comp {p D : ℕ} [Fact p.Prime] {K I J : Type} [Field K]
    [Algebra (ZMod p) K] {x : I → K} (hx : IndepTo (p := p) x D)
    (f : J → I) (hf : Function.Injective f) : IndepTo (p := p) (x ∘ f) D := by
  intro P hn hd
  rw [← aeval_rename]
  exact hx _ (fun hz => hn (rename_injective f hf (by simpa only [map_zero] using hz)))
    ((totalDegree_rename_le f P).trans hd)

/-- Specialize all variables except `none`. -/
private noncomputable def specialize {p : ℕ} [Fact p.Prime] {K I : Type} [Field K]
    [Algebra (ZMod p) K] (x : I → K) (f : MvPolynomial (Option I) (ZMod p)) : Polynomial K :=
  Polynomial.map (aeval x).toRingHom (optionEquivLeft (ZMod p) I f)

private theorem specialize_eval {p : ℕ} [Fact p.Prime] {K I : Type} [Field K]
    [Algebra (ZMod p) K] (x : I → K) (f : MvPolynomial (Option I) (ZMod p)) (z : K) :
    (specialize x f).eval z = aeval (fun j : Option I => j.elim z x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [specialize, optionEquivLeft_C]
  | add f g hf hg => simp [specialize, map_add, ← hf, ← hg]
  | mul_X f j hf => cases j <;> simp [specialize, map_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some, ← hf]

private theorem specialize_ne_zero {p D : ℕ} [Fact p.Prime] {K I : Type} [Field K]
    [Algebra (ZMod p) K] {x : I → K} (hx : IndepTo (p := p) x D)
    {f : MvPolynomial (Option I) (ZMod p)} (hn : f ≠ 0) (hd : f.totalDegree ≤ D) :
    specialize x f ≠ 0 := by
  let Q := optionEquivLeft (ZMod p) I f
  have hQ : Q ≠ 0 := fun hz => hn ((optionEquivLeft (ZMod p) I).injective (by
    simpa only [map_zero] using hz))
  have hc : Q.coeff Q.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hv := hx _ hc ((totalDegree_coeff_optionEquivLeft_le (ZMod p) I f Q.natDegree).trans hd)
  intro hz
  apply hv
  change (aeval x).toRingHom (Q.coeff Q.natDegree) = 0
  rw [← Polynomial.coeff_map]
  change (specialize x f).coeff Q.natDegree = 0
  rw [hz, Polynomial.coeff_zero]

private theorem specialize_natDegree_le {p : ℕ} [Fact p.Prime] {K I : Type} [Field K]
    [Algebra (ZMod p) K] (x : I → K) (f : MvPolynomial (Option I) (ZMod p)) :
    (specialize x f).natDegree ≤ f.totalDegree := calc
  _ ≤ (optionEquivLeft (ZMod p) I f).natDegree := Polynomial.natDegree_map_le
  _ = f.degreeOf none := natDegree_optionEquivLeft _ _
  _ ≤ _ := degreeOf_le_totalDegree _ _

/-- Uniform scalar bound for extending a tuple indexed by `I` by one coordinate. -/
private noncomputable def scalarBound (p : ℕ) [Fact p.Prime] (I : Type) (D : ℕ) : ℕ :=
  Nat.card (restrictTotalDegree (Option I) (ZMod p) D) * D

private theorem exists_forbidden {p D : ℕ} [Fact p.Prime] {K I : Type} [Finite I] [Field K]
    [Algebra (ZMod p) K] {x : I → K} (hx : IndepTo (p := p) x D) :
    ∃ B : Finset K, B.card ≤ scalarBound p I D ∧
      ∀ z ∉ B, IndepTo (p := p) (fun j : Option I => j.elim z x) D := by
  classical
  let V := restrictTotalDegree (Option I) (ZMod p) D
  let : Finite V := Module.finite_of_finite (ZMod p)
  let : Fintype V := Fintype.ofFinite V
  let bad (f : V) := (specialize x f.val).roots.toFinset
  refine ⟨univ.biUnion bad, ?_, ?_⟩
  · have hc (f : V) : (bad f).card ≤ D := calc
      _ ≤ (specialize x f.val).roots.card := Multiset.toFinset_card_le _
      _ ≤ (specialize x f.val).natDegree := Polynomial.card_roots' _
      _ ≤ f.val.totalDegree := specialize_natDegree_le _ _
      _ ≤ D := (mem_restrictTotalDegree _ _ _).mp f.property
    simpa only [scalarBound, Nat.card_eq_fintype_card, card_univ] using
      card_biUnion_le_card_mul univ bad D (fun f _ => hc f)
  · intro z hz f hn hd hv
    let g : V := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
    apply hz (mem_biUnion.mpr ⟨g, mem_univ _, Multiset.mem_toFinset.mpr ?_⟩)
    exact (Polynomial.mem_roots (specialize_ne_zero hx hn hd)).mpr ((specialize_eval x f z).trans hv)

/-- Scalar coordinates ignore the shore tag; a bad coordinate box thus has two copies. -/
private abbrev coords {K : Type} {b : ℕ} (v : (Fin b → K) ⊕ (Fin b → K)) : Fin b → K :=
  Sum.elim id id v

private theorem fresh_coord {K : Type} {b c n : ℕ}
    (v : Fin c → (Fin b → K) ⊕ (Fin b → K)) (hv : Function.Injective v)
    (g : Fin n → Fin c) (B : Finset K) (hc : n + 2 * B.card^b < c) :
    ∃ i : Fin c, i ∉ Set.range g ∧ ∃ j : Fin b, coords (v i) j ∉ B := by
  classical
  let T := Fintype.piFinset (fun _ : Fin b => B)
  let U := univ.image (v ∘ g)
  have hT : T.card = B.card^b := Fintype.card_piFinset_const _ _
  have hU : U.card ≤ n := by simpa only [card_univ, Fintype.card_fin] using
    (card_image_le (f := v ∘ g) (s := univ))
  have hlt : (U ∪ T.disjSum T).card < (univ.image v).card := calc
    _ ≤ U.card + (T.disjSum T).card := card_union_le ..
    _ ≤ n + 2 * B.card^b := by rw [card_disjSum, hT, two_mul]; omega
    _ < c := hc
    _ = _ := by rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  obtain ⟨w, hw, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨i, _, rfl⟩ := mem_image.mp hw
  refine ⟨i, ?_, ?_⟩
  · rintro ⟨j, rfl⟩
    exact hn (mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩))
  · by_contra! hall
    apply hn (mem_union_right _ ?_)
    cases he : v i with
    | inl u => exact inl_mem_disjSum.mpr (Fintype.mem_piFinset.mpr (by simpa [he, coords] using hall))
    | inr u => exact inr_mem_disjSum.mpr (Fintype.mem_piFinset.mpr (by simpa [he, coords] using hall))

/-- Name the new variable by the head of a `Fin (n+1)` tuple. -/
private theorem indep_cons {p D n : ℕ} [Fact p.Prime] {K I : Type} [Field K]
    [Algebra (ZMod p) K] {C : I → K} {w : Fin n → K} {z : K}
    (hx : IndepTo (p := p) (fun j : Option (I ⊕ Fin n) => j.elim z (Sum.elim C w)) D) :
    IndepTo (p := p) (Sum.elim C (Fin.cons z w)) D := by
  let f : I ⊕ Fin (n+1) → Option (I ⊕ Fin n) := Sum.elim (fun i => some (.inl i))
    (Fin.cases none (fun i => some (.inr i)))
  have hleft : Function.LeftInverse (fun j : Option (I ⊕ Fin n) => j.elim (Sum.inr 0) (Sum.map id Fin.succ)) f := by
    rintro (i | j)
    · rfl
    · cases j using Fin.cases <;> rfl
  have he : (fun j : Option (I ⊕ Fin n) => j.elim z (Sum.elim C w)) ∘ f =
      Sum.elim C (Fin.cons z w) := by
    funext q
    rcases q with i | j
    · rfl
    · cases j using Fin.cases <;> rfl
  rw [← he]
  exact indep_comp hx _ hleft.injective

/-- Uniformly over the extension, greedily select distinct groups and one
scalar in each of their designated vertices. -/
private theorem select_coords (p : ℕ) [Fact p.Prime] (I : Type) [Finite I] (D b s : ℕ) :
    ∃ c > 0, ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (C : I → K), IndepTo (p := p) C D →
      ∀ (v : Fin c → (Fin b → K) ⊕ (Fin b → K)), Function.Injective v →
      ∃ (g : Fin s → Fin c) (k : Fin s → Fin b), Function.Injective g ∧
        IndepTo (p := p) (Sum.elim C (fun i => coords (v (g i)) (k i))) D := by
  classical
  let L := (range s).sup (fun n => scalarBound p (I ⊕ Fin n) D)
  let c := s + 2 * L^b + 1
  refine ⟨c, Nat.zero_lt_succ _, fun K _ _ C hC v hv => ?_⟩
  have pick (n : ℕ) (hn : n ≤ s) : ∃ (g : Fin n → Fin c) (k : Fin n → Fin b), Function.Injective g ∧
      IndepTo (p := p) (Sum.elim C (fun i => coords (v (g i)) (k i))) D := by
    induction n with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, Function.injective_of_subsingleton _, ?_⟩
      let e := Equiv.sumEmpty I (Fin 0)
      have he : C ∘ e = Sum.elim C (fun i : Fin 0 => coords (v (Fin.elim0 i)) (Fin.elim0 i)) := by
        funext q; rcases q with i | j
        · rfl
        · exact Fin.elim0 j
      rw [← he]
      exact indep_comp hC e e.injective
    | succ n ih =>
      obtain ⟨g, k, hg, hgen⟩ := ih (by omega)
      obtain ⟨B, hB, hgood⟩ := exists_forbidden hgen
      have hL : B.card ≤ L := hB.trans (le_sup (f := fun n => scalarBound p (I ⊕ Fin n) D)
        (mem_range.mpr (by omega)))
      have hc : n + 2 * B.card^b < c := by
        have hpow := Nat.pow_le_pow_left hL b
        dsimp [c]; omega
      obtain ⟨i, hi, j, hj⟩ := fresh_coord v hv g B hc
      refine ⟨Fin.cons i g, Fin.cons j k, Fin.cons_injective_of_injective hi hg, ?_⟩
      have he : (fun l : Fin (n+1) => coords (v ((Fin.cons i g : Fin (n+1) → Fin c) l))
          ((Fin.cons j k : Fin (n+1) → Fin b) l)) =
          Fin.cons (coords (v i) j) (fun l => coords (v (g l)) (k l)) := by
        funext l; cases l using Fin.cases <;> rfl
      rw [he]
      exact indep_cons (hgood _ hj)
  exact pick s le_rfl

/-- Orient an actual host edge left-to-right, retaining both endpoint names.
The equality in `Sym2` is what transfers distinctness of the unordered edges. -/
private theorem orient {K V : Type} [CommSemiring K] {b a H t : ℕ} {C : CoIdx a H t → K}
    {v : V → (Fin b → K) ⊕ (Fin b → K)} {x y : V}
    (h : (algHostGraph b C).Adj (v x) (v y)) :
    ∃ l r : V, s(v x, v y) = s(Sum.inl (coords (v l)), Sum.inr (coords (v r))) ∧
      ∀ i, hostEval C i (pairArg (coords (v l)) (coords (v r))) = 0 := by
  cases hx : v x <;> cases hy : v y <;> rw [hx, hy] at h
  · exact False.elim h
  · refine ⟨x, y, by rw [hx, hy]; rfl, ?_⟩
    rw [hx, hy]; exact h
  · refine ⟨y, x, ?_, ?_⟩
    · rw [hx, hy]; exact Sym2.eq_swap
    · rw [hx, hy]; exact h
  · exact False.elim h

/-- Name every scalar coordinate of the given vertices and turn the ordered
endpoints into `Fin (b+b)` inputs for the configuration. -/
private theorem pack {p a b H t s m D : ℕ} [Fact p.Prime] {K V E : Type} [Field K]
    [Algebra (ZMod p) K] [Fintype V] [Fintype E] (C : CoIdx a H t → K)
    (v : V → (Fin b → K) ⊕ (Fin b → K)) (x y : E → V) (q : Fin s → V) (k : Fin s → Fin b)
    (hm : Fintype.card (Fin b × V) = m) (ht : Fintype.card E = t)
    (hadj : ∀ e, (algHostGraph b C).Adj (v (x e)) (v (y e)))
    (hinj : Function.Injective (fun e => s(v (x e), v (y e))))
    (hgen : IndepTo (p := p) (Sum.elim C (fun i => coords (v (q i)) (k i))) D) :
    Nonempty (AlgConfig p a (b+b) H t s m D K) := by
  choose left right hedge hzero using fun e => orient (hadj e)
  let name := Fintype.equivFinOfCardEq hm
  let edge := (Fintype.equivFinOfCardEq ht).symm
  let idx (w : V) (j : Fin b) := name (j, w)
  let u (j : Fin m) := coords (v (name.symm j).2) (name.symm j).1
  have lookup (w : V) (j : Fin b) : u (idx w j) = coords (v w) j := by simp [u, idx]
  let sel (i : Fin s) := idx (q i) (k i)
  let inp (e : Fin t) : Fin (b+b) → Fin m := Fin.addCases (idx (left (edge e))) (idx (right (edge e)))
  have input (e : Fin t) : (fun j => u (inp e j)) =
      pairArg (coords (v (left (edge e)))) (coords (v (right (edge e)))) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [inp, pairArg, Fin.addCases_left, Fin.addCases_right, lookup]
  refine ⟨⟨C, u, sel, inp, ?_, ?_, ?_⟩⟩
  · intro e f he
    simp only [input] at he
    have hp : (coords (v (left (edge e))), coords (v (right (edge e)))) =
        (coords (v (left (edge f))), coords (v (right (edge f)))) :=
      (Fin.appendEquiv (α := K) b b).injective he
    apply edge.injective
    apply hinj
    simp only [hedge]
    exact congrArg (fun uv : (Fin b → K) × (Fin b → K) => s(Sum.inl uv.1, Sum.inr uv.2)) hp
  · intro e i
    rw [input]; exact hzero _ _
  · have hs : u ∘ sel = fun i => coords (v (q i)) (k i) := funext fun i => lookup _ _
    rw [hs]; exact hgen

/-- Selection and packaging do not require the dimension inequality: in fact
we can prescribe any number `s` of selected groups. -/
theorem groups_config (p r a b H s D : ℕ) [Fact p.Prime] (ha : 0 < a) :
    ∃ c > 0, ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (C : CoIdx a H (b*s) → K),
      IndepTo (p := p) C D → Groups (algHostGraph b C) r a b c →
      Nonempty (AlgConfig p a (b+b) H (b*s) s (b*(r+a*s)) D K) := by
  obtain ⟨c, hc, hselect⟩ := select_coords p (CoIdx a H (b*s)) D b s
  refine ⟨c, hc, fun K _ _ C hC hgroups => ?_⟩
  rcases hgroups with ⟨v, hv, l, h, hadj, hinj⟩
  let w (i : Fin c) := Sum.elim (fun j => v (.inl j)) (fun j => v (.inr (i,j)))
  change ∀ i e, (algHostGraph b C).Adj (w i (l i e)) (w i (h i e)) at hadj
  change Function.Injective (fun e : Fin c × Fin b => s(w e.1 (l e.1 e.2), w e.1 (h e.1 e.2))) at hinj
  let j₀ : Fin a := ⟨0, ha⟩
  let repr (i : Fin c) := v (.inr (i, j₀))
  have hi : Function.Injective repr := by
    intro i j he
    exact congrArg Prod.fst (Sum.inr.inj (hv he))
  obtain ⟨g, k, hg, hgen⟩ := hselect K C hC repr hi
  let V := Fin r ⊕ (Fin s × Fin a)
  let vert : V → _ := Sum.elim (fun j => v (.inl j)) (fun q => v (.inr (g q.1, q.2)))
  let loc (i : Fin s) : Fin r ⊕ Fin a → V := Sum.elim Sum.inl (fun j => .inr (i,j))
  have at_loc (i : Fin s) (j : Fin r ⊕ Fin a) : vert (loc i j) = w (g i) j := by cases j <;> rfl
  let x (e : Fin s × Fin b) := loc e.1 (l (g e.1) e.2)
  let y (e : Fin s × Fin b) := loc e.1 (h (g e.1) e.2)
  apply pack C vert x y (fun i => .inr (i, j₀)) k ?_ ?_ ?_ ?_ hgen
  · simp [V, Fintype.card_prod, Fintype.card_sum, Nat.mul_comm]
  · simp [Fintype.card_prod, Nat.mul_comm]
  · intro e; simpa only [x, y, at_loc] using hadj (g e.1) e.2
  · intro e f hef
    simp only [x, y, at_loc] at hef
    exact hg.prodMap Function.injective_id (hinj (a₁ := (g e.1, e.2)) (a₂ := (g f.1, f.2)) hef)

end AlgSelect

/-- A single packing threshold forces an algebraic configuration in every
generic host, for the parameters used by the dimension obstruction. There is
no positivity requirement on the number of anchors `r`, nor any lower bound
on the extension field order. -/
theorem alg_select (p r a b H D : ℕ) [Fact p.Prime] (ha : 0 < a) :
    let s := b*r+1
    let t := b*s
    let d := b+b
    let m := b*(r+a*s)
    ∃ c > 0, ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (C : CoIdx a H t → K),
      IndepTo (p := p) C D → Groups (algHostGraph b C) r a b c →
      Nonempty (AlgConfig p a d H t s m D K) :=
  AlgSelect.groups_config p r a b H (b*r+1) D ha

end Erdos571
