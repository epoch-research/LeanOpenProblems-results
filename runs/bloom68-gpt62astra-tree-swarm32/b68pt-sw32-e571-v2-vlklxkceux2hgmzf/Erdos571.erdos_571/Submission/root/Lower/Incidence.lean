import Submission.Lower.Param
import Submission.Lower.Edges
import Submission.Lower.Interpolate
import Submission.Lower.Grid
import Submission.Lower.Coordinate

namespace Erdos571.Lower
open MvPolynomial
open scoped Classical

abbrev sampleCount (r b : ℕ) := r * b + 1
abbrev Vec (b : ℕ) (K : Type*) := Fin b → K
abbrev VarIndex (b : ℕ) := Bool × Fin b
abbrev CoeffIndex (r a b : ℕ) := Fin a × (VarIndex b → Fin (b * sampleCount r b + 1))
abbrev Node (r a t : ℕ) := Fin r ⊕ Fin t × Fin a

/-- One block of the equation matrix of the polynomial system describing the host graph. -/
noncomputable def eqRow {r a b : ℕ} {K : Type*} [CommSemiring K]
    (z : VarIndex b → K) (i : Fin a) (w : CoeffIndex r a b) : K :=
  if i = w.1 then ∏ c, z c ^ (w.2 c : ℕ) else 0

/-- Linear evaluation of the generic coefficient vector at an ordered pair of vertex labels. -/
noncomputable def eqValue {r a b : ℕ} {K : Type*} [Field K] (p : CoeffIndex r a b → K)
    (z : VarIndex b → K) : Fin a → K := fun i => ∑ w, eqRow z i w * p w

private theorem eval_eqRow {r a b : ℕ} {U K : Type*} [Field K] [Algebra (ZMod 2) K]
    (x : U → K) (z : VarIndex b → U) (i : Fin a) (w : CoeffIndex r a b) :
    aeval x (eqRow (fun c => (X (z c) : MvPolynomial U (ZMod 2))) i w) =
      eqRow (fun c => x (z c)) i w := by
  by_cases h : i = w.1 <;> simp [eqRow, h]

theorem eqValue_surjective {r a b : ℕ} {K T : Type*} [Field K] [Fintype T]
    (v : T → VarIndex b → K) (hv : Function.Injective v)
    (ht : Fintype.card T ≤ b * sampleCount r b + 1) :
    Function.Surjective (fun (p : CoeffIndex r a b → K) (ti : T × Fin a) =>
      eqValue p (v ti.1) ti.2) := by
  classical
  intro y
  choose g hg using fun i : Fin a => surj_monomial_evals ht v hv (fun t => y (t, i))
  refine ⟨fun u => g u.1 u.2, ?_⟩
  funext ⟨t, i⟩
  have h := congrFun (hg i) t
  simp [eqValue, eqRow, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel, atom] at h ⊢
  convert! h

private def labelsPoint {r a b t : ℕ} {K : Type*} (P : Pattern r a b) (σ : Fin b → Bool)
    (Xv : Node r a t → Vec b K) (je : Fin t × Fin b) (c : VarIndex b) : K :=
  Xv (P.ends σ je.1 je.2 c.1) c.2

/-- For any fixed orientation, reading one coordinate from each of `br+1` disjoint copies
satisfies a universal nontrivial relation over the graph parameters. -/
private theorem incidence_relation {r a b : ℕ} (P : Pattern r a b) (i₀ : Fin a)
    (σ : Fin b → Bool) (k : Fin b) :
    ∃ Q : MvPolynomial (CoeffIndex r a b ⊕ Fin (sampleCount r b)) (ZMod 2), Q ≠ 0 ∧
      ∀ {K : Type} [Field K] [Algebra (ZMod 2) K]
        (p : CoeffIndex r a b → K) (x : Node r a (sampleCount r b) → Vec b K),
        Function.Injective (labelsPoint P σ x) →
        (∀ je, eqValue p (labelsPoint P σ x je) = 0) →
        aeval (Sum.elim p (fun j => x (.inr (j, i₀)) k)) Q = 0 := by
  classical
  let m := sampleCount r b
  let I := Node r a m × Fin b
  let E := Fin m × Fin b
  let χ (t : E) (c : VarIndex b) : I := (P.ends σ t.1 t.2 c.1, c.2)
  let A (ti : E × Fin a) (w : CoeffIndex r a b) : MvPolynomial I (ZMod 2) :=
    eqRow (fun c => X (χ ti.1 c)) ti.2 w
  let Y (j : Fin m) : MvPolynomial I (ZMod 2) := X (Sum.inr (j, i₀), k)
  have hc : Fintype.card I < Fintype.card (E × Fin a) + Fintype.card (Fin m) := by
    simp [I, Node, E, m, sampleCount]
    ring_nf
    omega
  obtain ⟨Q, hQ, hrel⟩ := linear_family_relation hc A Y
  refine ⟨Q, hQ, ?_⟩
  intro K _ _ p x hx hz
  let v : I → K := fun i => x i.1 i.2
  have heval (ti : E × Fin a) (w : CoeffIndex r a b) :
      aeval v (A ti w) = eqRow (labelsPoint P σ x ti.1) ti.2 w :=
    eval_eqRow v (χ ti.1) ti.2 w
  have heval' (j : Fin m) : aeval v (Y j) = x (.inr (j, i₀)) k := aeval_X _ _
  have hsurj : Function.Surjective (fun (p' : CoeffIndex r a b → K) ti =>
      ∑ w, aeval v (A ti w) * p' w) := by
    simp_rw [heval]
    apply eqValue_surjective (labelsPoint P σ x) hx
    simp [mul_comm b]
  have hz' (ti : E × Fin a) : ∑ w, aeval v (A ti w) * p w = 0 := by
    simp_rw [heval]
    exact congrFun (hz ti.1) ti.2
  simpa only [heval'] using hrel v p hsurj hz'


private theorem incidence_condition {r a b : ℕ} (P : Pattern r a b) (i₀ : Fin a)
    (σ : Fin b → Bool) (k : Fin b) :
    ∃ (B : MvPolynomial (CoeffIndex r a b) (ZMod 2)) (d : ℕ), B ≠ 0 ∧
    ∀ {K : Type} [Field K] [Algebra (ZMod 2) K] (p : CoeffIndex r a b → K),
      aeval p B ≠ 0 → ∀ S : Finset K, d < S.card → ∃ y : Fin (sampleCount r b) → K,
        (∀ j, y j ∈ S) ∧ Function.Injective y ∧
        ∀ x : Node r a (sampleCount r b) → Vec b K,
          Function.Injective (labelsPoint P σ x) →
            (∀ je, eqValue p (labelsPoint P σ x je) = 0) →
              ¬(∀ j, x (.inr (j, i₀)) k = y j) := by
  obtain ⟨Q, hQ, hrel⟩ := incidence_relation P i₀ σ k
  obtain ⟨B, d, hB, hgrid⟩ := exists_grid_condition Q hQ
  refine ⟨B, d, hB, ?_⟩
  intro K _ _ p hp S hS
  obtain ⟨y, hyS, hyi, hy⟩ := hgrid p hp S hS
  refine ⟨y, hyS, hyi, ?_⟩
  intro x hx hz hv
  apply hy
  convert! hrel p x hx hz
  exact (hv _).symm

private def resize {r a t u : ℕ} (g : Fin t → Fin u) : Node r a t → Node r a u :=
  Sum.map id (Prod.map g id)

private theorem resize_injective {r a t u : ℕ} (g : Fin t → Fin u) (hg : Function.Injective g) :
    Function.Injective (resize (r:=r) (a:=a) g) := by
  refine Sum.map_injective.mpr ⟨Function.injective_id, ?_⟩
  intro x y eq
  exact Prod.ext (hg (congrArg Prod.fst eq)) (@congrArg _ _ _ _ (@Prod.snd (Fin u) (Fin a)) eq)

private theorem resize_node {r a t u : ℕ} (g : Fin t → Fin u) (j : Fin t) (v : Fin r ⊕ Fin a) :
    resize g (node j v) = node (g j) v := by cases v <;> rfl

private theorem resize_ends {r a b t u : ℕ} (P : Pattern r a b) (σ : Fin b → Bool)
    (g : Fin t → Fin u) (j : Fin t) (e : Fin b) (c : Bool) :
    resize g (P.ends σ j e c) = P.ends σ (g j) e c := resize_node ..

/-- Pack the labels of a left vertex and a right vertex into the argument of a polynomial. -/
def edgeLabel {b : ℕ} {K : Type*} (l r : Vec b K) (c : VarIndex b) :=
  if c.1 then r c.2 else l c.2

theorem edgeLabel_injective {b : ℕ} {K : Type*} : Function.Injective
    (fun e : Vec b K × Vec b K => edgeLabel e.1 e.2) := by
  intro s t h
  exact Prod.ext (funext fun k => congrFun h (false, k)) (funext fun k => congrFun h (true, k))

noncomputable def incidencePred {r a b : ℕ} {K : Type*} [Field K] (p : CoeffIndex r a b → K)
    (l v : Vec b K) : Prop := eqValue p (edgeLabel l v) = 0

open SimpleGraph

/-- Generically the algebraic graph has no clean power `P.power t`, with a uniform `t`
that does not depend on the finite field. -/
theorem exists_generic_exclusion {r a b : ℕ} (P : Pattern r a b) (ha : 0 < a) :
    ∃ (t : ℕ) (B : MvPolynomial (CoeffIndex r a b) (ZMod 2)),
      0 < t ∧ B ≠ 0 ∧ ∀ {K : Type} [Field K] [Algebra (ZMod 2) K]
        (p : CoeffIndex r a b → K), aeval p B ≠ 0 →
          (P.power t).Free (bipGraph (incidencePred p)) := by
  classical
  let i₀ : Fin a := ⟨0, ha⟩
  let C := (Fin b → Bool) × Bool
  let L := (Fin b → Bool) × Fin b
  choose B d hB hgood using fun i : L => incidence_condition P i₀ i.1 i.2
  let d' := Finset.univ.sup d
  let t := Fintype.card C * d' ^ b + 1
  refine ⟨t, ∏ i, B i, Nat.zero_lt_succ _, Finset.prod_ne_zero_iff.mpr (fun i _ => hB i), ?_⟩
  intro K _ _ p hp hc
  rw [map_prod] at hp
  obtain ⟨f, hf, hEdge⟩ := exists_map_of_contained P _ hc
  let color (j : Fin t) : C :=
    (fun e => (f (node j (P.src e))).1, (f (.inr (j, i₀))).1)
  obtain ⟨c, hcount⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card color
    (n := d' ^ b) (by simp [t])
  let J := (↑(Finset.univ.filter (fun j : Fin t => color j = c)) : Type)
  have hcj (j : J) : color j = c := (Finset.mem_filter.mp j.property).2
  let v (j : J) : Vec b K := (f (.inr (j.val, i₀))).2
  have hv : Function.Injective v := by
    intro u w eq
    have h : f (.inr (u.val, i₀)) = f (.inr (w.val, i₀)) :=
      Prod.ext ((congrArg Prod.snd (hcj u)).trans (congrArg Prod.snd (hcj w)).symm) eq
    exact Subtype.ext (congrArg Prod.fst (Sum.inr.inj (hf h)))
  obtain ⟨k, hk⟩ := exists_rich_coordinate v hv (d := d') (by simpa only [J, Fintype.card_coe] using hcount)
  let σ := c.1
  let S := Finset.univ.image (fun j : J => v j k)
  obtain ⟨y, hy, hyi, hbad⟩ := hgood (σ, k) p
    (Finset.prod_ne_zero_iff.mp hp (σ, k) (Finset.mem_univ _)) S
    ((Finset.le_sup (f := d) (Finset.mem_univ (σ, k))).trans_lt hk)
  choose ι hι using fun j => (Finset.mem_image.mp (hy j)).imp fun z h => h.2
  let g (j : Fin (sampleCount r b)) : Fin t := (ι j).val
  have hg : Function.Injective g := by
    intro u w eq
    have e' : ι u = ι w := Subtype.ext eq
    apply hyi
    rw [← hι u, ← hι w, e']
  have hsrc (j : Fin (sampleCount r b)) (e : Fin b) :
      (f (node (g j) (P.src e))).1 = σ e :=
    congrFun (congrArg Prod.fst (hcj (ι j))) e
  have htag (j : Fin (sampleCount r b)) (e : Fin b) (u : Bool) :
      (f (P.ends σ (g j) e u)).1 = u := by
    rcases hEdge (g j) e with h | h
    · have hσ := (hsrc j e).symm.trans h.1
      cases u <;> simp [Pattern.ends, hσ, h.1, h.2.1]
    · have hσ := (hsrc j e).symm.trans h.2.1
      cases u <;> simp [Pattern.ends, hσ, h.1, h.2.1]
  let x (u : Node r a (sampleCount r b)) : Vec b K := (f (resize g u)).2
  have heqv (j : Fin (sampleCount r b)) (e : Fin b) (ck : VarIndex b) :
      labelsPoint P σ x (j, e) ck = (f (P.ends σ (g j) e ck.1)).2 ck.2 := by
    simp [labelsPoint, x, resize_ends]
  apply hbad x ?_ ?_ (fun j => hι j)
  · intro u w eu
    apply P.ends_injective σ
    ext d
    apply resize_injective g hg
    rw [resize_ends, resize_ends]
    apply hf
    apply Prod.ext ((htag u.1 u.2 d).trans (htag w.1 w.2 d).symm)
    ext k
    simpa only [heqv] using congrFun eu (d, k)
  · rintro ⟨j, e⟩
    rcases hEdge (g j) e with h | h
    · have hσ := (hsrc j e).symm.trans h.1
      have hfp := h.2.2
      unfold incidencePred at hfp
      convert! hfp using 2
      ext ⟨c, k⟩
      cases c <;> simp [heqv, edgeLabel, Pattern.ends, hσ]
    · have hσ := (hsrc j e).symm.trans h.2.1
      have hfp := h.2.2
      unfold incidencePred at hfp
      convert! hfp using 2
      ext ⟨c, k⟩
      cases c <;> simp [heqv, edgeLabel, Pattern.ends, hσ]

end Erdos571.Lower
