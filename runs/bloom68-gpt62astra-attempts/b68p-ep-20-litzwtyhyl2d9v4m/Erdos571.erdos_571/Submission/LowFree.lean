import Submission.LowAtom
import Submission.LowGrid
import Submission.LowHost

/-! A uniform forbidden power for all sufficiently large finite extensions. -/
namespace E571.Low
noncomputable section
open Function Finset MvPolynomial SimpleGraph

variable (A : Atom)

private abbrev AV := A.PV (arity A)
private abbrev VVar := AV A × Coord A
private abbrev Orient := Row A (arity A) → Bool
private abbrev rowOf : Fin (rows A) ≃ Row A (arity A) := finProdFinEquiv.symm

private def xLabel (s : Orient A) (i : Fin (rows A)) : Input A → VVar A :=
  Sum.elim (fun d ↦ (orientedL A s (rowOf A i), d))
    (fun u ↦ (orientedR A s (rowOf A i), .inr u))
private def zLabel (s : Orient A) (i : Fin (rows A)) (o : Fin A.a) : VVar A :=
  (orientedR A s (rowOf A i), .inl o)
private def wLabel (d : Coord A) (o : Fin A.a) (i : Fin (arity A)) : VVar A := (.inr (i,o),d)

variable {K : Type} [Field K] [Fintype K]

/-- The projection relation for the `arity A`-arm configuration, simultaneously for
every assignment of edge directions and every coordinate of the marked private vertex. -/
theorem atom_relation (hab : A.a ≤ A.b) (o : Fin A.a)
    (hK : rows A * rows A < Fintype.card K) :
    ∃ R : MvPolynomial (Fin (arity A) ⊕ HC A K) K, R ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (c : HC A K → F) (h : AV A → HostV A F),
        Injective h → (∀ e : Row A (arity A), (host A c).Adj (h (start A e)) (h (finish A e))) →
        ∀ d : Coord A, aeval (Sum.elim (fun i ↦ (h (.inr (i,o))).2 d) c) R = 0 := by
  classical
  let B := Orient A × Coord A
  have dim : Fintype.card (VVar A) + 1 < Fintype.card (Fin A.a) * rows A + Fintype.card (Fin (arity A)) := by
    simp only [VVar,AV,Atom.PV,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,card_coord A hab,rows,arity]
    nlinarith
  have single (b : B) := interpolation_relation hK dim (xLabel A b.1) (zLabel A b.1) (wLabel A b.2 o)
  choose P hP hV using single
  refine ⟨∏ b, P b, Finset.prod_ne_zero_iff.mpr (fun b _ ↦ hP b), fun F _ _ c h hi ha d ↦ ?_⟩
  have hor (e : Row A (arity A)) : ∃ b : Bool,
      HRel A c (h (if b then finish A e else start A e)) (h (if b then start A e else finish A e)) := by
    rcases (ha e).2 with he | he
    · exact ⟨false,he⟩
    · exact ⟨true,he⟩
  choose s hs using hor
  have hrel (e) : HRel A c (h (orientedL A s e)) (h (orientedR A s e)) := hs e
  let v (x : VVar A) := (h x.1).2 x.2
  have hx (i) : v ∘ xLabel A s i = inputAt A (h (orientedL A s (rowOf A i)))
      (h (orientedR A s (rowOf A i))) := by funext d; cases d <;> rfl
  have hxin : Injective fun i ↦ v ∘ xLabel A s i := by
    intro i j he
    change v ∘ xLabel A s i = v ∘ xLabel A s j at he
    rw [hx i, hx j] at he
    have hh := input_inj A (hrel _) (hrel _) he
    exact (rowOf A).injective (oriented_inj A s (Prod.ext (hi hh.1) (hi hh.2)))
  rw [map_prod, Finset.prod_eq_zero_iff]
  refine ⟨(s,d), mem_univ _, hV (s,d) F c v hxin (fun i a ↦ ?_)⟩
  change response c (v ∘ xLabel A s i) a = _
  rw [hx]
  exact (hrel _).2.2 a

open scoped Classical in
/-- A large family of distinct tagged vectors has a large scalar projection. -/
private theorem large_axis {D F : Type} [Fintype D] {p N : ℕ} (u : Fin p → Bool × (D → F))
    (hu : Injective u) (hp : 2*N^(Fintype.card D) < p) :
    ∃ d, N < (univ.image fun i ↦ (u i).2 d).card := by
  by_contra! hsmall
  let S (d : D) := univ.image fun i ↦ (u i).2 d
  let e (i : Fin p) : Bool × ((d : D) → S d) :=
    ((u i).1, fun d ↦ ⟨(u i).2 d, mem_image_of_mem _ (mem_univ _)⟩)
  have he : Injective e := by
    intro i j hh
    have hfst := congrArg Prod.fst hh
    have hcoord (d : D) := congrArg (fun x : Bool × ((d : D) → S d) ↦ (x.2 d).val) hh
    exact hu (Prod.ext hfst (funext hcoord))
  have hc := Fintype.card_le_of_injective e he
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_pi,Fintype.card_coe] at hc
  have hprod : ∏ d, (S d).card ≤ ∏ _ : D, N := Finset.prod_le_prod' (fun d _ ↦ hsmall d)
  simp only [prod_const,card_univ] at hprod
  exact hp.not_ge (hc.trans (Nat.mul_le_mul_left 2 hprod))

/-- Some coefficient tuple rules out one fixed positive power of the atom, uniformly
as the extension field grows. -/
theorem free_hosts (ha : 0 < A.a) (hab : A.a ≤ A.b) (hK : rows A * rows A < Fintype.card K) :
    ∃ p : ℕ, 0 < p ∧ ∃ Q : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra K F],
      Q < Fintype.card F → ∃ c : HC A K → F, (A.graph p).Free (host A c) := by
  classical
  let o : Fin A.a := ⟨0,ha⟩
  obtain ⟨R,hn,hR⟩ := atom_relation A hab o hK
  obtain ⟨D,Q,hgrid⟩ := distinct_grid R hn
  let p := 2 * D^(Fintype.card (Coord A)) + 1
  refine ⟨p, Nat.succ_pos _, Q, fun F _ _ _ hq ↦ ?_⟩
  obtain ⟨c,hc⟩ := hgrid F hq
  refine ⟨c, ?_⟩
  rintro ⟨f⟩
  let u (i : Fin p) := f (.inr (i,o))
  have hu : Injective u := fun i j he ↦ congrArg Prod.fst (Sum.inr.inj (f.injective he))
  obtain ⟨d,hd⟩ := large_axis u hu (Nat.lt_succ_self _)
  obtain ⟨w,hw,hwmem,hwn⟩ := hc _ hd
  have hpre (i) : ∃ j : Fin p, (u j).2 d = w i := by simpa using hwmem i
  choose g hg using hpre
  have ginj : Injective g := fun i j he ↦ hw ((hg i).symm.trans (he ▸ hg j))
  let h := (⇑f) ∘ relabel A g
  have hi : Injective h := f.injective.comp (relabel_inj A ginj)
  have adj (e : Row A (arity A)) : (host A c).Adj (h (start A e)) (h (finish A e)) := by
    simpa [h,start,finish] using f.toHom.map_adj (labelled_adj A (g e.1, e.2))
  have eqw : (fun i ↦ (h (.inr (i,o))).2 d) = w := funext hg
  exact hwn (by rw [← eqw]; exact hR F c h hi adj d)

end
end E571.Low
