import Submission.AlgebraicModel
import Submission.ObstructionIncidence

noncomputable section
open scoped Classical
namespace Erdos571
namespace Obstruction
open Model

private abbrev Ed (P : Template) (s : ℕ) := Fin s × P.E
private abbrev Z (P : Template) (s b : ℕ) := P.V s × Fin b

private def src (P : Template) {s : ℕ} (j : Ed P s) : P.V s := P.lift j.1 (P.src j.2)
private def dst (P : Template) {s : ℕ} (j : Ed P s) : P.V s := P.lift j.1 (P.dst j.2)

/-- Clean copies have separately labelled edges. Forgetting copy indices first recovers
an edge label. A nonroot endpoint of that edge then recovers the copy index. -/
private theorem edge_injective (P : Template) (s : ℕ) :
    Function.Injective (fun j : Ed P s => s(src P j, dst P j)) := by
  rintro ⟨i,e⟩ ⟨i',e'⟩ h
  change s(P.lift i (P.src e), P.lift i (P.dst e)) =
    s(P.lift i' (P.src e'), P.lift i' (P.dst e')) at h
  have he : e = e' := P.uniq (by
    simpa only [Sym2.map_mk,Template.forget_lift] using congrArg (Sym2.map P.forget) h)
  subst e'
  rcases Sym2.eq_iff.mp h with he | he
  · rcases P.independent e with ⟨u, hu⟩ | ⟨u,hu⟩
    · have h := he.1
      rw [hu] at h
      have h' : (i,u) = (i',u) := Sum.inr.inj h
      have hij : i = i' := congrArg (fun v : Fin s × P.U => v.1) h'
      exact Prod.ext hij rfl
    · have h := he.2
      rw [hu] at h
      have h' : (i,u) = (i',u) := Sum.inr.inj h
      have hij : i = i' := congrArg (fun v : Fin s × P.U => v.1) h'
      exact Prod.ext hij rfl
  · have h : P.src e = P.dst e := by simpa only [Template.forget_lift] using congrArg P.forget he.1
    exact (P.proper e (congrArg P.col h)).elim

/-- Each bit says whether the labelled source is in the left part. -/
private def leftEnd (P : Template) {s : ℕ} (o : Ed P s → Bool) (j : Ed P s) : P.V s :=
  if o j then src P j else dst P j
private def rightEnd (P : Template) {s : ℕ} (o : Ed P s → Bool) (j : Ed P s) : P.V s :=
  if o j then dst P j else src P j
private def node (P : Template) {s b : ℕ} (o : Ed P s → Bool) (j : Ed P s) : Vars b → Z P s b :=
  Sum.elim (fun q => (leftEnd P o j,q)) (fun q => (rightEnd P o j,q))

private def point {A : Type} : A ⊕ A → A := Sum.elim id id
private def tag {A : Type} : A ⊕ A → Bool := Sum.elim (fun _ => true) (fun _ => false)

private theorem ordered {a b d : ℕ} {K : Type} [Field K] {c : Fin (Ncoeff a b d) → K}
    {v v' : Point b K ⊕ Point b K} (hadj : (graph c).Adj v v') :
    ∃ o : Bool, (if o then v else v') = .inl (point (if o then v else v')) ∧
      (if o then v' else v) = .inr (point (if o then v' else v)) ∧
      zeroAt c (point (if o then v else v')) (point (if o then v' else v)) := by
  cases v <;> cases v'
  · exact False.elim hadj
  · exact ⟨true,rfl,rfl,hadj⟩
  · exact ⟨false,rfl,rfl,hadj⟩
  · exact False.elim hadj

private theorem ends_unordered (P : Template) {s : ℕ} (o : Ed P s → Bool) (j) :
    s(leftEnd P o j, rightEnd P o j) = s(src P j, dst P j) := by
  cases h : o j <;> simp [leftEnd, rightEnd, h]

private def coords {P : Template} {s b : ℕ} {K : Type}
    (f : P.V s → Point b K ⊕ Point b K) (v : Z P s b) : K := point (f v.1) v.2

private theorem node_data (P : Template) {s a b d : ℕ} {K : Type} [Field K]
    {c : Fin (Ncoeff a b d) → K} (f : P.V s → Point b K ⊕ Point b K) (hf : Function.Injective f)
    (he : ∀ j : Ed P s, (graph c).Adj (f (src P j)) (f (dst P j))) :
    ∃ o : Ed P s → Bool, Function.Injective (fun j => coords f ∘ node P o j) ∧
      ∀ j, zeroAt c (point (f (leftEnd P o j))) (point (f (rightEnd P o j))) := by
  choose o ho using fun j => ordered (he j)
  have sides (j) : f (leftEnd P o j) = .inl (point (f (leftEnd P o j))) ∧
      f (rightEnd P o j) = .inr (point (f (rightEnd P o j))) ∧
      zeroAt c (point (f (leftEnd P o j))) (point (f (rightEnd P o j))) := by
    simpa only [leftEnd, rightEnd, apply_ite f] using ho j
  refine ⟨o, ?_, fun j => (sides j).2.2⟩
  intro j l h
  have hleft : point (f (leftEnd P o j)) = point (f (leftEnd P o l)) :=
    funext fun q => congrFun h (.inl q)
  have hright : point (f (rightEnd P o j)) = point (f (rightEnd P o l)) :=
    funext fun q => congrFun h (.inr q)
  have hl := hf (((sides j).1.trans (congrArg Sum.inl hleft)).trans (sides l).1.symm)
  have hr := hf (((sides j).2.1.trans (congrArg Sum.inr hright)).trans (sides l).2.1.symm)
  apply edge_injective P s
  change s(src P j,dst P j) = s(src P l,dst P l)
  rw [← ends_unordered P o j, ← ends_unordered P o l, hl, hr]

private def restrictMap (P : Template) {s t : ℕ} (idx : Fin s → Fin t) : P.V s → P.V t :=
  Sum.map id (Prod.map idx id)

private theorem restrictMap_lift (P : Template) {s t : ℕ} (idx : Fin s → Fin t) (i) (v) :
    restrictMap P idx (P.lift i v) = P.lift (idx i) v := by cases v <;> rfl

private theorem restrictMap_inj (P : Template) {s t : ℕ} {idx : Fin s → Fin t}
    (hi : Function.Injective idx) : Function.Injective (restrictMap P idx) :=
  Function.injective_id.sumMap (hi.prodMap Function.injective_id)

/-- Restrict a putative power copy to a sample indexed by distinct copies. -/
private theorem sample (P : Template) {s t a b d : ℕ} {K : Type} [Field K]
    {c : Fin (Ncoeff a b d) → K} (f : (P.graph t).Copy (Model.graph c))
    (idx : Fin s → Fin t) (hi : Function.Injective idx) :
    ∃ o : Ed P s → Bool, Incidence.Realizes (node P o) (coords (f ∘ restrictMap P idx)) c := by
  let f' := f ∘ restrictMap P idx
  have hf : Function.Injective f' := f.injective.comp (restrictMap_inj P hi)
  have he (j : Ed P s) : (Model.graph c).Adj (f' (src P j)) (f' (dst P j)) := by
    simpa only [f', Function.comp_apply, src, dst, restrictMap_lift, SimpleGraph.Copy.toHom_apply] using
      f.toHom.map_adj (P.edge (idx j.1) j.2)
  obtain ⟨o,ho,heq⟩ := node_data P f' hf he
  refine ⟨o,ho,?_⟩
  intro j i
  have h : coords f' ∘ node P o j =
      Sum.elim (point (f' (leftEnd P o j))) (point (f' (rightEnd P o j))) := by
    funext q; cases q <;> rfl
  rw [h]
  exact Incidence.block_zeroAt c _ _ (heq j) i

private def projectionSet {b t : ℕ} {K : Type} (v : Fin t → Point b K ⊕ Point b K)
    (q : Fin b) : Finset K := Finset.univ.image (fun i => point (v i) q)

private theorem eq_of_tag_point {A : Type} {x y : A ⊕ A} (ht : tag x = tag y)
    (hp : point x = point y) : x = y := by
  cases x <;> cases y <;> simp_all [tag, point]

/-- The tag and the scalar projections at the one marked vertex distinguish all
copies, even when opposite-part field vectors coincide. -/
private theorem projection_count {b t : ℕ} {K : Type} (v : Fin t → Point b K ⊕ Point b K)
    (hv : Function.Injective v) : t ≤ 2 * ∏ q, (projectionSet v q).card := by
  classical
  let key (i : Fin t) : Bool × ((q : Fin b) → ↥(projectionSet v q)) :=
    (tag (v i), fun q => ⟨point (v i) q, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
  have hk : Function.Injective key := by
    intro i j h
    apply hv
    apply eq_of_tag_point (congrArg Prod.fst h)
    exact funext fun q => congrArg Subtype.val (congrFun (congrArg Prod.snd h) q)
  simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
    Fintype.card_coe] using Fintype.card_le_of_injective key hk

/-- Every tuple of distinct projected values selects distinct indices of the original
power. These form a valid clean sample without any further injectivity equations on
vertex vectors. -/
private theorem lift_markers (P : Template) {s t a b d : ℕ} {K : Type} [Field K]
    {c : Fin (Ncoeff a b d) → K} (f : (P.graph t).Copy (Model.graph c)) (u : P.U) (q : Fin b)
    (y : Fin s → K) (hy : ∀ i, y i ∈ projectionSet (fun j : Fin t => f (.inr (j,u))) q)
    (hinj : Function.Injective y) :
    ∃ o z, Incidence.Realizes (node P o) z c ∧
      z ∘ (fun i : Fin s => (Sum.inr (i,u), q) : Fin s → Z P s b) = y := by
  have hget (i) : ∃ j : Fin t, point (f (.inr (j,u))) q = y i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hy i)
    exact ⟨j,hj⟩
  choose idx hidx using hget
  have hi : Function.Injective idx := by
    intro i j h
    apply hinj
    rw [← hidx i, ← hidx j, h]
  obtain ⟨o,hr⟩ := sample P f idx hi
  exact ⟨o, coords (f ∘ restrictMap P idx), hr, funext hidx⟩

end Obstruction

open Obstruction in
/-- A single nonzero condition on the model coefficients excludes a sufficiently large
clean power over every extension field of `ZMod 2`. No balance hypothesis is needed. -/
theorem obstruction (P : Template) (ha : 0 < Fintype.card P.U) (hb : 0 < Fintype.card P.E) :
    let a := Fintype.card P.U
    let b := Fintype.card P.E
    ∃ d t : ℕ, 0 < d ∧ 0 < t ∧
      ∃ h : MvPolynomial (Fin (Model.Ncoeff a b d)) (ZMod 2), h ≠ 0 ∧
        ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (c : Fin (Model.Ncoeff a b d) → K),
          MvPolynomial.aeval c h ≠ 0 → (P.graph t).Free (Model.graph c) := by
  classical
  let a := Fintype.card P.U
  let b := Fintype.card P.E
  let r := Fintype.card P.R
  let s := b*r + 1
  let d := s*b
  let u : P.U := Classical.choice (Fintype.card_pos_iff.mp ha)
  let mark (q : Fin b) (i : Fin s) : Z P s b := (Sum.inr (i,u),q)
  have hd : Fintype.card (Ed P s) - 1 ≤ d := by
    simpa only [Ed, Fintype.card_prod, Fintype.card_fin] using Nat.sub_le (s*b) 1
  have hsize : Fintype.card (Z P s b) < s + a * Fintype.card (Ed P s) := by
    simp only [Z, Ed, Template.V, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    change (r + s*a)*b < s + a*(s*b)
    calc
      _ = b*r + a*(s*b) := by ring
      _ < _ := Nat.add_lt_add_right (Nat.lt_succ_self _) _
  choose h hh D hD using fun q => Incidence.projection (ZMod 2) hd hsize
    (node P : (Ed P s → Bool) → Ed P s → Model.Vars b → Z P s b) (mark q)
  let t := 2 * (∏ q, D q) + 1
  refine ⟨d,t,Nat.mul_pos (Nat.succ_pos _) hb,Nat.succ_pos _, ∏ q, h q,
    Finset.prod_ne_zero_iff.mpr (fun q _ => hh q), ?_⟩
  intro K _ _ c hgood ⟨f⟩
  rw [map_prod] at hgood
  let v (j : Fin t) := f (Sum.inr (j,u))
  have hv : Function.Injective v := by
    intro i j h
    have he : (i,u) = (j,u) := Sum.inr.inj (f.injective h)
    exact congrArg Prod.fst he
  have hside (q : Fin b) : (projectionSet v q).card ≤ D q :=
    hD q K c (projectionSet v q) (Finset.prod_ne_zero_iff.mp hgood q (Finset.mem_univ q))
      (lift_markers P f u q)
  exact Nat.not_succ_le_self _ ((projection_count v hv).trans (Nat.mul_le_mul_left 2
    (Finset.prod_le_prod' fun q _ => hside q)))

end Erdos571
