import Submission.AmbientSpread
import Submission.StaticMarked

/-! # Realization of the marked-germ polynomial witness, with both conjugate partners -/

noncomputable section
namespace Erdos104.StaticSpread
open Filter RaggedScalars StaticMarked Polynomial
open scoped Erdos104.RaggedScalars Polynomial.Bivariate

/-- The three candidate ordinates, with slot zero the site itself. -/
def menu {K : Type*} [Field K] (t : Fin 3) (z w z' w' : K) : K :=
  if t = 0 then w else if t = 1 then w' else w'+4/(z-z')

lemma menu_map {A B : Type*} [Field A] [Field B] (f:A→+*B) (t:Fin 3) (z w z' w' : A) :
    f (menu t z w z' w') = menu t (f z) (f w) (f z') (f w') := by
  unfold menu; split_ifs <;> simp [map_ofNat]

lemma evalPair_hom {O A B : Type*} [Field O] [Field A] [Field B] [Algebra O A] [Algebra O B]
    (P : O[X][Y]) (f:A →ₐ[O] B) (x y : A) : f (evalPair P x y) = evalPair P (f x) (f y) := by
  change f.toRingHom _ = _
  unfold evalPair; rw [hom_eval₂]
  have h : f.toRingHom.comp (aeval (R:=O) x).toRingHom = (aeval (R:=O) (f x)).toRingHom := by
    ext <;> simp
  rw [h]; rfl

/-- Coefficients of the actual static-germ witness are given by genuine small-field rows. -/
lemma actual_range {I k L : Type*} [Field k] [Field L] (U : Ultrafilter I) (e : k →+* L) (g:I→L) :
    Germ.ofFun g ∈ (small U (fun _ => e.fieldRange)).subtype.fieldRange ↔
      ∀ᶠ i in U, g i ∈ e.fieldRange := by
  classical
  constructor
  · rintro ⟨a,ha⟩; obtain ⟨b,hb⟩ := a.property
    have hh : ∀ᶠ i in U, ((b i):L) = g i := Germ.coe_eq.mp (hb.trans ha)
    exact hh.mono (fun i hi => hi ▸ (b i).property)
  · intro h
    let b i : e.fieldRange := if h:g i∈e.fieldRange then ⟨_,h⟩ else 0
    exact ⟨valRow U b, Germ.coe_eq.mpr (h.mono (fun i hi => by change (b i:L) = _; simp only [b,dif_pos hi]))⟩

lemma pull_self {I L : Type*} [Field L] (U : Ultrafilter I) :
    PolynomialSpread.pull (U:=U) id tendsto_id (RingHom.id L) = RingHom.id _ := by
  ext x
  induction x using Germ.inductionOn; rfl

lemma pull_lift {I E L : Type*} [Field L] (V : Ultrafilter E) (r : E → I) :
    PolynomialSpread.pull (V:=V) (U:=V.map r) r (by exact le_rfl) (RingHom.id L) = lift V r := by
  ext x
  induction x using Germ.inductionOn; rfl

variable {I E k L : Type} [Field k] [Field L] (V : Ultrafilter E) (r : E→I) (e : k→+*L)
local notation "U" => V.map r
local notation "c₀" => (fun _ : I => e.fieldRange)
local notation "O" => small (V.map r) c₀
local notation "M" => UField (V.map r) L

set_option maxHeartbeats 1500000 in
/-- Unpack any witness polynomial at the actual static coordinates and at arbitrarily
many unary record pairs, from the same smaller-field coefficient roster. -/
theorem polynomial (P : O[X][Y]) (hp : Irreducible P) (a b : E → k)
    (hab : evalPair P (row V (e ∘ a)) (row V (e ∘ b)) = 0) :
    ∃ (D : ℕ) (Q : I → MvPolynomial (Fin 2) k),
      (∀ i, Irreducible (Q i) ∧ (Q i).totalDegree ≤ D ∧ (Q i).degreeOf 1 ≤ P.natDegree) ∧
      (∀ᶠ j in V, MvPolynomial.eval ![a j,b j] (Q (r j))=0) ∧
      ∀ (x y : I → L), evalPair P (row U x) (row U y) = 0 ↔
        ∀ᶠ i in U, MvPolynomial.eval₂ e ![x i,y i] (Q i) = 0 := by
  obtain ⟨D,Q,hQ,he⟩ := PolynomialSpread.ambient_carrier U (small U c₀).subtype (fun _ => e)
    (actual_range U e) P hp
  refine ⟨D,Q,hQ,?_,?_⟩
  · have h := he V r (by exact le_rfl) (e ∘ a) (e ∘ b)
    rw [pull_lift] at h
    filter_upwards [h.mp hab] with j hj
    apply e.injective
    rw [map_zero]
    change e (((MvPolynomial.eval ![a j,b j]) (Q (r j)))) = 0
    have ht := MvPolynomial.map_eval₂Hom (RingHom.id k) ![a j,b j] e (Q (r j))
    have hv : (fun s => e (![a j,b j] s)) = ![e (a j),e (b j)] := by funext s; fin_cases s <;> rfl
    rw [hv] at ht
    exact ht.trans hj
  · intro x y
    have h := he U id tendsto_id x y
    rw [pull_self] at h
    exact h

private lemma row_menu {I L : Type*} [Field L] (U_ : Ultrafilter I) (t : Fin 3)
    (z w z' w' : I → L) : row U_ (fun i => menu t (z i) (w i) (z' i) (w' i)) =
      menu t (row U_ z) (row U_ w) (row U_ z') (row U_ w') := by
  unfold menu; split_ifs <;> rfl

/-- Recover the reflected partner using the *same* one of the three menu slots. -/
lemma reflected {O_ A M_ : Type*} [Field O_] [Field A] [Field M_] [Algebra O_ A] [Algebra O_ M_]
    (P : O_[X][Y]) (f : A →ₐ[O_] M_) (τ : A ≃ₐ[O_] A) (z w z' w' : A)
    (hz : τ z=z') (hw : τ w=w') (hz' : τ z'=z) (hw' : τ w'=w)
    (H : evalPair P (f z) (f w) = 0 ∨ evalPair P (f z) (f w') = 0 ∨
      evalPair P (f z) (f w' + 4 / (f z - f z')) = 0) :
    ∃ t : Fin 3, evalPair P (f z) (menu t (f z) (f w) (f z') (f w'))=0 ∧
             evalPair P (f z') (menu t (f z') (f w') (f z) (f w))=0 := by
  have Ht : ∃ t : Fin 3, evalPair P (f z) (menu t (f z) (f w) (f z') (f w'))=0 := by
    rcases H with ha|hb|hc
    · exact ⟨0,ha⟩
    · exact ⟨1,hb⟩
    · exact ⟨2,hc⟩
  obtain ⟨t, ht⟩ := Ht
  refine ⟨t,ht,?_⟩
  have hA : evalPair P z (menu t z w z' w') = 0 := f.injective (by
    change f _ = f 0; rw [evalPair_hom,map_zero]; exact (menu_map f.toRingHom ..) ▸ ht)
  have hB := congrArg (f.comp τ.toAlgHom) hA
  rw [evalPair_hom,map_zero] at hB
  change evalPair P (f (τ z)) (f (τ (menu t z w z' w'))) = 0 at hB
  rw [show τ (menu t z w z' w') = menu t (τ z) (τ w) (τ z') (τ w') from menu_map τ.toAlgHom.toRingHom ..,
    show f (menu t (τ z) (τ w) (τ z') (τ w')) = menu t (f (τ z)) (f (τ w)) (f (τ z')) (f (τ w')) from menu_map f.toRingHom ..] at hB
  simpa only [hz,hw,hz',hw'] using hB

/-- A coordinate expressed in the static field embedded into the actual ambient field. -/
abbrev asStatic (a:k) : e.fieldRange := ⟨e a,⟨a,rfl⟩⟩

variable [CharZero L] [IsAlgClosed e.fieldRange]

/-- Directly from a true square of one joint discriminant. -/
theorem single (B : IntermediateField O M) (D : Derivation O B B)
    (hD : ∀ b, D b = 0 → ∃ x:O, algebraMap O B x = b)
    (a b : E→k) (x y : I → L) (z w : B) (hz : z.1 = row U x) (hw : w.1 = row U y)
    (hm : ∀ᶠ i in U, x i ∉ e.fieldRange)
    (ha : ∀ f : I → L, ¬∀ᶠ j in V, e (a j) = f (r j))
    (u : UField V L) (hu : u ∈ compField V r c₀ B)
    (H : disc (row V (e ∘ a)) (row V (e ∘ b)) (lift V r z.1) (lift V r w.1) = u*u) :
    ∃ (d:ℕ) (Q : I → MvPolynomial (Fin 2) k),
      (∀ i, Irreducible (Q i) ∧ (Q i).totalDegree ≤ d ∧ (Q i).degreeOf 1 ≤ 1) ∧
      ∀ᶠ j in V, MvPolynomial.eval ![a j,b j] (Q (r j))=0 ∧
        MvPolynomial.eval₂ e ![x (r j),y (r j)] (Q (r j))=0 := by
  obtain ⟨P,hP,hd,hA,hB⟩ := marked_carrier_single V r c₀ B D hD (asStatic e ∘ a) (asStatic e ∘ b)
    x z w hz hm ha u hu H
  obtain ⟨d,Q,hQ,hs,he⟩ := polynomial V r e P hP a b hA
  rw [hz,hw] at hB
  refine ⟨d,Q,fun i => ⟨(hQ i).1,(hQ i).2.1,(hQ i).2.2.trans hd⟩,?_⟩
  exact hs.and ((he x y).mp hB)

/-- From a square discriminant product in the joint field, spread an actual
unary carrier, fixing one global menu slot and carrying both reflected partners. -/
theorem paired (B : IntermediateField O M) (D : Derivation O B B)
    (hD : ∀ b, D b = 0 → ∃ x:O, algebraMap O B x = b)
    (a b : E→k) (x y x' y' : I → L) (z w z' w' : B)
    (hz : z.1 = row U x) (hw : w.1 = row U y) (hz' : z'.1 = row U x') (hw' : w'.1 = row U y')
    (τ : B ≃ₐ[O] B) (htz : τ z=z') (htw : τ w=w') (htz' : τ z'=z) (htw' : τ w'=w)
    (hm : ∀ᶠ i in U, x i ∉ e.fieldRange)
    (ha : ∀ f : I → L, ¬∀ᶠ j in V, e (a j) = f (r j))
    (u : UField V L) (hu : u ∈ compField V r c₀ B) (hne : z≠z')
    (H : disc (row V (e ∘ a)) (row V (e ∘ b)) (lift V r z.1) (lift V r w.1) *
         disc (row V (e ∘ a)) (row V (e ∘ b)) (lift V r z'.1) (lift V r w'.1) = u*u) :
    ∃ (d:ℕ) (Q : I → MvPolynomial (Fin 2) k) (t:Fin 3),
      (∀ i, Irreducible (Q i) ∧ (Q i).totalDegree ≤ d ∧ (Q i).degreeOf 1 ≤ 3) ∧
      ∀ᶠ j in V, let i := r j
        MvPolynomial.eval ![a j,b j] (Q i)=0 ∧
        MvPolynomial.eval₂ e ![x i,menu t (x i) (y i) (x' i) (y' i)] (Q i)=0 ∧
        MvPolynomial.eval₂ e ![x' i,menu t (x' i) (y' i) (x i) (y i)] (Q i)=0 := by
  obtain ⟨P,hP,hd,hA,hB⟩ := marked_carrier V r c₀ B D hD (asStatic e ∘ a) (asStatic e ∘ b)
    x z w z' w' hz hm ha u hu (Or.inr ⟨hne,H⟩)
  obtain ⟨d,Q,hQ,hs,he⟩ := polynomial V r e P hP a b hA
  obtain ⟨t,ht,ht'⟩ := reflected P B.val τ z w z' w' htz htw htz' htw' hB
  change evalPair P z.1 (menu t z.1 w.1 z'.1 w'.1)=0 at ht
  change evalPair P z'.1 (menu t z'.1 w'.1 z.1 w.1)=0 at ht'
  rw [hz,hw,hz',hw',← row_menu] at ht ht'
  refine ⟨d,Q,t,fun i => ⟨(hQ i).1,(hQ i).2.1,(hQ i).2.2.trans hd⟩,?_⟩
  exact hs.and (((he _ _).mp ht).and ((he _ _).mp ht'))

end Erdos104.StaticSpread
