import Mathlib

/-! # Finite pin tables and their hypercomplex limit

A physical point of the real plane is represented by `z : ℂ`, with split coordinates
`(z, conj z)`. In contrast, a hidden-site test quantifies over **all** split pairs,
not only physical ones. Distinctness of columns is distinctness of whole triples.
-/

namespace Erdos104.PinTable

noncomputable section
open Function Filter
open scoped ComplexConjugate

abbrev Pt (K : Type*) := K × K
abbrev Triple (K : Type*) := Fin 3 → Pt K

section Diagram
variable {K : Type*} [Field K]

def OnUnit (c s : Pt K) : Prop := (c.1 - s.1) * (c.2 - s.2) = 1

def Center (r p c : Pt K) : Prop := OnUnit c r ∧ OnUnit c p

def area (r p h : Pt K) : K :=
  (p.1 - r.1) * (h.2 - r.2) - (p.2 - r.2) * (h.1 - r.1)

def Genuine (r p h c : Pt K) : Prop := Center r p c ∧ OnUnit c h ∧ area r p h ≠ 0

def Fits (r p : Triple K) (h : Pt K) : Prop := ∀ j, ∃ c, Genuine (r j) (p j) h c

def TwoCenters (r p : Pt K) : Prop :=
  ∃ a b : Pt K, a ≠ b ∧ ∀ c, Center r p c ↔ c = a ∨ c = b

def Separate (r p r' p' : Pt K) : Prop := ∀ c, ¬ (Center r p c ∧ Center r' p' c)

structure Cell (r p : Triple K) : Prop where
  two : ∀ j, TwoCenters (r j) (p j)
  apart : ∀ j l, j ≠ l → Separate (r j) (p j) (r l) (p l)
  site : ∃! h : Pt K, Fits r p h

structure Admissible {I : Type*} (r : I → Triple K) (p : Triple K) : Prop where
  cell : ∀ i, Cell (r i) p
  apart : ∀ i i', i ≠ i' → ∀ j, Separate (r i j) (p j) (r i' j) (p j)

end Diagram

def split (z : ℂ) : Pt ℂ := (z, conj z)

def candidates {I : Type*} (r : I → Fin 3 → ℂ) : Set (Fin 3 → ℂ) :=
  {p | Admissible (fun i j => split (r i j)) (fun j => split (p j))}

def UniformBound : Prop := ∃ s T : ℕ, ∀ r : Fin s → Fin 3 → ℂ,
  (∀ j, Injective (fun i => r i j)) → (candidates r).encard ≤ T

structure RealTable (n : ℕ) where
  row : Fin n → Fin 3 → ℂ
  pin : Fin n → Fin 3 → ℂ
  row_inj : ∀ j, Injective (fun i => row i j)
  pin_inj : Injective pin
  valid : ∀ k, pin k ∈ candidates row

theorem squares_of_not_bound (h : ¬ UniformBound) (n : ℕ) : Nonempty (RealTable n) := by
  classical
  unfold UniformBound at h
  push Not at h
  obtain ⟨r, hr, hm⟩ := h n n
  obtain ⟨P, hP, hcard⟩ := Set.exists_subset_encard_eq hm.le
  let := (Set.finite_of_encard_eq_coe hcard).fintype
  have hc : Fintype.card P = n := by
    change ENat.card P = (n : ℕ∞) at hcard
    simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_inj] using hcard
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨⟨r, fun k => (e k).val, hr, Subtype.val_injective.comp e.injective,
    fun k => hP (e k).property⟩⟩

abbrev U := hyperfilter ℕ
abbrev H := Germ (U : Filter ℕ) ℂ
abbrev mkH (x : ℕ → ℂ) : H := Germ.ofFun x

instance instCharZeroH : CharZero H where
  cast_injective _ _ h := Nat.cast_injective (R := ℂ) (Germ.const_inj.mp h)

instance instIsAlgClosedH : IsAlgClosed H := by
  classical
  let π := Germ.coeRingHom (R := ℂ) (U : Filter ℕ)
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  let d := p.natDegree
  have hd : 0 < d := Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hp)
  have hc : p.coeff d ≠ 0 := Polynomial.coeff_natDegree.trans_ne (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero)
  obtain ⟨P, hP⟩ := Polynomial.map_surjective π (fun x => Quotient.exists_rep x) p
  rw [← hP, Polynomial.coeff_map] at hc
  have hn : ∀ᶠ n in U, (P.coeff d) n ≠ 0 := Ultrafilter.eventually_not.mpr fun he => hc (Germ.coe_eq.mpr he)
  let e n := Pi.evalRingHom (fun _ : ℕ => ℂ) n
  let x n := Classical.epsilon fun a => (P.map (e n)).eval a = 0
  have hx : ∀ᶠ n in U, (P.eval x) n = 0 := by
    filter_upwards [hn] with n hne
    have hc' : (P.map (e n)).coeff d ≠ 0 := by rw [Polynomial.coeff_map]; exact hne
    have hdeg := Polynomial.natDegree_pos_iff_degree_pos.mp (hd.trans_le (Polynomial.le_natDegree_of_ne_zero hc'))
    have hz : (P.map (e n)).eval (e n x) = 0 := Classical.epsilon_spec (IsAlgClosed.exists_root _ hdeg.ne')
    exact (Polynomial.eval_map_apply (e n) x).symm.trans hz
  refine ⟨π x, ?_⟩
  rw [← hP, Polynomial.eval_map_apply]
  exact Germ.coe_eq.mpr hx

def conjH : H ≃+* H where
  toFun := Germ.map conj
  invFun := Germ.map conj
  left_inv := fun x => Germ.inductionOn x fun f => Germ.coe_eq.mpr <|
    Eventually.of_forall fun i => Complex.conj_conj (f i)
  right_inv := fun x => Germ.inductionOn x fun f => Germ.coe_eq.mpr <|
    Eventually.of_forall fun i => Complex.conj_conj (f i)
  map_mul' := fun x y => Germ.inductionOn₂ x y fun f g => Germ.coe_eq.mpr <|
    Eventually.of_forall fun i => map_mul conj (f i) (g i)
  map_add' := fun x y => Germ.inductionOn₂ x y fun f g => Germ.coe_eq.mpr <|
    Eventually.of_forall fun i => map_add conj (f i) (g i)

def splitH (z : H) : Pt H := (z, conjH z)

def Tr (A : Prop) (a : ℕ → Prop) : Prop := A ↔ ∀ᶠ n in U, a n

namespace Tr
variable {A B : Prop} {a b : ℕ → Prop}
protected theorem and (h : Tr A a) (h' : Tr B b) : Tr (A ∧ B) (fun n => a n ∧ b n) :=
  (and_congr h h').trans eventually_and.symm
protected theorem or (h : Tr A a) (h' : Tr B b) : Tr (A ∨ B) (fun n => a n ∨ b n) :=
  (or_congr h h').trans Ultrafilter.eventually_or.symm
protected theorem not (h : Tr A a) : Tr (¬ A) (fun n => ¬ a n) :=
  (Iff.not h).trans Ultrafilter.eventually_not.symm
protected theorem imp (h : Tr A a) (h' : Tr B b) : Tr (A → B) (fun n => a n → b n) :=
  (imp_congr h h').trans Ultrafilter.eventually_imp.symm
protected theorem iff (h : Tr A a) (h' : Tr B b) : Tr (A ↔ B) (fun n => a n ↔ b n) := by
  simpa only [iff_iff_implies_and_implies] using (h.imp h').and (h'.imp h)

theorem finite_all {ι : Type*} [Finite ι] {P : ι → Prop} {p : ι → ℕ → Prop}
    (h : ∀ j, Tr (P j) (p j)) : Tr (∀ j, P j) (fun n => ∀ j, p j n) :=
  (forall_congr' h).trans eventually_all.symm
end Tr

def liftPt (a : ℕ → Pt ℂ) : Pt H := (mkH (fun n => (a n).1), mkH (fun n => (a n).2))
def liftTriple (a : ℕ → Triple ℂ) : Triple H := fun j => liftPt (fun n => a n j)

theorem liftPt_surjective : Surjective liftPt := by
  rintro ⟨x,y⟩
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  obtain ⟨g,rfl⟩ := Quotient.exists_rep y
  exact ⟨fun n => (f n,g n), rfl⟩

theorem liftPt_eq (a b : ℕ → Pt ℂ) : Tr (liftPt a = liftPt b) (fun n => a n = b n) := by
  simp only [Tr, Prod.ext_iff, liftPt, mkH, Germ.coe_eq, eventually_and, EventuallyEq]

theorem tr_exists {P : Pt H → Prop} {p : ℕ → Pt ℂ → Prop}
    (h : ∀ a, Tr (P (liftPt a)) (fun n => p n (a n))) :
    Tr (∃ x, P x) (fun n => ∃ x, p n x) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := liftPt_surjective x
    exact (h a |>.mp hx).mono (fun n hn => ⟨a n, hn⟩)
  · intro he
    let a n := Classical.epsilon (p n)
    exact ⟨liftPt a, (h a).mpr (he.mono fun _ hn => Classical.epsilon_spec hn)⟩

theorem tr_forall {P : Pt H → Prop} {p : ℕ → Pt ℂ → Prop}
    (h : ∀ a, Tr (P (liftPt a)) (fun n => p n (a n))) :
    Tr (∀ x, P x) (fun n => ∀ x, p n x) := by
  simpa only [not_exists, not_not] using (tr_exists (P := fun x => ¬ P x) (p := fun n x => ¬ p n x) (fun a => (h a).not)).not

theorem tr_unique {P : Pt H → Prop} {p : ℕ → Pt ℂ → Prop}
    (h : ∀ a, Tr (P (liftPt a)) (fun n => p n (a n))) :
    Tr (∃! x, P x) (fun n => ∃! x, p n x) :=
  tr_exists fun a => (h a).and (tr_forall fun b => (h b).imp (liftPt_eq b a))

theorem tr_unit (c s : ℕ → Pt ℂ) :
    Tr (OnUnit (liftPt c) (liftPt s)) (fun n => OnUnit (c n) (s n)) := Germ.coe_eq

theorem tr_center (r p c : ℕ → Pt ℂ) :
    Tr (Center (liftPt r) (liftPt p) (liftPt c)) (fun n => Center (r n) (p n) (c n)) :=
  (tr_unit c r).and (tr_unit c p)

theorem tr_genuine (r p h c : ℕ → Pt ℂ) :
    Tr (Genuine (liftPt r) (liftPt p) (liftPt h) (liftPt c))
      (fun n => Genuine (r n) (p n) (h n) (c n)) := by
  have te : Tr (area (liftPt r) (liftPt p) (liftPt h) = 0)
      (fun n => area (r n) (p n) (h n) = 0) := Germ.coe_eq
  exact (tr_center r p c).and ((tr_unit c h).and te.not)

theorem tr_fits (r p : ℕ → Triple ℂ) (h : ℕ → Pt ℂ) :
    Tr (Fits (liftTriple r) (liftTriple p) (liftPt h)) (fun n => Fits (r n) (p n) (h n)) :=
  Tr.finite_all fun j => tr_exists fun c => tr_genuine (fun n => r n j) (fun n => p n j) h c

theorem tr_two (r p : ℕ → Pt ℂ) :
    Tr (TwoCenters (liftPt r) (liftPt p)) (fun n => TwoCenters (r n) (p n)) :=
  tr_exists fun a => tr_exists fun b => (liftPt_eq a b).not.and <| tr_forall fun c =>
    (tr_center r p c).iff ((liftPt_eq c a).or (liftPt_eq c b))

theorem tr_separate (r p r' p' : ℕ → Pt ℂ) :
    Tr (Separate (liftPt r) (liftPt p) (liftPt r') (liftPt p'))
      (fun n => Separate (r n) (p n) (r' n) (p' n)) :=
  tr_forall fun c => ((tr_center r p c).and (tr_center r' p' c)).not

theorem lift_cell (r p : ℕ → Triple ℂ) (h : ∀ᶠ n in U, Cell (r n) (p n)) :
    Cell (liftTriple r) (liftTriple p) where
  two j := (tr_two _ _).mpr (h.mono fun _ hn => hn.two j)
  apart j l hj := (tr_separate _ _ _ _).mpr (h.mono fun _ hn => hn.apart j l hj)
  site := (tr_unique (tr_fits r p)).mpr (h.mono fun _ hn => hn.site)

abbrev RowKey := Set ℕ

theorem rowKey_uncountable : Uncountable RowKey := by
  rw [← not_countable_iff, ← Cardinal.mk_le_aleph0_iff]
  simpa only [Cardinal.mk_set_nat] using Cardinal.aleph0_lt_continuum.not_ge

private def side (n : ℕ) := max (Fintype.card (Set (Fin n))) (n + 1)
private def rowIx (n : ℕ) (i : RowKey) : Fin (side n) :=
  Fin.castLE (le_max_left ..) ((Fintype.equivFin (Set (Fin n))) (Fin.val ⁻¹' i))
private def colIx (n k : ℕ) : Fin (side n) :=
  Fin.castLE (le_max_right ..) (if hk : k < n+1 then ⟨k,hk⟩ else (0 : Fin (n+1)))

private theorem rowIx_ne {i i' : RowKey} (h : i ≠ i') : ∀ᶠ n in U, rowIx n i ≠ rowIx n i' := by
  obtain ⟨x,hx⟩ := not_forall.mp (Set.ext_iff.not.mp h)
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop x)] with n hn e
  exact hx (Set.ext_iff.mp ((Fintype.equivFin _).injective ((Fin.castLE_injective _) e)) ⟨x,hn⟩)

private theorem colIx_ne {k l : ℕ} (h : k ≠ l) : ∀ᶠ n in U, colIx n k ≠ colIx n l := by
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop (max k l))] with n hn e
  have hk : k < n+1 := by omega
  have hl : l < n+1 := by omega
  simp only [colIx, dif_pos hk, dif_pos hl] at e
  exact h (congrArg Fin.val ((Fin.castLE_injective _) e))

structure HyperTable where
  row : RowKey → Fin 3 → H
  pin : ℕ → Fin 3 → H
  row_inj : ∀ j, Injective (fun i => row i j)
  pin_inj : Injective pin
  valid : ∀ k, Admissible (fun i j => splitH (row i j)) (fun j => splitH (pin k j))

def liftSquares (h : ∀ n, Nonempty (RealTable n)) : HyperTable := by
  classical
  let t n := (h (side n)).some
  let r (i : RowKey) (j : Fin 3) n := (t n).row (rowIx n i) j
  let p (k : ℕ) (j : Fin 3) n := (t n).pin (colIx n k) j
  refine ⟨fun i j => mkH (r i j), fun k j => mkH (p k j), ?_, ?_, ?_⟩
  · intro j i i' e
    by_contra hi
    obtain ⟨n,hn,he⟩ := ((rowIx_ne hi).and (Germ.coe_eq.mp e)).exists
    exact hn ((t n).row_inj j he)
  · intro k l e
    by_contra hk
    have he : ∀ᶠ n in U, ∀ j, p k j n = p l j n :=
      eventually_all.mpr (fun j => Germ.coe_eq.mp (congrFun e j))
    obtain ⟨n,hn,he'⟩ := ((colIx_ne hk).and he).exists
    exact hn ((t n).pin_inj (funext he'))
  · intro k
    refine ⟨fun i => lift_cell (fun n j => split (r i j n)) (fun n j => split (p k j n))
      (Eventually.of_forall fun n => ((t n).valid (colIx n k)).cell (rowIx n i)), ?_⟩
    intro i i' hi j
    exact (tr_separate (fun n => split (r i j n)) (fun n => split (p k j n))
      (fun n => split (r i' j n)) (fun n => split (p k j n))).mpr <|
      (rowIx_ne hi).mono fun n hn => ((t n).valid (colIx n k)).apart (rowIx n i) (rowIx n i') hn j

def tableOfNotBound (h : ¬ UniformBound) : HyperTable := liftSquares (squares_of_not_bound h)

theorem thin_infinite_range {A : Type*} (f : ℕ → A) (hf : (Set.range f).Infinite) :
    ∃ e : ℕ ↪o ℕ, Injective (f ∘ e) := by
  classical
  let s := Set.range (Set.rangeSplitting f)
  have := hf.to_subtype
  have := (Set.infinite_range_of_injective (Set.rangeSplitting_injective f)).to_subtype
  let e := Nat.orderEmbeddingOfSet s
  have mem (n : ℕ) : e n ∈ s := (Nat.Subtype.ofNat s n).property
  refine ⟨e, fun a b he => e.injective ?_⟩
  obtain ⟨x, hx⟩ := mem a
  obtain ⟨y, hy⟩ := mem b
  have he' : f (e a) = f (e b) := he
  rw [← hx, ← hy, Set.apply_rangeSplitting f x, Set.apply_rangeSplitting f y] at he'
  exact hx.symm.trans ((congrArg (Set.rangeSplitting f) (Subtype.ext he')).trans hy)

theorem HyperTable.varying (t : HyperTable) :
    ∃ j : Fin 3, ∃ e : ℕ ↪o ℕ, Injective (fun n => t.pin (e n) j) ∧
      Injective (fun n => conjH (t.pin (e n) j)) := by
  classical
  have hinf : ∃ j, (Set.range (fun k => t.pin k j)).Infinite := by
    by_contra! h
    let A (j : Fin 3) := Set.range (fun k => t.pin k j)
    have (j : Fin 3) : Finite (A j) := (h j).to_subtype
    let f (n : ℕ) (j : Fin 3) : A j := ⟨t.pin n j, n, rfl⟩
    have hi : Injective f := fun x y he => t.pin_inj <| funext fun j => congrArg Subtype.val (congrFun he j)
    exact Infinite.not_finite (Finite.of_injective f hi)
  obtain ⟨j,hj⟩ := hinf
  obtain ⟨e,he⟩ := thin_infinite_range _ hj
  exact ⟨j,e,he,conjH.injective.comp he⟩

namespace HyperTable
variable (t : HyperTable)

def pinScalars : Set H :=
  Set.range (fun v : ℕ × Fin 3 => t.pin v.1 v.2) ∪
  Set.range (fun v : ℕ × Fin 3 => conjH (t.pin v.1 v.2))

def pinCore := Subfield.closure t.pinScalars

abbrev base := algebraicClosure t.pinCore H

instance countablePinCore : Countable t.pinCore := by
  have hc : t.pinScalars.Countable := (Set.countable_range _).union (Set.countable_range _)
  exact Cardinal.mk_le_aleph0_iff.mp <| (Subfield.cardinalMk_closure_le_max _).trans <|
    max_le (Cardinal.le_aleph0_iff_set_countable.mpr hc) le_rfl

instance countableBase : Countable t.base := Cardinal.mk_le_aleph0_iff.mp <|
  (Algebra.IsAlgebraic.cardinalMk_le_max t.pinCore t.base).trans
    (max_le (Cardinal.mk_le_aleph0_iff.mpr t.countablePinCore) le_rfl)

theorem pin_mem_base (k : ℕ) (j : Fin 3) : t.pin k j ∈ t.base ∧ conjH (t.pin k j) ∈ t.base := by
  have hm : t.pinScalars ⊆ t.base := fun x hx =>
    t.base.algebraMap_mem (⟨x,Subfield.subset_closure hx⟩ : t.pinCore)
  exact ⟨hm (Or.inl ⟨(k,j),rfl⟩), hm (Or.inr ⟨(k,j),rfl⟩)⟩

def rowScalars (i : RowKey) : Set H := Set.range (t.row i) ∪ Set.range (fun j => conjH (t.row i j))

abbrev rowField (i : RowKey) := IntermediateField.adjoin t.base (t.rowScalars i)

theorem row_mem_field (i : RowKey) (j : Fin 3) :
    t.row i j ∈ t.rowField i ∧ conjH (t.row i j) ∈ t.rowField i :=
  ⟨IntermediateField.subset_adjoin _ _ (Or.inl ⟨j,rfl⟩),
   IntermediateField.subset_adjoin _ _ (Or.inr ⟨j,rfl⟩)⟩

theorem pin_mem_field (i : RowKey) (k : ℕ) (j : Fin 3) :
    t.pin k j ∈ t.rowField i ∧ conjH (t.pin k j) ∈ t.rowField i :=
  let h := t.pin_mem_base k j
  ⟨(t.rowField i).algebraMap_mem (⟨_,h.1⟩ : t.base), (t.rowField i).algebraMap_mem (⟨_,h.2⟩ : t.base)⟩

def goodRows (F : Subfield H) : Set RowKey :=
  {i | ∀ j, Transcendental F (t.row i j) ∧ Transcendental F (conjH (t.row i j))}

theorem badRows_countable (F : Subfield H) [Countable F] : (t.goodRows F)ᶜ.Countable := by
  let A := algebraicClosure F H
  have hc : (A : Set H).Countable := Cardinal.le_aleph0_iff_set_countable.mp <|
    (Algebra.IsAlgebraic.cardinalMk_le_max F A).trans <|
      max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl
  let B j := ((fun i => t.row i j) ⁻¹' (A : Set H)) ∪
    ((fun i => conjH (t.row i j)) ⁻¹' (A : Set H))
  have hb : (⋃ j, B j).Countable := Set.countable_iUnion fun j =>
    (hc.preimage (t.row_inj j)).union (hc.preimage (conjH.injective.comp (t.row_inj j)))
  apply hb.mono
  intro i hi
  by_contra he
  apply hi
  intro j
  have hn := fun h => he (Set.mem_iUnion.mpr ⟨j,h⟩)
  exact ⟨fun h => hn (Or.inl (mem_algebraicClosure_iff.mpr h)),
         fun h => hn (Or.inr (mem_algebraicClosure_iff.mpr h))⟩

theorem goodRows_uncountable (F : Subfield H) [Countable F] : ¬ (t.goodRows F).Countable := by
  have := rowKey_uncountable
  exact fun h => Set.not_countable_univ (α := RowKey) (by simpa using h.union (t.badRows_countable F))

theorem two_good_rows (F : Subfield H) [Countable F] :
    ∃ i ∈ t.goodRows F, ∃ i' ∈ t.goodRows F, i ≠ i' ∧ ∀ j, t.row i j ≠ t.row i' j := by
  obtain ⟨i,hi,i',hi',hd⟩ := Set.not_subsingleton_iff.mp
    (fun hs => t.goodRows_uncountable F hs.countable)
  exact ⟨i,hi,i',hi',hd,fun j e => hd (t.row_inj j e)⟩

end HyperTable

section Geometry
variable {K L : Type*} [Field K] [Field L]

def mapPt (f : K →+* L) (x : Pt K) : Pt L := (f x.1, f x.2)
abbrev Draw (K : Type*) := Pt K × Triple K

def Sol (r p : Triple K) (x : Draw K) : Prop := ∀ j, Genuine (r j) (p j) x.1 (x.2 j)

def mapDraw (f : K →+* L) (x : Draw K) : Draw L := (mapPt f x.1, fun j => mapPt f (x.2 j))

theorem mapPt_injective (f : K →+* L) : Injective (mapPt f) :=
  fun _ _ e => Prod.ext (f.injective (congrArg Prod.fst e)) (f.injective (congrArg Prod.snd e))

theorem mapDraw_injective (f : K →+* L) : Injective (mapDraw f) := fun _ _ e =>
  Prod.ext (mapPt_injective f (congrArg Prod.fst e))
    (funext fun j => mapPt_injective f (congrFun (congrArg Prod.snd e) j))

theorem onUnit_map_iff (f : K →+* L) (c s : Pt K) : OnUnit (mapPt f c) (mapPt f s) ↔ OnUnit c s := by
  simp only [OnUnit, mapPt, ← map_sub, ← map_mul]
  rw [← map_one f, f.injective.eq_iff]

theorem genuine_map_iff (f : K →+* L) (r p h c : Pt K) :
    Genuine (mapPt f r) (mapPt f p) (mapPt f h) (mapPt f c) ↔ Genuine r p h c := by
  simp only [Genuine, Center, onUnit_map_iff]
  simp only [area, mapPt, ← map_sub, ← map_mul, map_ne_zero]

theorem sol_map_iff (f : K →+* L) (r p : Triple K) (x : Draw K) :
    Sol (mapPt f ∘ r) (mapPt f ∘ p) (mapDraw f x) ↔ Sol r p x :=
  forall_congr' fun _ => genuine_map_iff f ..

theorem Genuine.center_unique {r p h c c' : Pt K}
    (hc : Genuine r p h c) (hc' : Genuine r p h c') : c = c' := by
  obtain ⟨⟨c₁,c₂⟩,c₃,ha⟩ := hc
  obtain ⟨⟨d₁,d₂⟩,d₃,_⟩ := hc'
  unfold OnUnit at *
  have ep : (p.2-r.2)*(c.1-c'.1)+(p.1-r.1)*(c.2-c'.2)=0 := by linear_combination c₁-c₂-d₁+d₂
  have eh : (h.2-r.2)*(c.1-c'.1)+(h.1-r.1)*(c.2-c'.2)=0 := by linear_combination c₁-c₃-d₁+d₃
  apply Prod.ext <;> apply sub_eq_zero.mp <;> apply (mul_eq_zero.mp _).resolve_left ha <;> unfold area
  · linear_combination (p.1-r.1)*eh - (h.1-r.1)*ep
  · linear_combination (h.2-r.2)*ep - (p.2-r.2)*eh

theorem Cell.unique_draw {r p : Triple K} (hc : Cell r p) : ∃! d : Draw K, Sol r p d := by
  obtain ⟨h,hh,hu⟩ := hc.site
  choose q hq using hh
  refine ⟨(h,q),hq,?_⟩
  rintro ⟨x,u⟩ hx
  have e : x = h := hu x (fun j => ⟨u j, hx j⟩)
  subst x
  exact Prod.ext rfl (funext fun j => (hx j).center_unique (hq j))

theorem OnUnit.symm {r c : Pt K} (h : OnUnit r c) : OnUnit c r := by
  unfold OnUnit at *; linear_combination h

private theorem center_eqs {r p c : Pt K} (hc : Center r p c) :
    let s := c.1-r.1; let t := c.2-r.2; let a := p.1-r.1; let b := p.2-r.2
    s*t=1 ∧ b*s+a*t=a*b := by
  obtain ⟨h₁,h₂⟩ := hc
  unfold OnUnit at *
  exact ⟨h₁, by linear_combination h₁-h₂⟩

theorem Center.square {r p c : Pt K} (hc : Center r p c) :
    let D := (r.1-p.1)*(r.2-p.2); IsSquare (D*(D-4)) := by
  obtain ⟨h₁,h₂⟩ := center_eqs hc
  let a := p.1-r.1; let b := p.2-r.2; let s := c.1-r.1; let t := c.2-r.2
  change s*t=1 at h₁
  change b*s+a*t=a*b at h₂
  have he : (r.1-p.1)*(r.2-p.2)=a*b := by dsimp [a,b]; ring
  refine ⟨b*s-a*t, ?_⟩
  rw [he]
  linear_combination -(a*b+b*s+a*t)*h₂ + 4*a*b*h₁

def Over (S : Subfield K) (x : Pt K) : Prop := x.1 ∈ S ∧ x.2 ∈ S

def asPt (S : Subfield K) (x : Pt K) (h : Over S x) : Pt S := (⟨x.1,h.1⟩, ⟨x.2,h.2⟩)

theorem Center.over_closed [IsAlgClosed K] (S : Subfield K) [IsAlgClosed S]
    {r p c : Pt K} (hc : Center r p c) (hrp : r ≠ p) (hr : Over S r) (hp : Over S p) : Over S c := by
  let a : S := ⟨p.1-r.1,S.sub_mem hp.1 hr.1⟩
  let b : S := ⟨p.2-r.2,S.sub_mem hp.2 hr.2⟩
  let s := c.1-r.1; let t := c.2-r.2
  obtain ⟨hst,hlin⟩ := center_eqs hc
  change s*t=1 at hst
  change (b:K)*s+(a:K)*t=(a:K)*b at hlin
  have hb : b ≠ 0 := by
    intro e
    have hb' : (b:K) = 0 := congrArg Subtype.val e
    rw [hb', zero_mul, zero_add, mul_zero] at hlin
    have ha' := (mul_eq_zero.mp hlin).resolve_right (right_ne_zero_of_mul_eq_one hst)
    exact hrp (Prod.ext (sub_eq_zero.mp ha').symm (sub_eq_zero.mp hb').symm)
  have hs : IsAlgebraic S s := by
    let P := Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C (-(a*b)) * Polynomial.X + Polynomial.C a
    have hd : P.degree = 2 := Polynomial.degree_quadratic hb
    refine ⟨P, fun e => by simp [e] at hd, ?_⟩
    simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change (b:K)*s^2 + (-((a:K)*b))*s + (a:K) = 0
    linear_combination s*hlin - (a:K)*hst
  have hbot := (IsAlgClosed.algebraicClosure_eq_bot_iff S K).mpr inferInstance
  obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp (hbot ▸ mem_algebraicClosure_iff.mpr hs)
  have hsm : s ∈ S := hv ▸ v.property
  have htm : t ∈ S := (inv_eq_of_mul_eq_one_right hst) ▸ S.inv_mem hsm
  exact ⟨by simpa only [s, sub_add_cancel] using S.add_mem hsm hr.1,
         by simpa only [t, sub_add_cancel] using S.add_mem htm hr.2⟩

theorem Sol.over_closed [IsAlgClosed K] (S : Subfield K) [IsAlgClosed S]
    {r p : Triple K} {d : Draw K} (hd : Sol r p d) (hc : Cell r p)
    (hr : ∀ j, Over S (r j)) (hp : ∀ j, Over S (p j)) :
    Over S d.1 ∧ ∀ j, Over S (d.2 j) := by
  have hq j : Over S (d.2 j) := (hd j).1.over_closed S (fun e => (hd j).2.2 (by simp [area,e])) (hr j) (hp j)
  have hne : d.2 0 ≠ d.2 1 := by
    intro e
    exact hc.apart 0 1 (by decide) (d.2 0) ⟨(hd 0).1, e ▸ (hd 1).1⟩
  have hctr : Center (d.2 0) (d.2 1) d.1 := ⟨(hd 0).2.1.symm, (hd 1).2.1.symm⟩
  exact ⟨hctr.over_closed S hne (hq 0) (hq 1), hq⟩

theorem Cell.actual_over [CharZero K] [IsAlgClosed K] (E : Subfield K)
    {r p : Triple K} {d : Draw K} (hc : Cell r p) (hd : Sol r p d)
    (hr : ∀ j, Over E (r j)) (hp : ∀ j, Over E (p j)) :
    Over E d.1 ∧ ∀ j, Over E (d.2 j) := by
  let A := algebraicClosure E K
  have : IsAlgClosed A.toSubfield := (algebraicClosure.isAlgClosure E K).isAlgClosed
  let iA := A.toSubfield.subtype
  let emb := algebraMap E A
  have liftMem {u : Pt K} (hu : Over E u) : Over A.toSubfield u :=
    ⟨A.algebraMap_mem (⟨u.1,hu.1⟩ : E), A.algebraMap_mem (⟨u.2,hu.2⟩ : E)⟩
  obtain ⟨hg,hq⟩ := hd.over_closed A.toSubfield hc (fun j => liftMem (hr j)) (fun j => liftMem (hp j))
  let rA j := mapPt emb (asPt E (r j) (hr j))
  let pA j := mapPt emb (asPt E (p j) (hp j))
  let w : Draw A := (asPt A.toSubfield d.1 hg, fun j => asPt A.toSubfield (d.2 j) (hq j))
  have hw : Sol rA pA w := (sol_map_iff iA rA pA w).mp hd
  have hf (σ : A ≃ₐ[E] A) : mapDraw σ.toRingEquiv.toRingHom w = w := by
    let f := σ.toRingEquiv.toRingHom
    have fixed (v : Pt E) : mapPt f (mapPt emb v) = mapPt emb v := Prod.ext (σ.commutes v.1) (σ.commutes v.2)
    have hσ := (sol_map_iff f rA pA w).mpr hw
    rw [show mapPt f ∘ rA = rA from funext fun j => fixed (asPt E (r j) (hr j)),
        show mapPt f ∘ pA = pA from funext fun j => fixed (asPt E (p j) (hp j))] at hσ
    exact mapDraw_injective iA <| hc.unique_draw.unique ((sol_map_iff iA _ _ _).mpr hσ) hd
  have memE (x : A) (h : ∀ σ : A ≃ₐ[E] A, σ x = x) : (x : K) ∈ E := by
    obtain ⟨v,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr h
    exact v.property
  exact ⟨⟨memE w.1.1 (fun σ => congrArg (fun v : Draw A => v.1.1) (hf σ)),
          memE w.1.2 (fun σ => congrArg (fun v : Draw A => v.1.2) (hf σ))⟩,
    fun j => ⟨memE (w.2 j).1 (fun σ => congrArg (fun v : Draw A => (v.2 j).1) (hf σ)),
              memE (w.2 j).2 (fun σ => congrArg (fun v : Draw A => (v.2 j).2) (hf σ))⟩⟩

theorem Cell.descend [CharZero K] [IsAlgClosed K] (E : Subfield K) (r p : Triple E)
    (hc : Cell (mapPt E.subtype ∘ r) (mapPt E.subtype ∘ p)) : ∃! d : Draw E, Sol r p d := by
  obtain ⟨d,hd,hu⟩ := hc.unique_draw
  obtain ⟨hg,hq⟩ := hc.actual_over E hd (fun j => ⟨(r j).1.property,(r j).2.property⟩)
    (fun j => ⟨(p j).1.property,(p j).2.property⟩)
  let w := (asPt E d.1 hg, fun j => asPt E (d.2 j) (hq j))
  exact ⟨w, (sol_map_iff E.subtype r p w).mp hd,
    fun v hv => mapDraw_injective E.subtype (hu _ ((sol_map_iff E.subtype _ _ _).mpr hv))⟩

end Geometry

namespace HyperTable
variable (t : HyperTable)

def rPt (i : RowKey) (j : Fin 3) : Pt (t.rowField i) :=
  asPt (t.rowField i).toSubfield (splitH (t.row i j)) (t.row_mem_field i j)
def pPt (i : RowKey) (k : ℕ) (j : Fin 3) : Pt (t.rowField i) :=
  asPt (t.rowField i).toSubfield (splitH (t.pin k j)) (t.pin_mem_field i k j)

def bPt (k : ℕ) (j : Fin 3) : Pt t.base := asPt t.base.toSubfield (splitH (t.pin k j)) (t.pin_mem_base k j)

theorem rowWitness (i : RowKey) (k : ℕ) :
    ∃! d : Draw (t.rowField i), Sol (t.rPt i) (t.pPt i k) d :=
  Cell.descend (t.rowField i).toSubfield _ _ ((t.valid k).cell i)

theorem rowSquares (i : RowKey) (k : ℕ) (j : Fin 3) :
    let r := t.rPt i j; let p := t.pPt i k j; let D := (r.1-p.1)*(r.2-p.2)
    IsSquare (D*(D-4)) :=
  let ⟨_,h,_⟩ := t.rowWitness i k
  (h j).1.square

end HyperTable

theorem unitCenter_unique_on_tail {K : Type*} [Field K] {x : ℕ → Pt K}
    (hinj : Injective (fun n => (x n).1)) {c d : Pt K}
    (hc : ∀ᶠ n : ℕ in atTop, OnUnit c (x n)) (hd : ∀ᶠ n : ℕ in atTop, OnUnit d (x n)) : c = d := by
  let a := d.1-c.1; let b := d.2-c.2; let s n := (x n).1-c.1; let u n := (x n).2-c.2
  have h : ∀ᶠ n in atTop, s n*u n=1 ∧ b*s n+a*u n=a*b :=
    (hc.and hd).mono fun _ ⟨h₁,h₂⟩ => center_eqs ⟨h₁.symm,h₂.symm⟩
  by_cases hb : b=0
  · obtain ⟨n,hu,he⟩ := h.exists
    rw [hb, zero_mul, zero_add, mul_zero] at he
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (right_ne_zero_of_mul_eq_one hu))).symm
      (sub_eq_zero.mp hb).symm
  · let P := Polynomial.C b * Polynomial.X^2 + Polynomial.C (-(a*b)) * Polynomial.X + Polynomial.C a
    have hdeg : P.degree=2 := Polynomial.degree_quadratic hb
    have hn : P ≠ 0 := fun e => by simp [e] at hdeg
    have hz : ∀ᶠ n in atTop, P.IsRoot (s n) := h.mono fun n ⟨hu,he⟩ => by
      simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]; linear_combination s n*he-a*hu
    have hfin : (s ⁻¹' {y | P.IsRoot y}).Finite := (Polynomial.finite_setOfPred_isRoot hn).preimage
      ((show Injective s from fun _ _ hu => hinj (sub_left_inj.mp hu)).injOn)
    have hno : ∀ᶠ n in atTop, ¬ P.IsRoot (s n) := Nat.cofinite_eq_atTop ▸ hfin.compl_mem_cofinite
    exact ((hz.and hno).exists.elim fun _ hu => (hu.2 hu.1).elim)

def SingleRowExit (t : HyperTable) : Prop := ∀ (j : Fin 3) (e : ℕ ↪o ℕ),
  Injective (fun n => t.pin (e n) j) → ∀ i ∈ t.goodRows t.base.toSubfield,
    ∃ c : Pt H, OnUnit c (splitH (t.row i j)) ∧ ∀ᶠ n in atTop, OnUnit c (splitH (t.pin (e n) j))

theorem uniformBound_of_singleRowExit (exit : ∀ t : HyperTable, SingleRowExit t) : UniformBound := by
  by_contra hn
  let t := tableOfNotBound hn
  have : Countable t.base.toSubfield := t.countableBase
  obtain ⟨j,e,he,_⟩ := t.varying
  obtain ⟨i,hi,l,hl,hil,_⟩ := t.two_good_rows t.base.toSubfield
  obtain ⟨c,hc,hpc⟩ := exit t j e he i hi
  obtain ⟨d,hd,hpd⟩ := exit t j e he l hl
  have ecd := unitCenter_unique_on_tail (x := fun n => splitH (t.pin (e n) j)) he hpc hpd
  subst d
  obtain ⟨n,hp⟩ := hpc.exists
  exact (t.valid (e n)).apart i l hil j c ⟨⟨hc,hp⟩,⟨hd,hp⟩⟩

end
end Erdos104.PinTable
