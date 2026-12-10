import FormalConjecturesUtil
namespace Erdos184Framework
open SimpleGraph
private theorem exists_rotate_ascending {I A : Type*} [Fintype I] [LinearOrder A]
    (rank : I → A) (hinj : Function.Injective rank) :
    ∃ q : Equiv.Perm I, ∀ i j, ¬ rank i < rank (q i) → ¬ rank j < rank (q j) → i = j := by
  classical
  let : LinearOrder I := LinearOrder.lift' rank hinj
  match h : Fintype.card I with
  | 0 =>
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp h
    exact ⟨Equiv.refl _, fun i ↦ isEmptyElim i⟩
  | n + 1 =>
    let e := Fintype.orderIsoFinOfCardEq I h
    let q := e.symm.toEquiv.trans ((finRotate _).trans e.toEquiv)
    have uniq (i : I) (hi : ¬ rank i < rank (q i)) : e.symm i = Fin.last n := by
      by_contra hn
      have hlt := e.strictMono ((lt_finRotate_iff_ne_last _).2 hn)
      apply hi
      change i < e ((finRotate _) (e.symm i))
      simpa only [e.apply_symm_apply] using hlt
    exact ⟨q, fun i j hi hj ↦ e.symm.injective ((uniq i hi).trans (uniq j hj).symm)⟩
private theorem exists_fiber_rotate {E K A : Type*} [Fintype E] [LinearOrder A]
    (key : E → K) (rank : E → A)
    (hinj : ∀ i j, key i = key j → rank i = rank j → i = j) :
    ∃ r : Equiv.Perm E, (∀ i, key (r i) = key i) ∧
      ∀ i j, key i = key j → ¬rank i < rank (r i) → ¬rank j < rank (r j) → i = j := by
  classical
  have part (k : K) := exists_rotate_ascending
    (fun x : {e : E // key e = k} ↦ rank x.1)
    (fun x y hxy ↦ Subtype.ext (hinj x y (x.2.trans y.2.symm) hxy))
  choose q hq using part
  let r : Equiv.Perm E := Equiv.ofFiberEquiv q
  have eval (k : K) (x : {e : E // key e = k}) : r x.1 = (q k x).1 := by
    rcases x with ⟨x, rfl⟩
    rfl
  refine ⟨r, fun i ↦ (q (key i) ⟨i, rfl⟩).2, ?_⟩
  intro i j hij hi hj
  let x : {e : E // key e = key i} := ⟨i, rfl⟩
  let y : {e : E // key e = key i} := ⟨j, hij.symm⟩
  apply congrArg Subtype.val (hq (key i) x y ?_ ?_)
  · simpa only [← eval (key i) x] using hi
  · simpa only [← eval (key i) y] using hj
open scoped Classical in
theorem lowDescentSucc {V A : Type*} [Fintype V] [LinearOrder A]
    (G : SimpleGraph V) (rank : V → A) (hrank : Function.Injective rank)
    (pair : Equiv.Perm G.Dart) (hpFst : ∀ d, (pair d).fst = d.fst)
    (hNoBetween : ∀ d r : G.Dart, d.fst = r.fst →
      ¬ (rank (pair d).snd < rank r.snd ∧ rank r.snd < rank d.snd))
    (sign : G.Dart → Bool) (hRev : ∀ d, sign d.symm ≠ sign d)
    (hPair : ∀ d, sign (pair d) ≠ sign d) :
    ∃ σ : Equiv.Perm {d : G.Dart // sign d = true},
      (∀ x, (σ x).1.fst = x.1.snd) ∧
      (Finset.univ.filter (fun x ↦ rank (σ x).1.snd < rank x.1.fst)).card ≤ Fintype.card V := by
  classical
  let E := {d : G.Dart // sign d = true}
  let hp (x : E) : sign (pair x.1.symm) = true := by
    have h := hRev x.1
    have h' := hPair x.1.symm
    have h'' := x.property
    grind
  let raw (x : E) : E := ⟨pair x.1.symm, hp x⟩
  have rawI : Function.Injective raw := by
    intro x y h
    apply Subtype.ext
    apply Dart.symm_involutive.injective
    exact pair.injective (congrArg (fun z : E ↦ z.1) h)
  let p : Equiv.Perm E := Equiv.ofBijective raw (Finite.injective_iff_bijective.mp rawI)
  obtain ⟨r, hr, hr'⟩ := exists_fiber_rotate (fun x : E ↦ x.1.snd) (fun x ↦ rank x.1.fst) (by
    intro i j hik hif
    exact Subtype.ext (Dart.ext _ _ (Prod.ext (hrank hif) hik)))
  let σ := r.trans p
  have hpS (x : E) : (σ x).1.fst = x.1.snd := (hpFst (r x).1.symm).trans (hr x)
  have hbad (x : E) (h : rank (σ x).1.snd < rank x.1.fst) : ¬ rank x.1.fst < rank (r x).1.fst := by
    intro h'
    exact hNoBetween (r x).1.symm x.1.symm (hr x) ⟨h, h'⟩
  refine ⟨σ, hpS, ?_⟩
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun x : E ↦ x.1.snd) (fun _ _ ↦ Finset.mem_univ _)
  intro x hx y hy h
  exact hr' x y h (hbad _ (Finset.mem_filter.mp hx).2) (hbad _ (Finset.mem_filter.mp hy).2)
end Erdos184Framework
