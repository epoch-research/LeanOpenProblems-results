import Submission.Interfaces

/-! # Quadratic parameters and the multiplicity of their fibers -/

namespace VDW.PaletteProof

open Finset
open scoped Classical

/-- Chosen witnesses for `Shape`. In particular `A` depends only on the row,
not on the coarse label. -/
structure Params {k M : ℕ} {V Z : Type} (w : V → Fin k → Z) (r : V → Fin k → Fin (M+1)) where
  g : V → ℕ
  A : V → ℕ
  b : V → Z → ℤ
  c : V → Z → ℤ
  gpos : ∀ v, 0 < g v
  gle : ∀ v, g v ≤ k
  Apos : ∀ v, 0 < A v
  Ale : ∀ v, A v ≤ M
  ble : ∀ v a, (b v a).natAbs ≤ M
  cle : ∀ v a, (c v a).natAbs ≤ M
  equation : ∀ v a (j : Fin k), w v j = a → (g v : ℤ)^2 * ((r v j).val : ℤ) =
    (A v : ℤ) * (j.val : ℤ)^2 + b v a * (j.val : ℤ) + c v a

variable {k M : ℕ} {V Z : Type} {w : V → Fin k → Z} {r : V → Fin k → Fin (M+1)}

noncomputable def paramsOfShape (h : Shape M w (fun v j ↦ (r v j).val)) : Params w r := by
  choose g A gpos gle Apos Ale hlocal using h
  choose b c ble cle eqn using hlocal
  exact ⟨g, A, b, c, gpos, gle, Apos, Ale, ble, cle, eqn⟩

/-- Reduction of the original equation, before any cancellation. -/
lemma Params.eq_mod (d : Params w r) (q : ℕ) (v : V) (a : Z) (j : Fin k) (hj : w v j = a) :
    (d.g v : ZMod q)^2 * ((r v j).val : ZMod q) =
      (d.A v : ZMod q) * (j.val : ZMod q)^2 + (d.b v a : ZMod q) * (j.val : ZMod q) +
      (d.c v a : ZMod q) := by
  simpa only [map_mul, map_pow, map_natCast, map_add, Int.coe_castRingHom] using
    congrArg (Int.castRingHom (ZMod q)) (d.equation v a j hj)

/-- Subtracting the value at `x` and the value at `y` factors off `x-y`.
Consequently three distinct indices cannot all have the same quadratic value. -/
private lemma quadratic_mult {R ι : Type} [CommRing R] [IsDomain R]
    (x : ι → R) (hinj : Function.Injective x) (s : Finset ι) {A b c t : R} (hA : A ≠ 0)
    (heq : ∀ j ∈ s, A * (x j)^2 + b * x j + c = t) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := two_lt_card_iff.mp h
  have slope (a e : ι) (ha : a ∈ s) (he : e ∈ s) (hne : a ≠ e) : A * (x a + x e) + b = 0 := by
    have hz : (x a - x e) * (A * (x a + x e) + b) = 0 := by
      linear_combination heq a ha - heq e he
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hinj.ne hne))
  have hz : A * (x j - x l) = 0 := by
    linear_combination slope i j hi hj hij - slope i l hi hl hil
  exact (hinj.ne hjl) (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hA))

lemma fine_mult (d : Params w r) (v : V) (y : Z × Fin (M+1)) :
    (univ.filter fun j ↦ (w v j, r v j) = y).card ≤ 2 := by
  apply quadratic_mult (x := fun j : Fin k ↦ (j.val : ℤ))
    (fun _ _ he ↦ Fin.ext (Int.ofNat_inj.mp he)) _
    (A := (d.A v : ℤ)) (b := d.b v y.1) (c := d.c v y.1)
    (t := (d.g v : ℤ)^2 * (y.2.val : ℤ)) (by exact_mod_cast (d.Apos v).ne')
  intro j hj
  have h := (mem_filter.mp hj).2
  have hw : w v j = y.1 := congrArg Prod.fst h
  have hr : r v j = y.2 := congrArg Prod.snd h
  simpa only [hr] using (d.equation v y.1 j hw).symm

lemma middle_mult (d : Params w r) (p : Z → ℕ) (hp : ∀ a, (p a).Prime ∧ k < p a)
    (v : V) (y : Z × Fin (M+1)) (hgood : ¬p y.1 ∣ d.A v) :
    (univ.filter fun j ↦ reduceRadius p (w v j, r v j) = y).card ≤ 2 := by
  let : Fact (p y.1).Prime := ⟨(hp y.1).1⟩
  have hinj : Function.Injective (fun j : Fin k ↦ (j.val : ZMod (p y.1))) := by
    intro i j h
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans (hp y.1).2),
      ZMod.val_natCast_of_lt (j.isLt.trans (hp y.1).2)] using congrArg ZMod.val h
  apply quadratic_mult _ hinj _ (A := (d.A v : ZMod (p y.1)))
    (b := (d.b v y.1 : ZMod (p y.1))) (c := (d.c v y.1 : ZMod (p y.1)))
    (t := (d.g v : ZMod (p y.1))^2 * (y.2.val : ZMod (p y.1)))
    (fun h ↦ hgood ((ZMod.natCast_eq_zero_iff ..).mp h))
  intro j hj
  have h := (mem_filter.mp hj).2
  have hw : w v j = y.1 := congrArg Prod.fst h
  have hr : (r v j).val % (p (w v j)) = y.2.val := congrArg (fun t ↦ t.2.val) h
  rw [hw] at hr
  have hm : ((r v j).val : ZMod (p y.1)) = (y.2.val : ZMod (p y.1)) := by
    rw [← hr, ZMod.natCast_mod]
  simpa only [hm] using (d.eq_mod (p y.1) v y.1 j hw).symm

end VDW.PaletteProof
