import Submission.RotorMatrix
import Submission.TreeCycles
import Submission.WalkExistence

/-!
# The block family

A mask on a binary decision tree consists of a root bit and independent masks on
both subtrees. Thus `prob` is precisely the successful fraction of masks. A
successful mask has a directed cycle after the success edge is sent back to the
root. The reduced matrix therefore saves at least a quarter in its determinant,
while all its nonzero ternary relations have the prescribed minimum drift.
-/
namespace RotorWalk
open Finset

private def maskEquiv (p m : Prog) : ((p.fork m).Site → Bool) ≃
    Bool × (p.Site → Bool) × (m.Site → Bool) where
  toFun x := ⟨x (.inl ()), fun i => x (.inr (.inl i)), fun i => x (.inr (.inr i))⟩
  invFun z := Sum.elim (fun _ => z.1) (Sum.elim z.2.1 z.2.2)
  left_inv x := by funext i; rcases i with _ | (i|i) <;> rfl
  right_inv z := rfl

private theorem success_sum (t : Prog) :
    (∑ x : t.Site → Bool, (if t.run x then 1 else 0 : ℝ)) = t.prob * 2^Fintype.card t.Site := by
  classical
  induction t with
  | leaf b =>
    change (∑ _x : Empty → Bool, (if b then 1 else 0 : ℝ)) = (if b then 1 else 0) * 2^Fintype.card Empty
    simp
  | fork p m hp hm =>
    let E := maskEquiv p m
    let f := fun z : Bool × (p.Site → Bool) × (m.Site → Bool) =>
      if z.1 then (if p.run z.2.1 then 1 else 0 : ℝ) else (if m.run z.2.2 then 1 else 0 : ℝ)
    have he (x : (p.fork m).Site → Bool) : (if (p.fork m).run x then 1 else 0 : ℝ) = f (E x) := by
      change _ = if x (.inl ()) then (if p.run (fun i => x (.inr (.inl i))) then 1 else 0) else
        (if m.run (fun i => x (.inr (.inr i))) then 1 else 0)
      by_cases h : x (.inl ()) = true <;> simp [Prog.run,h]
    simp_rw [he]
    rw [E.sum_comp f]
    have hcard : Fintype.card (p.fork m).Site = 1 + (Fintype.card p.Site + Fintype.card m.Site) := by
      change Fintype.card (Unit ⊕ p.Site ⊕ m.Site) = _
      simp
    have extr (x : p.Site → Bool) : (∑ _y : m.Site → Bool, (if p.run x then 1 else 0 : ℝ)) =
        (2^Fintype.card m.Site : ℝ) * (if p.run x then 1 else 0 : ℝ) := by
      rw [Finset.sum_const]; simp [nsmul_eq_mul]
    simp only [f, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      extr, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, hp, hm, Prog.prob,
      hcard, pow_add, pow_one]
    ring

open Classical in
private theorem tree_bound {p m : Prog} (hp : (1/4:ℝ) ≤ (p.fork m).prob) :
    let t := p.fork m
    let r : t.Site := Sum.inl ()
    ((univ.filter (RootCycleFlow.Tree (t.edge r true) (t.edge r false))).card : ℝ) ≤
      (3/4:ℝ) * 2^Fintype.card t.Site := by
  classical
  let t := p.fork m
  let r : t.Site := Sum.inl ()
  let S := univ.filter (fun x : t.Site → Bool => t.run x = true)
  let B := univ.filter (RootCycleFlow.Tree (t.edge r true) (t.edge r false))
  have hS : (S.card : ℝ) = t.prob * 2^Fintype.card t.Site := by
    simpa only [Finset.sum_boole, S] using success_sum t
  have hd : Disjoint B S := by
    apply Finset.disjoint_left.mpr
    intro x hB hx
    exact not_tree_of_run (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hB).2
  have hb : B.card + S.card ≤ 2 ^ Fintype.card t.Site := by
    rw [← Finset.card_union_of_disjoint hd]
    simpa only [Fintype.card_fun,Fintype.card_bool] using Finset.card_le_univ (B ∪ S)
  change (B.card : ℝ) ≤ (3/4:ℝ) * 2^Fintype.card t.Site
  have hh : (B.card : ℝ) + S.card ≤ 2 ^ Fintype.card t.Site := by exact_mod_cast hb
  rw [hS] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ 2^Fintype.card t.Site)]

/-- A fixed index saving with arbitrarily high minimum absolute drift. -/
theorem blocks : DriftRadix.Family (3/4) := by
  intro H
  obtain ⟨p, m, hg, hp⟩ := exists_walk (H+1) (by omega)
  let t := p.fork m
  let r : t.Site := Sum.inl ()
  obtain ⟨k,M,hd,hs,hM⟩ := RotorMatrix.extract (t.edge r true) (t.edge r false) r (H+1)
    (by omega) (cycleLaw_of_good hg) (3/4) (tree_bound hp)
  exact ⟨k,M,hd,hs, fun z hz hn => (show (H:ℤ) ≤ ((H+1:ℕ):ℤ) by omega).trans (hM z hz hn)⟩

end RotorWalk
