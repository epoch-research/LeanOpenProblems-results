import Submission.PermSplit

/-!
# Counting two-step descents in bipartite flow permutations

An orbit alternates between the two source colors. In each color, an edge with
least source is preceded two steps earlier by an edge with strictly larger source.
-/

namespace EG184

open Equiv

/-- In a bipartite flow permutation without immediate backtracking, every orbit
contributes a two-step descent of each source color. -/
theorem two_mul_numOrbs_le_desc {E V : Type*} [Fintype E] [DecidableEq E] [LinearOrder V]
    (f : Perm E) (src dst : E → V) (hflow : ∀ e, src (f e) = dst e)
    (bip : V → Bool) (hbip : ∀ e, bip (src e) ≠ bip (dst e))
    (hnoBack : ∀ e, src e ≠ dst (f e)) :
    2 * numOrbs f ≤ desc f src dst := by
  classical
  let Q := Quotient (Perm.SameCycle.setoid f)
  let orb : E → Q := Quotient.mk (Perm.SameCycle.setoid f)
  let col (e : E) := bip (src e)
  have horb (e : E) : orb (f e) = orb e :=
    Quotient.sound (s := Perm.SameCycle.setoid f) (Perm.SameCycle.refl f e).apply_left
  have hcol (e : E) : col (f e) = !col e := by
    apply Bool.eq_not_of_ne
    simpa only [col, hflow] using (hbip e).symm
  let label (e : E) : Q × Bool := (orb e, col e)
  have htwo (e : E) : label (f (f e)) = label e := by simp [label, horb, hcol]
  have hsurj : Function.Surjective label := by
    rintro ⟨q, b⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    by_cases h : col a = b
    · exact ⟨a, Prod.ext rfl h⟩
    · refine ⟨f a, Prod.ext (horb a) ?_⟩
      change col (f a) = b
      rw [hcol, Bool.eq_not_of_ne h, Bool.not_not]

  let D := Finset.univ.filter (fun e => dst (f e) < src e)
  have witness (p : Q × Bool) : ∃ d : D, label d = p := by
    let S := Finset.univ.filter (fun e => label e = p)
    obtain ⟨a, ha⟩ := hsurj p
    have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    obtain ⟨m, hm, hmin⟩ := S.exists_min_image src hS
    -- The two-step predecessor of the minimum still has label p.
    let d := f.symm (f.symm m)
    have hd : f (f d) = m := by simp [d]
    have hp : label d = p := by
      rw [← htwo d, hd]
      exact (Finset.mem_filter.mp hm).2
    have hle : src m ≤ src d := hmin d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    have hdst : dst (f d) = src m := (hflow (f d)).symm.trans (congrArg src hd)
    have hlt : dst (f d) < src d := lt_of_le_of_ne (hdst.trans_le hle) (hnoBack d).symm
    exact ⟨⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, hp⟩

  -- The label recovers the index of each chosen descent, so the choices are injective.
  choose pick hpick using witness
  have hleft : Function.LeftInverse (fun d : D => label d) pick := hpick
  change 2 * Nat.card Q ≤ D.card
  rw [Nat.card_eq_fintype_card, Nat.mul_comm]
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] using
    Fintype.card_le_of_injective pick hleft.injective

end EG184
