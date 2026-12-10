import Submission.LiftBuckets

/-! # The only parallel classes to pay for

For a collision of projected complement edges, the unchanged end is an
actual vertex outside `C ∪ Y`; the two other ends are distinct original
neighbors in the *same* bucket. This also converts tests on unordered neighbor
pairs directly into the collision certificate for `select_retained`.
-/
namespace EG.Lift
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

theorem same_fiber {B : Finset (Finset V)} (hd : (B : Set (Finset V)).PairwiseDisjoint id)
    {x z : V} (hne : x ≠ z) (he : collapse B x = collapse B z) : ∃ Q ∈ B, x ∈ Q ∧ z ∈ Q := by
  classical
  by_cases hx : x ∈ B.biUnion id
  · obtain ⟨Q,hQ,hxQ⟩ := mem_biUnion.mp hx
    have xrep := collapse_of_mem hd hQ hxQ
    have hm : collapse B z ∈ Q := (he ▸ xrep.symm ▸ rep_mem _)
    by_cases hz : z ∈ B.biUnion id
    · obtain ⟨R,hR,hzR⟩ := mem_biUnion.mp hz
      have rm : collapse B z ∈ R := collapse_of_mem hd hR hzR ▸ rep_mem _
      have eq := hd.elim hQ hR (fun d => disjoint_left.mp d hm rm)
      exact ⟨Q,hQ,hxQ,eq ▸ hzR⟩
    · exact ⟨Q,hQ,hxQ,collapse_of_out hz ▸ hm⟩
  · rw [collapse_of_out hx] at he
    by_cases hz : z ∈ B.biUnion id
    · obtain ⟨Q,hQ,hzQ⟩ := mem_biUnion.mp hz
      have hm : x ∈ Q := he ▸ collapse_of_mem hd hQ hzQ ▸ rep_mem _
      exact ⟨Q,hQ,hm,hzQ⟩
    · exact False.elim (hne (he.trans (collapse_of_out hz)))

private theorem external_end {S C Y : Finset V} {E : Edges V} (hon : On E S) {x y : V}
    (hx : x ∈ C) (he : s(y,x) ∈ E \ held E C Y) : y ∈ S \ (C ∪ Y) := by
  obtain ⟨he,hh⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨(hon y x he).1,fun hy => hh (mem_held.mpr
    ⟨he,⟨x,Sym2.mem_mk_right ..,hx⟩,internal_mk.mpr ⟨hy,mem_union_left _ hx⟩⟩)⟩

/-- Private-bucket description of an unordered pair of colliding original edges. -/
def Collision (B : Finset (Finset V)) (outside : Finset V) (e d : Sym2 V) : Prop :=
  ∃ (y : V), y ∈ outside ∧ ∃ Q ∈ B, ∃ x ∈ Q, ∃ z ∈ Q, x ≠ z ∧ e = s(y,x) ∧ d = s(y,z)

private theorem aligned {B : Finset (Finset V)} {E : Edges V} {S C Y : Finset V} (hon : On E S)
    (hd : (B : Set (Finset V)).PairwiseDisjoint id) (sub : ∀ Q ∈ B, Q ⊆ C) {a b c d : V}
    (he : s(a,b) ∈ E \ held E C Y) (hn : s(a,b) ≠ s(c,d))
    (ac : collapse B a = collapse B c) (bd : collapse B b = collapse B d) :
    Collision B (S \ (C ∪ Y)) s(a,b) s(c,d) := by
  by_cases eq : a = c
  · subst c; have ne : b ≠ d := fun h => hn (h ▸ rfl)
    obtain ⟨Q,hQ,hb,hdQ⟩ := same_fiber hd ne bd
    exact ⟨a,external_end hon (sub _ hQ hb) he,Q,hQ,b,hb,d,hdQ,ne,rfl,rfl⟩
  · obtain ⟨Q,hQ,ha,hc⟩ := same_fiber hd eq ac
    have ex := external_end hon (sub _ hQ ha) (Sym2.eq_swap ▸ he)
    have hb : b ∉ C := fun hm => (mem_sdiff.mp ex).2 (mem_union_left _ hm)
    have same : b = d := by
      by_contra h; obtain ⟨R,hR,hbR,_⟩ := same_fiber hd h bd; exact hb (sub _ hR hbR)
    subst d
    exact ⟨b,ex,Q,hQ,a,ha,c,hc,eq,Sym2.eq_swap,Sym2.eq_swap⟩

theorem collision_of_parallel {B : Finset (Finset V)} {E : Edges V} {S C Y : Finset V} (hon : On E S)
    (hd : (B : Set (Finset V)).PairwiseDisjoint id) (sub : ∀ Q ∈ B, Q ⊆ C) {e d : Sym2 V}
    (he : e ∈ E \ held E C Y) (hne : e ≠ d)
    (eq : Sym2.map (collapse B) e = Sym2.map (collapse B) d) : Collision B (S \ (C ∪ Y)) e d := by
  induction e using Sym2.ind with | _ a b =>
  induction d using Sym2.ind with | _ c d =>
  rcases Sym2.eq_iff.mp eq with ⟨ac,bd⟩ | ⟨ad,bc⟩
  · exact aligned hon hd sub he hne ac bd
  · let h := aligned hon hd sub he (fun h => hne (h.trans Sym2.eq_swap)) ad bc
    exact (Sym2.eq_swap (a := d) (b := c)) ▸ h

/-- Converts a tested `(outside vertex, unordered pair of bucket neighbors)`
to an unordered pair of original edges. No multiplicative factor of two. -/
def edgePair (w : V × Sym2 V) : Sym2 (Sym2 V) := Sym2.map (Sym2.mk w.1) w.2

theorem collision_certificate {B : Finset (Finset V)} {S C Y : Finset V} {E : Edges V} (hon : On E S)
    (hd : (B : Set (Finset V)).PairwiseDisjoint id) (sub : ∀ Q ∈ B, Q ⊆ C) (bad : Finset (V × Sym2 V))
    (hits : ∀ y ∈ S \ (C ∪ Y), ∀ Q ∈ B, ∀ x ∈ Q, ∀ z ∈ Q, x ≠ z → s(y,x) ∈ E → s(y,z) ∈ E → (y,s(x,z)) ∈ bad)
    {e d : Sym2 V} (he : e ∈ E \ held E C Y) (hd' : d ∈ E \ held E C Y) (hn : e ≠ d)
    (eq : Sym2.map (collapse B) e = Sym2.map (collapse B) d) : s(e,d) ∈ bad.image edgePair := by
  obtain ⟨y,hy,Q,hQ,x,hx,z,hz,ne,rfl,rfl⟩ := collision_of_parallel hon hd sub he hn eq
  exact mem_image_of_mem edgePair (hits y hy Q hQ x hx z hz ne (mem_sdiff.mp he).1 (mem_sdiff.mp hd').1)
end
end EG.Lift
