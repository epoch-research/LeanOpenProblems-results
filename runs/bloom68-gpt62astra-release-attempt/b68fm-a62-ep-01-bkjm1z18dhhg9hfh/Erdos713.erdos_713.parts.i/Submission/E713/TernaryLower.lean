import Submission.E713.Basis

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The characteristic-three graph on a field times its additive quotient by the
prime field. Common neighbors of two distinct vertices have an affine coordinate
in `ZMod 3`; this gives both the codegree cap and the two-witness sum law. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos713Partial
namespace Ternary

variable (F : Type*) [Field F] [Algebra (ZMod 3) F]

/-- The additive copy of the prime field. -/
abbrev line : AddSubgroup F := (algebraMap (ZMod 3) F).toAddMonoidHom.range

abbrev Label := F ⧸ line F
abbrev proj : F →+ Label F := QuotientAddGroup.mk' (line F)
abbrev Vertex := F × Label F

/-- At location `u` the candidate neighbor of `x` has label `proj (x.1 * u) - x.2`.
Only loops are discarded. -/
def graph : SimpleGraph (Vertex F) where
  Adj x y := x ≠ y ∧ x.2 + y.2 = proj F (x.1 * y.1)
  symm := ⟨fun x y ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [add_comm, mul_comm]; exact h⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem card_line : Nat.card (line F) = 3 := calc
  _ = Nat.card (ZMod 3) := (Nat.card_congr (Equiv.ofInjective (algebraMap (ZMod 3) F)
    (algebraMap (ZMod 3) F).injective)).symm
  _ = 3 := Nat.card_zmod 3

variable {F}

private lemma neighbor_eq_of_fst_eq {p x y : Vertex F}
    (hx : (graph F).Adj p x) (hy : (graph F).Adj p y) (h : x.1 = y.1) : x = y := by
  apply Prod.ext h
  apply add_left_cancel (a := p.2)
  rw [hx.2, hy.2, h]

theorem degree_lower [Fintype F] (x : Vertex F) :
    Fintype.card F - 1 ≤ (graph F).degree x := by
  calc
    _ = ((univ : Finset F).erase x.1).card := by simp
    _ ≤ ((graph F).neighborFinset x).card := by
      apply card_le_card_of_surjOn Prod.fst
      intro u hu
      let y : Vertex F := (u, proj F (x.1 * u) - x.2)
      refine ⟨y, ((graph F).mem_neighborFinset _ _).mpr ⟨?_, ?_⟩, rfl⟩
      · exact fun e ↦ (mem_erase.mp hu).1 (congrArg Prod.fst e).symm
      · change x.2 + (proj F (x.1 * u) - x.2) = proj F (x.1 * u)
        abel
    _ = _ := rfl

/-- Choose a representative `c` of the difference of the witness labels. For
any common neighbor `t`, `(p.1 - q.1) * t.1 - c` lies in the prime field.
If there is a common neighbor then distinct witnesses have distinct locations,
so this affine coordinate determines `t`. -/
private theorem common_embedding {p q : Vertex F} (hpq : p ≠ q) :
    ∃ c : F, ∃ ι : (graph F).commonNeighbors p q ↪ ZMod 3,
      ∀ t, algebraMap (ZMod 3) F (ι t) = (p.1 - q.1) * t.val.1 - c := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective (line F) (p.2 - q.2)
  have lift (t : (graph F).commonNeighbors p q) :
      ∃ a : ZMod 3, algebraMap (ZMod 3) F a = (p.1 - q.1) * t.val.1 - c := by
    change (p.1 - q.1) * t.val.1 - c ∈ line F
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change proj F ((p.1 - q.1) * t.val.1 - c) = 0
    rw [map_sub, sub_mul, map_sub, ← t.prop.1.2, ← t.prop.2.2, hc]
    abel
  choose f hf using lift
  refine ⟨c, ⟨f, ?_⟩, hf⟩
  intro t u h
  apply Subtype.ext
  apply neighbor_eq_of_fst_eq t.prop.1 u.prop.1
  have hd : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr fun e ↦
    hpq (neighbor_eq_of_fst_eq (((graph F).adj_comm p _).mp t.prop.1)
      (((graph F).adj_comm q _).mp t.prop.2) e)
  apply mul_left_cancel₀ hd
  have he := (hf t).symm.trans ((congrArg (algebraMap (ZMod 3) F) h).trans (hf u))
  exact sub_left_inj.mp he

theorem card_commonNeighbors [Fintype F] {p q : Vertex F} (hpq : p ≠ q) :
    Fintype.card ((graph F).commonNeighbors p q) ≤ 3 := by
  obtain ⟨_, ι, _⟩ := common_embedding hpq
  simpa only [ZMod.card] using Fintype.card_le_of_injective ι ι.injective

omit [Algebra (ZMod 3) F] in
private lemma add_three_zero [CharP F 3] (a : F) : a + a + a = 0 := calc
  _ = (3 : F) * a := by ring
  _ = 0 := by rw [CharP.ofNat_eq_zero F 3, zero_mul]

private lemma label_three_zero [CharP F 3] (a : Label F) : a + a + a = 0 := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (line F) a
  rw [← map_add, ← map_add, add_three_zero, map_zero]

private lemma prime_field_sum : ∀ a b c : ZMod 3, a ≠ b → a ≠ c → b ≠ c → a + b + c = 0 := by
  decide

/-- Three distinct vertices with the same two witnesses sum to zero, using the
vertex's own pair of additive coordinates as its label. -/
theorem tripleSum [CharP F 3] : TripleSum (graph F) id := by
  intro x y z p q hxy hxz hyz hpq hxp hyp hzp hxq hyq hzq
  let X : (graph F).commonNeighbors p q := ⟨x, hxp.symm, hxq.symm⟩
  let Y : (graph F).commonNeighbors p q := ⟨y, hyp.symm, hyq.symm⟩
  let Z : (graph F).commonNeighbors p q := ⟨z, hzp.symm, hzq.symm⟩
  obtain ⟨c, ι, hι⟩ := common_embedding hpq
  have h3 := prime_field_sum (ι X) (ι Y) (ι Z)
    (fun e ↦ hxy (congrArg Subtype.val (ι.injective e)))
    (fun e ↦ hxz (congrArg Subtype.val (ι.injective e)))
    (fun e ↦ hyz (congrArg Subtype.val (ι.injective e)))
  have hsum : ((p.1 - q.1) * x.1 - c) + ((p.1 - q.1) * y.1 - c) +
      ((p.1 - q.1) * z.1 - c) = 0 := by
    simpa only [map_add, map_zero, hι] using congrArg (algebraMap (ZMod 3) F) h3
  have hm : (p.1 - q.1) * (x.1 + y.1 + z.1) = 0 := calc
    _ = (((p.1 - q.1) * x.1 - c) + ((p.1 - q.1) * y.1 - c) +
        ((p.1 - q.1) * z.1 - c)) + (c + c + c) := by ring
    _ = 0 := by rw [hsum, add_three_zero, add_zero]
  have hd : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr fun e ↦ hpq (neighbor_eq_of_fst_eq hxp hxq e)
  have hfirst := (mul_eq_zero.mp hm).resolve_left hd
  apply Prod.ext hfirst
  change x.2 + y.2 + z.2 = 0
  calc
    _ = (x.2 + y.2 + z.2) + (p.2 + p.2 + p.2) := by rw [label_three_zero, add_zero]
    _ = (x.2 + p.2) + (y.2 + p.2) + (z.2 + p.2) := by abel
    _ = 0 := by
      rw [hxp.2, hyp.2, hzp.2, ← map_add, ← map_add, ← add_mul, ← add_mul, hfirst,
        zero_mul, map_zero]

/-- The vertex count is `gridScale k`: the field has `3^(k+1)` elements and
its additive quotient by the prime field has `3^k`. -/
theorem card_vertex (k : ℕ) : Nat.card (Vertex (GaloisField 3 (k + 1))) = gridScale k := by
  let F := GaloisField 3 (k + 1)
  have hF : Nat.card F = 3 ^ (k + 1) := GaloisField.card 3 _ (Nat.succ_ne_zero k)
  have hQ : Nat.card (Label F) = 3 ^ k := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (line F)
    rw [hF, card_line, pow_succ] at h
    change Nat.card (F ⧸ line F) = 3 ^ k
    omega
  change Nat.card (F × Label F) = gridScale k
  rw [Nat.card_prod, hF, hQ, ← pow_add, gridScale]
  congr 1
  omega

end Ternary
end Erdos713Partial
