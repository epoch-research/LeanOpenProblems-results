import Submission.Wind.Orientation

/-! # Splitting a circuit by exchanging its departures

The successor permutation acts on *undirected edge indices*, thus no split can
lose or duplicate an edge. A switch within one orbit refines the orbit partition.
For successors without fixed points its number of classes must strictly grow:
if it stayed equal the cycle-type sign formula would preserve the sign, whereas
one transposition reverses it. Maximizing the class count under the amortized
budget terminates the splitting argument without choosing a cutting order.
-/
namespace EG184Winding
open SimpleGraph Equiv Function Finset
open scoped Classical
noncomputable section

variable {E : Type*}
/-- Circuits of a successor permutation, including fixed points if any. -/
abbrev Circuit (p : Perm E) := Quotient (Perm.SameCycle.setoid p)

def circuit (p : Perm E) (e : E) : Circuit p := Quotient.mk _ e

instance (p : Perm E) [Nonempty E] : Nonempty (Circuit p) := Nonempty.map (circuit p) inferInstance

theorem circuit_eq_iff {p : Perm E} {e f : E} : circuit p e = circuit p f ↔ p.SameCycle e f :=
  Quotient.eq

@[simp] theorem circuit_step (p : Perm E) (e : E) : circuit p (p e) = circuit p e :=
  circuit_eq_iff.mpr Perm.SameCycle.rfl.apply_left

@[simp] theorem circuit_prev (p : Perm E) (e : E) : circuit p (p.symm e) = circuit p e :=
  circuit_eq_iff.mpr Perm.SameCycle.rfl.symm_apply_left

abbrev Slot {p : Perm E} (C : Circuit p) := {e // circuit p e = C}

instance {p : Perm E} (C : Circuit p) : Nonempty (Slot C) := ⟨⟨C.out, C.out_eq⟩⟩

/-- Successor restricted to one of its own circuits. -/
def advance {p : Perm E} (C : Circuit p) : Perm (Slot C) := p.subtypePerm (fun e => by simp)

@[simp] lemma advance_val {p : Perm E} {C : Circuit p} (i : Slot C) :
    (advance C i).val = p i.val := rfl

variable [Fintype E]

def count (p : Perm E) := Fintype.card (Circuit p)

private lemma sign_count [DecidableEq E] (p : Perm E) (h : ∀ i, p i ≠ i) :
    Perm.sign p = (-1 : ℤˣ) ^ (Fintype.card E + count p) := by
  classical
  let key (x : E) : p.cycleFactorsFinset := ⟨p.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr (h x))⟩
  let k : Circuit p → p.cycleFactorsFinset := Quotient.lift key (fun x y hxy =>
    Subtype.ext (Perm.SameCycle.cycleOf_eq (f := p) (show p.SameCycle x y from hxy)))
  have bij : Bijective k := by
    constructor
    · intro X Y
      induction X using Quotient.inductionOn with | _ x =>
        induction Y using Quotient.inductionOn with | _ y =>
          intro heq
          apply circuit_eq_iff.mpr
          exact (Perm.sameCycle_iff_cycleOf_eq_of_mem_support (Perm.mem_support.mpr (h x))
            (Perm.mem_support.mpr (h y))).mpr (congrArg Subtype.val heq)
    · intro c
      obtain ⟨a,ha⟩ := (Perm.mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
      exact ⟨circuit p a, Subtype.ext (Perm.cycle_is_cycleOf ha c.prop).symm⟩
  have hc := Fintype.card_congr (Equiv.ofBijective k bij)
  have hc' : p.cycleType.card = count p := by
    simpa only [Perm.cycleType_def, Multiset.card_map, ← Finset.card_def, Fintype.card_coe, count] using hc.symm
  have hs : p.support = univ := eq_univ_of_forall fun i => Perm.mem_support.mpr (h i)
  rw [Perm.sign_of_cycleType, Perm.sum_cycleType, hs, card_univ, hc']

/-- A fixed-point-free square on an even nonempty type cannot be a single orbit:
its sign is positive rather than negative. -/
lemma two_le_count_square [Nonempty E] (p : Perm E) (he : Even (Fintype.card E))
    (hf : ∀ i, (p*p) i ≠ i) : 2 ≤ count (p*p) := by
  classical
  have hpos : 0 < count (p*p) := Fintype.card_pos
  by_contra hn
  have h1 : count (p*p) = 1 := by omega
  have h := sign_count (p*p) hf
  rw [map_mul,Int.units_mul_self,h1,pow_succ,he.neg_one_pow,one_mul] at h
  exact (by decide : (1 : ℤˣ) ≠ -1) h

private lemma count_mono {p q : Perm E} (hq : ∀ x, circuit p (q x) = circuit p x) :
    count p ≤ count q := by
  have invariant (x : E) (n : ℕ) : circuit p ((q^n) x) = circuit p x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, hq, ih]
  let forget : Circuit q → Circuit p := Quotient.lift (circuit p) (by
    intro x y h
    obtain ⟨n,rfl⟩ := Perm.SameCycle.exists_nat_pow_eq (show q.SameCycle x y from h)
    exact (invariant x n).symm)
  apply Fintype.card_le_of_surjective forget
  intro c; exact ⟨circuit q c.out, c.out_eq⟩

/-- Switching two distinct arrivals in the same orbit increases the number of
orbits, provided neither system has fixed points. -/
theorem count_lt_switch [DecidableEq E] (p : Perm E) {a b : E} (hab : a ≠ b) (hs : p.SameCycle a b)
    (hp : ∀ e, p e ≠ e) (hq : ∀ e, (p * Equiv.swap a b) e ≠ e) :
    count p < count (p * Equiv.swap a b) := by
  classical
  let q := p * Equiv.swap a b
  have hle : count p ≤ count q := count_mono (by
    intro x
    simp only [q, Perm.mul_apply, circuit_step, swap_apply_def]
    split_ifs with h h
    · subst x; exact (circuit_eq_iff.mpr hs).symm
    · subst x; exact circuit_eq_iff.mpr hs
    · rfl)
  apply lt_of_le_of_ne hle
  intro h
  have eq : Perm.sign p = Perm.sign q := by rw [sign_count p hp, sign_count q hq, h]
  have eq' : Perm.sign p * 1 = Perm.sign p * (-1 : ℤˣ) := by
    simpa only [q, map_mul, Perm.sign_swap hab, mul_one] using eq
  exact (by decide : (1 : ℤˣ) ≠ -1) (mul_left_cancel eq')

namespace Orientation
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (O : Orientation G)

/-- No circuit visits a head vertex twice. -/
def VertexSimple (p : Perm G.edgeSet) : Prop := ∀ ⦃e f⦄, p.SameCycle e f →
  (O.dart e).snd = (O.dart f).snd → e = f

omit [Fintype V] in
lemma switch_follows {p : Perm G.edgeSet} (hp : O.Follows p) {a b}
    (hs : (O.dart a).snd = (O.dart b).snd) : O.Follows (p * Equiv.swap a b) := by
  intro e
  rw [Perm.mul_apply, ← hp (Equiv.swap a b e), swap_apply_def]
  split_ifs with h h
  · subst e; exact hs
  · subst e; exact hs.symm
  · rfl

lemma switch_cost_le (r : V → ℕ) (p : Perm G.edgeSet) {a b : G.edgeSet} (hab : a ≠ b) :
    O.cost r (p * Equiv.swap a b) ≤ O.cost r p + 1 := by
  classical
  let s : Finset G.edgeSet := {a,b}
  let f (e : G.edgeSet) := O.turn r e (p e)
  let g (e : G.edgeSet) := O.turn r e (p (Equiv.swap a b e))
  have ho : ∑ e ∈ univ \ s, g e = ∑ e ∈ univ \ s, f e := by
    apply sum_congr rfl
    intro e he
    have hn := (mem_sdiff.mp he).2
    simp only [s, mem_insert, mem_singleton, not_or] at hn
    simp [f,g,swap_apply_of_ne_of_ne hn.1 hn.2]
  have hs : g a + g b ≤ f a + f b + 1 := by
    simp only [f,g,swap_apply_left,swap_apply_right,turn]; split_ifs <;> omega
  change ∑ e, g e ≤ ∑ e, f e + 1
  rw [← sum_sdiff (s.subset_univ) (f := g), ← sum_sdiff (s.subset_univ) (f := f), ho]
  dsimp only [s]; rw [sum_pair hab, sum_pair hab]; omega

/-- Split a system into vertex-simple circuits with at most one extra descent
per additional circuit. Empty edge sets are permitted. -/
theorem simplify_circuits (r : V → ℕ) {p : Perm G.edgeSet} (hp : O.Follows p) :
    ∃ q : Perm G.edgeSet, O.Follows q ∧ O.VertexSimple q ∧
      O.cost r q + count p ≤ O.cost r p + count q := by
  classical
  let S := univ.filter fun q : Perm G.edgeSet => O.Follows q ∧
    O.cost r q + count p ≤ O.cost r p + count q
  obtain ⟨q,hq,hmax⟩ := S.exists_max_image count ⟨p,mem_filter.mpr ⟨mem_univ _, hp,le_rfl⟩⟩
  obtain ⟨hf,hc⟩ := (mem_filter.mp hq).2
  refine ⟨q,hf,?_,hc⟩
  intro a b hsame hhead
  by_contra hab
  let q' := q * Equiv.swap a b
  have hf' : O.Follows q' := O.switch_follows hf hhead
  have lt : count q < count q' := count_lt_switch q hab hsame (O.no_fixed hf) (O.no_fixed hf')
  have hcost : O.cost r q' ≤ O.cost r q + 1 := O.switch_cost_le r q hab
  exact lt.not_ge (hmax q' (mem_filter.mpr ⟨mem_univ _,hf',by omega⟩))

end Orientation
end
end EG184Winding
