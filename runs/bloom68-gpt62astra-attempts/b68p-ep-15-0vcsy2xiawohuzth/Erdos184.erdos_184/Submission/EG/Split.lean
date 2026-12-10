import Submission.EG.Base

/-! # Splitting bipartite transition orbits

Right multiplication by a transposition exchanges the successors of two edges. At a
repeated vertex one may do this to its two incoming edges without losing compatibility.
The number of cycle factors increases by one; the counts for the two permutations cannot
agree because the swap reverses the sign and both permutations have full support. Only two
turn tests change, and their combined contribution can go up by at most one.

After maximizing the number of parts within this turn budget, bound the resulting parts
by counting a turn from each shore of each orbit.
-/

namespace Research184
open Equiv
open scoped Classical

namespace Split

/- Effect of a successor swap on cycle factors. -/

private theorem sign_parts {E : Type*} [Fintype E] (p : Perm E) (hm : ∀ x, p x ≠ x) :
    Perm.sign p = (-1 : ℤˣ) ^ (Fintype.card E + parts p) := by
  classical
  have h : p.support = Finset.univ := Finset.eq_univ_of_forall (fun x => Perm.mem_support.mpr (hm x))
  rw [Perm.sign_of_cycleType, Perm.sum_cycleType, h, Finset.card_univ]
  simp [Perm.cycleType_def, parts]

/-- Swapping successors in a single cycle increases the number of nontrivial cycles by
one, provided neither permutation has fixed points (which `parts` would not count). -/
theorem parts_swap_same {E : Type*} [Fintype E] (p : Perm E) {a b : E}
    (hab : a ≠ b) (hs : p.SameCycle a b) (hm : ∀ x, p x ≠ x)
    (hm' : ∀ x, (p * swap a b) x ≠ x) : parts (p * swap a b) = parts p + 1 := by
  classical
  let q := p * swap a b
  -- Full support makes the sign depend only on `parts`; the signs are opposite.
  have diff : parts q ≠ parts p := by
    intro h
    have he : Perm.sign q = Perm.sign p := by rw [sign_parts q hm', sign_parts p hm, h]
    have he' : Perm.sign p * (-1 : ℤˣ) = Perm.sign p * 1 := by
      simpa only [q, Perm.sign_mul, Perm.sign_swap hab, mul_one] using he
    exact (by decide : (-1 : ℤˣ) ≠ 1) (mul_left_cancel he')
  let hits (c : Perm E) := a ∈ c.support ∨ b ∈ c.support
  let rest (r : Perm E) := r.cycleFactorsFinset.filter fun c => ¬hits c
  have pair (r : Perm E) (hr : ∀ x, r x ≠ x) :
      r.cycleFactorsFinset.filter hits = {r.cycleOf a, r.cycleOf b} := by
    have hmem (x) : r.cycleOf x ∈ r.cycleFactorsFinset :=
      Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr (hr x))
    have hself (x) : x ∈ (r.cycleOf x).support :=
      Perm.mem_support.mpr (by simpa only [Perm.cycleOf_apply_self] using hr x)
    ext c
    simp only [Finset.mem_filter, hits, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, ha | hb⟩
      · exact Or.inl (Perm.cycle_is_cycleOf ha hc)
      · exact Or.inr (Perm.cycle_is_cycleOf hb hc)
    · rintro (rfl | rfl)
      · exact ⟨hmem a, Or.inl (hself a)⟩
      · exact ⟨hmem b, Or.inr (hself b)⟩
  have count (r : Perm E) (hr : ∀ x, r x ≠ x) :
      ({r.cycleOf a, r.cycleOf b} : Finset _).card + (rest r).card = parts r := by
    have h := Finset.card_filter_add_card_filter_not (s := r.cycleFactorsFinset) hits
    rwa [pair r hr] at h
  -- A cycle factor is characterized by agreement with the permutation on its support.
  have unchanged : rest q = rest p := by
    ext c
    simp only [rest, Finset.mem_filter, Perm.mem_cycleFactorsFinset_iff]
    refine and_congr_left fun h => and_congr_right fun _ => forall_congr' fun x =>
      forall_congr' fun hx => ?_
    have ha : x ≠ a := fun e => h (Or.inl (e ▸ hx))
    have hb : x ≠ b := fun e => h (Or.inr (e ▸ hx))
    simp only [q, Perm.mul_apply, swap_apply_of_ne_of_ne ha hb]
  have hp : 1 + (rest p).card = parts p := by simpa [hs.cycleOf_eq] using count p hm
  have hq := count q hm'
  rw [unchanged] at hq
  change parts q = parts p + 1
  rcases Finset.card_pair_eq_one_or_two (a := q.cycleOf a) (b := q.cycleOf b) with h | h <;> omega

/- Effect of a successor swap on compatibility and turns. -/

private theorem crossed {V : Type*} [LinearOrder V] (u v x y : V) :
    (if y ≤ u then 1 else 0) + (if x ≤ v then 1 else 0) ≤
      (if x ≤ u then 1 else 0) + (if y ≤ v then 1 else 0) + (1 : ℕ) := by
  -- The only bad case would give x ≤ v < y ≤ u < x.
  split_ifs <;> first | decide | exfalso; order

/-- Exchanging successors preserves compatibility when the two incoming edges end at
one vertex. -/
theorem compat_swap {E V : Type*} [DecidableEq E] {src dst : E → V} {p : Perm E}
    (hp : Compat src dst p) {a b : E} (h : dst a = dst b) :
    Compat src dst (p * swap a b) := by
  intro x
  rw [Perm.mul_apply, hp]
  by_cases ha : x = a
  · subst x; simpa using h.symm
  by_cases hb : x = b
  · subst x; simpa using h
  rw [swap_apply_of_ne_of_ne ha hb]

/-- A single exchange of successors costs at most one additional counted turn. -/
theorem turns_swap_le {E V : Type*} [Fintype E] [DecidableEq E] [LinearOrder V]
    (src dst : E → V) (p : Perm E) {a b : E} (hab : a ≠ b) :
    turns src dst (p * swap a b) ≤ turns src dst p + 1 := by
  let q := p * swap a b
  let t (r : Perm E) (e : E) : ℕ := if dst (r e) ≤ src e then 1 else 0
  let s : Finset E := {a, b}
  have count (r : Perm E) : turns src dst r = (t r a + t r b) + ∑ e ∈ sᶜ, t r e := by
    rw [turns, Finset.card_filter, ← Finset.sum_add_sum_compl s (t r)]
    simp [s, hab]
  have off : (∑ e ∈ sᶜ, t q e) = ∑ e ∈ sᶜ, t p e := by
    apply Finset.sum_congr rfl
    intro e he
    have ⟨ha, hb⟩ : e ≠ a ∧ e ≠ b := by simpa [s] using he
    simp [t, q, swap_apply_of_ne_of_ne ha hb]
  have onPair : t q a + t q b ≤ t p a + t p b + 1 := by
    simpa only [q, t, Perm.mul_apply, swap_apply_left, swap_apply_right] using
      crossed (src a) (src b) (dst (p a)) (dst (p b))
  rw [count q, count p, off]
  omega

/- Two descents per orbit. -/

/-- An immediate reversal would use the same undirected edge twice. In particular, the
nonascending tests counted by `turns` are strict descents for an orientation. -/
theorem no_backtrack {V : Type*} {G : SimpleGraph V} {o : Orientation G}
    {p : Perm G.edgeSet} (hp : Compat o.src o.dst p) (e : G.edgeSet) :
    o.dst (p e) ≠ o.src e := by
  intro h
  have he : p e = e := Subtype.ext <| calc
    (p e).val = s(o.src (p e), o.dst (p e)) := (o.edge_eq _).symm
    _ = s(o.dst e, o.src e) := by rw [hp e, h]
    _ = s(o.src e, o.dst e) := Sym2.eq_swap
    _ = e.val := o.edge_eq e
  have adj : G.Adj (o.src e) (o.dst e) := G.mem_edgeSet.mp (o.edge_eq e ▸ e.property)
  exact adj.ne (by simpa only [he] using h.symm)

/-- The counted turns map onto the pairs (cycle factor, shore). A source-maximal edge in
such a fiber is a turn, since taking two steps stays in the same fiber. This only needs
`≤`, the test used in `turns`; `no_backtrack` rules out equality in the graph setting. -/
theorem parts_mul_two_le_turns {E V : Type*} [Fintype E] [LinearOrder V]
    {src dst : E → V} (col : V → Bool) (hc : ∀ e, col (src e) ≠ col (dst e))
    {p : Perm E} (hp : Compat src dst p) : parts p * 2 ≤ turns src dst p := by
  classical
  let side (e : E) := col (src e)
  have flip (e : E) : side (p e) = !side e :=
    Bool.eq_not_iff.mpr (by simpa only [side, hp e] using (hc e).symm)
  have hcard : (p.cycleFactorsFinset ×ˢ (Finset.univ : Finset Bool)).card = parts p * 2 := by
    simp [parts]
  rw [← hcard, turns]
  apply Finset.card_le_card_of_surjOn (fun e => (p.cycleOf e, side e))
  rintro ⟨c, b⟩ hcb
  have hcycle : c ∈ p.cycleFactorsFinset := (Finset.mem_product.mp hcb).1
  let fiber := Finset.univ.filter fun e => p.cycleOf e = c ∧ side e = b
  have mem (e : E) : e ∈ fiber ↔ p.cycleOf e = c ∧ side e = b := by simp [fiber]
  obtain ⟨e, he⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hcycle).1.nonempty_support
  have hec := (Perm.cycle_is_cycleOf he hcycle).symm
  have nonempty : fiber.Nonempty := by
    rcases Bool.eq_or_eq_not (side e) b with h | h
    · exact ⟨e, (mem _).mpr ⟨hec, h⟩⟩
    · exact ⟨p e, (mem _).mpr ⟨by simpa only [Perm.cycleOf_self_apply] using hec,
        by rw [flip, h, Bool.not_not]⟩⟩
  obtain ⟨m, hm, hmax⟩ := fiber.exists_max_image src nonempty
  obtain ⟨hmcycle, hmside⟩ := (mem m).mp hm
  have hstep : p (p m) ∈ fiber := (mem _).mpr
    ⟨by simpa only [Perm.cycleOf_self_apply] using hmcycle, by rw [flip, flip, Bool.not_not, hmside]⟩
  refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hmcycle hmside⟩
  rw [← hp (p m)]
  exact hmax _ hstep

/- Maximizing the number of parts. -/

/-- Maximize the number of parts among compatible transitions for which every extra
turn (relative to `p₀`) is paid for by an extra part. -/
theorem exists_simple_in_budget {E V : Type*} [Fintype E] [LinearOrder V]
    (src dst : E → V) (hend : ∀ e, src e ≠ dst e)
    (p₀ : Perm E) (h₀ : Compat src dst p₀) :
    ∃ p : Perm E, Compat src dst p ∧ SimpleOrbits src p ∧
      turns src dst p + parts p₀ ≤ turns src dst p₀ + parts p := by
  classical
  let good (p : Perm E) := Compat src dst p ∧ turns src dst p + parts p₀ ≤ turns src dst p₀ + parts p
  let feasible := Finset.univ.filter good
  have mem (p : Perm E) : p ∈ feasible ↔ good p := by simp [feasible]
  have start : feasible.Nonempty := ⟨p₀, (mem _).mpr ⟨h₀, le_rfl⟩⟩
  obtain ⟨p, hgood, hmax⟩ := feasible.exists_max_image parts start
  obtain ⟨hp, hbudget⟩ := (mem p).mp hgood
  refine ⟨p, hp, ?_, hbudget⟩
  intro e f hcycle hsrc
  obtain ⟨a, rfl⟩ := p.surjective e
  obtain ⟨b, rfl⟩ := p.surjective f
  by_contra hne
  have hab : a ≠ b := fun h => hne (congrArg p h)
  have hdst : dst a = dst b := by rwa [hp a, hp b] at hsrc
  let q := p * swap a b
  have hq : Compat src dst q := compat_swap hp hdst
  have moved {r : Perm E} (hr : Compat src dst r) (x : E) : r x ≠ x :=
    fun hx => hend x (by simpa only [hx] using hr x)
  have hcount : parts q = parts p + 1 := parts_swap_same p hab hcycle.of_apply_left.of_apply_right
    (moved hp) (moved hq)
  have hcost : turns src dst q ≤ turns src dst p + 1 := turns_swap_le src dst p hab
  have hfeas : q ∈ feasible := (mem q).mpr ⟨hq, by omega⟩
  have := hmax q hfeas
  omega

end Split

/-- A compatible transition permutation of an oriented bipartite graph can be replaced
by one in which no source repeats on an orbit. The number of orbits is at most the original
turn count. -/
theorem bip_simple_orbits {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (o : Orientation G) (col : V → Bool)
    (hc : ∀ e, col (o.src e) ≠ col (o.dst e))
    (π0 : Equiv.Perm G.edgeSet) (hπ : Compat o.src o.dst π0) :
    ∃ π : Equiv.Perm G.edgeSet,
      Compat o.src o.dst π ∧ SimpleOrbits o.src π ∧ parts π ≤ turns o.src o.dst π0 := by
  obtain ⟨π, hp, hs, hbudget⟩ := Split.exists_simple_in_budget o.src o.dst
    (fun e he => hc e (congrArg col he)) π0 hπ
  have hlow := Split.parts_mul_two_le_turns col hc hp
  exact ⟨π, hp, hs, by omega⟩

end Research184
