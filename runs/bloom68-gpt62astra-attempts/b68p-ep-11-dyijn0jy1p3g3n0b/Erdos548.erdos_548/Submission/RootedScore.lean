import Mathlib

/-!
# Counting failures of rooted tree placements

Fix a host graph on `W`. For a directed edge `xy`, order `W \ {x}` uniformly at
random. With `P` the vertices strictly before the marker `y`, try to place the
root at `x` and the rest of the tree in `P`. The score of the tree sums failure
probabilities over all directed edges, scaled by `(|W| - 1)!` to stay in `ℕ`.

The key inequality is `score_bound`: the unscaled sum is at most the number of
tree edges times `|W|`. Identifying two roots uses subadditivity for disjoint
packing in a marker prefix. Adding a new root charges failures either to the
reverse arc or to the unique first successful reveal at the new root.

Finally `split_exists` places two rooted trees on opposite ends of an edge,
using disjoint vertex sets, whenever the arc count exceeds their combined bound.
-/

namespace Erdos548.RootedScore
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable section

/-- Number of orders of `W` plus a marker whose strict prefix has vertex set `P` (for `P ⊆ W`). -/
def wt (W P : Finset V) : ℕ := P.card.factorial * (W \ P).card.factorial

def mass (W : Finset V) (f : Finset V → ℕ) : ℕ := ∑ P ∈ W.powerset, wt W P * f P

theorem mass_mono (W : Finset V) {f g : Finset V → ℕ} (h : ∀ P ⊆ W, f P ≤ g P) :
    mass W f ≤ mass W g := Finset.sum_le_sum fun P hP => Nat.mul_le_mul_left _ (h P (mem_powerset.mp hP))

theorem mass_add (W : Finset V) (f g : Finset V → ℕ) :
    mass W (fun P => f P + g P) = mass W f + mass W g := by simp [mass, Nat.mul_add, sum_add_distrib]

theorem mass_complement (W : Finset V) (f : Finset V → ℕ) :
    mass W (fun P => f (W \ P)) = mass W f := by
  unfold mass
  apply sum_nbij' (W \ ·) (W \ ·)
  · simp
  · simp
  · exact fun P hP => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hP)
  · exact fun P hP => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hP)
  · intro P hP; simp only [wt, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hP)]; ac_rfl

private theorem mass_erase_pad (W : Finset V) (z : V) (hz : z ∈ W) (f : Finset V → ℕ) :
    mass (W.erase z) f = ∑ P ∈ W.powerset, if z ∉ P then
      P.card.factorial * ((W \ P).card - 1).factorial * f P else 0 := by
  apply sum_subset_zero_on_sdiff (powerset_mono.mpr (erase_subset z W))
  · intro P hP; have ⟨hm,hn⟩ := mem_sdiff.mp hP
    have h := mem_powerset.mp hm; simp [mem_powerset, subset_erase, h] at hn
    simp [hn]
  · intro P hP; have h := subset_erase.mp (mem_powerset.mp hP)
    simp [h.2, wt, erase_sdiff_comm, card_erase_of_mem (mem_sdiff.mpr ⟨hz,h.2⟩)]

private theorem des_fact {m : ℕ} (hm : m ≠ 0) :
    m * (m-1).factorial = m.factorial := by cases m <;> simp_all [Nat.factorial_succ]

/-- Split orders of `W` plus the marker according to their last symbol. -/
theorem mass_last (W : Finset V) (f : Finset V → ℕ) :
    mass W f = W.card.factorial * f W + ∑ z ∈ W, mass (W.erase z) f := by
  have e : (∑ z ∈ W, mass (W.erase z) f) = ∑ P ∈ W.powerset,
      if P = W then 0 else wt W P * f P := by
    calc
      _ = ∑ z ∈ W, ∑ P ∈ W.powerset, if z ∉ P then
          P.card.factorial * ((W \ P).card - 1).factorial * f P else 0 :=
        sum_congr rfl fun z hz => mass_erase_pad W z hz f
      _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro P hP
        rw [←sum_filter, ←sdiff_eq_filter]; by_cases h : P = W
        · subst P; simp
        · simp only [h, if_false, sum_const, nsmul_eq_mul, wt]
          have hn : (W \ P).card ≠ 0 := card_ne_zero.mpr (sdiff_nonempty.mpr (fun h' => h (Subset.antisymm (mem_powerset.mp hP) h')))
          rw [←des_fact hn]; simp only [Nat.cast_id]; ring
  rw [e]; unfold mass
  rw [← W.powerset.add_sum_erase (fun P => wt W P * f P) (mem_powerset.mpr (Subset.rfl : W ⊆ W))]
  simp only [wt, Finset.sdiff_self, card_empty, Nat.factorial_zero, Nat.mul_one]
  congr 1
  rw [← W.powerset.add_sum_erase _ (mem_powerset.mpr (Subset.rfl : W ⊆ W))]
  simp only [if_true, zero_add]
  apply sum_congr rfl; intro P hP; simp [(mem_erase.mp hP).1]

open Classical in
def miss (A : Finset V → Prop) (P : Finset V) : ℕ := if A P then 0 else 1

def pack (A B : Finset V → Prop) (P : Finset V) : Prop := ∃ S ⊆ P, A S ∧ B (P \ S)

/-- Subadditivity of the failure mass for disjoint packing in a marker prefix. -/
theorem packing (W : Finset V) (A B : Finset V → Prop) :
    mass W (miss (pack A B)) ≤ mass W (miss A) + mass W (miss B) := by
  induction W using Finset.strongInductionOn; rename_i W ih
  -- If all of W packs, the marker-last term costs nothing. Otherwise A on any
  -- prefix and B on its complement cannot both succeed; the two sets have the same law.
  by_cases h : pack A B W
  · rw [mass_last W (miss (pack A B)), mass_last W (miss A), mass_last W (miss B)]
    have hs := sum_le_sum (s:=W) (fun z hz => ih (W.erase z) (erase_ssubset hz))
    rw [sum_add_distrib] at hs
    simp only [miss, h, if_true, Nat.mul_zero, zero_add] at *; omega
  · calc
      _ ≤ mass W (fun P => miss A P + miss B (W \ P)) := by
        apply mass_mono; intro P hP
        have hn : ¬ (A P ∧ B (W \ P)) := fun hp => h ⟨P,hP,hp⟩
        unfold miss; split_ifs <;> simp_all
      _ = _ := by rw [mass_add, mass_complement]

open Classical in
/-- The indicator that revealing `y` changes failure into success. -/
def pivot (A : Finset V → Prop) (y : V) (P : Finset V) : ℕ := if ¬ A P ∧ A (insert y P) then 1 else 0

def pivots (W : Finset V) (A : Finset V → Prop) : ℕ := ∑ y ∈ W, mass (W.erase y) (pivot A y)

private theorem pivots_zero {W : Finset V} {A : Finset V → Prop} (hm : Monotone A) (h : ¬A W) :
    pivots W A = 0 := by
  apply sum_eq_zero; intro y hy; apply sum_eq_zero; intro P hP
  have hn : ¬ A (insert y P) := fun hp => h (hm (insert_subset hy ((mem_powerset.mp hP).trans (erase_subset y W))) hp)
  simp [pivot, hn]

private theorem offdiag (W : Finset V) (f : V → V → ℕ) :
    ∑ y ∈ W, ∑ z ∈ W.erase y, f y z = ∑ z ∈ W, ∑ y ∈ W.erase z, f y z := by
  simp_rw [← filter_ne', sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro z _
  apply sum_congr rfl; intro y _; by_cases h : z = y <;> simp [h, Ne.symm]

private theorem erase_swap (W : Finset V) (y z : V) : (W.erase y).erase z = (W.erase z).erase y := by
  ext a; simp only [mem_erase]; tauto

private theorem pivots_last (W : Finset V) (A : Finset V → Prop) :
    pivots W A = ∑ z ∈ W, ((W.erase z).card.factorial * pivot A z (W.erase z) + pivots (W.erase z) A) := by
  unfold pivots
  conv_lhs => enter [2, y]; rw [mass_last]
  rw [sum_add_distrib, sum_add_distrib]; congr 1
  rw [offdiag]; apply sum_congr rfl; intro z _; apply sum_congr rfl; intro y _; rw [erase_swap W y z]

/-- Among the reveals in an order of W, a monotone property has at most one first success. -/
theorem pivotal_bound (W : Finset V) (A : Finset V → Prop) (hm : Monotone A) :
    pivots W A ≤ W.card.factorial := by
  induction W using Finset.strongInductionOn; rename_i W ih
  by_cases hW : W = ∅
  · subst W; simp [pivots]
  have hn : W.card ≠ 0 := fun h => hW (card_eq_zero.mp h)
  rw [pivots_last, ← des_fact hn, ← sum_const_nat (s:=W) (f:=fun _ => (W.card-1).factorial) (fun _ _ => rfl)]
  apply sum_le_sum; intro z hz
  rw [←card_erase_of_mem hz]; by_cases h : A (W.erase z)
  · simpa [pivot, h] using ih (W.erase z) (erase_ssubset hz)
  · rw [pivots_zero hm h]; simp only [pivot, Nat.add_zero]; split_ifs <;> simp

/-! Expressions for a rooted tree: a single vertex, attach a fresh root by an edge,
or identify the roots of two otherwise disjoint trees. -/
inductive RTree | point | extend (t : RTree) | join (t u : RTree)

def RTree.edges : RTree → ℕ
  | .point => 0
  | .extend t => t.edges + 1
  | .join t u => t.edges + u.edges

/-- `ok G t x P` uses the available vertices `P` for everything except the root at `x`. -/
def ok (G : SimpleGraph V) : RTree → V → Finset V → Prop
  | .point, _, _ => True
  | .extend t, x, P => ∃ y ∈ P, G.Adj x y ∧ ok G t y (P.erase y)
  | .join t u, x, P => pack (ok G t x) (ok G u x) P

theorem ok_mono (G : SimpleGraph V) (t : RTree) (x : V) : Monotone (ok G t x) := by
  induction t generalizing x with
  | point => intro P Q h hp; trivial
  | extend t ih =>
    intro P Q h hp; obtain ⟨y,hy,ha,ht⟩ := hp
    exact ⟨y,h hy,ha,ih y (erase_subset_erase y h) ht⟩
  | join t u ih jh =>
    intro P Q h hp; obtain ⟨S,hS,ht,hu⟩ := hp
    exact ⟨S,hS.trans h,ht,jh x (Finset.sdiff_subset_sdiff_left S h) hu⟩

open Classical in
def arc (G : SimpleGraph V) (W : Finset V) (x y : V) (t : RTree) :=
  if G.Adj x y then mass ((W.erase x).erase y) (miss (ok G t x)) else 0

def score (G : SimpleGraph V) (W : Finset V) (t : RTree) : ℕ := ∑ x ∈ W, ∑ y ∈ W.erase x, arc G W x y t

theorem score_join (G : SimpleGraph V) (W : Finset V) (t u : RTree) :
    score G W (.join t u) ≤ score G W t + score G W u := by
  unfold score; rw [←sum_add_distrib]; apply sum_le_sum; intro x _
  rw [←sum_add_distrib]; apply sum_le_sum; intro y _
  by_cases h : G.Adj x y
  · simpa [arc, h, ok] using packing ((W.erase x).erase y) (ok G t x) (ok G u x)
  · simp [arc, h]

/-- If the smaller tree fits at `y` but the extension does not yet fit at `x`,
then inserting `y` is pivotal. The failure term on the right reverses `xy`. -/
private theorem arc_extend (G : SimpleGraph V) (W : Finset V) (x y : V) (t : RTree) :
    arc G W x y (.extend t) ≤ arc G W y x t + mass ((W.erase x).erase y) (pivot (ok G (.extend t) x) y) := by
  by_cases h : G.Adj x y
  · simp only [arc, h, h.symm, if_true, erase_swap W y x, ←mass_add]
    apply mass_mono; intro P hP; have hn : y ∉ P := (subset_erase.mp hP).2
    by_cases ht : ok G t y P
    · have hs : ok G (.extend t) x (insert y P) := ⟨y,mem_insert_self y P,h,by simpa [erase_insert hn] using ht⟩
      by_cases hp : ok G (.extend t) x P <;> simp [miss, pivot, hs,ht,hp]
    · simp only [miss, ht, if_false]; split_ifs <;> omega
  · simp [arc, h]

theorem score_extend (G : SimpleGraph V) (W : Finset V) (t : RTree) :
    score G W (.extend t) ≤ score G W t + W.card * (W.card-1).factorial := by
  calc
    _ ≤ ∑ x ∈ W, ∑ y ∈ W.erase x, (arc G W y x t + mass ((W.erase x).erase y) (pivot (ok G (.extend t) x) y)) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => arc_extend G W x y t
    _ = (∑ x ∈ W, ∑ y ∈ W.erase x, arc G W y x t) + ∑ x ∈ W, pivots (W.erase x) (ok G (.extend t) x) := by
      simp only [pivots, sum_add_distrib]
    _ ≤ _ := by
      rw [offdiag, ← sum_const_nat (s:=W) (f:=fun _ => (W.card-1).factorial) (fun _ _ => rfl)]
      apply Nat.add_le_add_left; apply sum_le_sum; intro x hx
      simpa only [card_erase_of_mem hx] using pivotal_bound (W.erase x) (ok G (.extend t) x) (ok_mono G (.extend t) x)

/-- The failure mass per tree edge is at most `|W| * (|W| - 1)!`. -/
theorem score_bound (G : SimpleGraph V) (W : Finset V) (t : RTree) :
    score G W t ≤ t.edges * (W.card * (W.card-1).factorial) := by
  induction t with
  | point => simp [score, arc, mass, miss, ok, RTree.edges]
  | extend t ih => simpa [RTree.edges, Nat.add_mul] using (score_extend G W t).trans (Nat.add_le_add_right ih _)
  | join t u ih jh => simpa [RTree.edges, Nat.add_mul] using (score_join G W t u).trans (Nat.add_le_add ih jh)

private theorem mass_one (W : Finset V) : mass W (fun _ => 1) = (W.card+1).factorial := by
  induction W using Finset.strongInductionOn; rename_i W ih
  by_cases he : W = ∅
  · subst W; simp [mass, wt]
  have h₁ : W.card ≥ 1 := Nat.pos_of_ne_zero fun hn => he (card_eq_zero.mp hn)
  rw [mass_last, Nat.mul_one, Nat.factorial_succ, Nat.add_mul, Nat.one_mul,
      sum_const_nat (m:=W.card.factorial) (fun z hz => by rw [ih (W.erase z) (erase_ssubset hz), card_erase_of_mem hz, Nat.sub_add_cancel h₁]), Nat.add_comm]

open Classical in
def arcCount (G : SimpleGraph V) (W : Finset V) : ℕ := ∑ x ∈ W, ∑ y ∈ W.erase x, if G.Adj x y then 1 else 0

/-- If no arc works, then for each arc `xy` and prefix `P`, either `t` fails
at `x` on `P`, or `u` fails at `y` on the complement. By complement symmetry,
the two scores would have to account for the entire mass of the arcs. -/
theorem split_exists (G : SimpleGraph V) (W : Finset V) (t u : RTree)
    (h : (t.edges + u.edges) * W.card < arcCount G W) :
    ∃ x ∈ W, ∃ y ∈ W.erase x, G.Adj x y ∧ pack (ok G t x) (ok G u y) ((W.erase x).erase y) := by
  classical
  by_contra hn
  have local_le (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ W.erase x) :
      (if G.Adj x y then 1 else 0) * (W.card-1).factorial ≤ arc G W x y t + arc G W y x u := by
    by_cases ha : G.Adj x y
    · simp only [arc, ha, ha.symm, if_true, Nat.one_mul, erase_swap W y x]
      let D := (W.erase x).erase y
      have hd : (D.card+1).factorial = (W.card-1).factorial := by
        have h₁ : (W.erase x).card ≥ 1 := Nat.pos_of_ne_zero (card_ne_zero_of_mem hy)
        rw [card_erase_of_mem hx] at h₁
        simp only [D, card_erase_of_mem hy, card_erase_of_mem hx, Nat.sub_add_cancel h₁]
      calc
        _ = mass D (fun _ => 1) := (mass_one D).trans hd |>.symm
        _ ≤ mass D (fun P => miss (ok G t x) P + miss (ok G u y) (D \ P)) := by
          apply mass_mono; intro P hP
          have hk : ¬ (ok G t x P ∧ ok G u y (D \ P)) := fun hp => hn ⟨x,hx,y,hy,ha,P,hP,hp⟩
          unfold miss; split_ifs <;> simp_all
        _ = _ := by rw [mass_add, mass_complement]
    · simp [ha]
  have hh : arcCount G W * (W.card-1).factorial ≤ score G W t + score G W u := by
    unfold arcCount score
    simp only [sum_mul]
    rw [offdiag W (fun y x => arc G W y x u), ←sum_add_distrib]
    apply sum_le_sum; intro x hx; rw [←sum_add_distrib]; exact sum_le_sum (fun y hy => local_le x hx y hy)
  have ht := hh.trans (Nat.add_le_add (score_bound G W t) (score_bound G W u))
  rw [←Nat.add_mul, ←Nat.mul_assoc] at ht
  exact (not_lt_of_ge ht) (Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos _))

end
end Erdos548.RootedScore
