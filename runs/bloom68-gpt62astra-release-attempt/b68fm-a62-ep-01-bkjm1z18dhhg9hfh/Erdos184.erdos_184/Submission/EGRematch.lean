import Submission.EGInterfaces

/-! Rematch incident edges in order of their opposite endpoints, with one cyclic shift. -/

namespace EG
namespace Rematching

open Finset

variable {E : Edges}

private abbrev Fiber (a : E → ℕ) (v : ℕ) := {e : E // a e = v}

/-- In one endpoint fiber the other endpoint determines the edge, so it gives a
linear order and hence an increasing enumeration. -/
private theorem sortedFiber (a b : E → ℕ) (hab : ∀ e, s(a e, b e) = e.val)
    (v n : ℕ) (hc : (univ.filter fun e => a e = v).card = n) :
    ∃ t : Fin n ≃ Fiber a v, StrictMono fun i => b (t i).val := by
  let key (x : Fiber a v) := b x.val
  have hinj : Function.Injective key := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    calc
      x.val.val = s(a x.val, b x.val) := (hab x.val).symm
      _ = s(a y.val, b y.val) := by
        rw [x.property, y.property]
        exact congrArg (Sym2.mk v) hxy
      _ = y.val.val := hab y.val
  let ord : LinearOrder (Fiber a v) := LinearOrder.lift' key hinj
  let t := Fintype.orderIsoFinOfCardEq (Fiber a v) ((Fintype.card_subtype _).trans hc)
  exact ⟨t.toEquiv, @OrderIso.strictMono _ _ _ ord.toPreorder t⟩

/-- Count a filtered fiber by its indices in any enumeration. -/
private theorem countFiber {a : E → ℕ} {v n : ℕ} (t : Fin n ≃ Fiber a v)
    (p : E → Prop) [DecidablePred p] :
    (univ.filter fun e => a e = v ∧ p e).card =
      (univ.filter fun i => p (t i).val).card := by
  symm
  apply card_bij (fun i _ => (t i).val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (t i).property, (mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact t.injective (Subtype.ext hij)
  · intro e he
    obtain ⟨ha, hp⟩ := (mem_filter.mp he).2
    refine ⟨t.symm ⟨e, ha⟩, ?_, ?_⟩ <;> simp [hp]

/-- The strict prefix ending at an element of a sorted fiber is its zero-based rank. -/
private theorem countBefore {a b : E → ℕ} {v n : ℕ} (t : Fin n ≃ Fiber a v)
    (ht : StrictMono fun i => b (t i).val) (i : Fin n) :
    (univ.filter fun e => a e = v ∧ b e < b (t i).val).card = i.val := by
  rw [countFiber t (fun e => b e < b (t i).val), ← Fin.card_Iio i]
  apply congrArg Finset.card
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_Iio]
  exact ht.lt_iff_lt

variable {V : Finset ℕ}

/-- An arrival and a departure at the same vertex cannot have the same other endpoint:
they would be the same undirected edge, oriented both ways. -/
private theorem no_reverse (h : Valid V E) (o : Orient E) {e d : E}
    (hv : o.dst e = o.src d) : o.src e ≠ o.dst d := by
  intro heq
  have he : e = d := Subtype.ext <| calc
    e.val = s(o.src e, o.dst e) := (o.edge_eq e).symm
    _ = s(o.dst d, o.src d) := by rw [hv, heq]
    _ = d.val := Sym2.eq_swap.trans (o.edge_eq d)
  subst d
  exact (h _ _ (o.edge_eq e ▸ e.property)).2.2 heq

/-- Before incoming neighbor `i` there are exactly `i` arrivals. If outgoing
neighbor `j` preceded it there would be at least `j+1` departures in that prefix. -/
private theorem rise (h : Valid V E) (o : Orient E) (hb : Balanced o) {v n : ℕ}
    (ins : Fin n ≃ Fiber o.dst v) (outs : Fin n ≃ Fiber o.src v)
    (hin : StrictMono fun i => o.src (ins i).val) (hout : StrictMono fun j => o.dst (outs j).val)
    {i j : Fin n} (hij : i < j) : o.src (ins i).val < o.dst (outs j).val := by
  by_contra! hle
  let u := o.src (ins i).val
  have hne := no_reverse h o ((ins i).property.trans (outs j).property.symm)
  have hlt : o.dst (outs j).val < u := lt_of_le_of_ne hle hne.symm
  have ha : incPrefix o v u = i.val := countBefore ins hin i
  have hd : j.val + 1 ≤ outPrefix o v u := by
    unfold outPrefix
    rw [countFiber outs (fun e => o.dst e < u), ← Fin.card_Iic j]
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, (hout.monotone (mem_Iic.mp hk)).trans_lt hlt⟩
  have hbal := hb.2 v u
  change i.val < j.val at hij
  omega

/-- Only the last index can fail to increase under cyclic successor. -/
private theorem wrap_unique {n : ℕ} {i j : Fin n} (hi : ¬ i < finRotate n i)
    (hj : ¬ j < finRotate n j) : i = j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [lt_finRotate_iff_ne_last, not_not] at hi hj
    exact hi.trans hj.symm

/-- The local matching is sorted arrival rank, then cyclic successor, then sorted departure. -/
private theorem localMatch (h : Valid V E) (o : Orient E) (hb : Balanced o) (v : ℕ) :
    ∃ m : Fiber o.dst v ≃ Fiber o.src v, ∀ x y : Fiber o.dst v,
      o.dst (m x).val ≤ o.src x.val → o.dst (m y).val ≤ o.src y.val → x = y := by
  let n := (univ.filter fun e => o.dst e = v).card
  obtain ⟨ins, hin⟩ := sortedFiber o.dst o.src (fun e => Sym2.eq_swap.trans (o.edge_eq e)) v n rfl
  obtain ⟨outs, hout⟩ := sortedFiber o.src o.dst o.edge_eq v n (hb.1 v).symm
  let m := (ins.symm.trans (finRotate n)).trans outs
  have wrap (x : Fiber o.dst v) (hx : o.dst (m x).val ≤ o.src x.val) :
      ¬ ins.symm x < finRotate n (ins.symm x) := by
    intro hlt
    have hr := rise h o hb ins outs hin hout hlt
    rw [ins.apply_symm_apply] at hr
    exact hx.not_gt hr
  exact ⟨m, fun x y hx hy => ins.symm.injective (wrap_unique (wrap x hx) (wrap y hy))⟩

end Rematching

open Rematching Finset in
/-- Rematch every arrival with a departure at its destination, with at most one
non-increasing transition per vertex. -/
theorem rematch (V : Finset ℕ) (E : Edges) (h : Valid V E) (o : Orient E) (hb : Balanced o) :
    ∃ f : Equiv.Perm E, (∀ e, o.src (f e) = o.dst e) ∧ descCount o f ≤ V.card := by
  classical
  choose m hm using localMatch h o hb
  let f : Equiv.Perm E := ((Equiv.sigmaFiberEquiv o.dst).symm.trans
    (Equiv.sigmaCongrRight m)).trans (Equiv.sigmaFiberEquiv o.src)
  have hf (v : ℕ) (x : Fiber o.dst v) : f x.val = (m v x).val := by
    rcases x with ⟨e, rfl⟩
    rfl
  refine ⟨f, fun e => (m (o.dst e) ⟨e, rfl⟩).property, ?_⟩
  unfold descCount
  apply card_le_card_of_injOn o.dst
  · intro e _
    exact (h _ _ (o.edge_eq e ▸ e.property)).2.1
  · intro e he d hd hed
    let x : Fiber o.dst (o.dst e) := ⟨e, rfl⟩
    let y : Fiber o.dst (o.dst e) := ⟨d, hed.symm⟩
    refine congrArg Subtype.val (hm _ x y ?_ ?_)
    · rw [← hf]
      exact (mem_filter.mp he).2
    · rw [← hf]
      exact (mem_filter.mp hd).2

end EG
