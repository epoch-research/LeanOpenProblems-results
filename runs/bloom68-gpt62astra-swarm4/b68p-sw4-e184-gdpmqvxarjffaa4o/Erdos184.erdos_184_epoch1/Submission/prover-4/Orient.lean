import FormalConjecturesUtil

/-! Ordered transition systems of finite even graphs. -/

namespace EG184

open Equiv

theorem exists_side_of_two_involutions {X : Type*} [Fintype X]
    (r j : Perm X) (hr : ∀ x, r (r x) = x) (hj : ∀ x, j (j x) = x)
    (nr : ∀ x, r x ≠ x) (nj : ∀ x, j x ≠ x) :
    ∃ A : X → Prop, (∀ x, A (r x) ↔ ¬A x) ∧ (∀ x, A (j x) ↔ ¬A x) := by
  classical
  let p := r * j
  have ri : r⁻¹ = r := by ext x; apply r.injective; simp [hr]
  have ji : j⁻¹ = j := by ext x; apply j.injective; simp [hj]
  have hcon : SemiconjBy r p p⁻¹ := by
    change r * (r * j) = (r * j)⁻¹ * r
    ext x
    simp [Perm.mul_apply, ri, ji, hr]
  have hrt (t : ℤ) (x : X) : r ((p ^ t) x) = (p ^ (-t)) (r x) := by
    rw [← Perm.mul_apply, hcon.zpow_right t, inv_zpow, zpow_neg]
    rfl
  have hd (x : X) : ¬p.SameCycle x (r x) := by
    rintro ⟨k, hk⟩
    have hv (t : ℤ) : r ((p ^ t) x) = (p ^ (k-t)) x := by
      rw [hrt, ← hk, ← Perm.mul_apply, ← zpow_add]; congr 2; ring
    rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact nr _ (by simpa only [show k - t = t by omega] using hv t)
    · apply nj ((p ^ t) x)
      have ht' : (p ^ (t+1)) x = p ((p ^ t) x) := by
        rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
      simpa only [show k - (t+1) = t by omega, ht', p, Perm.mul_apply, hr] using hv (t+1)
  let Q := Quotient (Perm.SameCycle.setoid p)
  let orb (x : X) : Q := Quotient.mk _ x
  let rank := Fintype.equivFin Q
  have hne (x) : rank (orb x) ≠ rank (orb (r x)) :=
    fun h => hd x (Quotient.exact (rank.injective h))
  have hop (x : X) : orb (p x) = orb x := Quotient.sound (Perm.SameCycle.rfl.apply_left)
  have her (x : X) : orb (j x) = orb (r x) := by
    have he : p (j x) = r x := by simp [p, Perm.mul_apply, hj]
    rw [← he, hop]
  have hlt (x) : rank (orb (r x)) < rank (orb x) ↔ ¬rank (orb x) < rank (orb (r x)) :=
    ⟨asymm, fun hn => lt_of_le_of_ne (le_of_not_gt hn) (hne x).symm⟩
  refine ⟨fun x => rank (orb x) < rank (orb (r x)), ?_, ?_⟩
  · intro x; dsimp only; rw [hr]; exact hlt x
  · intro x; change rank (orb (j x)) < rank (orb (p x)) ↔ _
    rw [her, hop]; exact hlt x

private theorem exists_outgoing {E : Type*} [Fintype E] (r : Perm (E × Bool))
    (hr : ∀ x, r (r x) = x) (nr : ∀ x, r x ≠ x) :
    ∃ (b : E → Bool) (q : Perm E), ∀ e, r (e,b e) = (q e, !(b (q e))) := by
  classical
  let j : Perm (E × Bool) := prodCongr (.refl E) ((Function.Involutive.toPerm Bool.not) (by intro a; cases a <;> rfl))
  have je (e : E) (a : Bool) : j (e,a) = (e,!a) := rfl
  obtain ⟨A, Ar, Aj⟩ := exists_side_of_two_involutions r j hr
    (by rintro ⟨e,a⟩; simp [je]) nr (by rintro ⟨e,b⟩; cases b <;> simp [je])
  let b (e : E) := decide (A (e, true))
  have cl (e : E) (a : Bool) : A (e,a) ↔ a = b e := by
    have h : A (e,false) ↔ ¬A (e,true) := Aj (e,true)
    cases a <;> simp [b, h]
  have fl (e : E) (a : Bool) : (r (e,a)).2 = b (r (e,a)).1 ↔ a ≠ b e := by
    simpa only [ne_eq, ← cl e a, ← cl (r (e,a)).1 (r (e,a)).2, Prod.eta] using Ar (e,a)
  let q (e : E) := (r (e,b e)).1
  let q' (e : E) := (r (e,!(b e))).1
  have hq (e : E) : r (e,b e) = (q e, !(b (q e))) := by
    refine Prod.ext rfl ?_
    have h : (r (e,b e)).2 ≠ b (q e) := fun he => (fl e _).mp he rfl
    cases a : (r (e,b e)).2 <;> cases h₂ : b (q e) <;> simp_all
  have hq' (e : E) : r (e,!(b e)) = (q' e,b (q' e)) :=
    Prod.ext rfl ((fl e _).mpr (by cases b e <;> decide))
  exact ⟨b, ⟨q,q', fun e => by simp only [q', ← hq, hr],
    fun e => by simp only [q, ← hq', hr]⟩, hq⟩

open SimpleGraph

private def nbrDartEquiv {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Σ v : V, G.neighborFinset v) ≃ G.Dart where
  toFun e := ⟨(e.1, e.2), (G.mem_neighborFinset _ _).mp e.2.property⟩
  invFun d := ⟨d.fst, ⟨d.snd, (G.mem_neighborFinset _ _).mpr d.adj⟩⟩

private lemma lt_rotate_of_not_last' {n : ℕ} (x : Fin n) (hx : x.val + 1 < n) :
    x < finRotate n x := by
  rcases n with _ | n
  · exact Fin.elim0 x
  · obtain ⟨a, ha⟩ := x
    rw [finRotate_of_lt (k := a) (show a < n by exact Nat.lt_of_succ_lt_succ hx)]
    exact Nat.lt_succ_self _

/-- Every even graph has an orientation and a permutation of its edges representing directed
closed trails in which at most one transition `u → v → w` with `w < u` takes place at any
particular `v`. -/
theorem exists_ordered_transition {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : ∀ v, Even (G.degree v)) :
    ∃ (src dst : G.edgeSet → V) (f : Perm G.edgeSet),
      (∀ e, s(src e, dst e) = e.val) ∧ (∀ e, src (f e) = dst e) ∧
      Set.InjOn dst {e | dst (f e) < src e} := by
  classical
  let k (v : V) := G.degree v / 2
  let E := Σ v : V, Fin (k v)
  have hk v : (G.neighborFinset v).card = k v * 2 := by
    rw [card_neighborFinset_eq_degree, mul_comm]
    exact (Nat.two_mul_div_two_of_even (heven v)).symm
  let loc (v : V) : Fin (k v) × Bool ≃ G.neighborFinset v :=
    (prodCongr (.refl _) finTwoEquiv.symm).trans (finProdFinEquiv.trans
      ((G.neighborFinset v).orderIsoOfFin (hk v)).toEquiv)
  let h : E × Bool ≃ G.Dart := (sigmaProdDistrib (fun v => Fin (k v)) Bool).trans
    ((sigmaCongrRight loc).trans (nbrDartEquiv G))
  have hf (x : E) (a : Bool) : (h (x,a)).fst = x.1 := rfl
  have hs {v : V} (x y : Fin (k v)) (hlt : x < y) (a b : Bool) :
      (h (⟨v,x⟩,a)).snd < (h (⟨v,y⟩,b)).snd := by
    change (((G.neighborFinset v).orderIsoOfFin (hk v)) _ : G.neighborFinset v) < _
    apply ((G.neighborFinset v).orderIsoOfFin (hk v)).strictMono
    change (finTwoEquiv.symm a).val + 2 * x.val < (finTwoEquiv.symm b).val + 2 * y.val
    have ha := (finTwoEquiv.symm a).isLt
    change x.val < y.val at hlt
    omega
  let rev := SimpleGraph.Dart.symm_involutive.toPerm (α := G.Dart) _
  let r := h.trans (rev.trans h.symm)
  have hrx (x : E × Bool) : h (r x) = (h x).symm := by simp [r, rev]
  have hr (x : E × Bool) : r (r x) = x := h.injective (by rw [hrx, hrx, Dart.symm_symm])
  have nr (x : E × Bool) : r x ≠ x := fun hx => (h x).symm_ne (by rw [← hrx, hx])
  obtain ⟨b,q,hq⟩ := exists_outgoing r hr nr
  let o (e : E) := h (e,b e)
  have hv (e : E) : (o e).symm = h (q e, !(b (q e))) := by rw [← hq, hrx]
  have hdest (e : E) : (o e).snd = (q e).1 := congrArg (fun d : G.Dart => d.fst) (hv e)
  have hedge : Function.Bijective (fun e : E => (⟨(o e).edge, (o e).edge_mem⟩ : G.edgeSet)) := by
    constructor
    · intro x y hxy
      rcases (G.dart_edge_eq_iff _ _).mp (Subtype.mk.inj hxy) with eq | eq
      · exact congrArg Prod.fst (h.injective eq)
      · rw [hv] at eq
        have ht := h.injective eq
        have hxy := congrArg Prod.fst ht
        have hb := congrArg Prod.snd ht
        change x = q y at hxy
        change b x = !(b (q y)) at hb
        rw [hxy] at hb
        exact False.elim ((by decide : ∀ c : Bool, c ≠ !c) _ hb)
    · rintro ⟨s, hs⟩
      induction s using Sym2.ind with | h v w =>
      let d : G.Dart := ⟨(v,w),hs⟩
      obtain ⟨⟨x,a⟩, hx⟩ := h.surjective d
      by_cases ha : a = b x
      · exact ⟨x, Subtype.ext (congrArg Dart.edge (ha ▸ hx))⟩
      · have hh : a = !(b x) := (by decide : ∀ c d : Bool, c ≠ d → c = !d) _ _ ha
        refine ⟨q.symm x, Subtype.ext ?_⟩
        change (o (q.symm x)).edge = d.edge
        rw [← (o _).edge_symm, hv, q.apply_symm_apply, ← hh, hx]
  let i : E ≃ G.edgeSet := ofBijective _ hedge
  let advance : Perm E := sigmaCongrRight (fun v => finRotate (k v))
  let f := q.trans advance
  have hd (e : E) (he : (o (f e)).snd < (o e).fst) : (q e).2.val + 1 = k ((q e).1) := by
    have H : (h (advance (q e), b (advance (q e)))).snd < (h (q e, !(b (q e)))).snd := by
      rw [← hv]
      exact he
    rcases z : q e with ⟨v, t⟩
    rw [z] at H
    have ht := t.isLt
    by_contra! hbad
    have hx : t.val + 1 < k v := by change t.val + 1 ≠ k v at hbad; omega
    exact (hs t _ (lt_rotate_of_not_last' _ hx) _ _).not_gt H
  have hinj : Set.InjOn (fun e : E => (o e).snd) {e | (o (f e)).snd < (o e).fst} := by
    intro x hx y hy hxy
    have h₁ := hd x hx
    have h₂ := hd y hy
    change (o x).snd = (o y).snd at hxy
    rw [hdest, hdest] at hxy
    apply q.injective
    have ends : ∀ {X Y : E}, X.1 = Y.1 → X.2.val + 1 = k X.1 → Y.2.val + 1 = k Y.1 → X = Y := by
      rintro ⟨v,t⟩ ⟨w,s⟩ rfl ht hs
      have he : t = s := Fin.ext (Nat.add_right_cancel (ht.trans hs.symm))
      rw [he]
    exact ends hxy h₁ h₂
  refine ⟨fun e => (o (i.symm e)).fst, fun e => (o (i.symm e)).snd, i.symm.trans (f.trans i), ?_, ?_, ?_⟩
  · intro e; exact congrArg Subtype.val (i.apply_symm_apply e)
  · intro e; simp only [trans_apply, i.symm_apply_apply]
    change (h (_, _)).fst = _
    rw [hf, hdest]
    rfl
  · intro x hx y hy hxy
    apply i.symm.injective
    apply hinj _ _ hxy
    · simpa only [Set.mem_ofPred_eq, trans_apply, i.symm_apply_apply] using hx
    · simpa only [Set.mem_ofPred_eq, trans_apply, i.symm_apply_apply] using hy

end EG184
