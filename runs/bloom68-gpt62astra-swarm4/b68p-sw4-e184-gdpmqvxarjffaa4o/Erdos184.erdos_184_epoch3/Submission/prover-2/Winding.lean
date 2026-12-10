import FormalConjecturesUtil
/-! # Pairing half-edges in an ordered transition system -/

namespace Erdos184.OrderedTransitions

open Equiv Equiv.Perm

/-- Choose opposite ends of each pair in both of two fixed-point-free matchings.
This is the 2-colouring of each even polygon of the union of two matchings. -/
theorem bicolor_of_two_pairs {α : Type*} [Fintype α]
    (s t : Perm α) (ss : s * s = 1) (tt : t * t = 1)
    (hs : ∀ x, s x ≠ x) (ht : ∀ x, t x ≠ x) :
    ∃ c : α → Prop, (∀ x, c (s x) ↔ ¬ c x) ∧ (∀ x, c (t x) ↔ ¬ c x) := by
  classical
  let p := s * t
  have si : s⁻¹ = s := inv_eq_of_mul_eq_one_left ss
  have ti : t⁻¹ = t := inv_eq_of_mul_eq_one_left tt
  have ss' (x : α) : s (s x) = x := by simpa using DFunLike.congr_fun ss x
  have irev : s * p * s⁻¹ = p⁻¹ := by simp [p, ← mul_assoc s, ss, si, ti]
  have rev (k : ℤ) (x : α) : s ((p ^ k) x) = (p ^ (-k)) (s x) := by
    have e := congrArg (· ^ k) irev
    rw [conj_zpow, inv_zpow, ← zpow_neg] at e
    have := DFunLike.congr_fun e (s x)
    simpa [Perm.mul_apply] using this
  have sep (x : α) : ¬ p.SameCycle x (s x) := by
    rintro ⟨k, hk⟩
    rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · apply hs ((p ^ j) x)
      rw [rev, ← hk, ← Perm.mul_apply, ← zpow_add]
      congr 2
      omega
    · apply ht ((p ^ j) x)
      have hsp (y : α) : t y = s (p y) := by simp [p, ss']
      have pow_step : p ((p ^ j) x) = (p ^ (1+j)) x := by
        rw [zpow_add, zpow_one]; rfl
      rw [hsp, pow_step, rev, ← hk, ← Perm.mul_apply, ← zpow_add]
      congr 2
      omega
  let q (x : α) : Quotient (SameCycle.setoid p) := Quotient.mk _ x
  have eqv {x y : α} : q x = q y ↔ p.SameCycle x y := Quotient.eq
  have ex (x : α) : q x ≠ q (s x) := eqv.not.mpr (sep x)
  let e := Fintype.equivFin (Quotient (SameCycle.setoid p))
  let c (x : α) := e (q x) < e (q (s x))
  have cs (x : α) : c (s x) ↔ ¬ c x := by
    dsimp [c]
    rw [ss', not_lt, le_iff_lt_or_eq]
    simp [e.injective.ne (ex x).symm]
  have cp (x : α) : c (p x) ↔ c x := by
    have q₁ : q (p x) = q x := eqv.mpr (SameCycle.rfl.apply_left)
    have q₂ : q (s (p x)) = q (s x) := by
      rw [show s (p x) = (p ^ (-(1 : ℤ))) (s x) by simpa using rev 1 x]
      exact eqv.mpr SameCycle.rfl.zpow_left
    simp only [c, q₁, q₂]
  refine ⟨c, cs, fun x ↦ ?_⟩
  have htx : t x = s (p x) := by simp [p, ss']
  rw [htx, cs, cp]

end Erdos184.OrderedTransitions

namespace Erdos184.OrderedTransitions
open Equiv Equiv.Perm

variable {E : Type*} [Fintype E]

/-- Number of circuits of a successor permutation, including possible singletons. -/
noncomputable def circuits (p : Perm E) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid p))

theorem sameCycle_step {p : Perm E} {r : E → E → Prop} (hr : Equivalence r)
    (h : ∀ x, r x (p x)) {a b : E} (hab : p.SameCycle a b) : r a b := by
  obtain ⟨k,rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction k with
  | zero => simpa using hr.refl a
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact hr.trans ih (h _)

/-- Refining the orbit relation and separating a pair gives strictly more circuits. -/
lemma circuits_lt_of_refines {p q : Perm E}
    (refi : ∀ x y, q.SameCycle x y → p.SameCycle x y)
    (sep : ∃ x y, p.SameCycle x y ∧ ¬ q.SameCycle x y) : circuits p < circuits q := by
  classical
  let F : Quotient (SameCycle.setoid q) → Quotient (SameCycle.setoid p) := Quotient.map' id refi
  have sur : Function.Surjective F := by
    rintro ⟨x⟩
    exact ⟨Quotient.mk _ x, rfl⟩
  have ninj : ¬ Function.Injective F := by
    obtain ⟨x,y,hxy,hq⟩ := sep
    intro inj
    apply hq
    exact Quotient.eq.mp (inj (show F (Quotient.mk _ x) = F (Quotient.mk _ y) from Quotient.sound hxy))
  simpa [circuits, Nat.card_eq_fintype_card] using Fintype.card_lt_of_surjective_not_injective F sur ninj

/-- Exchanging the predecessors of two distinct edges in the same circuit splits it. -/
lemma circuits_lt_by_swap [DecidableEq E] (p : Perm E) {a b : E} (hne : a ≠ b)
    (hab : p.SameCycle a b) : circuits p < circuits (Equiv.swap a b * p) := by
  let q := Equiv.swap a b * p
  have refi (x y : E) (h : q.SameCycle x y) : p.SameCycle x y := by
    apply sameCycle_step (r := p.SameCycle) (SameCycle.equivalence p) _ h
    intro z
    change p.SameCycle z (Equiv.swap a b (p z))
    by_cases ha : p z = a
    · rw [ha, Equiv.swap_apply_left]; exact ((SameCycle.rfl.apply_right : p.SameCycle z (p z)).trans (ha.symm ▸ hab))
    by_cases hb : p z = b
    · rw [hb, Equiv.swap_apply_right]; exact ((SameCycle.rfl.apply_right : p.SameCycle z (p z)).trans (hb.symm ▸ hab.symm))
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]; exact SameCycle.rfl.apply_right
  apply circuits_lt_of_refines refi
  refine ⟨a,b,hab,?_⟩
  have ha : a ∈ p.support := by
    apply Equiv.Perm.mem_support.mpr
    intro heq
    exact hne (hab.eq_of_left heq)
  obtain ⟨k,hk,hbk⟩ := List.getElem_of_mem (mem_toList_iff.mpr ⟨hab,ha⟩)
  let S : Set E := {x | ∃ (i : ℕ) (hi : i < k), (p.toList a)[i]'(lt_trans hi hk) = x}
  have hzero := p.toList_getElem_zero a ha
  have hk' : 0 < k := by
    by_contra! hh
    replace hh : k = 0 := Nat.eq_zero_of_le_zero hh
    subst k
    exact hne (hzero.symm.trans hbk)
  have hS (x : E) (hx : x ∈ S) : q x ∈ S := by
    obtain ⟨i,hi,rfl⟩ := hx
    have hi' : i+1 ≤ k := hi
    have step : p ((p.toList a)[i]'(hi.trans hk)) = (p.toList a)[i+1]'(hi'.trans_lt hk) := by
      rw [getElem_toList, getElem_toList, pow_succ', Perm.mul_apply]
    change Equiv.swap a b (p _) ∈ S
    rw [step]
    by_cases hi_eq : i+1 = k
    · have hh : (p.toList a)[i+1]'(hi'.trans_lt hk) = b := by simpa [hi_eq] using hbk
      rw [hh, Equiv.swap_apply_right]
      exact ⟨0,hk',hzero⟩
    · have hi'' : i+1 < k := by omega
      have nod := List.nodup_iff_injective_getElem.mp (p.nodup_toList a)
      have hn₁ : (p.toList a)[i+1]'(hi'.trans_lt hk) ≠ a := by
        intro eq
        have := nod (a₁ := ⟨i+1,hi'.trans_lt hk⟩) (a₂ := ⟨0, hk'.trans hk⟩) (eq.trans hzero.symm)
        exact Nat.succ_ne_zero i (congrArg Fin.val this)
      have hn₂ : (p.toList a)[i+1]'(hi'.trans_lt hk) ≠ b := by
        intro eq
        have := nod (a₁ := ⟨i+1,hi'.trans_lt hk⟩) (a₂ := ⟨k,hk⟩) (eq.trans hbk.symm)
        exact hi_eq (congrArg Fin.val this)
      rw [Equiv.swap_apply_of_ne_of_ne hn₁ hn₂]
      exact ⟨i+1,hi'',rfl⟩
  intro hq
  have hreach (n : ℕ) : (q ^ n) a ∈ S := by
    induction n with
    | zero => simpa using (show a ∈ S from ⟨0,hk',hzero⟩)
    | succ n ih => simpa [pow_succ'] using hS _ ih
  obtain ⟨n,hn⟩ := hq.exists_nat_pow_eq
  have := hreach n
  rw [hn] at this
  obtain ⟨i,hi,hh⟩ := this
  have nod := List.nodup_iff_injective_getElem.mp (p.nodup_toList a)
  have := nod (a₁ := ⟨i,hi.trans hk⟩) (a₂ := ⟨k,hk⟩) (hh.trans hbk.symm)
  exact (Nat.ne_of_lt hi) (congrArg Fin.val this)
end Erdos184.OrderedTransitions

namespace Erdos184.OrderedTransitions
open Equiv Equiv.Perm Finset
variable {E V : Type*} [Fintype E]

/-- A successor permutation follows the ends of the directed edges. -/
def Valid (head tail : E → V) (p : Perm E) : Prop := ∀ e, head (p e) = tail e

/-- The circuits of the successor permutation have no repeated vertices. -/
def SimpleOn (head : E → V) (p : Perm E) : Prop :=
  ∀ ⦃e d⦄, p.SameCycle e d → head e = head d → e = d

/-- Total turn cost for the permutation. -/
def cost (w : E → E → ℕ) (p : Perm E) : ℕ := ∑ e, w e (p e)

theorem circuits_le_card (p : Perm E) : circuits p ≤ Fintype.card E := by
  classical
  simpa [circuits] using (Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid p)) Quotient.mk_surjective)

lemma cost_by_swap [DecidableEq E] {w : E → E → ℕ} (p : Perm E) {a b : E} {K : ℕ}
    (hab : a ≠ b)
    (h : w (p.symm a) b + w (p.symm b) a ≤ w (p.symm a) a + w (p.symm b) b + K) :
    cost w (Equiv.swap a b * p) ≤ cost w p + K := by
  let U := (univ : Finset E).erase (p.symm a)
  have hn : p.symm a ≠ p.symm b := p.symm.injective.ne hab
  have hb : p.symm b ∈ U := by simp [U,hn.symm]
  have decomp (g : E → ℕ) : ∑ x, g x = (∑ x ∈ U.erase (p.symm b), g x) + g (p.symm a) + g (p.symm b) := by
    have e₁ := sum_erase_add univ g (mem_univ (p.symm a))
    have e₂ := sum_erase_add U g hb
    change ∑ x ∈ U, g x + _ = _ at e₁
    omega
  have hc : ∑ x ∈ U.erase (p.symm b), w x ((Equiv.swap a b * p) x) =
      ∑ x ∈ U.erase (p.symm b), w x (p x) := by
    apply sum_congr rfl
    intro x hx
    have hb' := (mem_erase.mp hx).1
    have ha' := (mem_erase.mp (mem_erase.mp hx).2).1
    simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (p.eq_symm_apply.not.mp ha')
      (p.eq_symm_apply.not.mp hb')]
  simp only [cost, decomp]
  rw [hc]
  simp only [Perm.mul_apply, apply_symm_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  omega

/-- Split at repeated vertices until all circuits are simple. A bound of `K` on the
cost of one switch gives a total charge of at most `K` per added circuit. -/
theorem simple_refinement {head tail : E → V} {w : E → E → ℕ} {K : ℕ}
    (sw : ∀ a b i j, head a = head b → head a = tail i → head a = tail j →
      w i b + w j a ≤ w i a + w j b + K)
    (p : Perm E) (hp : Valid head tail p) : ∃ q : Perm E, Valid head tail q ∧ SimpleOn head q ∧
      cost w q + K * circuits p ≤ cost w p + K * circuits q := by
  classical
  by_cases h : SimpleOn head p
  · exact ⟨p,hp,h, by rfl⟩
  unfold SimpleOn at h
  push Not at h
  obtain ⟨a,b,hs,ht,hn⟩ := h
  let p' := Equiv.swap a b * p
  have hv : Valid head tail p' := by
    intro x
    change head (Equiv.swap a b (p x)) = tail x
    by_cases ha : p x = a
    · simpa [ha,ht] using hp x
    by_cases hb : p x = b
    · simpa [hb,ht] using hp x
    simpa [Equiv.swap_apply_of_ne_of_ne ha hb] using hp x
  have cc : circuits p < circuits p' := circuits_lt_by_swap p hn hs
  obtain ⟨q,hq,h₁,h₂⟩ := simple_refinement sw p' hv
  refine ⟨q,hq,h₁,?_⟩
  have hswap : cost w p' ≤ cost w p + K := cost_by_swap p hn (sw _ _ _ _ ht
    (by simpa using hp (p.symm a)) (ht.trans (by simpa using hp (p.symm b))))
  have := Nat.mul_le_mul_left K cc
  rw [Nat.mul_succ] at this
  omega
termination_by Fintype.card E - circuits p
decreasing_by change Fintype.card E - circuits p' < _; have := circuits_le_card p'; omega

/-- A binary order descent has defect at most one upon exchanging two successors. -/
theorem descent_switch {L : Type*} [LinearOrder L] (u v x y : L) :
    (if v < x then 1 else 0) + (if u < y then 1 else 0) ≤
    (if u < x then 1 else 0) + (if v < y then 1 else 0) + (1 : ℕ) := by
  split_ifs <;> grind
end Erdos184.OrderedTransitions

namespace Erdos184.OrderedTransitions
open Equiv Equiv.Perm Finset

/-- Local port pairs at each vertex. Each vertex `v` has `k v` pairs of ports. -/
abbrev Block {V : Type*} (k : V → ℕ) := Σ v, Fin (k v)

/-- In the cyclic permutation of `Fin n`, all but the last index strictly increase. -/
lemma lt_rotate_of_not_last {n : ℕ} (i : Fin n) (h : i.val+1 < n) : i < finRotate n i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨j,hj⟩ := i
    rw [finRotate_of_lt (k := j) (show j < n by exact Nat.lt_of_succ_lt_succ h)]
    exact Nat.lt_succ_self _

/-- A half-edge model permitting one descent per vertex. `s` reverses ports along edges;
`key` is an incidence key that orders the ports at a vertex. Consecutive keys were first
paired, represented here by the two ports at each `Block`. -/
theorem low_initial {V : Type*} [Fintype V] (k : V → ℕ)
    (s : Perm (Block k × Bool)) (ss : s * s = 1) (hs : ∀ d, s d ≠ d)
    (key : Block k × Bool → ℕ)
    (sorted : ∀ v (i j : Fin (k v)), i < j → ∀ b c : Bool,
        key (⟨v,i⟩, b) < key (⟨v,j⟩, c)) :
    ∃ (chooseOut : Block k → Bool) (p : Perm (Block k)),
      (∀ d, ((s d).2 = chooseOut (s d).1 ↔ d.2 ≠ chooseOut d.1)) ∧
      Valid Sigma.fst (fun e ↦ (s (e,chooseOut e)).1.1) p ∧
      cost (fun i j ↦ if key (j,chooseOut j) < key (s (i,chooseOut i)) then 1 else 0) p ≤
        Fintype.card V := by
  classical
  let t : Perm (Block k × Bool) := (Equiv.refl _).prodCongr Equiv.boolNot
  have tapply (e : Block k) (b : Bool) : t (e,b) = (e,!b) := rfl
  have tt : t * t = 1 := by ext ⟨e,b⟩ <;> cases b <;> rfl
  have ht : ∀ d, t d ≠ d := by rintro ⟨e,b⟩; cases b <;> simp [tapply]
  obtain ⟨c,cs,ct⟩ := bicolor_of_two_pairs s t ss tt hs ht
  let out (e : Block k) : Bool := decide (c (e,true))
  have cp (d : Block k × Bool) : c d ↔ d.2 = out d.1 := by
    rcases d with ⟨e,b⟩
    cases b
    · change c (e,false) ↔ false = decide (c (e,true))
      have hc : c (e,false) ↔ ¬c (e,true) := ct (e,true)
      simp [hc]
    · simp [out]
  have ss' (d : Block k × Bool) : s (s d) = d := by simpa using DFunLike.congr_fun ss d
  have sa (d) : (s d).2 = out (s d).1 ↔ d.2 ≠ out d.1 := (cp _).symm.trans ((cs _).trans (cp _).not)
  have sout (e : Block k) : (s (e,out e)).2 = !(out (s (e,out e)).1) := by
    have h := sa (e,out e)
    generalize (s (e,out e)).2 = b at *
    generalize out (s (e,out e)).1 = z at *
    cases b <;> cases z <;> simp_all
  have sin (e : Block k) : (s (e,!(out e))).2 = out (s (e,!(out e))).1 :=
    (sa _).mpr (by cases h : out e <;> simp)
  let arr : Perm (Block k) :=
    { toFun e := (s (e,out e)).1
      invFun e := (s (e,!(out e))).1
      left_inv e := by
        simp only [← sout e, Prod.eta, ss']
      right_inv e := by
        simp only [← sin e, Prod.eta, ss'] }
  let rot : Perm (Block k) := Equiv.sigmaCongrRight fun v ↦ finRotate (k v)
  let p := rot * arr
  have papp (x : Block k) : p x = ⟨(arr x).1, finRotate _ (arr x).2⟩ := rfl
  let bad (i : Block k) := key (p i,out (p i)) < key (s (i,out i))
  have bad_ends (i : Block k) (hi : bad i) : (arr i).2.val + 1 = k (arr i).1 := by
    by_contra hh
    have hh' := (arr i).2.isLt
    have lt := lt_rotate_of_not_last (arr i).2 (show _ by omega)
    have ls := sorted (arr i).1 (arr i).2 (finRotate _ (arr i).2) lt (s (i,out i)).2 (out (p i))
    exact Nat.lt_asymm hi (by simpa only [bad, papp, Sigma.eta, show arr i = (s (i,out i)).1 from rfl, Prod.eta] using ls)
  refine ⟨out,p,sa, fun _ ↦ rfl, ?_⟩
  change (∑ i, if bad i then 1 else 0) ≤ _
  rw [← sum_filter]
  simp only [sum_const, smul_eq_mul, mul_one]
  apply card_le_card_of_injOn (fun i ↦ (arr i).1)
    (t := (univ : Finset V)) (by simp)
  intro a ha b hb hab
  apply arr.injective
  apply Sigma.ext hab
  have h₁ := bad_ends a (mem_filter.mp ha).2
  have h₂ := bad_ends b (mem_filter.mp hb).2
  change (arr a).1 = (arr b).1 at hab
  have hk := congrArg k hab
  exact (Fin.heq_ext_iff hk).mpr (by omega)
end Erdos184.OrderedTransitions

namespace Erdos184.OrderedTransitions
open Equiv Equiv.Perm Finset
variable {E : Type*} [Fintype E]

/-- A closed alternating circuit has at least one two-step descent on each side. -/
theorem two_descents (q : Perm E) (r : E → ℕ) (side : E → Bool)
    (alt : ∀ e, side (q e) = !(side e)) (hne : ∀ e, r (q (q e)) ≠ r e) :
    2 * circuits q ≤ ∑ e, if r (q (q e)) < r e then 1 else 0 := by
  classical
  let P := Quotient (SameCycle.setoid q)
  let cls (e : E) : P := Quotient.mk _ e
  have eqv (e f : E) : cls e = cls f ↔ q.SameCycle e f := Quotient.eq
  have st (e : E) : cls (q e) = cls e := (eqv ..).mpr SameCycle.rfl.apply_left
  let good : Finset E := univ.filter fun e ↦ r (q (q e)) < r e
  let F (e : good) : Bool × P := (side e.val, cls e.val)
  have sur : Function.Surjective F := by
    rintro ⟨b,z⟩
    let S : Finset E := univ.filter (fun e ↦ side e = b ∧ cls e = z)
    have ne : S.Nonempty := by
      obtain ⟨x,hx : cls x = z⟩ := Quotient.mk_surjective z
      by_cases h : side x = b
      · exact ⟨x, by simp [S,hx,h]⟩
      · refine ⟨q x, ?_⟩
        have hb : (!(side x)) = b := by cases hx' : side x <;> cases b <;> simp_all
        exact mem_filter.mpr ⟨mem_univ _, (alt x).trans hb, (st _).trans hx⟩
    obtain ⟨e,he,hmax⟩ := exists_max_image S r ne
    have he' : side e = b ∧ cls e = z := by simpa [S] using he
    have h2 : q (q e) ∈ S := by simp [S,alt,st,he']
    have hg : e ∈ good := by simp [good,lt_of_le_of_ne (hmax _ h2) (hne e)]
    exact ⟨⟨e,hg⟩, Prod.ext he'.1 he'.2⟩
  have hcard := Fintype.card_le_of_surjective F sur
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hcard
  rwa [← sum_filter, sum_const, smul_eq_mul, mul_one, circuits, Nat.card_eq_fintype_card]
end Erdos184.OrderedTransitions
