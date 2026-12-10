import Submission.CleanRows

/-! With the two apices fixed, a middle endpoint pair costs at most `M` candidates, and
an internal position with a prescribed vertex costs at most `M²`. A maximal packing of
compatible rows consequently retains a constant fraction, even when `k = 1`. -/

namespace Erdos571.Lift.CloudCounting
open Finset

variable {V : Type} {k : ℕ}

/-- Remove the two apex spokes. -/
def middle (p : Row V (k+2)) : Row V k := p.sub 1 k (by omega)

/-- The ordered branch vertices of the middle row. -/
def key (p : Row V (k+2)) : V × V := ((middle p).first, (middle p).last)

/-- Rows are compatible when they can reserve two different middle endpoint pairs and
have no common internal connector vertex. Cross-layer incidences are handled by coloring. -/
def Compatible (p q : Row V (k+2)) := key p ≠ key q ∧ Disjoint (middle p).inner (middle q).inner

private theorem same_row {p q : Row V (k+2)} (hu : p.first = q.first)
    (hv : p.last = q.last) (hm : middle p = middle q) : p = q := by
  funext i
  by_cases h₀ : i.val = 0
  · obtain rfl : i = 0 := Fin.ext h₀
    exact hu
  by_cases h₁ : i.val = k+2
  · obtain rfl : i = Fin.last (k+2) := Fin.ext h₁
    exact hv
  let b : Fin (k+1) := ⟨i.val-1, by omega⟩
  have hb : (⟨1+b.val, by dsimp [b]; omega⟩ : Fin ((k+2)+1)) = i := by
    apply Fin.ext
    change 1+(i.val-1) = i.val
    omega
  simpa only [middle, Row.sub, hb] using congrFun hm b

open Classical in
private theorem key_fiber (hk : 0 < k) (g : ∀ t, Finset (Row V t)) (M : ℕ)
    (hM : ∀ t, 1 ≤ t → t ≤ k → ∀ x y,
      ((g t).filter fun q => q.first = x ∧ q.last = y).card ≤ M)
    (Q : Finset (Row V (k+2))) (u v : V)
    (hQ : ∀ q ∈ Q, Clean g k q ∧ q.first = u ∧ q.last = v) (p : Row V (k+2)) :
    (Q.filter fun q => key q = key p).card ≤ M := by
  apply le_trans _ (hM k hk le_rfl (key p).1 (key p).2)
  apply card_le_card_of_injOn middle
  · intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(hQ q hq).1 1 k (by omega) hk le_rfl, congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro q hq r hr he
    have eqQ := (hQ q (mem_filter.mp hq).1).2
    have eqR := (hQ r (mem_filter.mp hr).1).2
    exact same_row (eqQ.1.trans eqR.1.symm) (eqQ.2.trans eqR.2.symm) he

/-- Internal vertices of the middle row occupy positions `2,...,k` of the full row. -/
private def atInner (q : Row V (k+2)) (i : Fin (k-1)) := q ⟨i.val+2, by omega⟩

open Classical in
private theorem vertex_fiber (g : ∀ t, Finset (Row V t)) (M : ℕ)
    (hM : ∀ t, 1 ≤ t → t ≤ k → ∀ x y,
      ((g t).filter fun q => q.first = x ∧ q.last = y).card ≤ M)
    (Q : Finset (Row V (k+2))) (u v : V)
    (hQ : ∀ q ∈ Q, Clean g k q ∧ q.first = u ∧ q.last = v) (w : V) (i : Fin (k-1)) :
    (Q.filter fun q => atInner q i = w).card ≤ M*M := by
  let a := i.val+2
  have ha : a ≤ k := by dsimp [a]; omega
  have h₂ : 2 ≤ a := by dsimp [a]; omega
  let L := (g a).filter fun p => p.first = u ∧ p.last = w
  let R := (g (k+2-a)).filter fun p => p.first = w ∧ p.last = v
  let pre (p : Row V (k+2)) := p.sub 0 a (by omega)
  let suf (p : Row V (k+2)) := p.sub a (k+2-a) (by omega)
  have preF (q) : (pre q).first = q.first := rfl
  have preL (q) : (pre q).last = atInner q i := by simp [pre,a,Row.sub,Row.last,atInner]
  have sufF (q) : (suf q).first = atInner q i := rfl
  have sufL (q) : (suf q).last = q.last := by
    apply congrArg q
    apply Fin.ext
    change a+(k+2-a) = k+2
    omega
  calc
    _ ≤ (L.product R).card := by
      apply card_le_card_of_injOn (fun q => (pre q,suf q))
      · intro q hq
        obtain ⟨hq,hw⟩ := mem_filter.mp hq
        obtain ⟨hclean,hu,hv⟩ := hQ q hq
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hclean 0 a (by omega) (by omega) ha,
          (preF q).trans hu, (preL q).trans hw⟩,
          mem_filter.mpr ⟨hclean a (k+2-a) (by omega) (by omega) (by omega), (sufF q).trans hw, (sufL q).trans hv⟩⟩
      · intro p _ q _ he
        exact Row.eq_of_sub_eq a (by omega) (congrArg Prod.fst he) (congrArg Prod.snd he)
    _ = L.card * R.card := card_product ..
    _ ≤ _ := Nat.mul_le_mul (hM _ (by omega) ha ..) (hM _ (by omega) (by omega) ..)

/-- Upper bound on the whole incompatible neighborhood of a candidate, including itself. -/
def charge (k M : ℕ) := M + ((k+2)+1)*((k-1)*(M*M))

open Classical in
private theorem charge_bound (hk : 0 < k) (g : ∀ t, Finset (Row V t)) (M : ℕ)
    (hM : ∀ t, 1 ≤ t → t ≤ k → ∀ x y,
      ((g t).filter fun q => q.first = x ∧ q.last = y).card ≤ M)
    (Q : Finset (Row V (k+2))) (u v : V)
    (hQ : ∀ q ∈ Q, Clean g k q ∧ q.first = u ∧ q.last = v) (p : Row V (k+2)) :
    (Q.filter fun q => ¬ Compatible p q).card ≤ charge k M := by
  let B := Q.filter fun q => key q = key p
  let H (a : Fin ((k+2)+1)) (b : Fin (k-1)) := Q.filter fun q => atInner q b = p a
  let J (a : Fin ((k+2)+1)) := univ.biUnion (H a)
  have hJ (a) : (J a).card ≤ (k-1)*(M*M) := by
    simpa only [card_univ,Fintype.card_fin] using
      card_biUnion_le_card_mul univ (H a) (M*M) (fun b _ => vertex_fiber g M hM Q u v hQ (p a) b)
  have hU : (univ.biUnion J).card ≤ ((k+2)+1)*((k-1)*(M*M)) := by
    simpa only [card_univ,Fintype.card_fin] using
      card_biUnion_le_card_mul univ J ((k-1)*(M*M)) (fun a _ => hJ a)
  apply le_trans _ ((card_union_le B (univ.biUnion J)).trans
    (Nat.add_le_add (key_fiber hk g M hM Q u v hQ p) hU))
  apply card_le_card
  intro q hq
  obtain ⟨hq,hn⟩ := mem_filter.mp hq
  by_cases he : key p = key q
  · exact mem_union_left _ (mem_filter.mpr ⟨hq,he.symm⟩)
  have hnd : ¬ Disjoint (middle p).inner (middle q).inner := fun hd => hn ⟨he,hd⟩
  obtain ⟨w, hw, hw'⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨a,_,ha⟩ := mem_image.mp hw
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hw'
  obtain ⟨hb₀,hb₁⟩ := (mem_filter.mp hb).2
  let i : Fin (k-1) := ⟨b.val-1, by omega⟩
  let a' : Fin ((k+2)+1) := ⟨1+a.val, by omega⟩
  have hi : atInner q i = middle q b := congrArg q (Fin.ext (show b.val-1+2 = 1+b.val by omega))
  exact mem_union_right _ (mem_biUnion.mpr ⟨a', mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _,
    mem_filter.mpr ⟨hq, hi.trans (hb'.trans ha.symm)⟩⟩⟩)

open Classical in
/-- A maximal pairwise-compatible set covers every candidate by an incompatible
neighborhood. This gives an integral size bound without losing a rounding term. -/
private theorem packing {α : Type} (Q : Finset α) (R : α → α → Prop)
    (hirr : ∀ p, ¬R p p) (hsym : ∀ {p q}, R p q → R q p) (b : ℕ)
    (hb : ∀ p ∈ Q, (Q.filter fun q => ¬R p q).card ≤ b) :
    ∃ T ⊆ Q, (T : Set α).Pairwise R ∧ Q.card ≤ b*T.card := by
  let F := Q.powerset.filter fun T : Finset α => (T : Set α).Pairwise R
  have hn : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨T,hm,hmax⟩ := F.exists_max_image Finset.card hn
  obtain ⟨hT,hR⟩ := mem_filter.mp hm
  have ht : T ⊆ Q := mem_powerset.mp hT
  let B (p : α) := Q.filter fun q => ¬R p q
  have hc : Q ⊆ T.biUnion B := by
    intro p hp
    by_contra hu
    have hrel (q) (hq : q ∈ T) : R q p := by
      by_contra h
      exact hu (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hp,h⟩⟩)
    have hpT : p ∉ T := fun h => hirr p (hrel p h)
    have hins : insert p T ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp ht), ?_⟩
      rw [coe_insert]
      exact Set.pairwise_insert.mpr ⟨hR, fun q hq _ => ⟨hsym (hrel q hq), hrel q hq⟩⟩
    have contra := hmax _ hins
    rw [card_insert_of_notMem hpT] at contra
    omega
  exact ⟨T,ht,hR, (card_le_card hc).trans (by
    rw [Nat.mul_comm]
    exact card_biUnion_le_card_mul T B b (fun p hp => hb p (ht hp)))⟩

open Classical in
/-- A constant-fraction set of distinct middle pairs with pairwise-disjoint interiors. -/
theorem pack_rows (hk : 0 < k) (g : ∀ t, Finset (Row V t)) (M : ℕ)
    (hM : ∀ t, 1 ≤ t → t ≤ k → ∀ x y,
      ((g t).filter fun q => q.first = x ∧ q.last = y).card ≤ M)
    (Q : Finset (Row V (k+2))) (u v : V)
    (hQ : ∀ q ∈ Q, Clean g k q ∧ q.first = u ∧ q.last = v) :
    ∃ T ⊆ Q, (T : Set (Row V (k+2))).Pairwise Compatible ∧ Q.card ≤ charge k M*T.card :=
  packing Q Compatible (fun _ h => h.1 rfl) (fun {_ _} h => ⟨h.1.symm,h.2.symm⟩) _
    (fun p _ => charge_bound hk g M hM Q u v hQ p)

end Erdos571.Lift.CloudCounting
