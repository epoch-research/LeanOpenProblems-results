import Submission.CtPairs

/-! Greedy coloring with a capacity constraint. A not-yet-colored wedge sees strictly fewer
than `2b` conflicting colors; at most `b` colors can already have their full complement. -/
namespace EG.Ct.Pairs
open Finset
open scoped Classical
noncomputable section
variable {A O : Type} [Fintype A] [Fintype O] {E : Finset (A × O)} (P : Pairs E)

theorem mem (w : P.W) (t : Bool) : (P.tip w t,P.mid w) ∈ E := ((P.spec _).2 ⟨w,t,rfl⟩).1

theorem finsize : Fintype.card P.W ≤ E.card := by
  apply le_trans _ (Fintype.card_coe E).le
  exact Fintype.card_le_of_injective (fun w => (⟨(P.tip w false,P.mid w),P.mem w false⟩ : E))
    fun w v h => congrArg Prod.fst (P.inj (a₁ := (w,false)) (a₂ := (v,false)) (congrArg Subtype.val h))

def clash (w v : P.W) := P.mid w = P.mid v ∨ ∃ t u, P.tip w t = P.tip v u
private theorem clash_symm {w v} : P.clash w v → P.clash v w := by
  rintro (h|⟨t,u,h⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨u,t,h.symm⟩

def conf (w) := univ.filter (P.clash w)

theorem conflict_bound {b : ℕ} {s : ℝ} (bpos : 0 < b) (ab : Fintype.card A ≤ b) (sb : s ≤ b)
    (load : ∀ a, ((E.filter (fun e => e.1 = a)).card : ℝ) ≤ s/64) (w) : (P.conf w).card < 2*b := by
  classical
  let mid := univ.filter fun v => P.mid v = P.mid w
  let tips (a : A) := univ.filter (fun v => ∃ t, P.tip v t = a)
  have midcap : mid.card ≤ b := (card_le_card_of_injOn (fun v => P.tip v false) (s := mid) (t := univ)
    (by simp) (fun v hv j hj h => congrArg Prod.fst (P.inj (a₁ := (v,false)) (a₂ := (j,false))
      (Prod.ext h ((mem_filter.mp hv).2.trans (mem_filter.mp hj).2.symm))))).trans (by simpa using ab)
  have tipcap (a : A) : ((tips a).card : ℝ) ≤ s/64 := by
    let t (v : P.W) := if P.tip v false = a then false else true
    have h : (tips a).card ≤ (E.filter (fun e => e.1 = a)).card := by
      apply card_le_card_of_injOn (fun v => (P.tip v (t v),P.mid v))
      · intro v hv; obtain ⟨u,hu⟩ := (mem_filter.mp hv).2
        refine mem_filter.mpr ⟨P.mem v _,?_⟩
        by_cases hh : P.tip v false = a
        · simpa [t,hh] using hh
        · cases u <;> simp_all [t]
      · exact fun v _ j _ h => congrArg Prod.fst (P.inj (a₁ := (v,t v)) (a₂ := (j,t j)) h)
    exact (by exact_mod_cast h : ((tips a).card : ℝ) ≤ (E.filter (fun e => e.1 = a)).card).trans (load a)
  have sub : P.conf w ⊆ mid ∪ tips (P.tip w false) ∪ tips (P.tip w true) := by
    intro v hv
    rcases (mem_filter.mp hv).2 with h|⟨_|_,u,h⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h.symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,u,h.symm⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,u,h.symm⟩)
  have cap : (P.conf w).card ≤ b+(tips (P.tip w false)).card+(tips (P.tip w true)).card := by
    have := card_le_card sub; have := card_union_le mid (tips (P.tip w false)); have := card_union_le (mid ∪ tips (P.tip w false)) (tips (P.tip w true)); omega
  have cap' : ((P.conf w).card : ℝ) ≤ b+(tips (P.tip w false)).card+(tips (P.tip w true)).card := by exact_mod_cast cap
  exact_mod_cast (show ((P.conf w).card : ℝ) < 2*b by
    linarith only [cap',tipcap (P.tip w false),tipcap (P.tip w true),sb,(by exact_mod_cast bpos : (0:ℝ)<b)])

theorem assign {b a : ℕ} (hb : 0<b) (ha : 0<a) (vol : Fintype.card P.W ≤ b*a)
    (conflict : ∀ w, (P.conf w).card < 2*b) : ∃ f : P.W → Fin (3*b),
      (∀ k, (univ.filter (fun v => f v = k)).card ≤ a) ∧
      ∀ v w, v ≠ w → f v = f w → ¬P.clash v w := by
  classical
  have run (S : Finset P.W) : ∃ f : P.W → Fin (3*b),
      (∀ k, (S.filter (fun v => f v = k)).card ≤ a) ∧
      ∀ v ∈ S, ∀ w ∈ S, v ≠ w → f v = f w → ¬P.clash v w := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,by omega⟩,by simp,by simp⟩
    | insert w S hw ih =>
      obtain ⟨f,cap,good⟩ := ih
      let bin (k) := S.filter (fun v => f v = k)
      let full := univ.filter (fun k => a ≤ (bin k).card)
      have count : full.card*a ≤ S.card := calc
        _ = ∑ _ ∈ full, a := by simp
        _ ≤ ∑ k ∈ full, (bin k).card := sum_le_sum fun _ hk => (mem_filter.mp hk).2
        _ = _ := (card_biUnion (by intro i hi j hj hn; apply Finset.disjoint_left.mpr; intro z zi zj
                                   exact hn ((mem_filter.mp zi).2.symm.trans (mem_filter.mp zj).2))).symm
        _ ≤ _ := card_le_card (biUnion_subset.mpr (fun k _ => filter_subset ..))
      have few : full.card ≤ b := Nat.le_of_mul_le_mul_right (count.trans ((card_le_univ S).trans vol)) ha
      let bad := (P.conf w).image f ∪ full
      have badSmall : bad.card < (univ : Finset (Fin (3*b))).card := by
        have h := card_union_le ((P.conf w).image f) full
        have h' := card_image_le (s := P.conf w) (f := f)
        change ((P.conf w).image f ∪ full).card < _
        simp only [card_univ,Fintype.card_fin]; have := conflict w; omega
      obtain ⟨c,_,fresh⟩ := exists_mem_notMem_of_card_lt_card badSmall
      have room : (bin c).card < a := lt_of_not_ge fun h => fresh (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      have safe (v) (h : f v = c) : ¬P.clash w v := fun cl => fresh (mem_union_left _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,cl⟩,h⟩))
      let g := Function.update f w c
      have old (v) (hv : v ∈ S) : g v = f v := Function.update_of_ne (show v ≠ w from fun eq => hw (eq ▸ hv)) c f
      have new : g w = c := Function.update_self ..
      refine ⟨g,?_,?_⟩
      · intro k
        have eq : S.filter (fun v => g v = k) = bin k := filter_congr fun v hv => by rw [old v hv]
        rw [filter_insert,new,eq]; split_ifs with h
        · subst k; exact (card_insert_le ..).trans room
        · exact cap k
      · intro v hv j hj ne eq
        rcases mem_insert.mp hv with vw|hV <;> rcases mem_insert.mp hj with jw|hJ
        · exact (ne (vw.trans jw.symm)).elim
        · subst v; exact safe j ((old j hJ).symm.trans (eq.symm.trans new))
        · subst j; exact fun h => safe v ((old v hV).symm.trans (eq.trans new)) (P.clash_symm h)
        · exact good v hV j hJ ne ((old v hV).symm.trans (eq.trans (old j hJ)))
  obtain ⟨f,hc,hg⟩ := run univ
  exact ⟨f,hc,fun v w => hg v (mem_univ _) w (mem_univ _)⟩
end
end EG.Ct.Pairs
