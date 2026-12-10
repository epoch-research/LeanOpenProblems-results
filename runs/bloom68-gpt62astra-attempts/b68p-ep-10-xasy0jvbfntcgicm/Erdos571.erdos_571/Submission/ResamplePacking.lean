import Submission.ResampleCycles

/-! Extract disjoint arm interiors from simple cycles, and select paths from local
packings while avoiding a fixed core and previously selected path interiors. -/

namespace Erdos571.Resampling
open Function

variable {X : Type} {G : SimpleGraph X} {k : ℕ} {ab : X × X}

/-- Index the two common endpoints by their apex labels. -/
def apex (ab : X × X) : Bool → X
  | false => ab.1
  | true => ab.2

private def apexPos (k : ℕ) : Bool → Fin (k+2)
  | false => 0
  | true => Fin.last (k+1)

@[simp] private theorem arm_apexPos (p : Arm G k ab) (b : Bool) :
    p.val.val (apexPos k b) = apex ab b := by
  cases b
  · exact p.property.1
  · exact p.property.2

/-- List the apices once and all the interiors of all the arms. -/
def armVertices {I : Type} (p : I → Arm G k ab) : Bool ⊕ (I × Fin k) → X :=
  Sum.elim (apex ab) (fun it => (p it.1).val.val (mid it.2))

/-- Pairwise simple closed walks give a packing (no coincidences, even with either apex). -/
theorem armVertices_injective {I : Type} [Nontrivial I] (p : I → Arm G k ab)
    (hs : ∀ i j, i ≠ j → Injective (join (p i, p j)).val) : Injective (armVertices p) := by
  have hi (i : I) : Injective (p i).val.val := by
    obtain ⟨j,hji⟩ := exists_ne i
    intro u v huv
    have h := hs i j hji.symm (show (join (p i, p j)).val (front u) =
      (join (p i, p j)).val (front v) by simpa only [join_front] using huv)
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  apply Injective.sumElim
  · apply Bool.injective_iff.mpr
    let i : I := Classical.arbitrary I
    intro he
    have h := hi i (show (p i).val.val 0 = (p i).val.val (Fin.last (k+1)) from
      ((p i).property.1.trans he).trans (p i).property.2.symm)
    have hv := congrArg Fin.val h
    simp at hv
  · rintro ⟨i,t⟩ ⟨j,u⟩ he
    change (p i).val.val (mid t) = (p j).val.val (mid u) at he
    by_cases hij : i = j
    · subst j
      apply congrArg (Prod.mk i); apply Fin.ext
      have hmid := congrArg Fin.val (hi i he)
      exact Nat.add_right_cancel (show t.val+1 = u.val+1 from hmid)
    · have h := hs i j hij (((join_front (p i,p j) (mid t)).trans he).trans
        (join_back (p i,p j) (mid u)).symm)
      exact False.elim (front_mid_ne_back_mid _ _ h)
  · rintro b ⟨i,t⟩ he
    change apex ab b = (p i).val.val (mid t) at he
    have h := congrArg Fin.val (hi i ((arm_apexPos (p i) b).trans he))
    have ht := t.isLt
    cases b <;> simp [apexPos,mid] at h
    omega

/-- On the false side take the first interior, and on the true side take the last. -/
def branchIdx (hk : 0 < k) (b : Bool) : Fin k := if b then lastMid hk else firstMid hk

theorem apex_adj_branch (hk : 0 < k) (p : Arm G k ab) (b : Bool) :
    G.Adj (apex ab b) (p.val.val (mid (branchIdx hk b))) := by
  cases b with
  | false =>
    change G.Adj ab.1 (p.val.val (mid (firstMid hk)))
    have h := p.val.property (0 : Fin (k+1))
    change G.Adj (p.val.val 0) (p.val.val (mid (firstMid hk))) at h
    simpa only [p.property.1] using h
  | true =>
    have h : (Fin.last k).castSucc = mid (lastMid hk) := by
      apply Fin.ext; dsimp [mid,lastMid]; omega
    change G.Adj ab.2 (p.val.val (mid (lastMid hk)))
    simpa only [Fin.succ_last, h, p.property.2] using (p.val.property (Fin.last k)).symm

section Select
variable {C E J T : Type} [Fintype C] [Fintype E] [Fintype J] [Fintype T]

/-- At most `card A` different members of a packing meet the old vertex list. -/
private theorem exists_miss {A : Type} [Fintype A] (old : A → X) (pts : T × J → X)
    (hp : Injective pts) (hlt : Fintype.card A < Fintype.card T) :
    ∃ t, ∀ j a, pts (t,j) ≠ old a := by
  classical
  by_contra! hn
  choose j a h using hn
  have ha : Injective a := by
    intro t t' he
    exact congrArg Prod.fst (hp ((h t).trans ((congrArg old he).trans (h t').symm)))
  exact (not_le_of_gt hlt) (Fintype.card_le_of_injective a ha)

/-- For each edge, select a member of its packing. All the selected interiors avoid
one another and the core. No relation between packings for different edges is needed. -/
theorem select_packed (core : C → X) (hcore : Injective core) (pts : E → T × J → X)
    (hp : ∀ e, Injective (pts e)) (hT : Fintype.card (C ⊕ (E × J)) < Fintype.card T) :
    ∃ f : E → T, Injective (Sum.elim core (fun ej : E × J => pts ej.1 (f ej.1, ej.2))) := by
  classical
  have : Nonempty T := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hT)
  let ok (s : Finset E) (f : E → T) : Prop :=
    (∀ e ∈ s, ∀ j c, pts e (f e,j) ≠ core c) ∧
    (∀ e ∈ s, ∀ d ∈ s, e ≠ d → ∀ i j, pts e (f e,i) ≠ pts d (f d,j))
  have aux (s : Finset E) : ∃ f, ok s f := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary T, by simp [ok]⟩
    | insert e s hes ih =>
      obtain ⟨f,hc,hd⟩ := ih
      obtain ⟨u,hu⟩ := exists_miss (Sum.elim core (fun q : E × J => pts q.1 (f q.1,q.2)))
        (pts e) (hp e) hT
      have hne {d : E} (hd : d ∈ s) : d ≠ e := fun h => hes (h ▸ hd)
      refine ⟨Function.update f e u, ?_, ?_⟩
      · intro d hm i c
        rcases Finset.mem_insert.mp hm with rfl | hm
        · rw [Function.update_self]; exact hu i (.inl c)
        · rw [Function.update_of_ne (hne hm)]; exact hc d hm i c
      · intro d hm d' hm' hdd i j
        rcases Finset.mem_insert.mp hm with rfl | hm
        · have h' : d' ∈ s := (Finset.mem_insert.mp hm').resolve_left hdd.symm
          rw [Function.update_self, Function.update_of_ne (hne h')]; exact hu i (.inr (d',j))
        · rcases Finset.mem_insert.mp hm' with rfl | hm'
          · rw [Function.update_self, Function.update_of_ne hdd]; exact (hu j (.inr (d,i))).symm
          · rw [Function.update_of_ne (hne hm), Function.update_of_ne (hne hm')]
            exact hd d hm d' hm' hdd i j
  obtain ⟨f,hc,hd⟩ := aux Finset.univ
  refine ⟨f, hcore.sumElim ?_ ?_⟩
  · rintro ⟨e,i⟩ ⟨d,j⟩ he
    change pts e (f e,i) = pts d (f d,j) at he
    by_cases h : e = d
    · subst d
      have hij := congrArg Prod.snd (hp e he)
      exact congrArg (Prod.mk e) hij
    · exact False.elim (hd e (Finset.mem_univ _) d (Finset.mem_univ _) h i j he)
  · rintro c ⟨e,j⟩; exact (hc e (Finset.mem_univ _) j c).symm

end Select
end Erdos571.Resampling
