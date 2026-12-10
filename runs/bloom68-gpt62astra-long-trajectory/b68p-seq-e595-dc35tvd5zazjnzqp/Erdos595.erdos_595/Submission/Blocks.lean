import Submission.Context

/-!
# Matched blocks on a well-ordered set of levels

Histories label the finite subsets of the level set injectively. At level `j`,
the two rows read the leaves strictly below `j`, respectively without and with
`j` inserted. The matching construction keeps the whole history outside a
single small set of labels that accounts for all the colorings.
-/

namespace Erdos595.Construction

universe u

open Set Function Cardinal

variable {I C K : Type u}

/-- Finite leaves supported strictly below a level (including the empty leaf). -/
private abbrev Leaf [LinearOrder I] (j : I) := {s : Finset I // s.max < (j : WithBot I)}

private def leftRow [LinearOrder I] (f : Finset I → K) (j : I) : Leaf j → K :=
  fun t => f t.val

private def rightRow [LinearOrder I] (f : Finset I → K) (j : I) : Leaf j → K :=
  fun t => f (insert j t.val)

private theorem rows_ne [LinearOrder I] (f : Finset I ↪ K) (j : I) :
    leftRow f j ≠ rightRow f j := by
  intro h
  have e : (∅ : Finset I) = insert j ∅ := f.injective (congrFun h ⟨∅, by simp⟩)
  simp at e

private theorem rows_res [LinearOrder I] {f g : Finset I → K} {i j : I} (hij : i < j)
    (h : leftRow f j = leftRow g j) :
    leftRow f i = leftRow g i ∧ rightRow f i = rightRow g i := by
  have hij' : (i : WithBot I) < j := WithBot.coe_lt_coe.mpr hij
  constructor
  · funext t
    exact congrFun h ⟨t.val, t.prop.trans hij'⟩
  · funext t
    exact congrFun h ⟨insert i t.val, by simpa only [Finset.max_insert, max_eq_left t.prop.le] using hij'⟩

private structure Clean {L : Type u} (W : Set K) (p : L → K) : Prop where
  inj : Injective p
  outside : ∀ t, p t ∉ W

private structure Partner {L : Type u} (W : Set K) (b : (L → K) → C) (p q : L → K) : Prop where
  clean : Clean W q
  separate : ∀ s t, q s ≠ p t
  same : b p = b q

private theorem small_union {A : Type u} {κ : Cardinal.{u}} (hω : ℵ₀ ≤ κ) (hA : #A ≤ κ)
    (U : A → Set K) (hs : ∀ a, #(U a) ≤ κ) : #(⋃ a, U a) ≤ κ :=
  (mk_iUnion_le U).trans ((mul_le_mul' hA (ciSup_le' hs)).trans_eq (mul_eq_self hω))

/-- Collect one small hitting set for each level and color for which one exists.
An injective prefix missing their union belongs to a class with no small hitting
set, so a same-colored mate can miss both the union and the prefix itself. -/
private theorem choose_partners {L : I → Type u} {κ : Cardinal.{u}} (hω : ℵ₀ ≤ κ)
    (hI : #I ≤ κ) (hC : #C ≤ κ) (hL : ∀ j, #(L j) ≤ κ) (hK : κ < #K)
    (b : (j : I) → (L j → K) → C) :
    ∃ (W : Set K) (a : K) (peer : (j : I) → (L j → K) → L j → K),
      a ∉ W ∧ ∀ j p, Clean W p → Partner W (b j) p (peer j p) := by
  classical
  let Hit (j : I) (c : C) (U : Set K) :=
    ∀ r : L j → K, Injective r → b j r = c → ∃ t, r t ∈ U
  have pool (j : I) (c : C) : ∃ U : Set K, #U ≤ κ ∧
      ((∃ V : Set K, #V ≤ κ ∧ Hit j c V) → Hit j c U) := by
    by_cases h : ∃ V : Set K, #V ≤ κ ∧ Hit j c V
    · obtain ⟨V, hs, hv⟩ := h
      exact ⟨V, hs, fun _ => hv⟩
    · exact ⟨∅, by simp, fun e => (h e).elim⟩
  choose M hM using pool
  let W : Set K := ⋃ j, ⋃ c, M j c
  have hW : #W ≤ κ := small_union hω hI _ fun j =>
    small_union hω hC _ fun c => (hM j c).1
  obtain ⟨a, ha⟩ : ∃ a, a ∉ W := by
    by_contra! h
    exact hK.not_ge (by simpa [eq_univ_of_forall h] using hW)
  have mates (j : I) (p : L j → K) (hp : Clean W p) : ∃ q, Partner W (b j) p q := by
    let U := W ∪ range p
    have hU : #U ≤ κ := (mk_union_le _ _).trans
      ((add_le_add hW (mk_range_le.trans (hL j))).trans_eq (add_eq_self hω))
    have miss : ¬Hit j (b j p) U := by
      intro h
      obtain ⟨t, ht⟩ := (hM j (b j p)).2 ⟨U, hU, h⟩ p hp.inj rfl
      exact hp.outside t (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨b j p, ht⟩⟩)
    unfold Hit at miss
    push Not at miss
    obtain ⟨q, hq, hc, hm⟩ := miss
    refine ⟨q, ⟨hq, fun t ht => hm t (Or.inl ht)⟩, ?_, hc.symm⟩
    intro s t he
    exact hm s (Or.inr ⟨t, he.symm⟩)
  let peer (j : I) (p : L j → K) := if h : Clean W p then (mates j p h).choose else p
  refine ⟨W, a, peer, ha, fun j p hp => ?_⟩
  simpa only [peer, dif_pos hp] using (mates j p hp).choose_spec

/-- Erasing the maximum gives exactly the index in the new right row. -/
private def eraseTop [LinearOrder I] (s : Finset I) {j : I} (h : s.max = ↑j) : Leaf j :=
  ⟨s.erase j, lt_of_le_of_ne ((Finset.max_mono (Finset.erase_subset j s)).trans_eq h)
    (fun e => Finset.notMem_erase j s (Finset.mem_of_max e))⟩

private theorem leaf_cases [LinearOrder I] {j : I} (s : Finset I) (h : s.max ≤ ↑j) :
    (∃ t : Leaf j, t.val = s) ∨ (∃ t : Leaf j, insert j t.val = s) := by
  rcases h.lt_or_eq with hl | he
  · exact .inl ⟨⟨s, hl⟩, rfl⟩
  · exact .inr ⟨eraseTop s he, Finset.insert_erase (Finset.mem_of_max he)⟩

/-- Recursion on the maximum of a leaf. Every call made in order to read a
left row has strictly smaller maximum than the leaf being written. -/
private theorem fill_leaves [LinearOrder I] [WellFoundedLT I] (a : K)
    (peer : (j : I) → (Leaf j → K) → Leaf j → K) :
    ∃ f : Finset I → K, f ∅ = a ∧ ∀ j, rightRow f j = peer j (leftRow f j) := by
  let F (s : Finset I) (prev : (t : Finset I) → t.max < s.max → K) : K :=
    match h : s.max with
    | ⊥ => a
    | (j : I) => peer j (fun t => prev t.val (t.prop.trans_eq h.symm)) (eraseTop s h)
  let wf : WellFounded (fun s t : Finset I => s.max < t.max) :=
    InvImage.wf Finset.max wellFounded_lt
  let f := wf.fix (C := fun _ => K) F
  have eqf (s) : f s = F s (fun t _ => f t) := wf.fix_eq _ s
  refine ⟨f, (eqf ∅).trans rfl, ?_⟩
  intro j
  funext t
  change f (insert j t.val) = _
  rw [eqf (insert j t.val)]
  dsimp only [F]
  split
  · rename_i h
    rw [Finset.max_insert, max_eq_left t.prop.le] at h
    exact (WithBot.coe_ne_bot h).elim
  · rename_i k h
    have hmax : (insert j t.val).max = (j : WithBot I) :=
      Finset.max_insert.trans (max_eq_left t.prop.le)
    have hjk : j = k := WithBot.coe_inj.mp (hmax.symm.trans h)
    subst k
    exact congrArg (peer j (leftRow f j))
      (Subtype.ext (Finset.erase_insert (Finset.notMem_of_max_lt_coe t.prop)))

/-- The left and right rows partition the leaves up to `j`. Glue their
injectivity and avoidance by induction on the bound, including limit bounds. -/
private theorem clean_history [LinearOrder I] [WellFoundedLT I] {W : Set K} (f : Finset I → K)
    (h0 : f ∅ ∉ W) (step : ∀ j, Clean W (leftRow f j) →
      Clean W (rightRow f j) ∧ ∀ t s, rightRow f j t ≠ leftRow f j s) : Clean W f := by
  let Good (k : WithBot I) := InjOn f {s | s.max ≤ k} ∧ ∀ s : Finset I, s.max ≤ k → f s ∉ W
  have good (k : WithBot I) : Good k := by
    refine wellFounded_lt.induction (C := Good) k ?_
    intro k ih
    cases k using WithBot.recBotCoe with
    | bot =>
      have emp {s : Finset I} (h : s.max ≤ ⊥) : s = ∅ := Finset.max_eq_bot.mp (bot_unique h)
      refine ⟨fun _ hs _ ht _ => (emp hs).trans (emp ht).symm, ?_⟩
      intro s hs
      rwa [emp hs]
    | coe j =>
      have lo : Clean W (leftRow f j) := by
        constructor
        · intro s t e
          exact Subtype.ext ((ih _ (max_lt s.prop t.prop)).1
            (le_max_left s.val.max t.val.max) (le_max_right s.val.max t.val.max) e)
        · exact fun t => (ih _ t.prop).2 t.val le_rfl
      obtain ⟨hi, sep⟩ := step j lo
      constructor
      · intro s hs t ht e
        rcases leaf_cases s hs with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
          rcases leaf_cases t ht with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact congrArg Subtype.val (lo.inj e)
        · exact (sep w v e.symm).elim
        · exact (sep v w e).elim
        · exact congrArg (fun u : Leaf j => insert j u.val) (hi.inj e)
      · intro s hs
        rcases leaf_cases s hs with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · exact lo.outside v
        · exact hi.outside v
  exact ⟨fun {s t} e => (good (max s.max t.max)).1 (le_max_left s.max t.max) (le_max_right s.max t.max) e,
    fun s => (good s.max).2 s le_rfl⟩

/-- On any well-ordered horizon there are coherent pairs of distinct keys
admitting a simultaneously matched history for every family of colorings. -/
theorem blocks_exist (I C : Type u) [LinearOrder I] [WellFoundedLT I] : Nonempty (Blocks I C) := by
  let κ : Cardinal.{u} := max (max ℵ₀ #I) (max #C #(Finset I))
  let K := (Order.succ κ).out
  have hω : ℵ₀ ≤ κ := le_max_of_le_left (le_max_left ..)
  have hI : #I ≤ κ := le_max_of_le_left (le_max_right ..)
  have hC : #C ≤ κ := le_max_of_le_right (le_max_left ..)
  have hL (j : I) : #(Leaf j) ≤ κ := (mk_subtype_le _).trans (le_max_of_le_right (le_max_right ..))
  have hK : κ < #K := (Order.lt_succ κ).trans_eq (mk_out _).symm
  refine ⟨{ X := Finset I ↪ K
            P := fun j => Leaf j → K
            p := fun j x => leftRow x j
            q := fun j x => rightRow x j
            ne := fun j x => rows_ne x j
            res := fun {_ _} hij {_ _} h => rows_res hij h
            avoid := ?_ }⟩
  intro b
  obtain ⟨W, a, peer, ha, hp⟩ := choose_partners hω hI hC hL hK b
  obtain ⟨f, h0, hrow⟩ := fill_leaves a peer
  have mate (j) (h : Clean W (leftRow f j)) : Partner W (b j) (leftRow f j) (rightRow f j) := by
    rw [hrow j]
    exact hp j _ h
  have hf := clean_history (W := W) f (by rwa [h0]) (fun j h => ⟨(mate j h).clean, (mate j h).separate⟩)
  refine ⟨⟨f, hf.inj⟩, fun j => ?_⟩
  exact (mate j ⟨hf.inj.comp Subtype.coe_injective, fun t => hf.outside t.val⟩).same

end Erdos595.Construction
