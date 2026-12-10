import Submission.HeavyDefs

/-! Selecting a fan from a supply of paths at each of its centers. -/

namespace Erdos571.Lift

open Finset

namespace FanSelect

variable {V : Type} [Fintype V] {G : SimpleGraph V} {i : ℕ}

private theorem mem_candidates {Y F : Finset V} {v : V} {p : Row V i} :
    p ∈ candidates G Y F i v ↔
      Row.isPath G p ∧ p.first = v ∧ p.last ∈ Y ∧ Disjoint p.verts F := by
  classical
  simp [candidates, Row.paths]

variable [DecidableRel G.Adj]

/-- With both the start and the vertex at `t.succ` prescribed, a walk can
be encoded by all of its neighbor choices *except* the one at `t`. -/
private theorem card_fixed_position {δ : ℕ} (hmax : ∀ v, G.degree v ≤ δ)
    (P : Finset (Row V i)) (v w : V) (t : Fin i)
    (hwalk : ∀ p ∈ P, Row.isWalk G p) (hstart : ∀ p ∈ P, p.first = v)
    (hpos : ∀ p ∈ P, p t.succ = w) : P.card ≤ δ^(i-1) := by
  classical
  have canLabel (a : V) : Nonempty (G.neighborSet a ↪ Fin δ) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [G.card_neighborSet_eq_degree, Fintype.card_fin]
      exact hmax a)
  let label (a : V) := (canLabel a).some
  let encode (p : ↥P) (k : {k : Fin i // k ≠ t}) : Fin δ :=
    label (p.val k.val.castSucc) ⟨p.val k.val.succ, hwalk p.val p.property k.val⟩
  have recover {a b c d : V} (hab : a = b) (hac : G.Adj a c) (hbd : G.Adj b d)
      (he : label a ⟨c, hac⟩ = label b ⟨d, hbd⟩) : c = d := by
    subst b
    exact congrArg Subtype.val ((label a).injective he)
  have hinj : Function.Injective encode := by
    intro p q he
    apply Subtype.ext
    funext j
    induction j using Fin.induction with
    | zero => exact (hstart p.val p.property).trans (hstart q.val q.property).symm
    | succ k ih =>
      by_cases hk : k = t
      · subst k
        exact (hpos p.val p.property).trans (hpos q.val q.property).symm
      · exact recover ih (hwalk p.val p.property k) (hwalk q.val q.property k)
          (congrFun he ⟨k, hk⟩)
  have hc := Fintype.card_le_of_injective encode hinj
  simpa [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq] using hc

open Classical in
/-- Hitting a prescribed vertex after the start costs at most `i * δ^(i-1)` candidates. -/
theorem candidates_hit_le {δ : ℕ} (hmax : ∀ v, G.degree v ≤ δ)
    (Y F : Finset V) (v w : V) :
    ((candidates G Y F i v).filter (fun p => w ∈ p.after)).card ≤ i * δ^(i-1) := by
  classical
  let C := candidates G Y F i v
  let hit (t : Fin i) := C.filter fun p => p t.succ = w
  calc
    _ ≤ (univ.biUnion hit).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hpC, hw⟩ := mem_filter.mp hp
      obtain ⟨t, _, ht⟩ := mem_image.mp hw
      exact mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨hpC, ht⟩⟩
    _ ≤ (univ : Finset (Fin i)).card * δ^(i-1) := by
      apply card_biUnion_le_card_mul
      intro t _
      exact card_fixed_position hmax (hit t) v w t
        (fun p hp => (mem_candidates.mp (mem_filter.mp hp).1).1.1)
        (fun p hp => (mem_candidates.mp (mem_filter.mp hp).1).2.1)
        (fun p hp => (mem_filter.mp hp).2)
    _ = _ := by simp

open Classical in
/-- Choose one arm whose vertices after the start avoid all of `R`. -/
private theorem clean_arm {δ K : ℕ} (hmax : ∀ v, G.degree v ≤ δ)
    {Y F : Finset V} {z v : V} (hs : Supply G Y F i δ (K*i) z v)
    (R : Finset V) (hR : R.card ≤ K) :
    ∃ p ∈ candidates G Y (insert z F) i v, Disjoint p.after R := by
  classical
  by_cases hi : i = 0
  · subst i
    let p : Row V 0 := fun _ => v
    refine ⟨p, mem_candidates.mpr ⟨⟨fun t => t.elim0, fun _ _ _ => Fin.ext (by omega)⟩,
      rfl, hs.2.2.1 rfl, disjoint_left.mpr ?_⟩, by simp [Row.after]⟩
    intro u hu hF
    obtain ⟨t, _, rfl⟩ := mem_image.mp hu
    exact (mem_insert.mp hF).elim (fun he => hs.1.ne he.symm) hs.2.1
  · let C := candidates G Y (insert z F) i v
    let bad (w : V) := C.filter fun p => w ∈ p.after
    have hb : (R.biUnion bad).card ≤ (K*i)*δ^(i-1) := calc
      _ ≤ R.card * (i*δ^(i-1)) := card_biUnion_le_card_mul _ _ _
        (fun w _ => candidates_hit_le hmax Y (insert z F) v w)
      _ ≤ K * (i*δ^(i-1)) := Nat.mul_le_mul_right _ hR
      _ = _ := (Nat.mul_assoc _ _ _).symm
    have hc : (R.biUnion bad).card < C.card := hb.trans_lt (hs.2.2.2 (Nat.pos_of_ne_zero hi))
    obtain ⟨p, hp, hn⟩ := exists_mem_notMem_of_card_lt_card hc
    refine ⟨p, hp, disjoint_left.mpr ?_⟩
    intro w hw hwR
    exact hn (mem_biUnion.mpr ⟨w, hwR, mem_filter.mpr ⟨hp, hw⟩⟩)

omit [Fintype V] in
private theorem card_after_le (p : Row V i) : p.after.card ≤ i := by
  classical
  simpa [Row.after] using (card_image_le (f := fun t : Fin i => p t.succ) (s := univ))

open Classical in
/-- Pack arms indexed by `T`, reserving the fixed set `U` (all centers) and
the positive-index vertices of arms at indices already processed. -/
private theorem pack {J : Type} [Fintype J] {Y F : Finset V} {z : V} {δ K : ℕ}
    (hmax : ∀ v, G.degree v ≤ δ) (U : Finset V) (x : J → V)
    (hK : U.card + Fintype.card J * i ≤ K)
    (hs : ∀ j, Supply G Y F i δ (K*i) z (x j)) (T : Finset J) :
    ∃ p : J → Row V i,
      (∀ j ∈ T, p j ∈ candidates G Y (insert z F) i (x j) ∧ Disjoint (p j).after U) ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (p a).after (p b).after := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ _ => z, by simp, by simp⟩
  | @insert a T _ ih =>
    obtain ⟨p, hp, hpair⟩ := ih
    let used := T.biUnion (fun j => (p j).after)
    have hused : used.card ≤ T.card * i :=
      card_biUnion_le_card_mul _ _ _ fun j _ => card_after_le (p j)
    have hbudget : (U ∪ used).card ≤ K := calc
      _ ≤ U.card + used.card := card_union_le ..
      _ ≤ U.card + Fintype.card J * i := Nat.add_le_add_left
        (hused.trans (Nat.mul_le_mul_right i T.card_le_univ)) _
      _ ≤ K := hK
    obtain ⟨r, hr, hd⟩ := clean_arm hmax (hs a) (U ∪ used) hbudget
    have hU : Disjoint r.after U := hd.mono_right subset_union_left
    have hdj (j : J) (hj : j ∈ T) : Disjoint r.after (p j).after := hd.mono_right (by
      intro w hw
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, hw⟩))
    let p' (j : J) := if j = a then r else p j
    refine ⟨p', ?_, ?_⟩
    · intro j hj
      by_cases hja : j = a
      · subst j
        simpa [p'] using And.intro hr hU
      · simpa [p', hja] using hp j ((mem_insert.mp hj).resolve_left hja)
    · intro j hj k hk hne
      by_cases hja : j = a
      · subst j
        simpa [p', hne.symm] using hdj k ((mem_insert.mp hk).resolve_left hne.symm)
      · have hjT := (mem_insert.mp hj).resolve_left hja
        by_cases hka : k = a
        · subst k
          simpa [p', hja] using (hdj j hjT).symm
        · simpa [p', hja, hka] using hpair j hjT k ((mem_insert.mp hk).resolve_left hka) hne

omit [DecidableRel G.Adj] [Fintype V] in
private theorem support_avoids {M D : Type} [Fintype M] [Fintype D] {Y F : Finset V}
    (f : Fan G Y i M D) (hz : f.z ∉ F) (hb : ∀ w, f.b w ∉ F)
    (hp : ∀ w e, Disjoint (f.p w e).verts F) : Disjoint f.support F := by
  classical
  apply disjoint_left.mpr
  intro u hu huF
  rcases mem_insert.mp hu with rfl | hu
  · exact hz huF
  rcases mem_union.mp hu with hu | hu
  · obtain ⟨w, _, rfl⟩ := mem_image.mp hu
    exact hb w huF
  · obtain ⟨w, _, hw⟩ := mem_biUnion.mp hu
    obtain ⟨e, _, he⟩ := mem_biUnion.mp hw
    exact disjoint_left.mp (hp w e) he huF

end FanSelect

/-- A bounded supply per center suffices to select all arms with pairwise
disjoint tails and with support avoiding `F`. -/
theorem select_fan (M D : Type) [Fintype M] [Fintype D] (i : ℕ) :
    ∃ B : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (δ : ℕ) (Y F : Finset V) (z : V) (S : Finset V),
      (∀ v, G.degree v ≤ δ) → z ∉ F → Fintype.card M ≤ S.card →
      (∀ v ∈ S, Supply G Y F i δ B z v) → ∃ f : Fan G Y i M D, Disjoint f.support F := by
  classical
  let K := Fintype.card M + Fintype.card (M × D) * i
  refine ⟨K*i, ?_⟩
  intro V _ G _ δ Y F z S hmax hz hsize hS
  obtain ⟨b, hb⟩ := Function.Embedding.exists_of_card_le_finset hsize
  have hs (w : M) := hS (b w) (hb ⟨w, rfl⟩)
  let U := univ.image b
  have hbU (w : M) : b w ∈ U := mem_image_of_mem b (mem_univ w)
  have hK : U.card + Fintype.card (M × D) * i ≤ K := by
    apply Nat.add_le_add_right
    simpa [U] using (card_image_le (s := univ) (f := (b : M → V)))
  obtain ⟨p, hp, hpair⟩ := FanSelect.pack hmax U (fun a : M × D => b a.1) hK
    (fun a => hs a.1) univ
  have hrow (w : M) (e : D) := FanSelect.mem_candidates.mp (hp (w,e) (mem_univ _)).1
  let f : Fan G Y i M D := {
    z := z
    b := b
    spoke := fun w => (hs w).1
    p := fun w e => p (w,e)
    walk := fun w e => (hrow w e).1
    left := fun w e => (hrow w e).2.1
    tip := fun w e => (hrow w e).2.2.1
    zero := fun h w => (hs w).2.2.1 h
    az := fun w e h => disjoint_left.mp (hrow w e).2.2.2 h (mem_insert_self ..)
    ab := fun w e w' h => disjoint_left.mp (hp (w,e) (mem_univ _)).2 h (hbU w')
    aa := fun w e w' e' hne => hpair (w,e) (mem_univ _) (w',e') (mem_univ _) hne }
  exact ⟨f, FanSelect.support_avoids f hz (fun w => (hs w).2.1)
    (fun w e => (hrow w e).2.2.2.mono_right (subset_insert ..))⟩

end Erdos571.Lift
