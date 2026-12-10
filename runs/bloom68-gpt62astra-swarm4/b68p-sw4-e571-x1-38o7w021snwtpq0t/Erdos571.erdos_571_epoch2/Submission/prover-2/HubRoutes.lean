import Submission.Hubs
import Submission.Chain

/-! Route each edge from a hub branch along a rich chain, then backwards along a fan arm. -/

namespace Erdos571.Lift

open SimpleGraph Finset Fintype

namespace HubRoutes

/-- Reserve `U` throughout, charging at most `s+1` more forbidden vertices for each
previously chosen row. Only interiors are reserved: endpoints may be shared. -/
private theorem packRows {V E : Type} [Fintype E] {s : ℕ} (U : Finset V)
    (P : E → Row V s → Prop)
    (pick : ∀ (e : E) (F : Finset V), F.card ≤ U.card + card E * (s+1) →
      ∃ p, P e p ∧ Disjoint p.inner F) (S : Finset E) :
    ∃ p : E → Row V s, (∀ e ∈ S, P e (p e) ∧ Disjoint (p e).inner U) ∧
      (S : Set E).PairwiseDisjoint (fun e => (p e).inner) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun e => (pick e ∅ (by simp)).choose, by simp, by simp⟩
  | @insert e S he ih =>
    obtain ⟨p, hp, hpair⟩ := ih
    let used := S.biUnion fun d => (p d).inner
    have hused : used.card ≤ S.card * (s+1) := by
      apply card_biUnion_le_card_mul
      intro d _
      exact card_image_le.trans (by
        simpa only [Fintype.card_fin] using (card_le_univ (α := Fin (s+1)) _))
    have hroom : (U ∪ used).card ≤ U.card + card E * (s+1) :=
      (card_union_le ..).trans (Nat.add_le_add_left
        (hused.trans (Nat.mul_le_mul_right _ S.card_le_univ)) _)
    obtain ⟨q, hq, hdis⟩ := pick e _ hroom
    obtain ⟨hU, hS⟩ := disjoint_union_right.mp hdis
    let p' := Function.update p e q
    have newRow : p' e = q := Function.update_self ..
    have oldRow (d : E) (hd : d ∈ S) : p' d = p d :=
      Function.update_of_ne (ne_of_mem_of_not_mem hd he) ..
    refine ⟨p', (forall_mem_insert ..).mpr ⟨?_, ?_⟩, ?_⟩
    · simpa only [newRow] using And.intro hq hU
    · intro d hd
      simpa only [oldRow d hd] using hp d hd
    · rw [coe_insert]
      refine (Set.pairwiseDisjoint_insert_of_notMem (show e ∉ (S : Set E) from he)).mpr ⟨?_, ?_⟩
      · apply hpair.mono_on
        intro d hd
        simp only [oldRow d hd, le_refl]
      · intro d hd
        simpa only [newRow, oldRow d hd] using (disjoint_biUnion_right ..).mp hS d hd

end HubRoutes

/-- A hub on the initial side of the alternating chain and a disjoint fan on the
terminal side supply the two apices and branches of a system of routes. -/
theorem hubs_routes {W E : Type} [Fintype W] [Fintype E] (l r : E → W) (side : W → Bool)
    (hl : ∀ e, side (l e) = false) (hr : ∀ e, side (r e) = true)
    (h j i : ℕ) (hh : 0 < h) (hj : 0 < j) :
    ∃ T : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (X Y : Finset V) (L : ℕ)
      (a : Hub G (if h % 2 = 1 then X else Y) W) (f : Fan G Y i W E),
      Disjoint a.support f.support → T ≤ L → T ≤ X.card → T ≤ Y.card → Disjoint X Y →
      (∀ x ∈ X, ∀ y ∈ Y, Rich G j L x y) → Nonempty (Routes G l r side (h*j+i)) := by
  classical
  let B := card W + 1 + (card W + card W * (card E * (i+1)) + 1)
  obtain ⟨T, hT⟩ := rich_chain j h (B + card E * (h*j+1)) hj hh
  refine ⟨T, ?_⟩
  intro V _ G X Y L a f hsep hL hX hY hxy hrich
  -- Reserve both supports when packing the hub-to-tip chains.
  let U := a.support ∪ f.support
  have hU : U.card ≤ B :=
    (card_union_le ..).trans (Nat.add_le_add a.support_card_le f.support_card_le)
  have ha (w : W) : a.b w ∈ a.support :=
    mem_insert_of_mem (mem_image_of_mem a.b (mem_univ w))
  let arm (e : E) := f.p (r e) e
  have armMem (e : E) : (arm e).verts ⊆ f.support := by
    intro v hv
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨r e, mem_univ _, mem_biUnion.mpr ⟨e, mem_univ _, hv⟩⟩))
  have startAvoid (e : E) : a.b (l e) ∉ (arm e).verts :=
    fun hv => disjoint_left.mp hsep (ha _) (armMem e hv)
  let good (e : E) (p : Row V (h*j)) :=
    Row.isPath G p ∧ p.first = a.b (l e) ∧ p.last = (arm e).last
  have pick (e : E) (F : Finset V) (hF : F.card ≤ U.card + card E * (h*j+1)) :
      ∃ p, good e p ∧ Disjoint p.inner F := by
    have hx : if h % 2 = 1 then a.b (l e) ∈ X else a.b (l e) ∈ Y := by
      split <;> rename_i hc <;> simpa [hc] using a.mem (l e)
    obtain ⟨p, hp, h₀, h₁, hd⟩ := hT G X Y F L (a.b (l e)) (arm e).last hL hX hY
      (hF.trans (Nat.add_le_add_right hU _)) hxy hrich hx (f.tip _ _)
      (fun eq => startAvoid e (eq ▸ RowJoin.mem_verts (arm e) (Fin.last i)))
    exact ⟨p, ⟨hp, h₀, h₁⟩, hd⟩
  obtain ⟨p, hpack, hpair⟩ := HubRoutes.packRows U good pick univ
  have hp (e : E) := (hpack e (mem_univ _)).1
  have clean (e : E) := (hpack e (mem_univ _)).2
  have avoidArm (e d : E) : Disjoint (p e).inner (arm d).verts :=
    (clean e).mono_right ((armMem d).trans subset_union_right)
  -- Joining at the tip adds only vertices in `arm.after` to the interior.
  choose q hq h₀ h₁ hinner using fun e => join_arm (p e) (arm e) (hp e).1 (f.walk _ _)
    (hp e).2.2 (avoidArm e e) (by rw [(hp e).2.1]; exact startAvoid e)
  have afterVerts (e : E) : (arm e).after ⊆ (arm e).verts := by
    intro v hv
    obtain ⟨t, _, rfl⟩ := mem_image.mp hv
    exact RowJoin.mem_verts (arm e) t.succ
  have avoid (e : E) {v : V} (hv : v ∈ U) (hn : v ∉ (arm e).after) : v ∉ (q e).inner :=
    fun hi => (mem_union.mp (hinner e hi)).elim (disjoint_right.mp (clean e) hv) hn
  have avoidHub (e : E) {v : V} (hv : v ∈ a.support) : v ∉ (q e).inner :=
    avoid e (mem_union_left _ hv) fun ht => disjoint_left.mp hsep hv (armMem e (afterVerts e ht))
  have haz : a.z ∈ a.support := mem_insert_self ..
  have hfz : f.z ∈ f.support := mem_insert_self ..
  have hf (w : W) : f.b w ∈ f.support :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem f.b (mem_univ w)))
  let apex : Bool ↪ V := ⟨fun c => if c then f.z else a.z, by
    have ne := hsep.forall_ne_finset haz hfz
    intro c d eq
    cases c <;> cases d <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim⟩
  let branch : W ↪ V := ⟨fun w => if side w then f.b w else a.b w, by
    intro u v eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact f.b.injective eq
    · exact (hsep.forall_ne_finset (ha v) (hf u) eq.symm).elim
    · exact (hsep.forall_ne_finset (ha u) (hf v) eq).elim
    · exact a.b.injective eq⟩
  have apex_apply (c : Bool) : apex c = (if c then f.z else a.z) := rfl
  have branch_apply (w : W) : branch w = (if side w then f.b w else a.b w) := rfl
  refine ⟨{
    a := apex, b := branch, ab := ?_, spoke := ?_, p := q, walk := hq
    left := fun e => by simpa [branch_apply, hl] using (h₀ e).trans (hp e).2.1
    right := fun e => by simpa [branch_apply, hr] using (h₁ e).trans (f.left _ _)
    ia := ?_, ib := ?_, ii := ?_ }⟩
  · intro c w
    cases c <;> cases hw : side w <;>
      simp [apex_apply, branch_apply, hw, (a.spoke w).ne, (f.spoke w).ne,
        hsep.forall_ne_finset haz (hf w), (hsep.forall_ne_finset (ha w) hfz).symm]
  · intro w
    cases hw : side w <;> simp [apex_apply, branch_apply, hw, a.spoke, f.spoke]
  · intro e c
    cases c
    · exact avoidHub e haz
    · exact avoid e (mem_union_right _ hfz) fun hv => f.az _ _ (afterVerts e hv)
  · intro e w
    cases hw : side w
    · simpa [branch_apply, hw] using avoidHub e (ha w)
    · simpa [branch_apply, hw] using avoid e (mem_union_right _ (hf w)) (f.ab _ _ w)
  · intro e d hed
    have mixed (x y : E) := (avoidArm x y).mono_right (afterVerts y)
    apply Disjoint.mono (hinner e) (hinner d)
    exact disjoint_union_left.mpr ⟨
      disjoint_union_right.mpr ⟨hpair (mem_univ _) (mem_univ _) hed, mixed e d⟩,
      disjoint_union_right.mpr ⟨(mixed d e).symm,
        f.aa _ _ _ _ (fun eq => hed (congrArg Prod.snd eq))⟩⟩

end Erdos571.Lift
