import Submission.PathBlocks
import Submission.PathRealize

/-! # Bounded endpoint congestion for simple-path decomposition of every finite graph -/

open SimpleGraph
namespace Erdos184.PathTools

noncomputable section

private theorem orderedSlots {D C : Type*} [Fintype D] (loc : D → C) (key : D → ℕ)
    (hinj : ∀ x y, loc x = loc y → key x = key y → x = y) :
    ∃ B : Slots D C, B.loc = loc ∧
      ∀ x y, loc x = loc y → B.idx x < B.idx y → key x < key y := by
  classical
  let F (c : C) := (Finset.univ.filter (fun d => loc d = c)).image key
  let enum (c : C) : Fin (F c).card ≃o (F c) := (F c).orderIsoOfFin rfl
  have hm (x : D) : key x ∈ F (loc x) := by
    exact Finset.mem_image.mpr ⟨x,by simp,rfl⟩
  let idxF (c : C) (x : D) (hx : loc x = c) := (enum c).symm (⟨key x,hx ▸ hm x⟩ : F c)
  let idx (x : D) := (idxF (loc x) x rfl).val
  have hh {c : C} {x : D} (hx : loc x = c) : (idxF c x hx).val = idx x := by subst c; rfl
  have hkey (x : D) : (enum (loc x) (idxF _ x rfl)).val = key x := by simp [idxF]
  let B : Slots D C := {
    loc := loc
    size := fun c => (F c).card
    idx := idx
    lt_size := fun x => (idxF _ x rfl).isLt
    slot_exists := by
      intro c i hi
      let a := enum c ⟨i,hi⟩
      obtain ⟨x,hx,hk⟩ := Finset.mem_image.mp a.2
      have hl : loc x = c := (Finset.mem_filter.mp hx).2
      have he : idxF c x hl = ⟨i,hi⟩ := by
        apply (enum c).injective; apply Subtype.ext
        simp only [idxF,OrderIso.apply_symm_apply]
        exact hk
      exact ⟨x,hl,(hh hl).symm.trans (congrArg Fin.val he)⟩
    slot_ext := by
      intro x y h he
      apply hinj _ _ h
      have hx : idxF (loc y) x h = idxF (loc y) y rfl := Fin.ext ((hh h).trans he)
      have he' := congrArg (fun a => (enum (loc y) a).val) hx
      simpa [idxF] using he'
  }
  refine ⟨B,rfl,?_⟩
  intro x y h hlt
  change idx x < idx y at hlt
  have hex : idxF (loc y) x h < idxF _ y rfl := by change _ < (idx y); rwa [hh h]
  have hlt' := (enum (loc y)).strictMono hex
  change ((enum _ (idxF (loc y) x h)).val < (enum _ (idxF (loc y) y rfl)).val) at hlt'
  simpa [idxF] using hlt'

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

set_option maxHeartbeats 800000 in
theorem exists_bounded_path_partition : BoundedPathPartition G 6 := by
  classical
  let rank (v : V) := ((Fintype.equivFin V) v).val
  let n := Fintype.card V
  have hrinj : Function.Injective rank := fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)
  have hrlt (v : V) : rank v < n := ((Fintype.equivFin V) v).isLt
  let low (d : G.Dart) := decide (rank d.snd < rank d.fst)
  let loc (d : G.Dart) := (d.fst, low d)
  let key (d : G.Dart) := if low d then rank d.snd else n - rank d.snd
  have hl (x y : G.Dart) (h : loc x = loc y) : x.fst = y.fst ∧ low x = low y :=
    ⟨congrArg (fun z : V × Bool => z.1) h,congrArg (fun z : V × Bool => z.2) h⟩
  have hkinj (x y : G.Dart) (h : loc x = loc y) (he : key x = key y) : x = y := by
    apply Dart.ext; apply Prod.ext (hl x y h).1; apply hrinj
    have ha := hrlt x.snd; have hb := hrlt y.snd
    dsimp only [key] at he
    rw [(hl x y h).2] at he
    split at he <;> omega
  obtain ⟨B,hBloc,hidx⟩ := orderedSlots loc key hkinj
  obtain ⟨sg,hrev,hm⟩ := B.exists_sign Dart.symm Dart.symm_involutive Dart.symm_ne
  let E := {d : G.Dart // sg d = true}
  let rel : E → E → Prop := B.Step sg Dart.symm
  have hnest : ∀ x y : E, rel x y → Nested rank x.1 y.1 := by
    intro x y h
    change B.Step sg Dart.symm x y at h
    have he := h.1
    rw [hBloc] at he
    have hxy := hl _ _ he
    change x.1.snd = y.1.fst ∧ _
    refine ⟨hxy.1,?_⟩
    have hblock := h.2.1
    have hix : B.idx x.1.symm < B.idx y := by unfold Slots.block at hblock; omega
    have hk := hidx _ _ he hix
    dsimp only [key] at hk
    have hlx := hxy.2
    rw [hlx] at hk
    have hneq : rank x.1.fst ≠ rank x.1.snd := fun h' => x.1.fst_ne_snd (hrinj h')
    have hyneq : rank y.1.fst ≠ rank y.1.snd := fun h' => y.1.fst_ne_snd (hrinj h')
    have heq : rank x.1.snd = rank y.1.fst := congrArg rank hxy.1
    have ha := hrlt x.1.fst; have hb := hrlt y.1.snd
    cases hy : low y.1 with
    | true =>
      have hly : rank y.1.snd < rank y.1.fst := of_decide_eq_true hy
      simp only [hy,if_true] at hk
      change rank x.1.fst < rank y.1.snd at hk
      exact Or.inl ⟨hk,by omega⟩
    | false =>
      have hly : ¬rank y.1.snd < rank y.1.fst := of_decide_eq_false hy
      simp only [hy,if_false,Bool.false_eq_true] at hk
      change n-rank x.1.fst < n-rank y.1.snd at hk
      exact Or.inr ⟨by omega,by omega⟩
  let w (e : E) := max (rank e.1.fst) (rank e.1.snd) - min (rank e.1.fst) (rank e.1.snd)
  have hdrop (x y) (h : rel x y) : w y < w x := by
    obtain ⟨ha,hb⟩ := hnest _ _ h; dsimp only [w]; rw [← ha]; omega
  let S := TraceSystem.ofRel rel w (B.step_functional sg hm Dart.symm)
    (B.step_inj sg hm Dart.symm Dart.symm_involutive hrev) hdrop
  have hRel (x y : E) : S.next x = some y ↔ rel x y := by simp [S]
  apply realize S (fun x : E => x.1) rank 6 (fun i j h => hnest _ _ ((hRel _ _).mp h))
    (Tools.orientedEdgeEquiv G sg hrev).bijective
  intro v
  let Start := {e : E // e.1.fst = v ∧ S.prev e = none}
  let Stop := {e : E // e.1.snd = v ∧ S.next e = none}
  change Nat.card Start + Nat.card Stop ≤ 6
  rw [← Nat.card_sum]
  let slot : Start ⊕ Stop → G.Dart := Sum.elim (fun x => x.1.1) (fun x => x.1.1.symm)
  have hst (x : Start ⊕ Stop) : (slot x).fst = v := by cases x with
    | inl a => exact a.2.1
    | inr a => exact a.2.1
  have heqsg (e : E) : sg e.1.symm = false := by have := hrev e.1; rw [e.2] at this; cases h : sg e.1.symm <;> simp_all
  have hslotinj : Function.Injective slot := by
    intro x y h; cases x with
    | inl a => cases y with
      | inl b => exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
      | inr b => change a.1.1 = b.1.1.symm at h
                 have := congrArg sg h; simp [a.1.2,heqsg] at this
    | inr a => cases y with
      | inl b => change a.1.1.symm = b.1.1 at h
                 have := congrArg sg h; simp [b.1.2,heqsg] at this
      | inr b => exact congrArg Sum.inr (Subtype.ext (Subtype.ext (Dart.symm_involutive.injective h)))
  -- record whether the slot is the singleton, a first-block start, or a last-block stop
  let tag (a : Start ⊕ Stop) : Fin 3 := if ¬ B.Full (slot a) then 0 else if sg (slot a) then 1 else 2
  have hcond (a : Start ⊕ Stop) (h : B.Full (slot a)) :
      if sg (slot a) then B.block (slot a) = 0 else
        B.block (slot a)+1 = B.size (B.loc (slot a))/2 := by
    cases a with
    | inl a =>
      simp only [slot,Sum.elim_inl,a.1.2,if_true]
      apply B.source_bound sg hm Dart.symm Dart.symm_involutive hrev a.1 _ h
      rintro ⟨y,hy⟩
      have hn := S.inv_iff.mp ((hRel _ _).mpr hy)
      simp [a.2.2] at hn
    | inr a =>
      simp only [slot,Sum.elim_inr,heqsg,Bool.false_eq_true,if_false]
      apply B.sink_bound sg hm Dart.symm a.1 _ h
      rintro ⟨y,hy⟩
      have hn := (hRel _ _).mpr hy
      simp [a.2.2] at hn
  let code (a : Start ⊕ Stop) := (low (slot a),tag a)
  have hcode : Function.Injective code := by
    intro a b h
    have ht : tag a = tag b := congrArg Prod.snd h
    have hl : B.loc (slot a) = B.loc (slot b) := by
      rw [hBloc]; exact Prod.ext ((hst a).trans (hst b).symm) (congrArg Prod.fst h)
    apply hslotinj
    by_cases ha : B.Full (slot a) <;> by_cases hb : B.Full (slot b)
    · have hs : sg (slot a) = sg (slot b) := by
        cases x : sg (slot a) <;> cases y : sg (slot b) <;> simp_all [tag]
      apply B.unique_sign sg hm hl _ hs
      have hca := hcond a ha; have hcb := hcond b hb
      rw [hl] at hca
      cases h : sg (slot b) <;> simp only [hs,h,Bool.false_eq_true,if_true,if_false] at hca hcb <;> omega
    · cases x : sg (slot a) <;> simp [tag,ha,hb,x] at ht
    · cases x : sg (slot b) <;> simp [tag,ha,hb,x] at ht
    · apply B.slot_ext _ _ hl
      have hx := B.lt_size (slot a); have hy := B.lt_size (slot b)
      unfold Slots.Full Slots.block at ha hb; rw [hl] at hx ha; omega
  simpa using Nat.card_le_card_of_injective code hcode

end
end Erdos184.PathTools
