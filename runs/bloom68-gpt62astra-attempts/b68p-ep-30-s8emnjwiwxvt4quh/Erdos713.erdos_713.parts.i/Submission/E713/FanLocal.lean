import Submission.E713.Core

/-! Local matchings of opposite mates. Both orientations of a rich label use the
same supply of host vertices. -/
namespace E713.Fan
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev N (x : V) := G.neighborFinset x
noncomputable def common (x y : V) := N G x ∩ N G y
noncomputable abbrev w (x y : V) := (common G x y).card
@[simp] theorem mem_common {G : SimpleGraph V} {x y b : V} : b ∈ common G x y ↔ G.Adj x b ∧ G.Adj y b := by
  simp [common]
theorem common_comm (x y : V) : common G x y = common G y x := inter_comm _ _

/-- Alternatives to `x` at the neighbor `a` with a rich diagonal. -/
noncomputable def rich (L : ℕ) (x a : V) := (N G a).filter fun y => y ≠ x ∧ L ≤ w G x y
@[simp] theorem mem_rich {G : SimpleGraph V} {L : ℕ} {x a y : V} : y ∈ rich G L x a ↔ G.Adj a y ∧ y ≠ x ∧ L ≤ w G x y := by
  simp [rich]

/-- Only edges touching the marked set must be free. -/
def FreeOn (A : Finset V) (s : ℕ) : Prop := ∀ ⦃x a : V⦄, x ∈ A ∨ a ∈ A → IsEmpty (FanAt G s x a)

omit [Fintype V] in
theorem freeOn_of_free {s : ℕ} (hf : FanFree G s) (A : Finset V) : FreeOn G A s := fun {x a} _ => hf x a

private def twoLists {s : ℕ} {y z : Fin s → V} (iy : Function.Injective y)
    (iz : Function.Injective z) (sep : ∀ i j, y i ≠ z j) : Fin s × Bool ↪ V where
  toFun p := if p.2 then z p.1 else y p.1
  inj' := by
    rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h
    · exact Prod.ext (iy h) rfl
    · exact (sep i j h).elim
    · exact (sep j i h.symm).elim
    · exact Prod.ext (iz h) rfl

/-- At a free center the *union* has size at most `s-1`. -/
theorem rich_union_lt {s L : ℕ} {x a : V} (hL : 2*s+2 ≤ L) (e : G.Adj x a)
    (hf : IsEmpty (FanAt G s x a)) : (rich G L x a ∪ rich G L a x).card < s := by
  by_contra! hh
  let R := rich G L x a ∪ rich G L a x
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := Fin s) (β := R) (by simpa only [Fintype.card_fin,Fintype.card_coe] using hh)
  let y (i : Fin s) : V := j i
  have iy : Function.Injective y := Subtype.val_injective.comp j.injective
  let side (i : Fin s) := y i ∈ rich G L x a
  let other (i : Fin s) := if side i then common G x (y i) else common G a (y i)
  let used := insert x (insert a (univ.image y))
  let cand (i : Fin s) := other i \ used
  have hr (i : Fin s) : side i ∨ y i ∈ rich G L a x := mem_union.mp (j i).property
  have hsize (i : Fin s) : s ≤ (cand i).card := by
    have ho : L ≤ (other i).card := by
      dsimp only [other]; split_ifs with h
      · exact (mem_rich.mp h).2.2
      · exact (mem_rich.mp ((hr i).resolve_left h)).2.2
    have hu : used.card ≤ s+2 := calc
      _ ≤ (insert a (univ.image y)).card + 1 := card_insert_le _ _
      _ ≤ ((univ.image y).card + 1) + 1 := Nat.add_le_add_right (card_insert_le _ _) _
      _ = _ := by simp [card_image_of_injective _ iy]
    have h := card_le_card_sdiff_add_card (s := other i) (t := used)
    change s ≤ (other i \ used).card
    omega
  obtain ⟨z,iz,hz⟩ := (all_card_le_biUnion_card_iff_exists_injective cand).mp (by
    intro S; rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    · have hSi : S.card ≤ s := by simpa using card_le_univ S
      exact hSi.trans ((hsize i).trans (card_le_card (subset_biUnion_of_mem cand hi))))
  have zout (i) : z i ∉ used := (mem_sdiff.mp (hz i)).2
  have sep (i j) : y i ≠ z j := fun he => zout j (by simp [used, ← he])
  let em := twoLists iy iz sep
  let flip : Fin s × Bool ↪ Fin s × Bool :=
    ⟨fun p => (p.1, if side p.1 then !p.2 else p.2), by
      rintro ⟨i,b⟩ ⟨j,c⟩ h; obtain ⟨rfl,h⟩ := Prod.mk.inj h
      exact congrArg (Prod.mk i) (show b = c by by_cases hs : side i <;> simpa [hs] using h)⟩
  have val (i) (b : Bool) : (flip.trans em) (i,b) = (if (if side i then !b else b) then z i else y i) := rfl
  apply hf.false
  refine {adj := e, inner := flip.trans em, fresh := ?_, path := ?_}
  · rintro ⟨i,b⟩
    have hy : y i ≠ x ∧ y i ≠ a := by
      rcases hr i with h|h
      · exact ⟨(mem_rich.mp h).2.1,(mem_rich.mp h).1.ne.symm⟩
      · exact ⟨(mem_rich.mp h).1.ne.symm,(mem_rich.mp h).2.1⟩
    have hz' : z i ≠ x ∧ z i ≠ a := ⟨fun he => zout i (by simp [he,used]),fun he => zout i (by simp [he,used])⟩
    by_cases hs : side i <;> cases b <;> simp [val,hs] <;> assumption
  · intro i
    have hzi := (mem_sdiff.mp (hz i)).1
    by_cases hs : side i
    · obtain ⟨hx,hy⟩ := mem_common.mp (show z i ∈ common G x (y i) by simpa [other,hs] using hzi)
      simpa [val,hs] using And.intro hx (And.intro hy.symm (mem_rich.mp hs).1.symm)
    · obtain ⟨ha,hy⟩ := mem_common.mp (show z i ∈ common G a (y i) by simpa [other,hs] using hzi)
      simpa [val,hs] using And.intro (mem_rich.mp ((hr i).resolve_left hs)).1 (And.intro hy ha.symm)

/-- A mate in the orientation `x-b-y-a`, disjoint from the center. -/
def Mate (x a b y : V) : Prop := G.Adj x b ∧ G.Adj b y ∧ G.Adj y a ∧ b ≠ a ∧ y ≠ x

private def extend {k : ℕ} {x a b y : V} (F : FanAt G k x a) (h : Mate G x a b y)
    (hb : ∀ z, b ≠ F.inner z) (hy : ∀ z, y ≠ F.inner z) : FanAt G (k+1) x a := by
  let v (c : Bool) := if c then y else b
  let f (z : Fin (k+1) × Bool) : V := Fin.cases (v z.2) (fun j => F.inner (j,z.2)) z.1
  have vi : Function.Injective v := by rintro (_|_) (_|_) he <;> first | rfl | exact (h.2.1.ne he).elim | exact (h.2.1.ne he.symm).elim
  have sep (c z) : v c ≠ F.inner z := by cases c <;> first | exact hb z | exact hy z
  refine {adj := F.adj, inner := ⟨f,?_⟩, fresh := ?_, path := ?_}
  · rintro ⟨i,c⟩ ⟨j,d⟩ he; cases i using Fin.cases <;> cases j using Fin.cases
    · exact Prod.ext rfl (vi he)
    · exact (sep _ _ he).elim
    · exact (sep _ _ he.symm).elim
    · rename_i i j
      exact congrArg (fun p : Fin k × Bool => (p.1.succ,p.2)) (F.inner.injective (show F.inner (i,c) = F.inner (j,d) from he))
  · rintro ⟨i,c⟩; cases i using Fin.cases
    · cases c
      · exact ⟨h.1.ne.symm,h.2.2.2.1⟩
      · exact ⟨h.2.2.2.2,h.2.2.1.ne⟩
    · exact F.fresh _
  · intro i; cases i using Fin.cases
    · exact ⟨h.1,h.2.1,h.2.2.1⟩
    · exact F.path _

omit [Fintype V] in
/-- The inner vertices of a longest partial fan hit every mate, including
mates that share a vertex in opposite orientations. -/
theorem mate_cover {s : ℕ} {x a : V} (e : G.Adj x a) (hf : IsEmpty (FanAt G s x a)) :
    ∃ H : Finset V, H.card ≤ 2*(s-1) ∧ ∀ b y, Mate G x a b y → b ∈ H ∨ y ∈ H := by
  let sizes := (range (s+1)).filter fun k => Nonempty (FanAt G k x a)
  have z : FanAt G 0 x a := ⟨e,⟨Fin.elim0 ∘ Prod.fst,fun ⟨i,_⟩ => i.elim0⟩,fun ⟨i,_⟩ => i.elim0,fun i => i.elim0⟩
  have ne : sizes.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),⟨z⟩⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image sizes id ne
  obtain ⟨hk,⟨F⟩⟩ := mem_filter.mp hk
  have hks : k < s := lt_of_le_of_ne (by simpa only [mem_range,Nat.lt_succ_iff] using hk) (fun he => hf.false (he ▸ F))
  let H := univ.map F.inner
  refine ⟨H,by simp [H,Fintype.card_prod]; omega,?_⟩
  intro b y hm; by_contra! hh
  have Fn := extend G F hm (fun z he => hh.1 (he ▸ mem_map_of_mem _ (mem_univ z))) (fun z he => hh.2 (he ▸ mem_map_of_mem _ (mem_univ z)))
  have hk' := hmax (k+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),⟨Fn⟩⟩)
  exact Nat.not_succ_le_self _ hk'
end E713.Fan
