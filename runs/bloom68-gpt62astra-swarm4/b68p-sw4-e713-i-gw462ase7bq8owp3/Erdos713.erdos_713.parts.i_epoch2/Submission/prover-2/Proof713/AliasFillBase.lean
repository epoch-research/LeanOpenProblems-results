import Submission.Proof713.AliasMixAPI

/-! A finite scaffold for the alias gadget, and the adapter from the mixing theorem.
`Old` includes all 30 pinned lines, not just the sampled main lines. `GoodPlacement`
requires seven clean values per socket; it does not mention global density, mixing,
loose mass, or an error rate. -/
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos713.AliasFill
open Alias Erdos713.Seq AliasLow

abbrev OldPoint := I ⊕ I
abbrev Pin := GroupId × Fin 2
abbrev Old := OldPoint ⊕ Pin
abbrev oa (i : I) : Old := .inl (.inl i)
abbrev ox (i : I) : Old := .inl (.inr i)
abbrev op (g : GroupId) (d : Fin 2) : Old := .inr (g,d)
abbrev ow (i : I) : Old := op (.inl i) 0
abbrev os (i : I) : Old := op (.inl i) 1
abbrev orow (j : Fin 8) (d : Fin 2) : Old := op (.inr j) d

def others (i : I) : Finset OldPoint := univ.filter fun p => p ≠ .inl i ∧ p ≠ .inr i
private theorem others_card : ∀ i, (others i).card = 12 := by decide
@[simp] theorem card_old : Fintype.card Old = 44 := by decide

variable {V : Type*} [Fintype V]

def oldValues (h : Old → V) := univ.image h

def block (G : SimpleGraph V) (h : Old → V) (i : I) (p : OldPoint) :=
  common G (h (ow i)) (h (.inl p)) ∪
    (common G (h (oa i)) (h (.inl p))).biUnion (common G (h (ow i)))

/-- Exclude actual old labels (from either side) and all forbidden incidences
on the witness fiber. In particular the alternate join of *every* other old
point with the anchor is included in the test. -/
def cleanY (G : SimpleGraph V) (h : Old → V) (i : I) :=
  choicesY G (h (oa i)) (h (ow i)) (h (os i)) \
    (oldValues h ∪ (others i).biUnion (block G h i))

structure GoodPlacement (G : SimpleGraph V) where
  lab : Old ↪ V
  anchorClear : ∀ i (p : OldPoint), ¬G.Adj (lab (oa i)) (lab (.inl p))
  sock : ∀ i, common G (lab (oa i)) (lab (ox i)) = {lab (ow i), lab (os i)}
  row : ∀ j d, lab (orow j d) ∈ common G (lab (oa (anchor j))) (lab (ox (parent j)))
  childFlag : ∀ j i, child j = some i → G.Adj (lab (ox i)) (lab (orow j 0))
  typA : ∀ i, typical G (lab (oa i))
  enough : ∀ i, 7 ≤ (cleanY G lab i).card

private def rolePt : OldPoint → Role := Sum.elim Role.a Role.x
private theorem rolePt_inj : Injective rolePt := by decide
private theorem rolePt_point : ∀ p, (rolePt p).point = true := by decide
private theorem child_near : ∀ (j : Fin 8) (i : I), child j = some i →
    ∃ k : Fin 6, rowNo k = j ∧ Role.x i ∈ Role.near (.m k) := by decide

variable {G : SimpleGraph V} {δ : ℝ} {room : ℕ}

/-- The one old label map used throughout the adapter. -/
def placementLabels (P : Placement G δ room) : Old ↪ V where
  toFun := Sum.elim (fun p => P.f (rolePt p)) P.pin
  inj' := Sum.elim_injective.mpr ⟨by
    intro p q e; by_contra hp
    exact (P.pair _ _ (rolePt_point p) (rolePt_point q) (rolePt_inj.ne hp)).1 e,
    P.pinInj,fun p u => P.newPin _ (rolePt_point p) u⟩

private lemma pin_mem (P : Placement G δ room) (g : GroupId) (d : Fin 2) :
    P.pin (g,d) ∈ joins G P.f g := by fin_cases d <;> rw [P.pins] <;> simp

private theorem le_two_of_not_bad {a b : V} (h : ¬bad G a b) : (common G a b).card ≤ 2 :=
  (show cd G a b = 2 from by_contra fun he => h (Or.inr he)).le

private lemma block_small (P : Placement G δ room) (i : I) (p : OldPoint) (hp : p ∈ others i) :
    (block G (placementLabels P) i p).card ≤ 6 := by
  obtain ⟨hne,hnx⟩ := (mem_filter.mp hp).2
  have hna : rolePt p ≠ .a i := rolePt_inj.ne hne
  have hnx' : rolePt p ≠ .x i := rolePt_inj.ne hnx
  let a := P.f (.a i); let w := P.pin (.inl i,0); let v := P.f (rolePt p)
  have pair : (common G a v).card = 2 :=
    (P.pair _ _ rfl (rolePt_point p) (Ne.symm hna)).2.2
  have alt := P.alt i (rolePt p) (rolePt_point p) hna hnx' w (pin_mem P _ 0)
  have hk : ((common G a v).biUnion (common G w)).card ≤ (common G a v).card * 2 := calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ common G a v, 2 := sum_le_sum fun K hK => le_two_of_not_bad (alt.2 K hK)
    _ = _ := by simp
  change (common G w v ∪ (common G a v).biUnion (common G w)).card ≤ 6
  have hw : (common G w v).card ≤ 2 := le_two_of_not_bad alt.1
  have hu := card_union_le (common G w v) ((common G a v).biUnion (common G w)); omega

/-- `122 < #choicesY` suffices: 44 old labels, at most `12*(2+2*2)`
other exclusions, and 7 representatives. No codegree estimate for `(w,s)`. -/
def ofPlacement (P : Placement G δ room) (hr : 122 ≤ room) : GoodPlacement G where
  lab := placementLabels P
  anchorClear := by
    intro i p; change ¬G.Adj (P.f (.a i)) (P.f (rolePt p))
    by_cases e : Role.a i = rolePt p
    · rw [←e]; exact G.loopless.irrefl _
    · exact (P.pair _ _ rfl (rolePt_point p) e).2.1
  sock := fun i => P.pins (.inl i)
  row := fun j d => pin_mem P (.inr j) d
  childFlag := by
    intro j i hc; obtain ⟨k,rfl,hk⟩ := child_near j i hc
    change G.Adj (P.f (.x i)) (P.pin (.inr (rowNo k),0)); rw [P.mainRow]; exact P.path _ _ hk
  typA := fun i => P.typ (.a i) rfl
  enough := by
    intro i; let h := placementLabels P
    let S := choicesY G (h (oa i)) (h (ow i)) (h (os i))
    let E := (others i).biUnion (block G h i)
    have he : E.card ≤ 72 := calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ others i, 6 := sum_le_sum fun p hp => block_small P i p hp
      _ = _ := by simp [others_card]
    have hold : (oldValues h).card ≤ 44 := card_image_le.trans (by simp)
    have hu := card_union_le (oldValues h) E
    have hl : room < S.card := P.roomY i
    have hsd := le_card_sdiff (oldValues h ∪ E) S
    change 7 ≤ (S \ (oldValues h ∪ E)).card; omega

end Erdos713.AliasFill
