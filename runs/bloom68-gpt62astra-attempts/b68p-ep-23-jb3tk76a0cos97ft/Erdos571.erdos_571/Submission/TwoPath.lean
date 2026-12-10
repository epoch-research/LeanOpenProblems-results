import Submission.TwoPathScaffold

/-! # Private two-paths between two oriented forests

Main entries:
* `dense_heavy_forests`: disjoint forest copies with simultaneous codegrees;
* `privateMiddles`: allocate all private middles outside a forbidden set;
* `dense_heavy_scaffold`: a side-preserving graph copy of the entire pattern.

The request maps `l` and `r` need not be injective, even jointly: parallel
requests get different private middles. No claim is made about nonedges.
-/
namespace E571.TwoPath
open Finset SimpleGraph
noncomputable section
variable {I J R : Type*} {n : ℕ} {H : Host n}

/-- Separate allocation lemma. After deleting the forbidden labels, even
one list in any nonempty subfamily has at least as many entries as there
are requests in the entire family. -/
theorem privateMiddles [Fintype R] (l r : R → Fin n) (avoid : Finset (Fin n))
    (room : ∀ e, #avoid + Fintype.card R ≤ #(middles H (l e) (r e))) :
    ∃ z : R ↪ Fin n, (∀ e, z e ∉ avoid) ∧ ∀ e, H.G.Adj (l e) (z e) ∧ H.G.Adj (z e) (r e) := by
  classical
  let options (e : R) := middles H (l e) (r e) \ avoid
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp (by
    intro T; rcases T.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · simp
    · apply (card_le_univ T).trans; apply le_trans _ (card_le_card (subset_biUnion_of_mem options he))
      exact le_trans (by have := room e; omega) (le_card_sdiff avoid _))
  exact ⟨⟨f,hf⟩,fun e => (mem_sdiff.mp (hm e)).2,fun e =>
    let h := (mem_middles H).mp (mem_sdiff.mp (hm e)).1
    ⟨h.1,h.2.symm⟩⟩

namespace ForestPair
variable {A : SimpleGraph I} {B : SimpleGraph J} {endA : I → Bool} {endB : J → Bool}
    {s : Bool} {M : ℕ} (F : ForestPair A B endA endB H s M)

/-- Forget surplus codegree, e.g. to use a prespecified allocation bound. -/
def weaken {m : ℕ} (h : m ≤ M) : ForestPair A B endA endB H s m where
  left := F.left
  right := F.right
  apart := F.apart
  left_side := F.left_side
  right_side := F.right_side
  common i j hi hj := h.trans (F.common i j hi hj)

variable [Fintype I] [Fintype J]

def used : Finset (Fin n) := univ.image F.left ∪ univ.image F.right

lemma used_card : #F.used ≤ Fintype.card I + Fintype.card J :=
  (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (card_le_univ _)) (card_image_le.trans (card_le_univ _)))

lemma left_used (i : I) : F.left i ∈ F.used := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
lemma right_used (j : J) : F.right j ∈ F.used := mem_union_right _ (mem_image_of_mem _ (mem_univ j))

end ForestPair

/-- The entire vertex type. Keeping request identities (rather than a set of
pairs) ensures the newly subdivided edges have private interiors. -/
abbrev Roles (I J R : Type*) := (I ⊕ J) ⊕ R

/-- Edges of the two forests and the two actual edges per request. -/
def link (A : SimpleGraph I) (B : SimpleGraph J) (l : R → I) (r : R → J) : Roles I J R → Roles I J R → Prop
  | .inl (.inl i), .inl (.inl j) => A.Adj i j
  | .inl (.inr i), .inl (.inr j) => B.Adj i j
  | .inl (.inl i), .inr e | .inr e, .inl (.inl i) => i = l e
  | .inl (.inr j), .inr e | .inr e, .inl (.inr j) => j = r e
  | _, _ => False

def scaffold (A : SimpleGraph I) (B : SimpleGraph J) (l : R → I) (r : R → J) : SimpleGraph (Roles I J R) where
  Adj := link A B l r
  symm := ⟨by rintro ((x|x)|x) ((y|y)|y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro ((x|x)|x) h; exact A.loopless.irrefl x h; exact B.loopless.irrefl x h; exact h⟩

def wantedSide (a : I → Bool) (b : J → Bool) (s : Bool) : Roles I J R → Bool :=
  Sum.elim (Sum.elim (fun i => if a i then s else !s) (fun j => if b j then s else !s)) (fun _ => !s)

/-- Build a copy *extending these very forest copies*, not just some other
unlabelled copy of the pattern. -/
theorem ForestPair.complete [Fintype I] [Fintype J] [Fintype R] {A : SimpleGraph I} {B : SimpleGraph J}
    {endA : I → Bool} {endB : J → Bool} {s : Bool} {M : ℕ} (F : ForestPair A B endA endB H s M)
    (l : R → I) (r : R → J) (hl : ∀ e, endA (l e) = true) (hr : ∀ e, endB (r e) = true)
    (room : Fintype.card I + Fintype.card J + Fintype.card R ≤ M) :
    ∃ f : (scaffold A B l r).Copy H.G, (∀ i, f (.inl (.inl i)) = F.left i) ∧
      (∀ j, f (.inl (.inr j)) = F.right j) ∧ ∀ v, H.side (f v) = wantedSide endA endB s v := by
  classical
  obtain ⟨z,hfresh,hz⟩ := privateMiddles (H := H) (fun e => F.left (l e)) (fun e => F.right (r e)) F.used
    (fun e => (Nat.add_le_add_right F.used_card _).trans (room.trans (F.common _ _ (hl e) (hr e))))
  let f : Roles I J R → Fin n := Sum.elim (Sum.elim F.left F.right) z
  have inj : Function.Injective f := by
    apply Sum.elim_injective.mpr
    refine ⟨Sum.elim_injective.mpr ⟨F.left.injective,F.right.injective,F.apart⟩,z.injective,?_⟩
    rintro (i|j) e h
    · exact hfresh e (h ▸ F.left_used i)
    · exact hfresh e (h ▸ F.right_used j)
  have adj : ∀ {u v}, (scaffold A B l r).Adj u v → H.G.Adj (f u) (f v) := by
    rintro ((i|j)|e) ((i'|j')|e') h
    · exact F.left.toHom.map_adj h
    · contradiction
    · change i = l e' at h; subst i; exact (hz e').1
    · contradiction
    · exact F.right.toHom.map_adj h
    · change j = r e' at h; subst j; exact (hz e').2.symm
    · change i' = l e at h; subst i'; exact (hz e).1.symm
    · change j' = r e at h; subst j'; exact (hz e).2
    · contradiction
  let c : (scaffold A B l r).Copy H.G := ⟨⟨f,adj⟩,inj⟩
  refine ⟨c,fun _ => rfl,fun _ => rfl,?_⟩
  rintro ((i|j)|e)
  · exact F.left_side i
  · exact F.right_side j
  · have diff := H.apart (hz e).1
    rw [F.left_side,hl] at diff
    exact (show ∀ a b : Bool, a ≠ b → b = !a by decide) s _ diff

/-- Final graph-level statement. `M` may be any value above the two displayed
bounds: one for counting the forests, one for the private middles. -/
theorem dense_heavy_scaffold [Fintype I] [Fintype J] [Fintype R]
    (A : SimpleGraph I) (B : SimpleGraph J) (acyA : A.IsAcyclic) (acyB : B.IsAcyclic)
    (endA : I → Bool) (endB : J → Bool) (altA : ∀ {i i'}, A.Adj i i' → endA i ≠ endA i')
    (altB : ∀ {j j'}, B.Adj j j' → endB j ≠ endB j') (l : R → I) (r : R → J)
    (hl : ∀ e, endA (l e) = true) (hr : ∀ e, endB (r e) = true) (s : Bool) {d M K L : ℕ}
    (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K) (ab : Abundant H s M d L)
    (large : threshold K L (Fintype.card I) (Fintype.card J) ≤ M)
    (room : Fintype.card I + Fintype.card J + Fintype.card R ≤ M) :
    ∃ f : (scaffold A B l r).Copy H.G, ∀ v, H.side (f v) = wantedSide endA endB s v := by
  obtain ⟨F⟩ := dense_heavy_forests A B acyA acyB endA endB altA altB H s hn hd reg ab large
  obtain ⟨f,_,_,hf⟩ := F.complete l r hl hr room
  exact ⟨f,hf⟩

end
end E571.TwoPath
