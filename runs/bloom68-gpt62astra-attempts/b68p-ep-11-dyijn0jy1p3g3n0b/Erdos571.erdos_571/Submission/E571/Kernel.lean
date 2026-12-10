import Submission.E571.KernelBoundary
import Submission.E571.Engel
import Mathlib.Data.List.Infix

/-! # The two-active-tip kernel family and all its prefix cuts

`family` folds the concrete join over a chronological list of digits. For a
positive rational `β`, `atPrefix β hβ n` and `finalKernel β hβ` use the *same*
`β` and `k = ⌊1/β⌋₊` at every height. `prefix_cut_bound` applies to any finset
with a unique oriented crossing edge; `prefix_component_bound` specializes
it to the actual component obtained by deleting a bond.

All counts here are on the kernel. On a side, every node stands for one root,
every internal bond for `k` edges, and every cell for one more edge. In
particular the inward bond is **not** in the count. There is no assumption of
whole-tree balance at an intermediate height.
-/

noncomputable section
open SimpleGraph
open scoped Classical
namespace Erdos571.Upper.Kernel

variable (K : Kernel)

/-- A cut's edge budget counts actual bonds of its induced kernel tree. -/
theorem Boundary.sideEdges_eq {S : Finset K.A} {a b} (h : Boundary K.D S a b) (k : ℕ) :
    K.sideEdges k S = k * Nat.card (K.D.induce (S : Set K.A)).edgeSet + K.cellsIn S := by
  rw [h.internal_bonds K]; rfl

theorem sideEdges_liftSide_away {s} (hs : 2 ≤ s) (i : Fin s) {T : Finset K.A}
    (ht : K.tip0 ∉ T) (k : ℕ) :
    (K.join s hs).sideEdges k (K.liftSide i T) = K.sideEdges k T := by
  obtain ⟨hc,hn⟩ := K.liftSide_away_counts hs i T ht
  change k * ((K.liftSide i T).card - 1) + _ = k * (T.card - 1) + _
  rw [hc, hn]

theorem sideEdges_liftSide_hub {s} (hs : 2 ≤ s) (i : Fin s) {T : Finset K.A}
    (ht : K.tip0 ∈ T) (k : ℕ) : (K.join s hs).sideEdges k (K.liftSide i T) =
    K.sideEdges k T + (s - 1) * K.physicalEdges k + 1 := by
  obtain ⟨hc,hn⟩ := K.liftSide_hub_counts hs i T ht
  have hp := Finset.card_pos.mpr (show T.Nonempty from ⟨_,ht⟩)
  change k * ((K.liftSide i T).card - 1) + _ = k * (T.card - 1) + _ + (s - 1) * (k * K.bonds + K.cellCount) + 1
  rw [hc, hn]
  rw [show T.card + (s - 1) * K.bonds - 1 = T.card - 1 + (s - 1) * K.bonds by omega]
  ring

/-- The whole-kernel quantity `P - β e` (not the root count minus `β e`). -/
def defect (β : ℚ) (k : ℕ) : ℚ := K.bonds - β * K.physicalEdges k

/-- On a side `S` the root count really is `S.card`, including its first vertex. -/
def sideExcess (β : ℚ) (k : ℕ) (S : Finset K.A) : ℚ := S.card - β * K.sideEdges k S

theorem sideExcess_liftSide_away {s} (hs : 2 ≤ s) (i : Fin s) {T : Finset K.A}
    (ht : K.tip0 ∉ T) (β : ℚ) (k : ℕ) :
    (K.join s hs).sideExcess β k (K.liftSide i T) = K.sideExcess β k T := by
  change ((K.liftSide i T).card : ℚ) - β * _ = _
  rw [(K.liftSide_away_counts hs i T ht).1, K.sideEdges_liftSide_away hs i ht]; rfl

/-- The prefix update at a kernel cut containing the join. The `-β` is
 for the extra short leaf of the hub, which replaces a consumed root role. -/
theorem sideExcess_liftSide_hub {s} (hs : 2 ≤ s) (i : Fin s) {T : Finset K.A}
    (ht : K.tip0 ∈ T) (β : ℚ) (k : ℕ) :
    (K.join s hs).sideExcess β k (K.liftSide i T) =
      K.sideExcess β k T + (s - 1 : ℚ) * K.defect β k - β := by
  change ((K.liftSide i T).card : ℚ) - β * _ = _
  rw [(K.liftSide_hub_counts hs i T ht).1, K.sideEdges_liftSide_hub hs i ht]
  simp only [sideExcess, defect, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
  ring

/-- A local statement about *every* oriented boundary of this particular kernel. -/
def CutBalanced (β : ℚ) (k : ℕ) : Prop :=
  ∀ ⦃S : Finset K.A⦄ ⦃a b : K.A⦄, Boundary K.D S a b → K.sideExcess β k S ≤ 1

theorem CutBalanced.bound {β k} (h : K.CutBalanced β k) {S : Finset K.A} {a b}
    (hc : Boundary K.D S a b) : ((S.card - 1 : ℕ) : ℚ) ≤ β * K.sideEdges k S := by
  have hp := Finset.card_pos.mpr (show S.Nonempty from ⟨a,hc.inside⟩)
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h' := h hc
  unfold sideExcess at h'; linarith

theorem base_cutBalanced (β : ℚ) (k : ℕ) : base.CutBalanced β k := by
  intro S a b h
  have hp := Finset.card_pos.mpr (show S.Nonempty from ⟨a,h.inside⟩)
  have hq := Finset.card_pos.mpr (show Sᶜ.Nonempty from ⟨b,Finset.mem_compl.mpr h.outer⟩)
  have hc := S.card_add_card_compl
  rw [card_nodes, bonds_base] at hc
  have he : S.card = 1 := by omega
  simp [sideExcess, sideEdges, he]

/-- One structural induction step, independent of any choice of digit algorithm. -/
theorem CutBalanced.join {β k} (old : K.CutBalanced β k) (s : ℕ) (hs : 2 ≤ s)
    (hn : (s - 1 : ℚ) * K.defect β k - β ≤ 0) : (K.join s hs).CutBalanced β k := by
  intro S u v h
  obtain ⟨i,a,b,_,_,ht,he⟩ := (show Boundary (K.joinGraph s) S u v from h).descend K
  have hold := old ht
  rw [he]
  by_cases hh : K.tip0 ∈ K.pull i S
  · rw [K.sideExcess_liftSide_hub hs i hh]; linarith
  · rw [K.sideExcess_liftSide_away hs i hh]; exact hold

/-- Apply the listed joins, reading from left to right. -/
def grow (ds : List Engel.Digit) : Kernel := ds.foldl (fun T s => T.join s.val s.prop) K

@[simp] theorem grow_nil : K.grow [] = K := rfl
@[simp] theorem grow_cons (s : Engel.Digit) (ds) : K.grow (s :: ds) = (K.join s.val s.prop).grow ds := rfl

theorem grow_append (ds ts : List Engel.Digit) : K.grow (ds ++ ts) = (K.grow ds).grow ts := List.foldl_append

/-- The actual family, also defined for digit lists not coming from a rational. -/
def family (ds : List Engel.Digit) : Kernel := base.grow ds

@[simp] theorem family_nil : family [] = base := rfl
@[simp] theorem family_snoc (ds : List Engel.Digit) (s : Engel.Digit) :
    family (ds ++ [s]) = (family ds).join s.val s.prop := by rw [family, grow_append]; rfl

/-- Induction by removing the *last* join; the hypothesis sees the actual child kernel. -/
theorem family_induction {P : Kernel → Prop} (initial : P base)
    (next : ∀ ds (s : Engel.Digit), P (family ds) → P ((family ds).join s.val s.prop))
    (ds : List Engel.Digit) : P (family ds) :=
  List.reverseRecOn ds initial (fun ts t ih => by rw [family_snoc]; exact next ts t ih)

theorem grow_bonds (ds : List Engel.Digit) : (K.grow ds).bonds = (ds.map Subtype.val).prod * K.bonds := by
  induction ds generalizing K with
  | nil => simp
  | cons s ds ih => simp [ih, Nat.mul_left_comm, Nat.mul_assoc]

@[simp] theorem family_bonds (ds : List Engel.Digit) : (family ds).bonds = (ds.map Subtype.val).prod := by
  simp [family, grow_bonds]

theorem defect_join {β k R} (hi : K.defect β k = β * R) (s : Engel.Digit) :
    (K.join s.val s.prop).defect β k = β * Engel.step R s := by
  simp only [defect, bonds_join, physicalEdges_join, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  exact Engel.step_identity hi s

/-- Exact residual, even for a list stopped before its remainder vanishes. -/
theorem defect_grow {β k R} (hi : K.defect β k = β * R) (ds : List Engel.Digit) :
    (K.grow ds).defect β k = β * Engel.remainder R ds := by
  induction ds generalizing K R with
  | nil => exact hi
  | cons s ds ih => exact ih _ (K.defect_join hi s)

/-- Start from a balanced kernel with a specified whole residual. Any prefix
of the certified continuation preserves its oriented-cut inequalities. -/
theorem cutBalanced_grow_take {β : ℚ} (hβ : 0 < β) {k R ds} (run : Engel.Greedy R ds)
    (hi : K.defect β k = β * R) (old : K.CutBalanced β k) (n : ℕ) :
    (K.grow (ds.take n)).CutBalanced β k := by
  induction run generalizing K n with
  | nil => simpa using old
  | @cons R s ds hp hlo hhi tail ih =>
    cases n with
    | zero => exact old
    | succ n =>
      have hr := Engel.Greedy.cons hp hlo hhi tail
      exact ih _ (K.defect_join hi s) (old.join K s.val s.prop (hr.increment_neg hβ hi).le) n

/-- At `n` joins, saturating at the full height. -/
def atPrefix (β : ℚ) (hβ : 0 < β) (n : ℕ) : Kernel := family ((Engel.digits β hβ).take n)

def finalKernel (β : ℚ) (hβ : 0 < β) : Kernel := family (Engel.digits β hβ)

@[simp] theorem atPrefix_zero (β : ℚ) (hβ : 0 < β) : atPrefix β hβ 0 = base := rfl

theorem atPrefix_succ (β : ℚ) (hβ : 0 < β) (n : ℕ) (hn : n < (Engel.digits β hβ).length) :
    let s := (Engel.digits β hβ)[n]
    atPrefix β hβ (n + 1) = (atPrefix β hβ n).join s.val s.prop := by
  simp only [atPrefix, List.take_succ_eq_append_getElem hn, family_snoc]

@[simp] theorem atPrefix_length (β : ℚ) (hβ : 0 < β) :
    atPrefix β hβ (Engel.digits β hβ).length = finalKernel β hβ := by simp [atPrefix, finalKernel]

theorem defect_base {β : ℚ} (hβ : 0 < β) : base.defect β (Engel.k β) = β * Engel.start β := by
  simpa [defect] using Engel.start_identity hβ

theorem prefix_residual (β : ℚ) (hβ : 0 < β) (n : ℕ) :
    (atPrefix β hβ n).defect β (Engel.k β) = β * Engel.remainder (Engel.start β) ((Engel.digits β hβ).take n) :=
  base.defect_grow (defect_base hβ) _

theorem prefix_cutBalanced (β : ℚ) (hβ : 0 < β) (n : ℕ) : (atPrefix β hβ n).CutBalanced β (Engel.k β) :=
  base.cutBalanced_grow_take hβ (Engel.digits_greedy β hβ) (defect_base hβ) (base_cutBalanced ..) n

theorem cutBalanced_of_prefix {β : ℚ} (hβ : 0 < β) {ds : List Engel.Digit}
    (h : ds <+: Engel.digits β hβ) : (family ds).CutBalanced β (Engel.k β) := by
  have he := List.prefix_iff_eq_take.mp h
  exact he ▸ prefix_cutBalanced β hβ ds.length

theorem final_cutBalanced (β : ℚ) (hβ : 0 < β) : (finalKernel β hβ).CutBalanced β (Engel.k β) := by
  simpa only [atPrefix_length] using prefix_cutBalanced β hβ (Engel.digits β hβ).length

/-- **All prefix cuts**, with the final `β` and with the inward bond omitted. -/
theorem prefix_cut_bound (β : ℚ) (hβ : 0 < β) (n : ℕ) {S : Finset (atPrefix β hβ n).A} {a b}
    (h : Boundary (atPrefix β hβ n).D S a b) :
    ((S.card - 1 : ℕ) : ℚ) ≤ β * ((Engel.k β * (S.card - 1) + (atPrefix β hβ n).cellsIn S : ℕ) : ℚ) :=
  (prefix_cutBalanced β hβ n).bound _ h

/-- Component form of the same inequality: list the first endpoint of the side first. -/
theorem prefix_component_bound (β : ℚ) (hβ : 0 < β) (n : ℕ) {a b : (atPrefix β hβ n).A}
    (h : (atPrefix β hβ n).D.Adj a b) :
    let K := atPrefix β hβ n
    let S := K.cutSide a b
    ((S.card - 1 : ℕ) : ℚ) ≤ β * K.sideEdges (Engel.k β) S :=
  prefix_cut_bound β hβ n ((atPrefix β hβ n).cutSide_boundary h)

/-- Exact whole-tree equation in bond and cell counts. The number of roots is
`Fintype.card (finalKernel β hβ).A = (finalKernel β hβ).bonds + 1` by `card_nodes`. -/
theorem final_exact (β : ℚ) (hβ : 0 < β) :
    let K := finalKernel β hβ
    β * ((Engel.k β * K.bonds + K.cellCount : ℕ) : ℚ) = K.bonds := by
  have hi := base.defect_grow (defect_base hβ) (Engel.digits β hβ)
  rw [(Engel.digits_greedy β hβ).finish, mul_zero] at hi
  exact (sub_eq_zero.mp hi).symm

/-- Single entry point for a prescribed rational excess in `(0,1/2]`. The
witness is the chronological list of the actual joins, not just a list of sizes. -/
theorem realize (β : ℚ) (hβ : 0 < β) (hb : β ≤ 1/2) :
    ∃ ds : List Engel.Digit, 2 ≤ Engel.k β ∧ Engel.Greedy (Engel.start β) ds ∧
      β * (family ds).physicalEdges (Engel.k β) = (family ds).bonds ∧
      Fintype.card (family ds).A = (family ds).bonds + 1 ∧
      ∀ n, (family (ds.take n)).CutBalanced β (Engel.k β) :=
  ⟨Engel.digits β hβ, Engel.two_le_k hβ hb, Engel.digits_greedy β hβ, final_exact β hβ,
    (finalKernel β hβ).card_nodes, prefix_cutBalanced β hβ⟩

end Erdos571.Upper.Kernel
