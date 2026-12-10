import Submission.HTRecDefs713
import Submission.HTStrict713

/-! The finite, fixed-patch part of the recurrence cleanup. The host is trimmed
once using its original capacities; neither the patch graph nor its labels change. -/
namespace HTRecCleanup713
open Finset SimpleGraph HeavyTag713
open HT713 (p StrictMax removedArcs)
open scoped Classical

variable {V : Type*} [Fintype V]

theorem rec_p_eq (G Γ : SimpleGraph V) (x y : V) : HTRec713.p G Γ x y = p G Γ x y := rfl

/-- The schedule-level directed root test, using the original strict-max API. -/
def RootTest (k : ℕ) (G Γ : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ 8 ≤ p G Γ x y ∧ p G Γ x y ≤ p G Γ y x ∧
    2*(k+2) ≤ 2*p G Γ y x + p G Γ x y ∧ ¬ StrictMax G Γ x y

theorem not_strictMax_iff (G Γ : SimpleGraph V) (x y : V) :
    ¬ StrictMax G Γ x y ↔ ∃ z, G.Adj x z ∧ Γ.Adj y z ∧ p G Γ y x ≤ p G Γ z x := by
  constructor
  · intro hn
    by_contra h
    apply hn
    intro z _ hx hy
    exact lt_of_not_ge fun hz => h ⟨z,hx,hy,hz⟩
  · rintro ⟨z,hx,hy,hz⟩ hm
    exact hz.not_gt (hm z hy.ne.symm hx hy)

theorem bad_iff_rootTest (k : ℕ) (G Γ : SimpleGraph V) (x y : V) :
    HTRec713.Bad k G Γ x y ↔ RootTest k G Γ x y := by
  unfold RootTest
  rw [not_strictMax_iff]
  rfl

theorem bad_arcs_eq (k : ℕ) (G Γ : SimpleGraph V) :
    HTTrain713.relset (HTRec713.Bad k G Γ) = removedArcs (RootTest k G Γ) := by
  ext a
  simp only [HTTrain713.relset, HT713.removedArcs, mem_filter, mem_univ, true_and, bad_iff_rootTest]

/-- Keep exactly those edges whose sum is safe in the *original* host. -/
def trim (s : ℕ) (G Γ : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ p G Γ x y + p G Γ y x ≤ 2*s
  symm := ⟨fun _ _ h => ⟨h.1.symm, (Nat.add_comm _ _).trans_le h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem trim_adj_iff (s : ℕ) (G Γ : SimpleGraph V) (x y : V) :
    (trim s G Γ).Adj x y ↔ G.Adj x y ∧ p G Γ x y + p G Γ y x ≤ 2*s := Iff.rfl

theorem trim_le (s : ℕ) (G Γ : SimpleGraph V) : trim s G Γ ≤ G := fun _ _ h => h.1

theorem trim_cap (s : ℕ) (G Γ : SimpleGraph V) {x y : V} (h : (trim s G Γ).Adj x y) :
    p (trim s G Γ) Γ x y + p (trim s G Γ) Γ y x ≤ 2*s :=
  (Nat.add_le_add (HT713.p_mono (trim_le s G Γ) Γ x y)
    (HT713.p_mono (trim_le s G Γ) Γ y x)).trans h.2

/-- Charge the orientation with the smaller forward entry (both in a tie).
The use of `≤` here is important for coverage of *all* removed edges. -/
def Unsafe (s : ℕ) (G Γ : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ p G Γ x y ≤ p G Γ y x ∧ 2*s < p G Γ x y + p G Γ y x

/-- Part of the unsafe relation not covered by the sparse root-test estimate. -/
def Rest (s : ℕ) (G Γ : SimpleGraph V) (x y : V) : Prop :=
  Unsafe s G Γ x y ∧ ¬RootTest (Pages s) G Γ x y

theorem rest_adj {s : ℕ} {G Γ : SimpleGraph V} {x y : V} (h : Rest s G Γ x y) : G.Adj x y :=
  h.1.1

theorem rest_rule {s : ℕ} {G Γ : SimpleGraph V} {x y : V} (h : Rest s G Γ x y) :
    p G Γ x y ≤ 7 ∨ StrictMax G Γ x y := by
  obtain ⟨⟨hxy,horient,hunsafe⟩, hnot⟩ := h
  by_cases hlow : p G Γ x y ≤ 7
  · exact Or.inl hlow
  · apply Or.inr
    by_contra hmax
    exact hnot ⟨hxy, by omega, horient, by unfold Pages; omega, hmax⟩

/-- Forget orientation only after counting: every discarded unordered edge is
in the image of an unsafe ordered arc. No representative or tie-breaking cost. -/
theorem trim_loss_le_unsafe (s : ℕ) (G Γ : SimpleGraph V) :
    (G.edgeFinset \ (trim s G Γ).edgeFinset).card ≤ (removedArcs (Unsafe s G Γ)).card := by
  classical
  let A := removedArcs (Unsafe s G Γ)
  have hsub : G.edgeFinset \ (trim s G Γ).edgeFinset ⊆ A.image (fun a => s(a.1,a.2)) := by
    intro e
    induction e using Sym2.inductionOn with | hf x y
    intro he
    obtain ⟨hg,hj⟩ := mem_sdiff.mp he
    have hxy : G.Adj x y := G.mem_edgeFinset.mp hg
    have hu : 2*s < p G Γ x y + p G Γ y x := lt_of_not_ge
      (fun h => hj ((trim s G Γ).mem_edgeFinset.mpr (show (trim s G Γ).Adj x y from ⟨hxy,h⟩)))
    obtain h | h := le_total (p G Γ x y) (p G Γ y x)
    · exact mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨mem_univ _,hxy,h,hu⟩, rfl⟩
    · exact mem_image.mpr ⟨(y,x), mem_filter.mpr ⟨mem_univ _,hxy.symm,h,
          by simpa only [Nat.add_comm (p G Γ x y)] using hu⟩, Sym2.eq_swap⟩
  exact (card_le_card hsub).trans card_image_le

/-- Partition the directed charge into the native root test and the
low-or-strict-max remainder. The first count can overestimate unsafe roots. -/
theorem trim_loss_le_arcs (s : ℕ) (G Γ : SimpleGraph V) :
    (G.edgeFinset \ (trim s G Γ).edgeFinset).card ≤
      (removedArcs (RootTest (Pages s) G Γ)).card + (removedArcs (Rest s G Γ)).card := by
  apply (trim_loss_le_unsafe s G Γ).trans
  apply (card_le_card _).trans (card_union_le _ _)
  intro a ha
  obtain ⟨_,hu⟩ := mem_filter.mp ha
  by_cases hb : RootTest (Pages s) G Γ a.1 a.2
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hb⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hu,hb⟩)

/-- Exact finite bound (no small-error hypothesis and no nonemptiness hypothesis). -/
theorem trim_loss_le_sqrt (s : ℕ) (G Γ : SimpleGraph V) :
    ((G.edgeFinset \ (trim s G Γ).edgeFinset).card : ℝ) ≤
      ((removedArcs (RootTest (Pages s) G Γ)).card : ℝ) +
      Real.sqrt (8 + (2 * (G.edgeFinset.card : ℝ) + HT713.badW G Γ) / (Fintype.card V : ℝ)^2) *
        (Fintype.card V : ℝ)^(3/2 : ℝ) := by
  exact (Nat.cast_le.mpr (trim_loss_le_arcs s G Γ)).trans (by
    rw [Nat.cast_add]
    exact add_le_add_right (HT713.removed_card_le_sqrt G Γ (Rest s G Γ) (fun _ _ => rest_adj) (fun _ _ => rest_rule)) _)

theorem twice_edges_le_sq (G : SimpleGraph V) : (2 : ℝ)*G.edgeFinset.card ≤ (Fintype.card V : ℝ)^2 := by
  have h : 2*G.edgeFinset.card ≤ (Fintype.card V)^2 := by
    rw [← HT713.card_arcs]; simpa only [Fintype.card_prod, sq] using card_le_univ (HT713.arcs G)
  exact_mod_cast h

/-- Uniform loss, with no dependence on the page count in the extra coefficient `4`. -/
theorem trim_loss_le_four (s : ℕ) (G Γ : SimpleGraph V)
    (hW : (HT713.badW G Γ : ℝ) ≤ (Fintype.card V : ℝ)^2) :
    ((G.edgeFinset \ (trim s G Γ).edgeFinset).card : ℝ) ≤
      ((removedArcs (RootTest (Pages s) G Γ)).card : ℝ) +
        4 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
  let n : ℝ := Fintype.card V
  have hB : 2*(G.edgeFinset.card : ℝ) + HT713.badW G Γ ≤ 2*n^2 := by
    dsimp only [n]; linarith [twice_edges_le_sq G]
  have hr := HT713.removed_card_le_sqrt_of_error G Γ (Rest s G Γ) (fun _ _ => rest_adj) (fun _ _ => rest_rule) 2 hB
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have he : n^(3/2 : ℝ) = n*Real.sqrt n := by
    rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hs : Real.sqrt (8+2) ≤ 4 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hb : ((removedArcs (Rest s G Γ)).card : ℝ) ≤ 4*n*Real.sqrt n := calc
    _ ≤ _ := hr
    _ ≤ 4*n^(3/2 : ℝ) := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hn _)
    _ = _ := by rw [he, mul_assoc]
  exact (Nat.cast_le.mpr (trim_loss_le_arcs s G Γ)).trans (by
    rw [Nat.cast_add]; exact add_le_add_right hb _)

end HTRecCleanup713
