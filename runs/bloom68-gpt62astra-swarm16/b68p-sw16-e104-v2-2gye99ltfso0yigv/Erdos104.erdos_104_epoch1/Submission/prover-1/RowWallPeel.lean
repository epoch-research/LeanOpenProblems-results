import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Ring
namespace Erdos104.RowWallPeel
open Finset
attribute [local instance low] Classical.propDecidable
variable {E A B : Type*}
noncomputable def residual (A₀ : Finset A) (C : Finset (Set A)) : Finset A :=
  A₀.filter fun x ↦ ∀ f ∈ C, x ∉ f
@[simp] theorem mem_residual {A₀ : Finset A} {C : Finset (Set A)} {x : A} :
    x ∈ residual A₀ C ↔ x ∈ A₀ ∧ ∀ f ∈ C, x ∉ f := mem_filter
private theorem residual_insert (A₀ : Finset A) (f : Set A) (C : Finset (Set A)) :
    residual A₀ (insert f C) = residual (A₀.filter (· ∉ f)) C := by
  ext x
  simp [and_assoc]
theorem exists_peel (A₀ : Finset A) (F : Set (Set A)) {h : ℕ} (hh : 0 < h) :
    ∃ C : Finset (Set A), (↑C : Set (Set A)) ⊆ F ∧ C.card ≤ A₀.card / h ∧
      ∀ f ∈ F, ((residual A₀ C).filter (· ∈ f)).card < h := by
  induction A₀ using Finset.strongInduction with
  | H s ih =>
    by_cases heavy : ∃ f ∈ F, h ≤ (s.filter (· ∈ f)).card
    · obtain ⟨f, hf, hheavy⟩ := heavy
      let t := s.filter (· ∉ f)
      obtain ⟨x, hx⟩ := card_pos.mp (hh.trans_le hheavy)
      have ht : t ⊂ s := filter_ssubset.mpr ⟨x, (mem_filter.mp hx).1,
        fun hn ↦ hn (mem_filter.mp hx).2⟩
      obtain ⟨C, hC, hcost, hthin⟩ := ih t ht
      refine ⟨insert f C, ?_, (Nat.le_div_iff_mul_le hh).2 ?_, ?_⟩
      · simpa only [coe_insert, Set.insert_subset_iff] using And.intro hf hC
      · calc
          (insert f C).card * h ≤ (C.card + 1) * h := Nat.mul_le_mul_right _ (card_insert_le ..)
          _ = h + C.card * h := by rw [Nat.succ_mul, Nat.add_comm]
          _ ≤ (s.filter (· ∈ f)).card + t.card :=
            Nat.add_le_add hheavy ((Nat.le_div_iff_mul_le hh).1 hcost)
          _ = s.card := card_filter_add_card_filter_not _
      · simpa only [residual_insert, t] using hthin
    · refine ⟨∅, by simp, Nat.zero_le _, fun f hf ↦ ?_⟩
      simpa [residual] using lt_of_not_ge fun hge ↦ heavy ⟨f, hf, hge⟩
section Counting
noncomputable def rowHits (S : Finset E) (a : E → A) (b : E → B) (row : B → Set A) :
    Finset E := S.filter fun e ↦ a e ∈ row (b e)
variable {S : Finset E} {a : E → A} {b : E → B} {row : B → Set A} {F : Set (Set A)}
variable {N K W h : ℕ}
@[simp] theorem mem_rowHits {e : E} : e ∈ rowHits S a b row ↔ e ∈ S ∧ a e ∈ row (b e) :=
  mem_filter
def PairCap [DecidableEq A] [DecidableEq B] (S : Finset E) (a : E → A) (b : E → B) (K : ℕ) : Prop :=
  ∀ x y, (S.filter fun e ↦ a e = x ∧ b e = y).card ≤ K
def UniformSupport (S : Finset E) (a : E → A) (F : Set (Set A)) (W : ℕ) : Prop :=
  ∀ f ∈ F, (S.filter fun e ↦ a e ∈ f).card ≤ W
theorem card_covered_le (C : Finset (Set A)) (hC : (↑C : Set (Set A)) ⊆ F)
    (hw : UniformSupport S a F W) :
    (S.filter fun e ↦ ∃ f ∈ C, a e ∈ f).card ≤ C.card * W := by
  let onLocus (f : Set A) := S.filter fun e ↦ a e ∈ f
  refine (card_le_card (t := C.biUnion onLocus) ?_).trans
    (card_biUnion_le_card_mul C onLocus W fun f hf ↦ hw f (hC hf))
  intro e he
  obtain ⟨heS, f, hf, he'⟩ := mem_filter.mp he
  exact mem_biUnion.mpr ⟨f, hf, mem_filter.mpr ⟨heS, he'⟩⟩
variable [DecidableEq A] [DecidableEq B]
theorem card_rowHitsOn_le_of_thin (R : Finset A) (hk : PairCap S a b K)
    (hthin : ∀ y ∈ S.image b, (R.filter (· ∈ row y)).card ≤ h) :
    ((rowHits S a b row).filter fun e ↦ a e ∈ R).card ≤ K * (S.image b).card * h := by
  let T := (rowHits S a b row).filter fun e ↦ a e ∈ R
  have hT {e} (he : e ∈ T) : (e ∈ S ∧ a e ∈ row (b e)) ∧ a e ∈ R := by
    simpa only [T, mem_filter, mem_rowHits] using he
  have fiber (y : B) (hy : y ∈ S.image b) : (T.filter (b · = y)).card ≤ K * h := by
    refine (card_le_mul_card_image_of_maps_to (f := a) (t := R.filter (· ∈ row y)) ?_ K ?_).trans
      (Nat.mul_le_mul_left _ (hthin y hy))
    · intro e he
      obtain ⟨heT, rfl⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(hT heT).2, (hT heT).1.2⟩
    · intro x _
      refine (card_le_card ?_).trans (hk x y)
      intro e he
      obtain ⟨he', hax⟩ := mem_filter.mp he
      obtain ⟨heT, hby⟩ := mem_filter.mp he'
      exact mem_filter.mpr ⟨(hT heT).1.1, hax, hby⟩
  calc
    T.card ≤ (K * h) * (S.image b).card := card_le_mul_card_image_of_maps_to
      (fun e he ↦ mem_image_of_mem b (hT he).1.1) _ fiber
    _ = K * (S.image b).card * h := by ac_rfl
theorem card_rowHitsOn_le (A₀ : Finset A) (hA : A₀.card ≤ N) (hB : (S.image b).card ≤ N)
    (hk : PairCap S a b K) (hw : UniformSupport S a F W) (hr : ∀ y ∈ S.image b, row y ∈ F)
    (hh : 0 < h) :
    ((rowHits S a b row).filter fun e ↦ a e ∈ A₀).card ≤ N / h * W + K * N * h := by
  obtain ⟨C, hC, hsize, hthin⟩ := exists_peel A₀ F hh
  let charged := S.filter fun e ↦ ∃ f ∈ C, a e ∈ f
  let light := (rowHits S a b row).filter fun e ↦ a e ∈ residual A₀ C
  have hcharged : charged.card ≤ N / h * W := (card_covered_le C hC hw).trans
    (Nat.mul_le_mul_right _ (hsize.trans (Nat.div_le_div_right hA)))
  have hlight : light.card ≤ K * N * h := (card_rowHitsOn_le_of_thin (residual A₀ C) hk
    fun y hy ↦ (hthin _ (hr y hy)).le).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB))
  refine (card_le_card (t := charged ∪ light) ?_).trans
    ((card_union_le ..).trans (Nat.add_le_add hcharged hlight))
  intro e he
  obtain ⟨heHits, heA⟩ := mem_filter.mp he
  by_cases hx : ∃ f ∈ C, a e ∈ f
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_rowHits.mp heHits).1, hx⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨heHits, mem_residual.mpr
      ⟨heA, fun f hf he' ↦ hx ⟨f, hf, he'⟩⟩⟩)
theorem card_rowHits_le (hA : (S.image a).card ≤ N) (hB : (S.image b).card ≤ N)
    (hk : PairCap S a b K) (hw : UniformSupport S a F W) (hr : ∀ y ∈ S.image b, row y ∈ F)
    (hh : 0 < h) : (rowHits S a b row).card ≤ N / h * W + K * N * h := by
  have hall : ∀ e ∈ rowHits S a b row, a e ∈ S.image a :=
    fun e he ↦ mem_image_of_mem a (mem_rowHits.mp he).1
  simpa only [filter_true_of_mem hall] using card_rowHitsOn_le (S.image a) hA hB hk hw hr hh
end Counting
section Asymptotics
open Filter Asymptotics
end Asymptotics
end Erdos104.RowWallPeel
