import Submission.Proof.BalanceReset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! A finite, once-per-square capped greedy scan, on actual unordered square
keys. No optimizer, packing oracle, or rounding of real weights is assumed. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace InactiveGrid
open Finset SimpleGraph Balance713
open scoped Classical
universe u
attribute [local instance] Classical.propDecidable
noncomputable section

namespace Greedy
variable {Q E : Type*} [DecidableEq Q]

/-- Actual current load of the accepted keys, with weight b on each. -/
def load (I : Q → E → Prop) (b : ℝ) (A : Finset Q) (e : E) : ℝ :=
  incidenceLoad I (fun _ => b) A e

/-- Scan the list in order, inserting a key iff all its resulting physical
loads are at most 1/2. At the application the list has no repeated key. -/
def scan (I : Q → E → Prop) (b : ℝ) (qs : List Q) (A : Finset Q) : Finset Q :=
  List.rec (fun Z => Z)
    (fun q _ next Z => if ∀ e, I q e → load I b Z e + b ≤ 1/2
      then next (insert q Z) else next Z) qs A

lemma load_nonneg (I : Q → E → Prop) {b : ℝ} (hb : 0 ≤ b) (A : Finset Q) (e : E) :
    0 ≤ load I b A e := incidenceLoad_nonneg I (fun _ => b) (fun _ => hb) A e

lemma load_mono (I : Q → E → Prop) {b : ℝ} (hb : 0 ≤ b) {A Z : Finset Q}
    (hAZ : A ⊆ Z) (e : E) : load I b A e ≤ load I b Z e := by
  apply sum_le_sum_of_subset_of_nonneg hAZ
  intro q _ _
  split_ifs <;> first | exact hb | exact le_rfl

lemma load_insert (I : Q → E → Prop) (b : ℝ) {A : Finset Q} {q : Q}
    (hq : q ∉ A) (e : E) :
    load I b (insert q A) e = (if I q e then b else 0) + load I b A e := by
  exact sum_insert hq

lemma subset_scan (I : Q → E → Prop) (b : ℝ) (qs : List Q) (A : Finset Q) :
    A ⊆ scan I b qs A := by
  induction qs generalizing A with
  | nil => exact Subset.rfl
  | cons q qs ih =>
    simp only [scan]
    split_ifs
    · exact (subset_insert q A).trans (ih _)
    · exact ih _

lemma scan_subset (I : Q → E → Prop) (b : ℝ) (qs : List Q) (A : Finset Q) :
    scan I b qs A ⊆ A ∪ qs.toFinset := by
  induction qs generalizing A with
  | nil => simp [scan]
  | cons q qs ih =>
    simp only [scan]
    split_ifs
    · exact (ih _).trans (by intro x hx; simpa [or_assoc,or_left_comm,or_comm] using hx)
    · apply (ih _).trans
      intro x hx
      simp only [mem_union] at hx ⊢
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])

lemma scan_cap (I : Q → E → Prop) {b : ℝ} (_hb : 0 ≤ b) (qs : List Q) (A : Finset Q)
    (hA : ∀ e, load I b A e ≤ 1/2) : ∀ e, load I b (scan I b qs A) e ≤ 1/2 := by
  induction qs generalizing A with
  | nil => exact hA
  | cons q qs ih =>
    simp only [scan]
    split_ifs with ht
    · apply ih
      intro e
      by_cases hq : q ∈ A
      · simpa only [insert_eq_of_mem hq] using hA e
      · rw [load_insert I b hq]
        by_cases hi : I q e
        · simpa only [if_pos hi,add_comm] using ht e hi
        · simpa only [if_neg hi,zero_add] using hA e
    · exact ih A hA

/-- Every rejected key has a genuinely saturated final edge. The witness is
from the failed CURRENT test; later loads only increase during the scan. -/
lemma rejected (I : Q → E → Prop) {b : ℝ} (hb : 0 ≤ b) (qs : List Q) (A : Finset Q)
    {q : Q} (hq : q ∈ qs) (hn : q ∉ scan I b qs A) :
    ∃ e, I q e ∧ 1/2-b < load I b (scan I b qs A) e := by
  induction qs generalizing A with
  | nil => simp at hq
  | cons r rs ih =>
    simp only [scan] at hn ⊢
    split_ifs at hn ⊢ with ht
    · rcases List.mem_cons.mp hq with h | h
      · subst q
        exact (hn (subset_scan I b rs (insert r A) (mem_insert_self r A))).elim
      · exact ih _ h hn
    · rcases List.mem_cons.mp hq with h | h
      · subst q
        push Not at ht
        obtain ⟨e,hi,he⟩ := ht
        refine ⟨e,hi,?_⟩
        have hm := load_mono I hb (subset_scan I b rs A) e
        change 1/2-b < load I b (scan I b rs A) e
        linarith
      · exact ih _ h hn
end Greedy

variable {V : Type u} [Fintype V]

/-- Both unordered diagonals are outside the EXTERNAL relation B. -/
def Allowed (B : SimpleGraph V) (Q : SquareKey V) : Prop :=
  ∀ p ∈ Q, p ∉ B.edgeFinset

def allowedSquares (G B : SimpleGraph V) : Finset (SquareKey V) :=
  (squares G).filter (Allowed B)

/-- Once-counted physical square count; a K4 has three keys, not one. -/
def L (G B : SimpleGraph V) : ℕ := (allowedSquares G B).card

@[simp] lemma mem_allowedSquares (G B : SimpleGraph V) (Q : SquareKey V) :
    Q ∈ allowedSquares G B ↔ Q ∈ squares G ∧ Allowed B Q := by
  simp [allowedSquares]

lemma allowedSquares_subset (G B : SimpleGraph V) : allowedSquares G B ⊆ squares G :=
  filter_subset _ _

lemma allowedSquares_mono {J G : SimpleGraph V} (hJG : J ≤ G) (B : SimpleGraph V) :
    allowedSquares J B ⊆ allowedSquares G B := by
  intro Q hQ
  exact mem_allowedSquares G B Q |>.mpr ⟨squares_mono hJG (mem_allowedSquares J B Q |>.mp hQ).1,
    (mem_allowedSquares J B Q |>.mp hQ).2⟩

def accepted (G B : SimpleGraph V) (b : ℝ) : Finset (SquareKey V) :=
  Greedy.scan (Incident G) b (allowedSquares G B).toList ∅

lemma scan_once (G B : SimpleGraph V) : (allowedSquares G B).toList.Nodup :=
  Finset.nodup_toList _

lemma accepted_subset (G B : SimpleGraph V) (b : ℝ) : accepted G B b ⊆ allowedSquares G B := by
  simpa [accepted] using Greedy.scan_subset (Incident G) b (allowedSquares G B).toList ∅

/-- The actual new weight: exactly b or zero on each original key. -/
def greedyPack (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) : SquareWeight G :=
  (⟨fun _ => b,fun _ => hb⟩ : SquareWeight G).restrict (accepted G B b)

lemma greedy_weight (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) (Q : SquareKey V) :
    (greedyPack G B b hb).weight Q = if Q ∈ accepted G B b then b else 0 := rfl

lemma greedy_cap (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) (Q : SquareKey V) :
    (greedyPack G B b hb).weight Q ≤ b := by
  rw [greedy_weight]; split_ifs <;> first | exact le_rfl | exact hb

lemma greedy_off (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) (Q : SquareKey V)
    (hQ : Q ∉ allowedSquares G B) : (greedyPack G B b hb).weight Q = 0 := by
  rw [greedy_weight,if_neg (fun h => hQ (accepted_subset G B b h))]

lemma greedy_mass (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) :
    (greedyPack G B b hb).mass = (accepted G B b).card*b := by
  rw [greedyPack,SquareWeight.restrict_mass _ _ ((accepted_subset G B b).trans (allowedSquares_subset G B))]
  simp

lemma greedy_load (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) (e : Sym2 V) :
    (greedyPack G B b hb).edgeLoad e = Greedy.load (Incident G) b (accepted G B b) e := by
  exact SquareWeight.restrict_edgeLoad _ _ ((accepted_subset G B b).trans (allowedSquares_subset G B)) e

lemma greedy_load_cap (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) (e : Sym2 V) :
    (greedyPack G B b hb).edgeLoad e ≤ 1/2 := by
  rw [greedy_load]
  exact Greedy.scan_cap (Incident G) hb _ ∅ (by simp [Greedy.load,incidenceLoad]) e

/-- The actual paid cut, a set of physical edges of the input graph. -/
def saturatedCut (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => 1/2-b < (greedyPack G B b hb).edgeLoad e)

lemma saturatedCut_subset (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) :
    saturatedCut G B b hb ⊆ G.edgeFinset := filter_subset _ _

lemma rejected_hits_cut (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b)
    {Q : SquareKey V} (hQ : Q ∈ allowedSquares G B) (hn : Q ∉ accepted G B b) :
    ∃ e ∈ saturatedCut G B b hb, Incident G Q e := by
  obtain ⟨e,hi,hs⟩ := Greedy.rejected (Incident G) hb (allowedSquares G B).toList ∅
    (by simpa using hQ) hn
  exact ⟨e,mem_filter.mpr ⟨incident_mem_edges hi,by simpa only [greedy_load,accepted] using hs⟩,hi⟩

lemma saturated_bill (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) (hb4 : b ≤ 1/4) :
    ((saturatedCut G B b hb).card:ℝ) ≤ 16*(greedyPack G B b hb).mass := by
  have hs : ((saturatedCut G B b hb).card:ℝ)*(1/4) ≤
      ∑ e ∈ saturatedCut G B b hb, (greedyPack G B b hb).edgeLoad e := by
    calc
      _ = ∑ _e ∈ saturatedCut G B b hb, (1/4:ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun e he => by have h := (mem_filter.mp he).2; linarith)
  have hm := sum_le_sum_of_subset_of_nonneg (saturatedCut_subset G B b hb)
    (fun e _ _ => (greedyPack G B b hb).edgeLoad_nonneg e)
  rw [(greedyPack G B b hb).total_edgeLoad] at hm
  linarith

lemma residual_subset_accepted (G B : SimpleGraph V) (b : ℝ) (hb : 0 ≤ b) :
    allowedSquares (G.deleteEdges (saturatedCut G B b hb)) B ⊆ accepted G B b := by
  intro Q hQ
  have hG := (allowedSquares_mono (G.deleteEdges_le _) B) hQ
  by_contra hn
  obtain ⟨e,he,hi⟩ := rejected_hits_cut G B b hb hG hn
  have hsq := (mem_allowedSquares _ _ _ |>.mp hQ).1
  have hi' := (incident_host_iff (G.deleteEdges_le _) hsq e).mpr hi
  have hed := incident_mem_edges hi'
  rw [edgeFinset_deleteEdges] at hed
  exact (mem_sdiff.mp hed).2 he

lemma residual_count (G B : SimpleGraph V) (b : ℝ) (hb : 0 < b) :
    (L (G.deleteEdges (saturatedCut G B b hb.le)) B : ℝ) ≤
      (greedyPack G B b hb.le).mass/b := by
  rw [greedy_mass,mul_div_cancel_right₀ _ hb.ne']
  exact Nat.cast_le.mpr (card_le_card (residual_subset_accepted G B b hb.le))

end
end InactiveGrid
