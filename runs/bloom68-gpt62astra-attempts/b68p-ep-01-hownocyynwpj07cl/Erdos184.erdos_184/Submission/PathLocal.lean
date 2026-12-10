import Submission.PathData
import Submission.BipPair
import Submission.BipOrder

/-! Pair consecutive distances in each of the two halves of a neighborhood. To
orient all these pairs simultaneously, double the darts and match each leftover
to its copy on the other sheet. Restrict the alternating coloring to one sheet. -/
namespace EG184.PathProof
noncomputable section
open Finset BipProof
open scoped Classical

/-- Recover a vertex from its side of `v` and its distance from `v`. -/
def endpoint (v : ℕ) (b : Bool) (d : ℕ) : ℕ := if b then v - d else v + d

lemma endpoint_gap (v w : ℕ) : endpoint v (side v w) (gap v w) = w := by
  by_cases h : w < v <;> simp [endpoint, side, gap, h] <;> omega

def lengths (E : Edges) (v : ℕ) (b : Bool) : Finset ℕ :=
  ((nb E v).filter (fun w => side v w = b)).image (gap v)

lemma mem_lengths {E : Edges} {v w : ℕ} (h : s(v,w) ∈ E) :
    gap v w ∈ lengths E v (side v w) := mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_nb.mpr h,rfl⟩,rfl⟩

lemma coords {E : Edges} {v d : ℕ} {b : Bool} (hd : d ∈ lengths E v b) :
    s(v,endpoint v b d) ∈ E ∧ side v (endpoint v b d) = b ∧ gap v (endpoint v b d) = d := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  rw [← hs, endpoint_gap]; exact ⟨mem_nb.mp hw,rfl,rfl⟩

/-- In an odd half, the nearest neighbor is the leftover. -/
def trim (s : Finset ℕ) := if s.card % 2 = 0 then s else s.erase (atIdx s 0)

lemma trim_even (s : Finset ℕ) : (trim s).card % 2 = 0 := by
  unfold trim; split
  · assumption
  · rename_i h
    rw [card_erase_of_mem (atIdx_mem (show 0 < s.card by omega))]; omega

lemma trim_sub (s : Finset ℕ) : trim s ⊆ s := by
  unfold trim; split
  · exact Subset.rfl
  · exact erase_subset ..

lemma trim_miss {s : Finset ℕ} {d : ℕ} (hd : d ∈ s) (h : d ∉ trim s) : d = atIdx s 0 := by
  unfold trim at h; split at h
  · contradiction
  · simpa [hd] using h

def full (E : Edges) (v : ℕ) (b : Bool) := trim (lengths E v b)

def paired (E : Edges) (v w : ℕ) : Prop := gap v w ∈ full E v (side v w)

def partner (E : Edges) (v w : ℕ) :=
  endpoint v (side v w) (mate (full E v (side v w)) (gap v w))

lemma paired_edge {E : Edges} {v w : ℕ} (h : paired E v w) : s(v,w) ∈ E := by
  simpa only [endpoint_gap] using (coords (trim_sub _ h)).1

lemma partner_fact {E : Edges} {v w : ℕ} (hp : paired E v w) :
    s(v,partner E v w) ∈ E ∧ paired E v (partner E v w) ∧
    partner E v (partner E v w) = w ∧ partner E v w ≠ w := by
  have hm := mate_mem (trim_even _) hp
  obtain ⟨he,hs,hg⟩ := coords (trim_sub _ hm)
  change side v (partner E v w) = side v w at hs
  change gap v (partner E v w) = mate _ (gap v w) at hg
  refine ⟨he,?_,?_,?_⟩
  · unfold paired; rw [hs,hg]; exact hm
  · change endpoint v (side v (partner E v w)) (mate _ (gap v (partner E v w))) = w
    rw [hs,hg,full,mate_inv (trim_even _) hp,endpoint_gap]
  · intro h; rw [h] at hg; exact mate_ne (trim_even _) hp hg.symm

structure Coloring (E : Edges) where
  color : Dart → Bool
  rev : ∀ v w, s(v,w) ∈ E → color (w,v) = !(color (v,w))
  opp : ∀ v w, paired E v w → color (v,partner E v w) = !(color (v,w))

private lemma bool_flip (P Q : Prop) (h : P ↔ ¬Q) : decide P = !(decide Q) := by
  by_cases hQ : Q <;> simp [h,hQ]

lemma coloring (E : Edges) (V : Finset ℕ) (hOn : On E V) : Nonempty (Coloring E) := by
  let U := (V.product V).filter (fun a => unordered a ∈ E)
  have hU (v w : ℕ) : (v,w) ∈ U ↔ s(v,w) ∈ E := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(hOn _ _ h).1,(hOn _ _ h).2.1⟩,h⟩
  let T := (univ : Finset Bool).product U
  have hT (i : Bool) (v w : ℕ) : (i,v,w) ∈ T ↔ s(v,w) ∈ E := by simp [T,hU]
  let m : Bool × Dart → Bool × Dart := fun (i,v,w) =>
    if paired E v w then (i,v,partner E v w) else (!i,v,w)
  let r : Bool × Dart → Bool × Dart := fun (i,v,w) => (i,w,v)
  have hm : Pairing T m := by
    constructor
    · rintro ⟨i,v,w⟩ ha; by_cases h : paired E v w
      · simpa only [m,if_pos h,hT] using (partner_fact h).1
      · simpa only [m,if_neg h,hT] using (hT _ _ _).mp ha
    · rintro ⟨i,v,w⟩ ha; by_cases h : paired E v w
      · obtain ⟨_,h',hi,_⟩ := partner_fact h; simp [m,h,h',hi]
      · simp [m,h]
    · rintro ⟨i,v,w⟩ ha; by_cases h : paired E v w
      · simp [m,h,(partner_fact h).2.2.2]
      · simp [m,h]
  have hr : Pairing T r := by
    constructor
    · rintro ⟨i,v,w⟩ ha; apply (hT _ _ _).mpr
      rw [Sym2.eq_swap]; exact (hT _ _ _).mp ha
    · rintro ⟨i,v,w⟩ ha; rfl
    · rintro ⟨i,v,w⟩ ha he; exact (hOn v w ((hT _ _ _).mp ha)).2.2 (congrArg (fun z => z.2.2) he)
  obtain ⟨C,hC⟩ := alternating T m r hm hr
  refine ⟨⟨fun d => decide (C (false,d)),?_,?_⟩⟩
  · intro v w h; exact bool_flip _ _ (hC (false,v,w) ((hT _ _ _).mpr h)).2
  · intro v w hp
    have hh := (hC (false,v,w) ((hT _ _ _).mpr (paired_edge hp))).1
    apply bool_flip; simpa only [m,if_pos hp] using hh

end
end EG184.PathProof
