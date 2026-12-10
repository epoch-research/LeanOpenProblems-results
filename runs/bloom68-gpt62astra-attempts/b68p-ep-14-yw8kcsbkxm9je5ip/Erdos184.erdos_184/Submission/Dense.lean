import Submission.Classes
import Submission.Patch
import Submission.Route
import Submission.Stocks
import Submission.EdgeSampling
import Submission.VertexSampling

/-!
# Uniform bound for a high-degree vertex cover

Keep the small marked star apart from the body and the reservoir. Assign each
ordinary body edge a hue absent at both endpoints. Patch the three bodies in
their respective reservoirs and use hereditary sparsity only on the unused
reservoir edges. All costs, including the cost of the marked star, are for
edge partitions rather than covers.
-/

namespace EG184.Local

private lemma cost_iUnion {ι : Type*} (s : Finset ι) (f : ι → Edges)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    cost (s.biUnion f) ≤ ∑ i ∈ s, cost (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi]
    refine (cost_union ((Finset.disjoint_biUnion_right ..).mpr ?_)).trans
      (Nat.add_le_add_left (ih (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))) _)
    exact fun j hj => h i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj) (fun he => hi (he ▸ hj))

private lemma has_free_hue (col : ℕ → Hue) (e : Edge) : ∃ l : Hue, ∀ v ∈ e, col v ≠ l := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have h : ∀ i j : Hue, ∃ l, i ≠ l ∧ j ≠ l := by decide
    obtain ⟨l,ha,hb⟩ := h (col a) (col b)
    exact ⟨l,fun v hv => (Sym2.mem_iff.mp hv).elim (fun eq => eq ▸ ha) (fun eq => eq ▸ hb)⟩

set_option exponentiation.threshold 1100 in
private theorem cover_bound_of_reservoir {t K : ℕ} (ht : 1000 ≤ t) {A S : Finset ℕ} {E : Edges}
    (hlo : t^1000 ≤ A.card) (hhi : A.card ≤ 2*t^1000) (hSA : S ⊆ A) (hs : Supported A E)
    (hl : Loopless E) (hc : Covers S E) (C : Classes t A S E) (D : Stocks t A S E C)
    (col : ℕ → Hue) (R : Reservoir C D col) (routes : Routes t A (S \ C.hubs) D.tag col R.R)
    (spare : ∀ P ⊆ Finset.univ.biUnion R.R, cost P ≤ K*A.card) :
    cost E ≤ (K+211)*A.card := by
  classical
  let pool := Finset.univ.biUnion R.R
  have hpool : pool ⊆ E := Finset.biUnion_subset.mpr fun l _ => R.sub l
  have hpool' (l : Hue) : R.R l ⊆ pool := Finset.subset_biUnion_of_mem _ (Finset.mem_univ l)
  let plain := E \ pool
  let star := plain.filter fun e => ∃ v ∈ D.marked, v ∈ e
  have hstar : star ⊆ plain := Finset.filter_subset ..
  have hplain : plain ⊆ E := Finset.sdiff_subset
  have hstarE : star ⊆ E := hstar.trans hplain
  have hstarR : Disjoint star pool := (Finset.sdiff_disjoint : Disjoint (E \ pool) pool).mono_left hstar
  have hsstar : cost star ≤ 10*A.card := by
    apply SmallCover.cost_le_linear_of_pow_five_le D.marked_sub (Supported.mono hs Finset.Subset.rfl hstarE)
      (Loopless.mono hl hstarE) (fun _ he => (Finset.mem_filter.mp he).2)
    calc
      _ ≤ (t^130)^5 := Nat.pow_le_pow_left D.marked_card _
      _ = t^650 := (pow_mul t 130 5).symm
      _ ≤ t^1000 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hlo
  let rest := plain \ star
  have hrest : rest ⊆ plain := Finset.sdiff_subset
  have hno {e : Edge} (he : e ∈ rest) {v : ℕ} (hv : v ∈ e) : v ∉ D.marked := fun hm =>
    (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨hrest he, v,hm,hv⟩)
  choose hue hfree using has_free_hue col
  let B := fun l : Hue => rest.filter fun e => hue e = l
  let T := S \ C.hubs
  have hT : T ⊆ A := Finset.sdiff_subset.trans hSA
  have hB (l : Hue) : B l ⊆ rest := Finset.filter_subset ..
  have hBE (l : Hue) : B l ⊆ E := (hB l).trans (hrest.trans hplain)
  have hBpool (l : Hue) : Disjoint (B l) pool := Finset.sdiff_disjoint.mono_left ((hB l).trans hrest)
  have hlocal (l : Hue) : ∃ U ⊆ R.R l, cost (B l ∪ U) ≤ 67*A.card := by
    apply patch_color ht l hlo hhi hT (tag := D.tag) (idx := C.idx) (F := D.fringe) (col := col)
    · intro e he v hv
      refine Finset.mem_filter.mpr ⟨hs _ (hBE l he) _ hv,?_⟩
      rw [← (Finset.mem_filter.mp he).2]; exact hfree e v hv
    · exact Loopless.mono hl (hBE l)
    · intro e he; obtain ⟨v,hv,hve⟩ := hc e (hBE l he)
      exact ⟨v,Finset.mem_sdiff.mpr ⟨hv,fun hh => hno (hB l he) hve (D.marked_hubs hh)⟩,hve⟩
    · exact D.fringe_card
    · exact (hBpool l).mono_right (hpool' l)
    · intro x y he; obtain ⟨hb,hf⟩ := Finset.mem_sdiff.mp he
      exact D.body x y (Finset.mem_sdiff.mpr ⟨hBE l hb,hf⟩) (hno (hB l hb) (Sym2.mem_mk_left ..))
        (hno (hB l hb) (Sym2.mem_mk_right ..))
    · exact C.idx_lt
    · exact D.same
    · exact routes
  choose U hU hprice using hlocal
  let used := Finset.univ.biUnion fun l => B l ∪ U l
  have used_sub : used ⊆ E \ star := by
    refine Finset.biUnion_subset.mpr fun l _ e he => ?_
    rcases Finset.mem_union.mp he with hb | hu
    · exact Finset.mem_sdiff.mpr ⟨hBE l hb,(Finset.mem_sdiff.mp (hB l hb)).2⟩
    · have hr := hpool' l (hU l hu)
      exact Finset.mem_sdiff.mpr ⟨hpool hr,fun hh => Finset.disjoint_left.mp hstarR hh hr⟩
  have disj {i j : Hue} (hn : i ≠ j) : Disjoint (B i ∪ U i) (B j ∪ U j) := by
    rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
    refine ⟨⟨?_,(hBpool i).mono_right ((hU j).trans (hpool' j))⟩,
      ((hBpool j).mono_right ((hU i).trans (hpool' i))).symm,(R.disj hn).mono (hU i) (hU j)⟩
    exact Finset.disjoint_left.mpr fun e hi hj => hn ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have used_cost : cost used ≤ 201*A.card := calc
    _ ≤ ∑ l : Hue, cost (B l ∪ U l) := cost_iUnion _ _ (fun _ _ _ _ => disj)
    _ ≤ ∑ _l : Hue, 67*A.card := Finset.sum_le_sum (fun l _ => hprice l)
    _ = _ := by simp [Hue]; omega
  have unused : (E \ star) \ used ⊆ pool := by
    intro e he; obtain ⟨hes,hno'⟩ := Finset.mem_sdiff.mp he
    by_contra hp
    have h : e ∈ B (hue e) := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hes).1,hp⟩,(Finset.mem_sdiff.mp hes).2⟩,rfl⟩
    exact hno' (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,Finset.mem_union_left _ h⟩)
  have ha := cost_split hstarE
  have hb := cost_split used_sub
  have hc' := spare _ unused
  rw [Nat.add_mul]
  omega

/-- The integer-scale, one-sided high-degree bound. All constants are absolute. -/
theorem scaled_bound :
    ∃ K N : ℕ, ∀ t ≥ N, ∀ (A S : Finset ℕ) (E : Edges),
      t^1000 ≤ A.card → A.card ≤ 2*t^1000 → S ⊆ A → Supported A E → Loopless E →
      Covers S E → (∀ v ∈ S, t^999 ≤ degree E v) → cost E ≤ K*A.card := by
  obtain ⟨K,N,hK⟩ := exists_reservoir
  refine ⟨K+211,max N 1000,?_⟩
  intro t ht A S E hlo hhi hSA hs hl hc hd
  have ht' : 1000 ≤ t := (le_max_right _ _).trans ht
  obtain ⟨C⟩ := exists_classes (by omega) hlo hhi hs hl hSA hd
  obtain ⟨D⟩ := exists_stocks (by omega) hlo hhi hs hl hSA hc C
  obtain ⟨col,hcolor⟩ := exists_colors (by omega) hlo hhi C D
  obtain ⟨R,spare⟩ := hK t ((le_max_left _ _).trans ht) A S E hlo hhi hs hl C D col hcolor
  exact cover_bound_of_reservoir ht' hlo hhi hSA hs hl hc C D col R
    (routes_of_reservoir (by omega) hhi hs hSA hd C D col hcolor R) spare

end EG184.Local
