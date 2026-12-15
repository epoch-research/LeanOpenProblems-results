import Mathlib

/-!
## Comparing two extremizers using colored copies

Embed an old extremizer in a larger vertex set. The fresh vertices can absorb
some of the new edges, up to prices accounting for growth of the extremal number.
The other edges have to be compared with old edges, either by identity or at a
mixed copy of the forbidden graph. The dual inequality below charges a copy by
the sum of arbitrary nonnegative prices on *all* its edges.
-/

open Finset SimpleGraph MeasureTheory
namespace Erdos713.Comparison

variable {I J K : Type*}

private lemma integral_segment (a b : ℝ) (hab : a ≤ b) :
    (∫ x : ℝ, if a ≤ x ∧ x < b then (1 : ℝ) else 0) = b - a := by
  rw [show (fun x : ℝ => if a ≤ x ∧ x < b then (1 : ℝ) else 0) =
    (Set.Ico a b).indicator 1 by funext x; simp [Set.indicator], integral_indicator_one measurableSet_Ico,
    Real.volume_real_Ico, max_eq_left (by linarith)]

private lemma integral_tail (S : Finset I) (f w : I → ℝ) (l : ℝ) (h : ∀ i ∈ S, l ≤ f i) :
    Integrable (fun t : ℝ => ∑ i ∈ S, if l ≤ t ∧ t < f i then w i else 0) ∧
    (∫ t : ℝ, ∑ i ∈ S, if l ≤ t ∧ t < f i then w i else 0) =
      (∑ i ∈ S, w i * f i) - (∑ i ∈ S, w i) * l := by
  have ha (i : I) (_ : i ∈ S) :
      Integrable (fun t : ℝ => if l ≤ t ∧ t < f i then w i else (0 : ℝ)) := by
    rw [show (fun t => if l ≤ t ∧ t < f i then w i else 0) =
        (Set.Ico l (f i)).indicator (fun _ => w i) by funext x; simp [Set.indicator]]
    exact (integrableOn_const (measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  refine ⟨integrable_finsetSum _ ha, ?_⟩
  rw [integral_finsetSum _ ha, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sub, ← integral_segment l (f i) (h i hi), ← integral_const_mul]
  simp only [mul_ite, mul_one, mul_zero]

lemma compare_tails (S : Finset I) (T : Finset J) (U : Finset K)
    (f : I → ℝ) (g : J → ℝ) (r p : K → ℝ)
    (hm : (S.card : ℝ) = T.card + ∑ k ∈ U, p k)
    (ht : ∀ t : ℝ, ((S.filter fun i => t < f i).card : ℝ) ≤
      (T.filter fun j => t < g j).card + ∑ k ∈ U with t < r k, p k) :
    ∑ i ∈ S, f i ≤ (∑ j ∈ T, g j) + ∑ k ∈ U, p k * r k := by
  obtain ⟨l,hl⟩ := (S.image f ∪ T.image g ∪ U.image r).bddBelow
  obtain ⟨hS,eS⟩ := integral_tail S f (fun _ => 1) l fun i hi =>
    hl (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hi)))
  obtain ⟨hT,eT⟩ := integral_tail T g (fun _ => 1) l fun i hi =>
    hl (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi)))
  obtain ⟨hU,eU⟩ := integral_tail U r p l fun i hi =>
    hl (mem_union_right _ (mem_image_of_mem _ hi))
  have h := integral_mono hS (hT.add hU) (by
    intro t
    simp only [Pi.add_apply]
    by_cases lt : l ≤ t
    · simp only [lt, true_and, sum_boole, ← sum_filter]
      exact ht t
    · simp [lt])
  simp only [Pi.add_apply] at h
  rw [integral_add hT hU, eS, eT, eU] at h
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, hm] at h
  linarith

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
  {H : SimpleGraph W} [DecidableRel H.Adj]
  {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj]
  {u v p q : Sym2 V → ℝ}

/-- On any two-color copy of `H`, every comparison of an edge with an edge of the
opposite color is valid after paying prices on the whole copy. -/
def WitnessTest (H : SimpleGraph W) [DecidableRel H.Adj]
    (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj]
    (u v p q : Sym2 V → ℝ) : Prop :=
  ∀ (f : W ↪ V) (R L : Finset (Sym2 V)), R ⊆ B.edgeFinset → L ⊆ A.edgeFinset →
    Disjoint R L → R ∪ L = H.edgeFinset.map f.sym2Map →
    ∀ b ∈ R, ∀ a ∈ L, u b ≤ v a + (∑ x ∈ R, p x) + ∑ x ∈ L, q x

private lemma not_subset (h : H.Free A) (f : W ↪ V) :
    ¬ H.edgeFinset.map f.sym2Map ⊆ A.edgeFinset := by
  intro hs
  apply h
  refine isContained_iff_exists_le_comap.mpr ⟨f, ?_⟩
  rw [← map_le_iff_le_comap, ← edgeFinset_subset_edgeFinset, edgeFinset_map]
  exact hs

/-- No mixed copy survives a cut with the designated price margins. -/
lemma WitnessTest.free_cut (ht : WitnessTest H A B u v p q) (ha : H.Free A) (hb : H.Free B)
    (hp0 : ∀ x ∈ B.edgeFinset, 0 ≤ p x) (hq0 : ∀ x ∈ A.edgeFinset, 0 ≤ q x)
    {R L : Finset (Sym2 V)} (hR : R ⊆ B.edgeFinset) (hL : L ⊆ A.edgeFinset)
    (t : ℝ) (h1 : ∀ x ∈ R, t < u x - H.edgeFinset.card * p x)
    (h2 : ∀ x ∈ L, v x + H.edgeFinset.card * q x ≤ t) :
    H.Free (fromEdgeSet (↑(R ∪ L : Finset (Sym2 V)) : Set (Sym2 V))) := by
  intro hc
  obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp hc
  rw [← map_le_iff_le_comap, le_fromEdgeSet_iff] at hf
  let E := H.edgeFinset.map f.sym2Map
  have hE : E ⊆ R ∪ L := by
    intro x hx
    apply hf
    rw [← mem_edgeFinset, edgeFinset_map]
    exact hx
  let U := E ∩ R
  let T := E \ U
  have hU : U ⊆ R := inter_subset_right
  have hT : T ⊆ L := by
    intro x hx
    obtain ⟨he, hn⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (hE he)).resolve_left fun h => hn (mem_inter.mpr ⟨he,h⟩)
  have hd : Disjoint U T := disjoint_sdiff
  have hu : U ∪ T = E := union_sdiff_of_subset inter_subset_left
  have hpos : U.Nonempty := by
    by_contra! hem
    have hn := not_subset ha f
    change ¬ E ⊆ _ at hn
    rw [← hu, hem, empty_union] at hn
    exact hn (hT.trans hL)
  have hpos' : T.Nonempty := by
    by_contra! hem
    have hn := not_subset hb f
    change ¬ E ⊆ _ at hn
    rw [← hu, hem, union_empty] at hn
    exact hn (hU.trans hR)
  obtain ⟨b, hb', hmax⟩ := U.exists_max_image p hpos
  obtain ⟨a, ha', hmax'⟩ := T.exists_max_image q hpos'
  have hp : ∑ x ∈ U, p x ≤ U.card * p b := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hmax
  have hq : ∑ x ∈ T, q x ≤ T.card * q a := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hmax'
  have hc : (H.edgeFinset.card : ℝ) = U.card + (T.card : ℝ) := by
    norm_cast
    rw [← card_union_of_disjoint hd, hu, show E = _ from rfl, card_map]
  have hlt := h1 b (hU hb')
  have hle := h2 a (hT ha')
  have hw := ht f U T (hU.trans hR) (hT.trans hL) hd hu b hb' a ha'
  rw [hc] at hlt hle
  linarith [mul_nonneg (by positivity : 0 ≤ (T.card : ℝ)) (hp0 b (hR (hU hb'))),
    mul_nonneg (by positivity : 0 ≤ (U.card : ℝ)) (hq0 a (hL (hT ha')))]

omit [Fintype W] [DecidableRel H.Adj] in
private lemma inside_bound (E : Finset (Sym2 V)) (S : Finset V)
    (hn : ∀ e ∈ E, ¬e.IsDiag) (hs : ∀ e ∈ E, e.toFinset ⊆ S)
    (hf : H.Free (fromEdgeSet (↑E : Set (Sym2 V)))) :
    E.card ≤ extremalNumber S.card H := by
  classical
  let G := fromEdgeSet (↑E : Set (Sym2 V))
  have hin : H.Free (G.induce (S : Set V)) := fun h => hf (h.trans ⟨Copy.induce G _⟩)
  have hb := card_edgeFinset_le_extremalNumber hin
  rw [show Fintype.card (S : Set V) = S.card from Fintype.card_coe _,
    ← card_filter_edgeFinset_toFinset_subset S] at hb
  refine (card_le_card ?_).trans hb
  intro e he
  rw [mem_filter, @mem_edgeFinset V G e G.fintypeEdgeSet]
  refine ⟨?_, hs e he⟩
  rw [show G = _ from rfl, edgeSet_fromEdgeSet]
  exact ⟨he,hn e he⟩

/-- The costs on the two edge sets can be arbitrary. The prices `w` on the
additional vertices account for changes in the extremal number. -/
theorem transport_dual {S : Finset V} {w r : V → ℝ}
    (ht : WitnessTest H A B u v p q) (ha : H.Free A) (hb : H.Free B)
    (hp : ∀ x ∈ B.edgeFinset, 0 ≤ p x) (hq : ∀ x ∈ A.edgeFinset, 0 ≤ q x)
    (hae : ∀ x ∈ A.edgeFinset, x.toFinset ⊆ S)
    (hid : ∀ x ∈ B.edgeFinset, x ∈ A.edgeFinset → u x ≤ v x)
    (hw : ∀ x ∈ B.edgeFinset, ∀ s ∈ x.toFinset, s ∉ S → u x ≤ w s)
    (hm : (B.edgeFinset.card : ℝ) = A.edgeFinset.card + ∑ s ∈ Sᶜ, r s)
    (hg : ∀ T ⊆ Sᶜ, (extremalNumber (S.card + T.card) H : ℝ) ≤
      A.edgeFinset.card + ∑ s ∈ T, r s) :
    ∑ x ∈ B.edgeFinset, u x ≤ (∑ x ∈ A.edgeFinset, v x) + (∑ s ∈ Sᶜ, r s * w s) +
      H.edgeFinset.card * ((∑ x ∈ B.edgeFinset, p x) + ∑ x ∈ A.edgeFinset, q x) := by
  let f (x : Sym2 V) := u x - H.edgeFinset.card * p x
  let g (x : Sym2 V) := v x + H.edgeFinset.card * q x
  have h : ∑ i ∈ B.edgeFinset, f i ≤ (∑ i ∈ A.edgeFinset, g i) + ∑ s ∈ Sᶜ, r s * w s := by
    apply compare_tails _ _ _ f g w r hm
    intro t
    let R := B.edgeFinset.filter fun x => t < f x
    let L := A.edgeFinset.filter fun x => g x ≤ t
    let T := Sᶜ.filter fun s => t < w s
    have hle (x : Sym2 V) (hx : x ∈ R) : t < u x := by
      obtain ⟨hb', ht'⟩ := mem_filter.mp hx
      exact ht'.trans_le (sub_le_self _ (mul_nonneg (by positivity) (hp x hb')))
    have hd : Disjoint R L := by
      rw [Finset.disjoint_left]
      intro x hr hl
      obtain ⟨ha', ht'⟩ := mem_filter.mp hl
      exact (hle x hr).not_ge ((hid x (mem_filter.mp hr).1 ha').trans
        ((le_add_of_nonneg_right (mul_nonneg (by positivity) (hq x ha'))).trans ht'))
    have hcut := ht.free_cut ha hb hp hq (filter_subset _ _ : R ⊆ B.edgeFinset)
      (filter_subset _ _ : L ⊆ A.edgeFinset) t
      (fun x h => (mem_filter.mp h).2) (fun x h => (mem_filter.mp h).2)
    have he : ∀ e ∈ R ∪ L, ¬e.IsDiag := by
      intro e h
      rcases mem_union.mp h with h|h
      · exact not_isDiag_of_mem_edgeFinset (mem_filter.mp h).1
      · exact not_isDiag_of_mem_edgeFinset (mem_filter.mp h).1
    have hs : ∀ e ∈ R ∪ L, e.toFinset ⊆ S ∪ T := by
      intro e h
      rcases mem_union.mp h with h|h
      · intro a ha'
        by_cases hS : a ∈ S
        · exact mem_union_left _ hS
        exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hS,
          (hle e h).trans_le (hw e (mem_filter.mp h).1 a ha' hS)⟩)
      · exact (hae e (mem_filter.mp h).1).trans subset_union_left
    have hbound := inside_bound _ _ he hs hcut
    have hd' : Disjoint S T := disjoint_compl_right.mono_right (filter_subset _ _)
    rw [card_union_of_disjoint hd, card_union_of_disjoint hd'] at hbound
    have hb' : (R.card : ℝ) + L.card ≤ A.edgeFinset.card + ∑ s ∈ T, r s := by
      exact (show (R.card : ℝ) + L.card ≤ extremalNumber (S.card + T.card) H by
        exact_mod_cast hbound).trans (hg T (filter_subset _ _))
    have hcard : ((A.edgeFinset.filter fun x => t < g x).card : ℝ) + L.card =
        A.edgeFinset.card := by
      exact_mod_cast (by simpa [L] using
        card_filter_add_card_filter_not (s := A.edgeFinset) (fun x => t < g x) :
          (A.edgeFinset.filter fun x => t < g x).card + L.card = A.edgeFinset.card)
    rw [← hcard] at hb'
    change (R.card : ℝ) ≤ _ + ∑ s ∈ T, r s
    linarith
  simp only [f, g, sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  linarith

/-- At equal orders the comparison does not involve vertex costs. -/
theorem compare_at_order
    (ht : WitnessTest H A B u v p q) (ha : H.Free A) (hb : H.Free B)
    (hp : ∀ x ∈ B.edgeFinset, 0 ≤ p x) (hq : ∀ x ∈ A.edgeFinset, 0 ≤ q x)
    (hid : ∀ x ∈ B.edgeFinset, x ∈ A.edgeFinset → u x ≤ v x)
    (hA : A.edgeFinset.card = extremalNumber (Fintype.card V) H)
    (hB : B.edgeFinset.card = extremalNumber (Fintype.card V) H) :
    ∑ x ∈ B.edgeFinset, u x ≤ (∑ x ∈ A.edgeFinset, v x) +
      H.edgeFinset.card * ((∑ x ∈ B.edgeFinset, p x) + ∑ x ∈ A.edgeFinset, q x) := by
  have h := transport_dual (S := univ) (r := fun _ => 0) (w := fun _ => 0)
    ht ha hb hp hq (by simp) hid (by simp) (by simp [hA,hB]) (by
      intro T hT
      simp only [compl_univ, subset_empty] at hT
      simp [hT,hA])
  simpa using h

end Erdos713.Comparison
