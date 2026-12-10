import Submission.Lower.Pattern

/-! # A linear base case: the subdivided star

The two-edge path rooted at one endpoint has both colors among its free
vertices. Its `t`-th rooted power glues `t` such paths at their root.
-/

namespace Erdos571.Lower
open SimpleGraph Asymptotics Filter Finset

def basePattern : Pattern 1 2 2 where
  src := ![.inl 0, .inr 0]
  dst := ![.inr 0, .inr 1]
  loopless := by decide
  simple := by decide
  interior := by decide

def baseColor : Fin 1 ⊕ Fin 2 → Bool :=
  Sum.elim (fun _ => false) (fun i => decide (i = 0))

lemma baseColor_proper : ∀ e, baseColor (basePattern.src e) ≠ baseColor (basePattern.dst e) := by decide

lemma baseColor_exists_side (b : Bool) : ∃ i : Fin 2, baseColor (.inr i) = b := by
  cases b <;> decide

private lemma base_adj_mid {t : ℕ} (j : Fin t) :
    (basePattern.power t).Adj (.inl 0) (.inr (j, 0)) :=
  basePattern.power_adj j 0

private lemma base_adj_leaf {t : ℕ} (j : Fin t) :
    (basePattern.power t).Adj (.inr (j, 0)) (.inr (j, 1)) :=
  basePattern.power_adj j 1

lemma base_connected : (basePattern.power 1).Connected := by
  apply ((basePattern.power 1).connected_iff_exists_forall_reachable).2
  refine ⟨.inl 0, ?_⟩
  rintro (r | ⟨j, i⟩)
  · have : r = 0 := Subsingleton.elim _ _
    subst r; exact .rfl
  · fin_cases i
    · exact (base_adj_mid j).reachable
    · exact (base_adj_mid j).reachable.trans (base_adj_leaf j).reachable

private lemma base_copy {t : ℕ} {V : Type*} (G : SimpleGraph V) (c : V)
    {v w : Fin t → V} (hv : ∀ i, G.Adj c (v i)) (hw : ∀ i, G.Adj (v i) (w i))
    (hv' : Function.Injective v) (hw' : Function.Injective w)
    (hcw : ∀ i, c ≠ w i) (hvw : ∀ i j, v i ≠ w j) : basePattern.power t ⊑ G := by
  let f : Fin 1 ⊕ Fin t × Fin 2 → V := Sum.elim (fun _ => c)
    (fun p => if p.2 = 0 then v p.1 else w p.1)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · rintro x y ⟨j,e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · fin_cases e
      · simpa [f, node, basePattern] using hv j
      · simpa [f, node, basePattern] using hw j
    · fin_cases e
      · simpa [f, node, basePattern] using (hv j).symm
      · simpa [f, node, basePattern] using (hw j).symm
  · change Function.Injective f
    rintro (r | ⟨i,x⟩) (r' | ⟨j,y⟩) h
    · exact congrArg _ (Subsingleton.elim r r')
    · fin_cases y
      · exact (hv j).ne.elim h
      · exact (hcw j <| by simpa [f] using h).elim
    · fin_cases x
      · exact ((hv i).ne.symm <| by simpa [f] using h).elim
      · exact ((hcw i).symm <| by simpa [f] using h).elim
    · fin_cases x <;> fin_cases y
      · simpa [hv'.eq_iff, f] using h
      · exact (hvw i j <| by simpa [f] using h).elim
      · exact ((hvw j i).symm <| by simpa [f] using h).elim
      · simpa [hw'.eq_iff, f] using h

private lemma base_contained_of_degree {t : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ v, 2*t+1 ≤ G.degree v) :
    basePattern.power t ⊑ G := by
  classical
  let c := Classical.arbitrary V
  obtain ⟨v₀ : Fin t ↪ G.neighborFinset c⟩ := (Function.Embedding.nonempty_iff_card_le (α := Fin t) (β := ↥(G.neighborFinset c))).mpr (by
    simp only [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree]
    have := h c; omega)
  let v : Fin t → V := fun i => (v₀ i).val
  have hv : ∀ i, G.Adj c (v i) := fun i => G.mem_neighborFinset _ _ |>.mp (v₀ i).property
  let used := insert c (univ.image v)
  have hused : used.card ≤ t+1 := (card_insert_le ..).trans (by gcongr; exact card_image_le.trans_eq (by simp))
  let S (i : Fin t) := G.neighborFinset (v i) \ used
  have hS (i : Fin t) : t ≤ (S i).card := by
    apply le_trans _ (Finset.le_card_sdiff ..)
    rw [card_neighborFinset_eq_degree]
    have := h (v i); omega
  obtain ⟨w, hw', hw⟩ := (all_card_le_biUnion_card_iff_exists_injective S).mp fun u => by
    rcases u.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp
    · exact (u.card_le_univ.trans_eq (by simp)).trans <| (hS j).trans <| card_le_card <| subset_biUnion_of_mem _ hj
  have hn (j : Fin t) := Finset.mem_sdiff.mp (hw j)
  apply base_copy G c hv (fun i => (G.mem_neighborFinset ..).mp (hn i).1) _ hw'
  · intro j e
    exact (hn j).2 (by simp [used, ← e])
  · intro i j e
    exact (hn j).2 (by simp [used, ← e])
  · exact Subtype.val_injective.comp v₀.injective

lemma base_upper_nat (t n : ℕ) :
    extremalNumber n (basePattern.power t) ≤ (2*t+1)*n := by
  classical
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff]
    intro G _ _
    simp [Subsingleton.elim G ⊥]
  | succ n ih =>
    conv_lhs => enter [1]; rw [← Fintype.card_fin (n+1)]
    rw [extremalNumber_le_iff]
    intro G _ hg
    have : ¬ ∀ v, 2*t+1 ≤ G.degree v := fun h => hg (base_contained_of_degree G h)
    push Not at this
    obtain ⟨v,hv⟩ := this
    have hd := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hg v
    rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at hd
    rw [Nat.mul_succ]
    omega

theorem base_upper (t : ℕ) (_ht : 0 < t) :
    (fun n : ℕ => (extremalNumber n (basePattern.power t) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) + 0)) := by
  apply IsBigO.of_bound (2*t+1)
  filter_upwards with n
  simp only [add_zero, Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast base_upper_nat t n

end Erdos571.Lower
