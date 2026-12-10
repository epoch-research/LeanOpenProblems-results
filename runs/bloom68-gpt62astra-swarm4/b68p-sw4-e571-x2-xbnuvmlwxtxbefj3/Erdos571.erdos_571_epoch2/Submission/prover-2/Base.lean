import Submission.Realization

/-!
# The linear base case for rooted powers

Use the two-edge path rooted at one end. Its `t`-th power consists of `t`
two-edge paths with a common root and otherwise disjoint vertices. In a graph
of minimum degree greater than `2*t` it embeds at any root. Deletion of a
low-degree vertex therefore gives `ex(n, F.G t) ≤ 2*t*n`.
-/

namespace Erdos571.Realization
open SimpleGraph Finset Function Filter Asymptotics Erdos571.PowerGraph Erdos571.Transform

private def path₂ : Template 1 2 2 where
  u e := if e = 0 then .inl 0 else .inr 0
  v e := if e = 0 then .inr 0 else .inr 1
  loopless := by decide
  edge_injective := by decide
  has_nonroot := by decide

private def goodPath : Good path₂ where
  color := Sum.elim (fun _ ↦ 0) (fun i ↦ if i=0 then 1 else 0)
  proper := by decide
  both := by decide
  cover := by decide
  root := 0
  generate P h0 h x := by
    have h1 : P (.inr 0) := (h 0).mp h0
    have h2 : P (.inr 1) := (h 1).mp h1
    rcases x with z | i
    · fin_cases z; exact h0
    · fin_cases i
      · exact h1
      · exact h2

/-- Choose distinct representatives from `t` lists each of size at least `t`. -/
private lemma representatives {W : Type*} [DecidableEq W] {t : ℕ} (S : Fin t → Finset W)
    (hS : ∀ i, t ≤ (S i).card) : ∃ f : Fin t → W, Injective f ∧ ∀ i, f i ∈ S i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' S).mp
  intro s
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · calc
      s.card ≤ t := by simpa using s.card_le_univ
      _ ≤ (S i).card := hS i
      _ ≤ _ := card_le_card (subset_biUnion_of_mem S hi)

private lemma contains_path_power {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] {t : ℕ} (root : W) (hdeg : ∀ v, 2*t < G.degree v) :
    path₂.G t ⊑ G := by
  classical
  obtain ⟨mid, hmid, hmid_mem⟩ := representatives (fun _ : Fin t ↦ G.neighborFinset root)
    (by intro _; rw [card_neighborFinset_eq_degree]; have := hdeg root; omega)
  have hfirst (i) : G.Adj root (mid i) := (G.mem_neighborFinset _ _).mp (hmid_mem i)
  let used := insert root (univ.image mid)
  have hused : used.card ≤ t + 1 := by
    simpa [used, card_image_of_injective _ hmid] using card_insert_le root (univ.image mid)
  let S (i : Fin t) := G.neighborFinset (mid i) \ used
  have hS (i) : t ≤ (S i).card := by
    apply le_trans _ (le_card_sdiff used (G.neighborFinset (mid i)))
    rw [card_neighborFinset_eq_degree]
    have := hdeg (mid i)
    omega
  obtain ⟨leaf, hleaf, hleaf_mem⟩ := representatives S hS
  have hsecond (i) : G.Adj (mid i) (leaf i) :=
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hleaf_mem i)).1
  have hfresh (i) : leaf i ∉ used := (mem_sdiff.mp (hleaf_mem i)).2
  have hroot_leaf (i) : root ≠ leaf i := by
    intro he; apply hfresh i; rw [← he]; exact mem_insert_self ..
  have hmid_leaf (i j) : mid i ≠ leaf j := by
    intro he; apply hfresh j; rw [← he]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  let arm (p : Fin t × Fin 2) := if p.2 = 0 then mid p.1 else leaf p.1
  have harm : Injective arm := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    fin_cases a <;> fin_cases b
    · exact Prod.ext (hmid h) rfl
    · exact (hmid_leaf i j h).elim
    · exact (hmid_leaf j i h.symm).elim
    · exact Prod.ext (hleaf h) rfl
  let f : PowerVertex 1 2 t → W := Sum.elim (fun _ ↦ root) arm
  have hf : Injective f := (injective_of_subsingleton _).sumElim harm (by
    rintro _ ⟨i,j⟩; fin_cases j
    · exact (hfirst i).ne
    · exact hroot_leaf i)
  have hedge (i : Fin t) (e : Fin 2) :
      G.Adj (f (copyMap i (path₂.u e))) (f (copyMap i (path₂.v e))) := by
    fin_cases e
    · exact hfirst i
    · exact hsecond i
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro p q hpq
  rcases path₂.G_adj_iff.mp hpq with ⟨i,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hedge i e
  · exact (hedge i e).symm

private lemma path_extremal (t n : ℕ) : extremalNumber n (path₂.G t) ≤ 2*t*n := by
  classical
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff]
    intro G _ _
    simpa using (card_edgeFinset_le_card_choose_two (G := G))
  | succ n ih =>
    rw [← Fintype.card_fin (n+1), extremalNumber_le_iff]
    intro G _ hfree
    obtain ⟨v,hv⟩ : ∃ v, G.degree v ≤ 2*t := by
      by_contra! hdeg
      exact hfree (contains_path_power G 0 hdeg)
    have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hfree v
    rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.succ_sub_one] at hdel
    rw [Fintype.card_fin, Nat.mul_succ]
    omega

/-- The rooted two-edge path realizes the zero increment above the linear exponent. -/
theorem base : Achieved 0 := by
  refine ⟨1, 2, 0, path₂, ⟨goodPath⟩, by norm_num, fun t _ ↦ ?_⟩
  apply IsBigO.of_bound (2 * t : ℝ)
  refine Eventually.of_forall fun n ↦ ?_
  simp only [add_zero, Real.rpow_one, Real.norm_natCast]
  exact_mod_cast path_extremal t n

end Erdos571.Realization
