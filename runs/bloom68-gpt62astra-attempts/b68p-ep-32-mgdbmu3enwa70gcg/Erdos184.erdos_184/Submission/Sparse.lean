import Submission.LocalDefs
import Submission.SparseCounting

/-!
# Linear packings for graphs without a `32 × 32` biclique

In a light graph, `candidates` and star counting give a live vertex of
bounded degree. Isolating just this one vertex is enough for the live-vertex
account. In a non-light graph we use the degree bank to pay for a heavy cycle.
Both removals preserve biclique-freeness.
-/

open SimpleGraph

universe u
namespace Weighted184
variable {V : Type u}

/-- Edge deletion on a fixed vertex type preserves biclique-freeness. -/
theorem BicFree.mono {G J : SimpleGraph V} {k : ℕ} (hf : BicFree G k) (h : J ≤ G) :
    BicFree J k := fun A B hA hB hall => hf A B hA hB fun x hx y hy => h (hall x hx y hy)

private lemma scale_of_weight {b d : ℕ} (hd : 0 < d) (hdb : d ≤ b)
    (hw : (b : ℝ) * logWeight 2 d ≤ 24) : logScale 2 b d := by
  have hlog := logarg_pos d
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [logWeight, mul_one_div, div_le_iff₀ (by positivity), ← mul_assoc] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog.le
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hdb 2)) (by norm_num))
    (by positivity))

open Classical in
private theorem small_star_in_light : ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    BicFree G 32 → Light G (fun x => logWeight 2 (G.degree x)) → (∃ x y, G.Adj x y) →
    ∃ x, 0 < G.degree x ∧ G.degree x ≤ C := by
  obtain ⟨C, hC⟩ := bicFree_logScale_bound.{u}
  refine ⟨C, ?_⟩
  intro V _ G hf light he
  obtain ⟨U, X, hu, _, hsize, hX⟩ := candidates (weight_nn 2) (weight_lt_one (by norm_num)) light he
  have hdeg (x : V) (hx : x ∈ X) : G.degree x ≤ U.card :=
    Finset.card_le_card fun y hy => (hX x hx).2.2 ((G.mem_neighborFinset x y).mp hy)
  have hUC : U.card ≤ C := hC G hf U X hsize fun x hx =>
    ⟨(hX x hx).2.2, scale_of_weight (hX x hx).1 (hdeg x hx) (hX x hx).2.1⟩
  have hpos := hu.card_pos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  exact ⟨x, (hX x hx).1, (hdeg x hx).trans hUC⟩

open Classical in
private theorem star_singles [Fintype V] (G : SimpleGraph V) (x : V) :
    ∃ P : Blocks V, Packing G P ∧ P.card ≤ G.degree x ∧ (rest G P).IsIsolated x := by
  let f (y : V) := ({s(x,y)} : Set (Sym2 V))
  let P := (G.neighborFinset x).image f
  refine ⟨P, ⟨?_, ?_⟩, Finset.card_image_le, ?_⟩
  · intro s hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
    have h := (G.mem_neighborFinset x y).mp hy
    exact ⟨_, Or.inr ⟨x,y,h,rfl⟩, edgeSet_subgraphOfAdj h⟩
  · intro s hs t ht hne
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ht
    exact Set.disjoint_singleton.mpr (by simpa [f] using hne)
  · intro y hy
    obtain ⟨h, hnot⟩ := deleteEdges_adj.mp hy
    exact hnot (Set.mem_iUnion₂.mpr ⟨f y, Finset.mem_image_of_mem _ ((G.mem_neighborFinset x y).mpr h),
      Set.mem_singleton _⟩)

open Classical in
/-- Pay for a bounded-degree star in the light case, or one cycle otherwise. -/
private theorem paid_removal [Fintype V] {G : SimpleGraph V} {w : ℕ → ℝ} {C : ℕ}
    (hn : ∀ i, 0 ≤ w i)
    (small : Light G (fun x => w (G.degree x)) → ∃ x, 0 < G.degree x ∧ G.degree x ≤ C) :
    ∃ P : Blocks V, Packing G P ∧ rest G P < G ∧
      (P.card : ℝ) + fund C w (rest G P) ≤ fund C w G := by
  by_cases light : Light G (fun x => w (G.degree x))
  · obtain ⟨x, hx, hC⟩ := small light
    obtain ⟨P, hP, hcost, hiso⟩ := star_singles G x
    have hlt : rest G P < G := lt_of_le_of_ne (G.deleteEdges_le _) fun heq =>
      (G.degree_pos x).mp hx (heq ▸ hiso)
    refine ⟨P, hP, hlt, pay_local (T := {x}) hn ?_ ?_⟩
    · simpa using (hcost.trans hC).trans (show C ≤ 8*C by omega)
    · intro y hy
      obtain rfl := Finset.mem_singleton.mp hy
      exact ⟨hx, hiso⟩
  · unfold Light at light
    push Not at light
    obtain ⟨r, p, hp, hbig⟩ := light
    refine ⟨{p.toSubgraph.edgeSet}, ?_, pay_heavy hn hp hbig C⟩
    have hatom : Atom G p.toSubgraph.edgeSet := ⟨_, Or.inl ⟨r,p,hp,rfl⟩, rfl⟩
    exact ⟨by simpa using hatom, by simp⟩

open Classical in
private theorem packing_of_small_stars [Fintype V] {w : ℕ → ℝ} {C k : ℕ}
    (hn : ∀ i, 0 ≤ w i) (hC : ∀ J : SimpleGraph V, BicFree J k →
      Light J (fun x => w (J.degree x)) → (∃ x y, J.Adj x y) →
      ∃ x, 0 < J.degree x ∧ J.degree x ≤ C) (G : SimpleGraph V) :
    BicFree G k → ∃ P : Blocks V, Packing G P ∧ used P = G.edgeSet ∧ (P.card : ℝ) ≤ fund C w G := by
  induction G using (measure (fun J : SimpleGraph V => J.edgeFinset.card)).wf.induction with
  | h G ih =>
    intro hf
    by_cases he : ∃ x y, G.Adj x y
    · obtain ⟨P, hp, hlt, hpay⟩ := paid_removal hn fun light => hC G hf light he
      obtain ⟨Q, hq, hfull, hbound⟩ := ih (rest G P)
        (Finset.card_lt_card (edgeFinset_strict_mono hlt)) (hf.mono hlt.le)
      obtain ⟨hPQ, hcover⟩ := glue hp hq hfull
      refine ⟨P ∪ Q, hPQ, hcover, ?_⟩
      have hcard : ((P ∪ Q).card : ℝ) ≤ P.card + Q.card := by exact_mod_cast Finset.card_union_le P Q
      linarith
    · have hb : G = ⊥ := bot_unique (fun x y hxy => (he ⟨x,y,hxy⟩).elim)
      subst G
      refine ⟨∅, by simp [Packing], by simp [used], ?_⟩
      have hbank : 0 ≤ bank w (⊥ : SimpleGraph V) := Finset.sum_nonneg fun x _ =>
        Finset.sum_nonneg fun i _ => hn i
      simp only [Finset.card_empty, Nat.cast_zero, fund]
      positivity

private lemma fund_le [Fintype V] {w : ℕ → ℝ} (hs : Summable w) (hn : ∀ i, 0 ≤ w i)
    (C : ℕ) (G : SimpleGraph V) : fund C w G ≤ ((∑' i, w i) + (8*C : ℕ)) * Fintype.card V := by
  classical
  have hbank : bank w G ≤ (Fintype.card V : ℝ) * (∑' i, w i) := calc
    _ ≤ ∑ _ : V, (∑' i, w i) := Finset.sum_le_sum fun x _ =>
      hs.sum_le_tsum (Finset.range (G.degree x+1)) (fun i _ => hn i)
    _ = _ := by simp
  have hlive : ((live G).card : ℝ) ≤ Fintype.card V := by exact_mod_cast (live G).card_le_univ
  rw [fund, add_mul, mul_comm (∑' i, w i)]
  exact add_le_add hbank (mul_le_mul_of_nonneg_left hlive (by positivity))

/-- A graph containing no `32 × 32` complete bipartite subgraph admits an
exact edge partition into linearly many ordinary cycles and single edges. -/
theorem sparse_packing : ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    BicFree G 32 → ∃ P : Blocks V, Packing G P ∧ used P = G.edgeSet ∧ P.card ≤ K * Fintype.card V := by
  classical
  obtain ⟨C, hC⟩ := small_star_in_light.{u}
  obtain ⟨K, hK⟩ := exists_nat_ge ((∑' i, logWeight 2 i) + (8*C : ℕ))
  refine ⟨K, ?_⟩
  intro V _ G hf
  obtain ⟨P, hp, hcover, hbudget⟩ := packing_of_small_stars (weight_nn 2) hC G hf
  have h := hbudget.trans ((fund_le (logWeight_summable (by norm_num)) (weight_nn 2) C G).trans
    (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (Fintype.card V))))
  exact ⟨P, hp, hcover, by exact_mod_cast h⟩

end Weighted184
