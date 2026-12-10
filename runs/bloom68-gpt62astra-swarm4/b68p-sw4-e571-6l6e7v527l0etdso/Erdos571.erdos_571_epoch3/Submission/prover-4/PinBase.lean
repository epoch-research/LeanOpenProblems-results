import Submission.PinCore

/-!
# The base pattern for the two-pin induction

Each arm of the base power has edges `root — z — x`.  In a graph of minimum
degree greater than `2*h`, choose `h` neighbors `z` of a root.  Each `z` has
at least `h` choices of `x` outside the root and all the chosen neighbors;
Hall's theorem gives distinct choices.  Deleting a vertex of degree at most
`2*h` in each free host now gives the bound `2*h*n` by induction on `n`.
-/

namespace Erdos571.PinCore

open LowerTemplate SimpleGraph Filter Asymptotics Finset
open scoped Sym2

/-- Row zero is `root → z`; row one is `x → z`.  The variables `z` and `x`
are numbered zero and one respectively. -/
private def baseRow : Template 1 2 2 where
  left := ![.inl 0, .inr 1]
  right := fun _ ↦ .inr 0
  nonLoop := by decide
  uniqueEdge := by decide
  touchesInternal := fun _ ↦ Or.inr ⟨0, rfl⟩

private def basePattern : Pattern 1 2 2 where
  T := baseRow
  color := Sum.elim (fun _ ↦ false) (fun w ↦ decide (w = 0))
  left_false := by decide
  right_true := by decide
  both := by decide
  connected := by
    intro h _
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨.inl 0, ?_⟩
    rintro (v | ⟨i,w⟩)
    · rw [Subsingleton.elim v 0]
    · have hcz : (baseRow.power h).Adj (.inl 0) (.inr (i,0)) := baseRow.lift_adj i 0
      have hxz : (baseRow.power h).Adj (.inr (i,1)) (.inr (i,0)) := baseRow.lift_adj i 1
      fin_cases w
      · exact hcz.reachable
      · exact hcz.reachable.trans hxz.symm.reachable

/-- Embed the power using distinct, disjoint lists of middles and ends. -/
private theorem arms_copy {h : ℕ} {V : Type*} (G : SimpleGraph V) (c : V) (z x : Fin h → V)
    (hz : Function.Injective z) (hx : Function.Injective x)
    (hcz : ∀ i, G.Adj c (z i)) (hzx : ∀ i, G.Adj (z i) (x i))
    (hcx : ∀ i, c ≠ x i) (hd : ∀ i j, z i ≠ x j) : baseRow.power h ⊑ G := by
  let f : Node 1 2 h → V := Sum.elim (fun _ ↦ c) (fun (i,w) ↦ ![z i, x i] w)
  refine ⟨(baseRow.powerHom h f ?_).toCopy ?_⟩
  · intro i t
    fin_cases t
    · exact hcz i
    · exact (hzx i).symm
  · change Function.Injective f
    rintro (v | ⟨i,t⟩) (w | ⟨j,u⟩) he
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · fin_cases u
      · exact ((hcz j).ne he).elim
      · exact (hcx j he).elim
    · fin_cases t
      · exact ((hcz i).ne' he).elim
      · exact ((hcx i).symm he).elim
    · fin_cases t <;> fin_cases u
      · exact congrArg (fun a : Fin h ↦ Sum.inr (a,0)) (hz he)
      · exact (hd i j he).elim
      · exact ((hd j i).symm he).elim
      · exact congrArg (fun a : Fin h ↦ Sum.inr (a,1)) (hx he)

private theorem copy_of_degree {h : ℕ} {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V) (hdeg : ∀ v, 2*h < G.degree v) : baseRow.power h ⊑ G := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin h ↪ G.neighborSet c) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, card_neighborSet_eq_degree]; have := hdeg c; omega)
  let z (i : Fin h) : V := e i
  have hz : Function.Injective z := Subtype.val_injective.comp e.injective
  let used := insert c (univ.image z)
  have hc : #used ≤ h+1 := by
    simpa [used] using (card_insert_le c (univ.image z)).trans (Nat.succ_le_succ card_image_le)
  let choices (i : Fin h) := G.neighborFinset (z i) \ used
  have hchoices (i : Fin h) : h ≤ #(choices i) := by
    have hd := hdeg (z i)
    rw [← card_neighborFinset_eq_degree] at hd
    exact (show h ≤ #(G.neighborFinset (z i)) - #used by omega).trans (le_card_sdiff ..)
  obtain ⟨x,hx,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    · exact (show #s ≤ h by simpa using s.card_le_univ).trans <|
        (hchoices i).trans (card_le_card (subset_biUnion_of_mem _ hi)))
  have hm (i : Fin h) := mem_sdiff.mp (hmem i)
  refine arms_copy G c z x hz hx (fun i ↦ (e i).property) (fun i ↦ ?_) (fun i he ↦ ?_)
    (fun i j he ↦ ?_)
  · exact (G.mem_neighborFinset ..).mp (hm i).1
  · exact (hm i).2 (he ▸ mem_insert_self _ _)
  · exact (hm j).2 (he ▸ mem_insert_of_mem (mem_image_of_mem z (mem_univ i)))

private theorem base_extremal (h n : ℕ) : extremalNumber n (baseRow.power h) ≤ 2*h*n := by
  classical
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff]
    intro G _ _
    simpa using (card_edgeFinset_le_card_choose_two (G := G))
  | succ n ih =>
    conv_lhs => rw [← Fintype.card_fin (n+1)]
    apply (extremalNumber_le_iff _ _).mpr
    intro G _ hf
    obtain ⟨v,hv⟩ : ∃ v, G.degree v ≤ 2*h := by
      by_contra! hd
      exact hf (copy_of_degree G 0 hd)
    have he := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hf v
    simp only [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at he
    rw [Nat.mul_succ]
    omega

/-- The path rooted at an endpoint starts the rational-exponent induction. -/
theorem exists_base : ∃ I : Pattern 1 2 2, ∀ h, 0 < h → Upper (I.T.power h) 0 := by
  refine ⟨basePattern, fun h hh ↦ ⟨2*(h:ℝ), by positivity, fun n ↦ ?_⟩⟩
  simp only [add_zero, Real.rpow_one]
  exact_mod_cast base_extremal h n

/-- The two tip edges at height two are disjoint. They cannot both map to
edges incident to the center of a star. -/
private theorem star_free {V : Type*} (r : V) : (baseRow.power 2).Free (starGraph r) := by
  rintro ⟨f⟩
  have he (i : Fin 2) : f (.inr (i,1)) = r ∨ f (.inr (i,0)) = r :=
    (starGraph_adj.mp (f.toHom.map_adj (baseRow.lift_adj i 1))).2
  rcases he 0 with u | u <;> rcases he 1 with v | v <;>
    exact absurd (f.injective (u.trans v.symm)) (by decide)

/-- The height-two power (a five-vertex path) itself realizes exponent one. -/
theorem one_endpoint : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  let H := baseRow.power 2
  let e := Fintype.equivFin (Node 1 2 2)
  have hcolor : H.IsBipartite := baseRow.isBipartite_power 2
    (fun v ↦ finTwoEquiv.symm (basePattern.color v)) (by decide)
  refine ⟨_, H.map e, hcolor.map e.toEmbedding, ?_⟩
  have hr (n : ℕ) : extremalNumber n (H.map e) = extremalNumber n H :=
    extremalNumber_congr rfl (Iso.map e H).symm
  simp_rw [hr, Real.rpow_one]
  constructor <;> apply isBigO_iff.mpr
  · refine ⟨4, Eventually.of_forall fun n ↦ ?_⟩
    simp only [Real.norm_natCast]
    exact_mod_cast base_extremal 2 n
  · refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    let r : Fin n := ⟨0, by omega⟩
    have he := card_edgeFinset_le_extremalNumber (star_free r)
    have hc := (isTree_starGraph r).card_edgeFinset
    simp only [Fintype.card_fin] at he hc
    have hl : n ≤ 2 * extremalNumber n H := by dsimp [H]; omega
    simp only [Real.norm_natCast]
    exact_mod_cast hl

end Erdos571.PinCore
