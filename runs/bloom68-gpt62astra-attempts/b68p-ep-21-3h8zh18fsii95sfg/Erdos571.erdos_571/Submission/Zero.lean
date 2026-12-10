import Submission.SeedAPI

/-! The zero-excess seed: a path of length two, rooted at one end. -/
namespace TurEx
open SimpleGraph Finset

namespace Zero

/-- `none` is the root, `some false` the center, and `some true` the other leaf. -/
private def path : Seed where
  V := Option Bool
  E := Bool
  side v := v.getD true
  left _ := some false
  right e := if e then some true else none
  sl _ := rfl
  sr e := by cases e <;> rfl
  uniqueEdge := by decide
  root := Option.isNone
  noRR _ := Or.inl rfl

private lemma path_nice : path.Nice := by
  let R := fun x y : path.V ↦ ∃ e, x = path.left e ∧ y = path.right e
  have fromCenter (v : path.V) : Relation.EqvGen R (some false) v := by
    rcases v with _ | (_ | _)
    · exact .rel _ _ ⟨false, rfl, rfl⟩
    · exact .refl _
    · exact .rel _ _ ⟨true, rfl, rfl⟩
  exact ⟨fun u v ↦ .trans _ _ _ (.symm _ _ (fromCenter u)) (fromCenter v),
    ⟨⟨none, rfl⟩⟩, fun b ↦ ⟨⟨some b, rfl⟩, rfl⟩⟩

private def nonroots : path.U ≃ Bool where
  toFun u := u.val.getD false
  invFun b := ⟨some b, rfl⟩
  left_inv := by rintro ⟨_ | b, h⟩ <;> first | rfl | cases h
  right_inv _ := rfl

private lemma path_a : path.a = 2 := (Fintype.card_congr nonroots).trans Fintype.card_bool
private lemma path_b : path.b = 2 := Fintype.card_bool

/-- A common root, distinct centers, and distinct leaves outside the root and
centers give an injection of the clean power (not just a homomorphism). -/
private lemma occ_of_branches {t : ℕ} {W : Type} {G : SimpleGraph W} (x : W)
    (c l : Fin t ↪ W) (hc : ∀ i, G.Adj (c i) x) (hl : ∀ i, G.Adj (c i) (l i))
    (hlx : ∀ i, l i ≠ x) (hlc : ∀ i j, l i ≠ c j) : (path.power t).Occ G := by
  let branch (p : Fin t × path.U) : W := if nonroots p.2 then l p.1 else c p.1
  have hb : Function.Injective branch := by
    rintro ⟨i,u⟩ ⟨j,v⟩ hij
    cases hu : nonroots u <;> cases hv : nonroots v <;> simp [branch, hu, hv] at hij
    · exact Prod.ext hij (nonroots.injective (hu.trans hv.symm))
    · exact (hlc j i hij.symm).elim
    · exact (hlc i j hij).elim
    · exact Prod.ext hij (nonroots.injective (hu.trans hv.symm))
  have hr (r : path.R) : r = ⟨none, rfl⟩ := by
    rcases r with ⟨_ | b, h⟩ <;> first | rfl | cases h
  let f := Sum.elim (fun _ : path.R ↦ x) branch
  have hf : Function.Injective f := by
    refine Sum.elim_injective.mpr ⟨fun a b _ ↦ (hr a).trans (hr b).symm, hb, ?_⟩
    rintro _ ⟨i,u⟩
    dsimp only [branch]
    split
    · exact (hlx i).symm
    · exact (hc i).ne.symm
  refine ⟨⟨f, hf⟩, ?_⟩
  rintro ⟨i, _ | _⟩
  · exact hc i
  · exact hl i

/-- From minimum degree `2*t+1`, first take `t` centers adjacent to `x`.
Each center still has at least `t` available leaves, enough for distinct choices. -/
private lemma occ_of_degree (t : ℕ) {W : Type} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (x : W) (hd : ∀ v, 2*t+1 ≤ G.degree v) : (path.power t).Occ G := by
  classical
  have hx : t ≤ G.degree x := by have := hd x; omega
  obtain ⟨k⟩ : Nonempty (Fin t ↪ G.neighborFinset x) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe,
      G.card_neighborFinset_eq_degree] using hx)
  let c : Fin t ↪ W := k.trans (.subtype (· ∈ G.neighborFinset x))
  have hc (i) : G.Adj (c i) x := ((G.mem_neighborFinset x _).mp (k i).property).symm
  let B := insert x (univ.map c)
  have hB : B.card ≤ t+1 := by simpa [B] using card_insert_le x (univ.map c)
  let S (i : Fin t) := G.neighborFinset (c i) \ B
  have hS (i) : t ≤ (S i).card := by
    refine le_trans ?_ (le_card_sdiff B (G.neighborFinset (c i)))
    rw [G.card_neighborFinset_eq_degree]
    have := hd (c i)
    omega
  have hall (s : Finset (Fin t)) : s.card ≤ (s.biUnion S).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · calc s.card ≤ t := by simpa using s.card_le_univ
           _ ≤ (S i).card := hS i
           _ ≤ _ := card_le_card (subset_biUnion_of_mem S hi)
  obtain ⟨l, hinj, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' S).mp hall
  have hout i : l i ∉ B := (mem_sdiff.mp (hmem i)).2
  apply occ_of_branches x c ⟨l, hinj⟩ hc
  · exact fun i ↦ (G.mem_neighborFinset ..).mp (mem_sdiff.mp (hmem i)).1
  · intro i he
    apply hout i
    change l i = x at he
    rw [he]
    exact mem_insert_self ..
  · intro i j he
    apply hout i
    change l i = c j at he
    rw [he]
    exact mem_insert_of_mem (mem_map_of_mem _ (mem_univ j))

/-- Deleting a vertex of degree less than `d` preserves `d * |V| < |E|`.
Thus it suffices to force the pattern in a nonempty graph of minimum degree `d`. -/
private lemma force_dense {P : Pat} {d : ℕ}
    (H : ∀ {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (_ : W),
      (∀ v, d ≤ G.degree v) → P.Occ G)
    {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (he : d * Fintype.card W < G.edgeFinset.card) : P.Occ G := by
  classical
  by_cases hall : ∀ v, d ≤ G.degree v
  · obtain ⟨x, _, _⟩ := G.ne_bot_iff_exists_adj.mp <|
      G.edgeFinset_nonempty.mp (card_pos.mp (Nat.zero_lt_of_lt he))
    exact H G x hall
  push Not at hall
  obtain ⟨v,hv⟩ := hall
  let s : Set W := {v}ᶜ
  have hn : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcard : Fintype.card s + 1 = Fintype.card W := by
    dsimp only [s]
    rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set W)]; omega
  have he' : d * Fintype.card s < (G.induce s).edgeFinset.card := by
    have hdel : (G.induce s).edgeFinset.card = G.edgeFinset.card - G.degree v := by
      dsimp only [s]
      rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
    rw [hdel]
    rw [← hcard, Nat.mul_add, Nat.mul_one] at he
    omega
  obtain ⟨f, hf⟩ := force_dense H (G.induce s) he'
  exact ⟨f.trans (.subtype (· ∈ s)), hf⟩
termination_by Fintype.card W
decreasing_by
  classical
  change Fintype.card s < Fintype.card W
  omega

private lemma path_upper (t : ℕ) : (path.power t).Upper 0 := by
  refine ⟨(2*t+1 : ℕ), by positivity, ?_⟩
  intro W _ G _ he
  simp only [add_zero, Real.rpow_one] at he
  apply force_dense (@occ_of_degree t) G
  exact_mod_cast he

end Zero

/-- The rooted path of length two is a nice seed of density one with linear-extremal powers. -/
theorem seed_zero : ∃ T : Seed, T.Nice ∧ 0 < T.a ∧ T.b = T.a ∧
    ∀ t : ℕ, 0 < t → (T.power t).Upper 0 :=
  ⟨Zero.path, Zero.path_nice, by rw [Zero.path_a]; decide, Zero.path_b.trans Zero.path_a.symm,
    fun t _ ↦ Zero.path_upper t⟩

end TurEx
