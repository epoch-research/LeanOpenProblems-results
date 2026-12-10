import Submission.CoronaUpperCoefficients

/-!
# Elementary tree endpoints and prescribed tree forcing

The B-empty auxiliary base is proved in the prescribed orientation, not
inferred from an unoriented occurrence. The t=1 and mu=1 final endpoints
have unconditional linear extremal bounds.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaUpper
open SimpleGraph Finset StationaryTree TreeCut RootedGraph
variable {W V R U P : Type*}

/-- A finite tree is forced by minimum degree at least its order. -/
theorem tree_copy_of_degree [Fintype W] [Fintype V] [Nonempty V]
    {T : SimpleGraph W} (hT : T.IsTree) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, Fintype.card W ≤ G.degree v) : Nonempty (Copy T G) := by
  let r : W := Classical.choice hT.connected.nonempty
  let v : V := Classical.choice (inferInstance : Nonempty V)
  have hcard : Fintype.card W ≤ Fintype.card V := (hd v).trans (G.degree_lt_card_verts v).le
  have hdeg : CommonNeighbor.ListDegrees T G (fun _ => univ) (Fintype.card W) := by
    intro u w _ x _
    have hb : Fintype.card W ≤ (G.neighborFinset x).card := by simpa using hd x
    convert hb using 1
    congr 1
    ext y
    simp
  obtain ⟨e,_,_,_⟩ := CommonNeighbor.tree_embed_lists hT r G (fun _ => univ) univ ∅
    (Fintype.card W) (by exact Finset.Subset.refl _) (by simpa using hcard) hdeg (by simp)
  exact ⟨e⟩

/-- Each prescribed host color has at least the minimum degree many vertices. -/
lemma color_class_large [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (hside : ProperColor G side) (k : ℕ) (hk : 0 < k)
    (hd : ∀ v, k ≤ G.degree v) (c : Bool) : k ≤ (univ.filter (fun v => side v = c)).card := by
  let v : V := Classical.choice (inferInstance : Nonempty V)
  have hex : ∃ x, side x ≠ c := by
    by_cases hv : side v = c
    · have hp : 0 < (G.neighborFinset v).card := by rw [card_neighborFinset_eq_degree]; exact hk.trans_le (hd v)
      obtain ⟨x,hx⟩ := card_pos.mp hp
      exact ⟨x,by simpa only [hv] using (hside ((G.mem_neighborFinset v x).mp hx)).symm⟩
    · exact ⟨v,hv⟩
  obtain ⟨x,hx⟩ := hex
  have hsub : G.neighborFinset x ⊆ univ.filter (fun v => side v = c) := by
    intro y hy
    have hxy := hside ((G.mem_neighborFinset x y).mp hy)
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    cases h₁ : side x <;> cases h₂ : side y <;> cases c <;> simp_all
  exact (hd x).trans (by simpa using card_le_card hsub)

/-- Elementary forcing with the orientation specified in advance. -/
theorem oriented_tree_copy_of_degree [Fintype W] [Fintype V] [Nonempty V]
    {T : SimpleGraph W} (hT : T.IsTree) (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor T σ)
    (hd : ∀ v, Fintype.card W ≤ G.degree v) :
    ∃ e : Copy T G, ∀ w, side (e w) = σ w := by
  let r : W := Classical.choice hT.connected.nonempty
  have hk : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hT.connected.nonempty
  let D : W → Finset V := fun w => univ.filter (fun v => side v = σ w)
  have hdeg : CommonNeighbor.ListDegrees T G D (Fintype.card W) := by
    intro u w huw x hx
    have hxu := (mem_filter.mp hx).2
    have he : (D w).filter (G.Adj x) = G.neighborFinset x := by
      ext y
      simp only [D,mem_filter,mem_univ,true_and,G.mem_neighborFinset]
      refine ⟨And.right,fun hxy => ⟨?_,hxy⟩⟩
      have hn := hside hxy
      have hw := hσ huw
      rw [hxu] at hn
      cases h₁ : σ u <;> cases h₂ : σ w <;> cases h₃ : side y <;> simp_all
    have hb : Fintype.card W ≤ (G.neighborFinset x).card := by simpa using hd x
    convert hb using 1
    congr 1
    convert he using 1
    ext y
    simp
  obtain ⟨e,he,_,_⟩ := CommonNeighbor.tree_embed_lists hT r G D (D r) ∅ (Fintype.card W)
    (Finset.Subset.refl _) (color_class_large G side hside _ hk hd _) hdeg (by simp)
  exact ⟨e,fun w => (mem_filter.mp (he w)).2⟩

/-- Connected petals sharing a nonempty root block have connected union. -/
theorem power_connected {F : SimpleGraph (R ⊕ U)} (hF : F.Connected)
    (hR : RootsIndependent F) [Nonempty R] [Nonempty P] : (power F P).Connected := by
  let r : R := Classical.choice (inferInstance : Nonempty R)
  let p₀ : P := Classical.choice (inferInstance : Nonempty P)
  let : Nonempty (R ⊕ (P × U)) := ⟨.inl r⟩
  have hr (v : R ⊕ (P × U)) : (power F P).Reachable (.inl r) v := by
    cases v with
    | inl s => exact (hF (.inl r) (.inl s)).map (petalCopy F hR p₀).toHom
    | inr v => exact (hF (.inl r) (.inr v.2)).map (petalCopy F hR v.1).toHom
  exact ⟨fun x y => (hr x).symm.trans (hr y)⟩

/-- With one shared root, gluing tree petals is again an ordinary tree. -/
theorem power_tree_of_one_root [Fintype R] [Fintype U] [Fintype P] [Nonempty R] [Nonempty P]
    {F : SimpleGraph (R ⊕ U)} (hF : F.IsTree) (hR : RootsIndependent F)
    (hcard : Fintype.card R = 1) : (power F P).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨power_connected hF.connected hR,?_⟩
  have h := hF.card_edgeFinset
  rw [Fintype.card_sum,hcard] at h
  have he : F.edgeFinset.card = Fintype.card U := by omega
  simp only [Nat.card_eq_fintype_card]
  rw [← edgeFinset_card,card_edgeFinset_power F hR,
    he,Fintype.card_sum,Fintype.card_prod,hcard]
  omega

/-- A single petal is literally the original independent-root graph. -/
def singlePowerIso {F : SimpleGraph (R ⊕ U)} (hR : RootsIndependent F) : power F (Fin 1) ≃g F where
  toEquiv := {
    toFun := foldVertex
    invFun := Sum.elim Sum.inl (fun u => .inr (0,u))
    left_inv := by rintro (r | ⟨p,u⟩); rfl; have hp : p = 0 := Subsingleton.elim _ _; subst p; rfl
    right_inv := by rintro (r | u) <;> rfl }
  map_rel_iff' := by
    rintro (r | ⟨p,u⟩) (s | ⟨q,v⟩)
    · exact iff_false_intro (hR r s)
    · rfl
    · rfl
    · change F.Adj (.inr u) (.inr v) ↔ p = q ∧ F.Adj (.inr u) (.inr v)
      simp only [Subsingleton.elim p q,true_and]

/-- All-orders linear edge upper bound for an arbitrary finite forbidden tree. -/
theorem tree_free_edges_le [Fintype W] [Fintype V] {T : SimpleGraph W} (hT : T.IsTree)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : T.Free G) :
    (G.edgeFinset.card : ℝ) ≤ Fintype.card W * (Fintype.card V : ℝ) := by
  by_contra hh
  have hlt : (Fintype.card W : ℝ)*Fintype.card V < G.edgeFinset.card := lt_of_not_ge hh
  obtain ⟨s,_,hm,hd⟩ := Regularization.exists_pruned_subset G univ (d := (Fintype.card W : ℝ)) (by positivity)
  have hmass : 0 < (Regularization.mass G s : ℝ) := by
    rw [Regularization.mass_univ,card_univ,Nat.cast_mul,Nat.cast_ofNat] at hm
    linarith
  have hs : s.Nonempty := by
    by_contra hn
    have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he,Regularization.mass] at hmass
  let : Nonempty s := ⟨⟨hs.choose,hs.choose_spec⟩⟩
  have hdegrees (v : s) : Fintype.card W ≤ (G.induce (s : Set V)).degree v := by
    have h := hd v.val v.property
    rw [Regularization.degreeIn_eq_degree_induce G s v] at h
    exact_mod_cast h
  obtain ⟨e⟩ := tree_copy_of_degree hT (G.induce (s : Set V)) hdegrees
  exact hfree ⟨(Copy.induce G (s : Set V)).comp e⟩

/-- No almost-regularization or positive-exponent assumption at the tree endpoint. -/
theorem tree_extremal_isBigO [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => (n : ℝ)^(1 : ℝ)) := by
  apply Asymptotics.isBigO_iff'.mpr
  refine ⟨(Fintype.card W : ℝ)+1,by positivity,Filter.Eventually.of_forall (fun n => ?_)⟩
  have he : (extremalNumber n T : ℝ) ≤ (Fintype.card W : ℝ)*n := by
    rw [← Fintype.card_fin n,extremalNumber_le_iff_of_nonneg T (by positivity)]
    intro G _ hfree
    exact tree_free_edges_le hT G hfree
  rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ extremalNumber n T from Nat.cast_nonneg _),
    abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg _)]
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _]

end Erdos571.CoronaUpper

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree TreeCut RootedGraph
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] (C : Core A B)

include C in
lemma card_A_one_of_B_empty [IsEmpty B] : Fintype.card A = 1 := by
  have he : C.graph = ⊥ := by
    ext u v
    cases u with
    | inl a => cases v with
      | inl a' => simp only [bot_adj,iff_false]; exact C.noAA a a'
      | inr b => exact isEmptyElim b
    | inr b => exact isEmptyElim b
  have hs : Subsingleton (A ⊕ B) := preconnected_bot_iff_subsingleton.mp (he ▸ C.tree.connected.preconnected)
  let hA : Subsingleton A := ⟨fun a b => Sum.inl_injective (hs.elim (.inl a) (.inl b))⟩
  exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hA) Fintype.card_pos

lemma card_A_one_of_mu_one (hμ : C.mu = 1) : Fintype.card A = 1 := by
  have hh := C.mass_le_mu_mul_card C.univ_core_connected
  rw [← C.target_edge_mass,card_univ,hμ,one_mul] at hh
  have hh' : C.target.edgeFinset.card ≤ Fintype.card (A ⊕ B) := by exact_mod_cast hh
  have he := C.target_tree.card_edgeFinset
  have ha : 0 < Fintype.card A := Fintype.card_pos
  simp only [TargetVertex,Fintype.card_sum] at he hh'
  omega

theorem target_power_tree_of_one_A (hA : Fintype.card A = 1) {t : ℕ} (ht : 0 < t) :
    (power C.target (Fin t)).IsTree := by
  let : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  exact CoronaUpper.power_tree_of_one_root C.target_tree C.target_rootsIndependent hA

/-- B-empty relative base, explicitly oriented. -/
theorem empty_B_oriented [IsEmpty B] {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) (hside : ProperColor G side)
    {t : ℕ} (ht : 0 < t)
    (hd : ∀ v, Fintype.card A + t*Fintype.card (A ⊕ B) ≤ G.degree v) :
    C.OrientedPower G side t := by
  apply CoronaUpper.oriented_tree_copy_of_degree (C.target_power_tree_of_one_A C.card_A_one_of_B_empty ht)
    G side (C.color ∘ foldVertex) hside
  · intro u v huv
    exact C.color_proper ((foldHom C.target (Fin t)).map_rel huv)
  · simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using hd

end Erdos571.CoronaFrontier.Core
