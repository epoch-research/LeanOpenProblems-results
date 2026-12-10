import Submission.LocalDefs

/-! # Small connected dominating layers

In the graph on `U`, maintain a set of hubs `H` and independent centers
`I ⊆ H`. Hubs in the same old component must already be connected inside
`H`. Across the boundary of the dominated region, add the two ends of a
crossing edge; its undominated end is a fresh independent center. If there
is no crossing edge, one can start a fresh component with a single center.
Thus at most two hubs per center suffice, *in total* over all components.
-/

namespace EG184.Local.ClassConstruction

/-- The induced graph, keeping the old labels and isolating vertices outside `U`. -/
def within (G : SimpleGraph ℕ) (U : Finset ℕ) : SimpleGraph ℕ where
  Adj x y := x ∈ U ∧ y ∈ U ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem within_mono (G : SimpleGraph ℕ) {U V : Finset ℕ} (h : U ⊆ V) :
    within G U ≤ within G V := fun _ _ he => ⟨h he.1, h he.2.1, he.2.2⟩

abbrev Indep (G : SimpleGraph ℕ) (I : Finset ℕ) :=
  (I : Set ℕ).Pairwise (fun x y => ¬ G.Adj x y)

abbrev IndepBound (G : SimpleGraph ℕ) (S : Finset ℕ) (k : ℕ) :=
  ∀ I ⊆ S, Indep G I → I.card ≤ k

private def Near (G : SimpleGraph ℕ) (x y : ℕ) := x = y ∨ G.Adj x y

private def Dom (G : SimpleGraph ℕ) (H : Finset ℕ) (x : ℕ) := ∃ a ∈ H, Near G x a

private lemma dom_of_mem {G : SimpleGraph ℕ} {H : Finset ℕ} {x : ℕ} (hx : x ∈ H) : Dom G H x :=
  ⟨x, hx, .inl rfl⟩

private lemma near_reach {G : SimpleGraph ℕ} {U : Finset ℕ} {x y : ℕ}
    (hx : x ∈ U) (hy : y ∈ U) (h : Near G x y) : (within G U).Reachable x y := by
  rcases h with rfl | ha
  · exact .rfl
  · exact (show (within G U).Adj x y from ⟨hx, hy, ha⟩).reachable

/-- A property closed under adjacency propagates along a walk. -/
private lemma propagate {J : SimpleGraph ℕ} {P : ℕ → Prop}
    (hs : ∀ {u v}, J.Adj u v → P u → P v) {x y : ℕ} (hr : J.Reachable x y) (hx : P x) : P y := by
  rw [J.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hx
  | tail _ he ih => exact hs he ih

private def Preserves (G : SimpleGraph ℕ) (U H : Finset ℕ) :=
  ∀ a ∈ H, ∀ b ∈ H, (within G U).Reachable a b → (within G H).Reachable a b

private structure State (G : SimpleGraph ℕ) (U H I : Finset ℕ) : Prop where
  sub : H ⊆ U
  centers : I ⊆ H
  indep : Indep G I
  small : H.card ≤ 2 * I.card
  liftReach : Preserves G U H

private lemma enlarge {G : SimpleGraph ℕ} {U H I K : Finset ℕ} (st : State G U H I)
    {w : ℕ} (hw : ¬ Dom G H w) (hwK : w ∈ K) (hHK : H ⊆ K) (hKU : K ⊆ U)
    (hsize : K.card ≤ H.card + 2) (hlift : Preserves G U K) : State G U K (insert w I) := by
  have hwI : w ∉ I := fun h => hw (dom_of_mem (st.centers h))
  refine ⟨hKU, Finset.insert_subset_iff.mpr ⟨hwK, st.centers.trans hHK⟩, ?_, ?_, hlift⟩
  · change ((↑(insert w I) : Set ℕ)).Pairwise _
    rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨st.indep, fun b hb _ => ⟨fun h => hw ⟨b,st.centers hb,.inr h⟩,
      fun h => hw ⟨b,st.centers hb,.inr h.symm⟩⟩⟩
  · rw [Finset.card_insert_of_notMem hwI]
    have := st.small
    omega

/-- An unfinished state can be strictly enlarged. -/
private lemma extend_state {G : SimpleGraph ℕ} {U H I : Finset ℕ} (st : State G U H I)
    (hun : ∃ w ∈ U, ¬ Dom G H w) : ∃ K J, State G U K J ∧ H.card < K.card := by
  classical
  by_cases border : ∃ z w, z ∈ U ∧ Dom G H z ∧ w ∈ U ∧ ¬ Dom G H w ∧ G.Adj z w
  · obtain ⟨z, w, hzU, ⟨a, ha, hza⟩, hwU, hw, hzw⟩ := border
    let K := insert w (insert z H)
    have hwK : w ∈ K := Finset.mem_insert_self ..
    have hzK : z ∈ K := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    have hHK : H ⊆ K := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
    have hKU : K ⊆ U := Finset.insert_subset_iff.mpr ⟨hwU,Finset.insert_subset_iff.mpr ⟨hzU,st.sub⟩⟩
    have rz : (within G K).Reachable z a := near_reach hzK (hHK ha) hza
    have rw' : (within G K).Reachable w a := (near_reach hwK hzK (.inr hzw.symm)).trans rz
    have anchor (v : ℕ) (hv : v ∈ K) : ∃ b ∈ H, (within G K).Reachable v b := by
      simp only [K, Finset.mem_insert] at hv
      rcases hv with rfl | rfl | hv
      · exact ⟨a,ha,rw'⟩
      · exact ⟨a,ha,rz⟩
      · exact ⟨v,hv,.rfl⟩
    have hlift : Preserves G U K := by
      intro v hv v' hv' hr
      obtain ⟨b,hb,rb⟩ := anchor v hv
      obtain ⟨c,hc,rc⟩ := anchor v' hv'
      have rbc := ((rb.mono (within_mono G hKU)).symm.trans hr).trans (rc.mono (within_mono G hKU))
      exact (rb.trans ((st.liftReach b hb c hc rbc).mono (within_mono G hHK))).trans rc.symm
    have hsize : K.card ≤ H.card + 2 := by
      have := Finset.card_insert_le w (insert z H)
      have := Finset.card_insert_le z H
      dsimp only [K]; omega
    exact ⟨K, _, enlarge st hw hwK hHK hKU hsize hlift, Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hHK).2 ⟨w,hwK,fun h => hw (dom_of_mem h)⟩)⟩
  · obtain ⟨w, hwU, hw⟩ := hun
    have hwH : w ∉ H := fun h => hw (dom_of_mem h)
    have sep (b : ℕ) (hb : b ∈ H) : ¬ (within G U).Reachable b w := by
      intro hr
      apply hw
      refine propagate (P := Dom G H) ?_ hr (dom_of_mem hb)
      intro v v' he hd
      by_contra hn
      exact border ⟨v, v', he.1, hd, he.2.1, hn, he.2.2⟩
    have hlift : Preserves G U (insert w H) := by
      intro b hb c hc hr
      rcases Finset.mem_insert.mp hb with rfl | hbH <;> rcases Finset.mem_insert.mp hc with rfl | hcH
      · exact .rfl
      · exact (sep _ hcH hr.symm).elim
      · exact (sep _ hbH hr).elim
      · exact (st.liftReach _ hbH _ hcH hr).mono (within_mono G (Finset.subset_insert ..))
    refine ⟨insert w H, _, enlarge st hw (Finset.mem_insert_self ..) (Finset.subset_insert ..)
      (Finset.insert_subset_iff.mpr ⟨hwU,st.sub⟩) ?_ hlift, Finset.card_lt_card (Finset.ssubset_insert hwH)⟩
    exact (Finset.card_insert_le ..).trans (by omega)

private lemma saturated (G : SimpleGraph ℕ) (U : Finset ℕ) :
    ∃ H I, State G U H I ∧ ∀ x ∈ U, Dom G H x := by
  classical
  let F := U.powerset.filter fun H => ∃ I, State G U H I
  have empty : State G U ∅ ∅ := ⟨by simp, by simp, by simp [Indep], by simp, by simp [Preserves]⟩
  have hF : F.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp),∅,empty⟩⟩
  obtain ⟨H, hH, hmax⟩ := F.exists_max_image Finset.card hF
  obtain ⟨I, st⟩ := (Finset.mem_filter.mp hH).2
  refine ⟨H,I,st,?_⟩
  by_contra! hn
  obtain ⟨K,J,st',hlt⟩ := extend_state st hn
  exact hlt.not_ge (hmax K (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr st'.sub,J,st'⟩))

private lemma walk_inside {G : SimpleGraph ℕ} {U : Finset ℕ} {x y : ℕ}
    (p : (within G U).Walk x y) (hx : x ∈ U) : ∀ z ∈ p.support, z ∈ U := by
  induction p with
  | nil => simpa using hx
  | cons he _ ih => simpa using And.intro hx (ih he.2.1)

private lemma short_via {G : SimpleGraph ℕ} {H : Finset ℕ} {x y : ℕ}
    (hr : (within G (insert x (insert y H))).Reachable x y) :
    ∃ p : Word, Via x y H (H.card + 2) p ∧ p.IsChain G.Adj := by
  let K := insert x (insert y H)
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hin : ∀ z ∈ p.support, z ∈ K := walk_inside p (Finset.mem_insert_self ..)
  refine ⟨p.support, ⟨p.support_ne_nil, ?_, ?_, ?_, ?_⟩, p.isChain_adj_support.imp (fun {_ _} h => h.2.2)⟩
  · simp [List.head?_eq_some_head p.support_ne_nil]
  · simp [List.getLast?_eq_some_getLast p.support_ne_nil]
  · rw [← List.toFinset_card_of_nodup hp.support_nodup]
    have hsub : p.support.toFinset ⊆ K := fun z hz => hin z (List.mem_toFinset.mp hz)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_insert_le x (insert y H)
    have h₃ := Finset.card_insert_le y H
    dsimp only [K] at h₁; omega
  · intro z hz
    simpa only [K, Finset.mem_insert] using hin z hz

/-- One layer. The certificate includes a *single* independent set paying for
all its hubs. Terminals connected in `U` can be joined using only these hubs. -/
theorem exists_layer (G : SimpleGraph ℕ) (U : Finset ℕ) :
    ∃ H ⊆ U, (∃ I ⊆ U, Indep G I ∧ H.card ≤ 2 * I.card) ∧
      ∀ x ∈ U, ∀ y ∈ U, (within G U).Reachable x y →
        ∃ p : Word, Via x y H (H.card + 2) p ∧ p.IsChain G.Adj := by
  obtain ⟨H,I,st,dom⟩ := saturated G U
  refine ⟨H,st.sub,⟨I,st.centers.trans st.sub,st.indep,st.small⟩,?_⟩
  intro x hx y hy hr
  obtain ⟨a,ha,hxa⟩ := dom x hx
  obtain ⟨b,hb,hyb⟩ := dom y hy
  let K := insert x (insert y H)
  have hHK : H ⊆ K := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have hxK : x ∈ K := Finset.mem_insert_self ..
  have hyK : y ∈ K := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have rab := ((near_reach hx (st.sub ha) hxa).symm.trans hr).trans (near_reach hy (st.sub hb) hyb)
  have mid := (st.liftReach a ha b hb rab).mono (within_mono G hHK)
  exact short_via (((near_reach hxK (hHK ha) hxa).trans mid).trans (near_reach hyK (hHK hb) hyb).symm)

/-- Number the nonempty components on `U`. Their least representatives are
independent, so the labels fit into the independence bound. -/
theorem number_components (G : SimpleGraph ℕ) (U : Finset ℕ) {k : ℕ} (hi : IndepBound G U k) :
    ∃ idx : ℕ → ℕ, (∀ x ∈ U, idx x < k) ∧ ∀ x ∈ U, ∀ y ∈ U,
      idx x = idx y ↔ (within G U).Reachable x y := by
  classical
  let reach := (within G U).Reachable
  have ex (x : ℕ) : ∃ r, reach x r := ⟨x, SimpleGraph.Reachable.rfl⟩
  let rep (x : ℕ) := Nat.find (ex x)
  have hr (x : ℕ) : reach x (rep x) := Nat.find_spec (ex x)
  have hmin (x y : ℕ) (h : reach x y) : rep x ≤ y := Nat.find_min' (ex x) h
  let R := U.image rep
  have hR (x : ℕ) (hx : x ∈ U) : rep x ∈ R := Finset.mem_image_of_mem _ hx
  have hRU : R ⊆ U := by
    intro r hrR
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hrR
    exact propagate (J := within G U) (P := (· ∈ U)) (fun he _ => he.2.1) (hr x) hx
  have hrep {x y : ℕ} (h : reach x y) : rep x = rep y :=
    le_antisymm (hmin _ _ (h.trans (hr y))) (hmin _ _ (h.symm.trans (hr x)))
  have hind : Indep G R := by
    intro a ha b hb hab he
    have edge : (within G U).Adj a b := ⟨hRU ha,hRU hb,he⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact hab (hrep (((hr x).trans edge.reachable).trans (hr y).symm))
  have hcard := hi R hRU hind
  let idx (x : ℕ) : ℕ := if h : rep x ∈ R then (R.equivFin ⟨rep x,h⟩).val else 0
  refine ⟨idx,?_,?_⟩
  · intro x hx
    simpa only [idx, dif_pos (hR x hx)] using ((R.equivFin ⟨rep x,hR x hx⟩).isLt.trans_le hcard)
  · intro x hx y hy
    simp only [idx, dif_pos (hR x hx), dif_pos (hR y hy)]
    constructor
    · intro h
      have heq : rep x = rep y := congrArg Subtype.val (R.equivFin.injective (Fin.ext h))
      exact (hr x).trans (heq ▸ (hr y).symm)
    · intro h
      have heq : (⟨rep x,hR x hx⟩ : R) = ⟨rep y,hR y hy⟩ := Subtype.ext (hrep h)
      rw [heq]

end EG184.Local.ClassConstruction
