import Submission.PermutationBudget.Budget
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Injective rooted-copy calculus and the strict Erdős–Sós bound. -/
namespace BernoulliHalves
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open SimpleGraph
open scoped BigOperators
universe u v
variable {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]

noncomputable section
open Classical
variable (G : SimpleGraph α)

/-- Injection, actual edges, the fixed root, and all nonroot images in `U`. -/
def CanRoot (T : SimpleGraph β) (r : β) (x : α) (U : Finset α) : Prop :=
  ∃ f : β → α, Function.Injective f ∧ (∀ a b, T.Adj a b → G.Adj (f a) (f b)) ∧
    f r = x ∧ ∀ a, a ≠ r → f a ∈ U

lemma canRoot_mono (T : SimpleGraph β) (r : β) (x : α) : Monotone (CanRoot G T r x) := by
  intro U W hUW h
  rcases h with ⟨f, hi, he, hr, hU⟩
  exact ⟨f, hi, he, hr, fun a ha => hUW (hU a ha)⟩

lemma contained_of_canRoot {T : SimpleGraph β} {r : β} {x : α} {U : Finset α}
    (h : CanRoot G T r x U) : T.IsContained G := by
  rcases h with ⟨f, hi, he, _, _⟩
  exact ⟨⟨⟨f, fun {_ _} ha => he _ _ ha⟩, hi⟩⟩

lemma canRoot_single [Subsingleton β] (T : SimpleGraph β) (r : β) (x : α) (U : Finset α) :
    CanRoot G T r x U := by
  refine ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _, ?_, rfl, ?_⟩
  · intro a b hab
    exact (hab.ne (Subsingleton.elim a b)).elim
  · intro a ha
    exact (ha (Subsingleton.elim a r)).elim

/-- Append the deleted leaf at a real host neighbor of the child root. -/
lemma canRoot_leaf {T : SimpleGraph β} {r b : β} (hrb : T.Adj r b)
    (only : ∀ z, T.Adj r z → z = b) {x y : α} {U : Finset α}
    (hxy : G.Adj x y) (hx : x ∉ U)
    (h : CanRoot G (T.induce ({r} : Set β)ᶜ) ⟨b, by simpa using hrb.ne.symm⟩ y U) :
    CanRoot G T r x (insert y U) := by
  let b' : ↑(({r} : Set β)ᶜ) := ⟨b, by simpa using hrb.ne.symm⟩
  change CanRoot G _ b' y U at h
  obtain ⟨f, hi, he, hb, hU⟩ := h
  have avoids : ∀ z, f z ≠ x := by
    intro z
    by_cases hz : z = b'
    · subst z
      simpa [hb] using hxy.ne.symm
    · intro ha
      exact hx (ha ▸ hU z hz)
  let g (z : β) : α := if hz : z = r then x else f ⟨z, by simpa using hz⟩
  have gr : g r = x := by simp [g]
  have gb : g b = y := by simp [g, hrb.ne.symm, ← hb, b']
  refine ⟨g, ?_, ?_, gr, ?_⟩
  · intro z w hzw
    by_cases hz : z = r <;> by_cases hw : w = r
    · exact hz.trans hw.symm
    · subst z
      exact (avoids ⟨w, by simpa using hw⟩ (by simpa [g, hw] using hzw.symm)).elim
    · subst w
      exact (avoids ⟨z, by simpa using hz⟩ (by simpa [g, hz] using hzw)).elim
    · exact congrArg Subtype.val (hi (by simpa [g, hz, hw] using hzw))
  · intro z w hzw
    by_cases hz : z = r
    · subst z
      have : w = b := only w hzw
      subst w
      simpa [gr, gb] using hxy
    · by_cases hw : w = r
      · subst w
        have : z = b := only z hzw.symm
        subst z
        simpa [gr, gb] using hxy.symm
      · simpa [g, hz, hw] using he ⟨z, by simpa using hz⟩ ⟨w, by simpa using hw⟩ (induce_adj.mpr hzw)
  · intro z hz
    by_cases hzb : z = b
    · subst z; simp [gb]
    · apply Finset.mem_insert_of_mem
      have hn : (⟨z, by simpa using hz⟩ : ↑(({r} : Set β)ᶜ)) ≠ b' :=
        fun hh => hzb (congrArg Subtype.val hh)
      simpa [g, hz] using hU _ hn

/-- An oriented edge cut, with only the seam crossing the two components. -/
structure EdgeSide (T : SimpleGraph β) (r b : β) where
  side : Set β
  right_mem : b ∈ side
  left_notMem : r ∉ side
  connected_side : (T.induce side).Connected
  connected_compl : (T.induce sideᶜ).Connected
  cross : ∀ ⦃z w⦄, T.Adj z w → z ∉ side → w ∈ side → z = r ∧ w = b

private lemma reachable_preserves' {T : SimpleGraph β} {P : β → Prop} {a b : β}
    (step : ∀ ⦃x y⦄, T.Adj x y → P x → P y) (p : T.Reachable a b) (hp : P a) : P b := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => exact hp
  | cons e w ih => exact ih (step e hp)

private lemma connected_reachableSet {T H : SimpleGraph β} (hHT : H ≤ T) (a : β) :
    (T.induce {z | H.Reachable a z}).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨a, Reachable.refl a⟩, ?_⟩
  rintro ⟨z, hz⟩
  obtain ⟨p⟩ := hz
  let w := p.mapLe hHT
  have hw : ∀ x ∈ w.support, H.Reachable a x := by
    intro x hx
    have hx' : x ∈ p.support := by simpa only [w, Walk.support_mapLe_eq_support] using hx
    exact (p.takeUntil x hx').reachable
  exact (w.induce _ hw).reachable

/-- The two sides obtained by deleting a tree edge. -/
lemma EdgeSide.exists_of_adj {T : SimpleGraph β} {r b : β} (hT : T.IsTree) (hrb : T.Adj r b) :
    Nonempty (EdgeSide T r b) := by
  classical
  let H := T.deleteEdges {s(r,b)}
  have hbridge : ¬ H.Reachable r b :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hrb)
  have hDel {z w : β} : H.Adj z w ↔ T.Adj z w ∧ s(z,w) ≠ s(r,b) := by simp [H]
  have hcover (z : β) : H.Reachable r z ∨ H.Reachable b z := by
    apply reachable_preserves' (P := fun v => H.Reachable r v ∨ H.Reachable b v) _
      (hT.connected r z) (Or.inl (Reachable.refl r))
    intro x y hxy hx
    by_cases h : s(x,y) = s(r,b)
    · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (Reachable.refl _)
      · exact Or.inl (Reachable.refl _)
    · exact hx.imp (fun hp => hp.trans (hDel.mpr ⟨hxy, h⟩).reachable)
        (fun hp => hp.trans (hDel.mpr ⟨hxy, h⟩).reachable)
  let S : Set β := {z | H.Reachable b z}
  have hcomp : Sᶜ = {z | H.Reachable r z} := by
    ext z
    change (¬ H.Reachable b z) ↔ H.Reachable r z
    exact ⟨fun hz => (hcover z).resolve_right hz, fun hz hw => hbridge (hz.trans hw.symm)⟩
  refine ⟨⟨S, Reachable.refl b, fun h => hbridge h.symm,
    connected_reachableSet (T := T) (deleteEdges_le _) b, ?_, ?_⟩⟩
  · rw [hcomp]
    exact connected_reachableSet (T := T) (deleteEdges_le _) r
  · intro z w hzw hz hw
    have he : s(z,w) = s(r,b) := by
      by_contra hn
      exact hz (hw.trans (hDel.mpr ⟨hzw, hn⟩).symm.reachable)
    rcases Sym2.eq_iff.mp he with h | ⟨hzb, _⟩
    · exact h
    · exact (hz (hzb.symm ▸ (show b ∈ S from Reachable.refl b))).elim

lemma EdgeSide.insert_connected {T : SimpleGraph β} {r b : β} (E : EdgeSide T r b)
    (hrb : T.Adj r b) : (T.induce (insert r E.side)).Connected := by
  let f : (T.induce E.side) →g (T.induce (insert r E.side)) :=
    ⟨fun z => ⟨z, Set.mem_insert_of_mem r z.prop⟩, fun h => h⟩
  let r' : (insert r E.side : Set β) := ⟨r, Set.mem_insert r _⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨r', ?_⟩
  intro z
  rcases Set.mem_insert_iff.mp z.prop with hz | hz
  · have hzr : z = r' := Subtype.ext hz
    rw [hzr]
  · have h : (T.induce (insert r E.side)).Adj r' (f ⟨b, E.right_mem⟩) := hrb
    exact h.reachable.trans ((E.connected_side ⟨b, E.right_mem⟩ ⟨z, hz⟩).map f)

lemma canRoot_fusion {T : SimpleGraph β} {r b : β} (E : EdgeSide T r b)
    {x : α} {A B : Finset α}
    (h1 : CanRoot G (T.induce E.sideᶜ) ⟨r, E.left_notMem⟩ x A)
    (h2 : CanRoot G (T.induce (insert r E.side)) ⟨r, Set.mem_insert _ _⟩ x B)
    (hAB : Disjoint A B) : CanRoot G T r x (A ∪ B) := by
  obtain ⟨f, fi, fe, fr, fA⟩ := h1
  obtain ⟨g, gi, ge, gr, gB⟩ := h2
  let h (z : β) : α := if hz : z ∈ E.side then g ⟨z, Set.mem_insert_of_mem _ hz⟩ else f ⟨z, hz⟩
  have hr : h r = x := by simpa [h, E.left_notMem] using fr
  have usedF {z : β} {hz : z ∉ E.side} (hne : z ≠ r) : f ⟨z,hz⟩ ∈ A :=
    fA _ (fun e => hne (congrArg Subtype.val e))
  have usedG {z : β} {hz : z ∈ E.side} : g ⟨z,Set.mem_insert_of_mem _ hz⟩ ∈ B :=
    gB _ (fun e => by
      have hr' : z = r := congrArg Subtype.val e
      exact E.left_notMem (hr' ▸ hz))
  have hc {z w : β} (hz : z ∉ E.side) (hw : w ∈ E.side) : h z ≠ h w := by
    intro hh
    by_cases hzr : z = r
    · subst z
      have hsame : g ⟨w, Set.mem_insert_of_mem _ hw⟩ = g ⟨r, Set.mem_insert _ _⟩ := by
        rw [gr, ← hr, hh]
        simp [h, hw]
      have hr' : w = r := congrArg Subtype.val (gi hsame)
      exact E.left_notMem (hr' ▸ hw)
    · have hmem : h z ∈ A := by simpa [h, hz] using usedF (hz := hz) hzr
      have hmem' : h w ∈ B := by simpa [h, hw] using (usedG (hz := hw))
      exact Finset.disjoint_left.mp hAB (hh ▸ hmem) hmem'
  have across {z w : β} (hz : z ∉ E.side) (hw : w ∈ E.side) (hzw : T.Adj z w) :
      G.Adj (h z) (h w) := by
    have hzr := (E.cross hzw hz hw).1
    subst z
    have hh := ge ⟨r, Set.mem_insert _ _⟩ ⟨w, Set.mem_insert_of_mem _ hw⟩ (induce_adj.mpr hzw)
    simpa [hr, h, hw, E.left_notMem, fr, gr] using hh
  refine ⟨h, ?_, ?_, hr, ?_⟩
  · intro z w heq
    by_cases hz : z ∈ E.side <;> by_cases hw : w ∈ E.side
    · exact congrArg Subtype.val (gi (by simpa [h, hz, hw] using heq))
    · exact (hc hw hz heq.symm).elim
    · exact (hc hz hw heq).elim
    · exact congrArg Subtype.val (fi (by simpa [h, hz, hw] using heq))
  · intro z w hzw
    by_cases hz : z ∈ E.side <;> by_cases hw : w ∈ E.side
    · simpa [h, hz, hw] using ge ⟨z, Set.mem_insert_of_mem _ hz⟩ ⟨w, Set.mem_insert_of_mem _ hw⟩
        (induce_adj.mpr hzw)
    · exact (across hw hz hzw.symm).symm
    · exact across hz hw hzw
    · simpa [h, hz, hw] using fe ⟨z,hz⟩ ⟨w,hw⟩ (induce_adj.mpr hzw)
  · intro z hzr
    by_cases hz : z ∈ E.side
    · exact Finset.mem_union_right _ (by simpa [h,hz] using usedG (hz := hz))
    · exact Finset.mem_union_left _ (by simpa [h,hz] using usedF (hz := hz) hzr)

lemma canRoot_budget [Fintype β] (T : SimpleGraph β) (hT : T.IsTree) (r : β) :
    budget G (CanRoot G T r) ≤ (Fintype.card β - 1) * (Fintype.card α * denom α) := by
  classical
  have main : ∀ k : ℕ, ∀ (W : Type v) [Fintype W] (F : SimpleGraph W) (r : W),
      F.IsTree → Fintype.card W = k → budget G (CanRoot G F r) ≤
        (k-1) * (Fintype.card α * denom α) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro W inst F a hF hcard
      by_cases hk : k ≤ 1
      · haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hk)
        have hf (x : α) (l : List α) : hit (CanRoot G F a x) ∅ l = 0 := by
          cases l <;> simp [hit, canRoot_single G F a x ∅]
        simp [budget, charge, hf]
      · haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨b, hab⟩ := hF.connected.preconnected.exists_adj_of_nontrivial a
        by_cases hdeg : F.degree a = 1
        · have only : ∀ z, F.Adj a z → z = b := by
            obtain ⟨v, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
            exact fun z hz => (hu z hz).trans (hu b hab).symm
          let S := ({a} : Set W)ᶜ
          let b' : S := ⟨b, by simpa [S] using hab.ne.symm⟩
          have hF' : (F.induce S).IsTree :=
            ⟨hF.connected.induce_compl_singleton_of_degree_eq_one hdeg, hF.isAcyclic.induce _⟩
          have hS : Fintype.card S = k-1 := by
            rw [show Fintype.card S = Fintype.card W - Fintype.card ({a} : Set W) from
              Fintype.card_subtype_compl (fun z => z ∈ ({a} : Set W)),
              Set.fintypeCard_eq_ncard, Set.ncard_singleton, hcard]
          have hlt : Fintype.card S < k := by omega
          have hb := ih (Fintype.card S) hlt S (F.induce S) b' hF' rfl
          have hs := budget_leaf G (canRoot_mono G F a) (canRoot_mono G (F.induce S) b')
            (fun hxy hx hd => canRoot_leaf G hab only hxy hx hd)
          refine hs.trans (Nat.add_le_add_left hb _ |>.trans ?_)
          have hk' : 1 + (Fintype.card S-1) = k-1 := by omega
          rw [← hk', Nat.add_mul, Nat.one_mul]
        · obtain ⟨E⟩ := EdgeSide.exists_of_adj hF hab
          let S := E.side
          let L := Sᶜ
          let R := insert a S
          let aL : L := ⟨a, E.left_notMem⟩
          let aR : R := ⟨a, Set.mem_insert _ _⟩
          have hL : (F.induce L).IsTree := ⟨E.connected_compl, hF.isAcyclic.induce _⟩
          have hR : (F.induce R).IsTree := ⟨E.insert_connected hab, hF.isAcyclic.induce _⟩
          have hother : ∃ z, z ≠ b ∧ F.Adj a z := by
            by_contra h
            apply hdeg
            apply degree_eq_one_iff_existsUnique_adj.mpr
            refine ⟨b, hab, ?_⟩
            intro z hz
            by_contra hn
            exact h ⟨z, hn, hz⟩
          obtain ⟨z, hzb, haz⟩ := hother
          have hz : z ∉ R := by
            intro h
            rcases Set.mem_insert_iff.mp h with he | he
            · exact haz.ne he.symm
            · exact hzb (E.cross haz E.left_notMem he).2
          have hLt : Fintype.card L < k := by
            rw [← hcard]
            exact Fintype.card_subtype_lt (x := b) (by simpa [L, S] using E.right_mem)
          have hRt : Fintype.card R < k := by
            rw [← hcard]
            exact Fintype.card_subtype_lt (x := z) hz
          have hsum : Fintype.card L + Fintype.card S = k := by
            have hc := Fintype.card_subtype_compl (fun z => z ∈ S)
            have hle : Fintype.card S ≤ Fintype.card W := Fintype.card_subtype_le _
            change Fintype.card L = Fintype.card W - Fintype.card S at hc
            omega
          have hRcard : Fintype.card R = Fintype.card S + 1 := by
            rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, Set.ncard_insert_of_notMem E.left_notMem]
          have hLpos : 1 ≤ Fintype.card L := Fintype.card_pos_iff.mpr ⟨aL⟩
          have hadd : (Fintype.card R - 1) + (Fintype.card L - 1) = k-1 := by omega
          have hl := ih (Fintype.card L) hLt L (F.induce L) aL hL rfl
          have hr := ih (Fintype.card R) hRt R (F.induce R) aR hR rfl
          have hs := budget_fusion G (fun x {_ _} hu hv hd => canRoot_fusion G E (x := x) hu hv hd)
          exact hs.trans ((Nat.add_le_add hr hl).trans (by rw [← Nat.add_mul, hadd]))
  exact main _ β T r hT rfl

/-- Strict Erdős–Sós for finite simple graphs, proved by the finite rank charge.
    A leaf seam suffices for existence; the other seam counts are in PROOF.md. -/
theorem strict_erdos_sos [Fintype β] (T : SimpleGraph β) (hT : T.IsTree)
    (h : (Fintype.card β - 2) * Fintype.card α < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  by_cases hsmall : Fintype.card β ≤ 1
  · haveI : Subsingleton β := Fintype.card_le_one_iff_subsingleton.mp hsmall
    have ht : Nonempty β := hT.connected.nonempty
    have hn : Nonempty α := by
      have he : G.edgeFinset.Nonempty := by
        apply Finset.card_pos.mp
        rw [G.edgeFinset_card, Set.fintypeCard_eq_ncard]
        omega
      obtain ⟨p, _⟩ := he
      exact Sym2.inductionOn p (fun u _ => ⟨u⟩)
    exact contained_of_canRoot G (canRoot_single G T (Classical.choice ht) (Classical.choice hn) ∅)
  · haveI : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, had⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨b, hab, only⟩ := degree_eq_one_iff_existsUnique_adj.mp had
    let S := ({a} : Set β)ᶜ
    let b' : S := ⟨b, by simpa [S] using hab.ne.symm⟩
    have hS : (T.induce S).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one had, hT.isAcyclic.induce _⟩
    have hb := canRoot_budget G (T.induce S) hS b'
    have hc : Fintype.card S = Fintype.card β - 1 := by
      rw [show Fintype.card S = Fintype.card β - Fintype.card ({a} : Set β) from
        Fintype.card_subtype_compl (fun z => z ∈ ({a} : Set β)),
        Set.fintypeCard_eq_ncard, Set.ncard_singleton]
    rw [hc, Nat.sub_sub] at hb
    by_contra hn
    have hfail : ∀ {x y U}, G.Adj x y → U ⊆ others x y →
        ¬ CanRoot G (T.induce S) b' x U := by
      intro x y U hxy hU hgood
      have hy : y ∉ U := fun hh => by simpa [others] using hU hh
      exact hn (contained_of_canRoot G (canRoot_leaf G hab only hxy.symm hy hgood))
    rw [budget_all_fail G (canRoot_mono G (T.induce S) b') hfail,
      G.edgeFinset_card, Set.fintypeCard_eq_ncard, ← Nat.mul_assoc] at hb
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos _))) hb

end
end BernoulliHalves
