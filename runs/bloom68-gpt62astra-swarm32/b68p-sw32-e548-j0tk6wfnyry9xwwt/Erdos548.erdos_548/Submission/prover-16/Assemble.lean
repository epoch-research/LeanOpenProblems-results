import Submission.MaskFits
import Submission.MaskInd

/-! # From the three rooted-mass laws to the edge bound -/
open SimpleGraph Finset
namespace Erdos548.Rank

variable {A V : Type*} [DecidableEq A] [DecidableEq V] [Fintype V]

/-- Analytic laws of the sum of missing-root masses over host darts. -/
structure WeightLaws (G : SimpleGraph V) where
  q : (V → Finset V → Prop) → ℚ
  point : ∀ P, (∀ u S, P u S) → q P = 0
  unary : ∀ P R, (∀ u, Monotone (P u)) → (∀ u, Monotone (R u)) →
    (∀ u v, G.Adj u v → ∀ S : Finset V, u ∉ S → v ∉ S → P v S → R u (insert v S)) →
    q R ≤ (Fintype.card V : ℚ) + q P
  merge : ∀ P Q R, (∀ u, Monotone (P u)) → (∀ u, Monotone (Q u)) → (∀ u, Monotone (R u)) →
    (∀ u S U, Disjoint S U → P u S → Q u U → R u (S ∪ U)) → q R ≤ q P + q Q
  blocked : ∀ P, (∀ u v, G.Adj u v → ∀ S : Finset V, u ∉ S → v ∉ S → ¬P u S) →
    2 * (G.edgeSet.ncard : ℚ) ≤ q P

theorem fits_mono (T : SimpleGraph A) (G : SimpleGraph V) (M : Finset A) (r : A)
    (u : V) : Monotone (Fits T G M r u) := fun _ _ h hF => hF.mono h

theorem weight_bound (T : SimpleGraph A) (hT : T.IsAcyclic) (G : SimpleGraph V)
    (K : WeightLaws G) (M : Finset A) (r : A) (hr : r ∈ M) :
    K.q (Fits T G M r) ≤ (M.card - 1 : ℚ) * Fintype.card V := by
  classical
  apply MaskInd.forest_induction T hT (fun M r =>
    K.q (Fits T G M r) ≤ (M.card - 1 : ℚ) * Fintype.card V) _ _ _ M r hr
  · intro r
    have hh := K.point (Fits T G {r} r) (fits_singleton T G r)
    simp [hh]
  · intro B r s hr hs hsole hB
    have h := K.unary (Fits T G B s) (Fits T G (insert r B) r)
      (fun _ => fits_mono ..) (fun _ => fits_mono ..) (fun u v huv S hu _ hF =>
        hF.addParent hr hs (fun {_} hx ha => hsole _ hx ha) huv hu)
    rw [Finset.card_insert_of_notMem hr]
    push_cast
    linarith
  · intro M N r hm hn hcap hcross hM hN
    have ho : ∀ {a}, a ∈ M → a ∈ N → a = r := by
      intro a h h'
      exact Finset.mem_singleton.mp (hcap ▸ Finset.mem_inter.mpr ⟨h,h'⟩)
    have he : ∀ {a b}, a ∈ M ∪ N → b ∈ M ∪ N → T.Adj a b →
        (a ∈ M ∧ b ∈ M) ∨ (a ∈ N ∧ b ∈ N) := by
      intro a b ha hb hab
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact Or.inl ⟨ha,hb⟩
      · rcases hcross a ha b hb hab with rfl | rfl
        · exact Or.inr ⟨hn,hb⟩
        · exact Or.inl ⟨ha,hm⟩
      · rcases hcross b hb a ha hab.symm with rfl | rfl
        · exact Or.inr ⟨ha,hn⟩
        · exact Or.inl ⟨hm,hb⟩
      · exact Or.inr ⟨ha,hb⟩
    have h := K.merge (Fits T G M r) (Fits T G N r) (Fits T G (M∪N) r)
      (fun _ => fits_mono ..) (fun _ => fits_mono ..) (fun _ => fits_mono ..)
      (fun _ _ _ hd a b => a.merge b hm hn (fun {_} => ho) (fun {_ _} => he) hd)
    have hc : (M ∪ N).card + 1 = M.card + N.card := by
      simpa [hcap] using Finset.card_union_add_card_inter M N
    have hc' : (((M ∪ N).card : ℕ) : ℚ) + 1 = (M.card : ℚ) + (N.card : ℚ) := by exact_mod_cast hc
    calc K.q (Fits T G (M ∪ N) r) ≤ _ := h
      _ ≤ _ := add_le_add hM hN
      _ = _ := by rw [← add_mul]; congr 1; linarith

theorem complete (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (K : WeightLaws G) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let y : Fin n := ⟨0, by omega⟩
    haveI : Subsingleton (Fin (0 + 1)) := (inferInstance : Subsingleton (Fin 1))
    exact ⟨⟨⟨fun _ ↦ y, fun {u v} huv ↦ (huv.ne (Subsingleton.elim ..)).elim⟩,
      fun _ _ _ ↦ Subsingleton.elim ..⟩⟩
  | succ k =>
    by_contra hc
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hp, hp'⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let M := (univ : Finset (Fin (k+1+1))).erase l
    have hlM : l ∉ M := Finset.notMem_erase _ _
    have hpM : p ∈ M := Finset.mem_erase.mpr ⟨hp.ne.symm, Finset.mem_univ _⟩
    have h := weight_bound T hT.isAcyclic G K M p hpM
    have hh := K.blocked (Fits T G M p) (by
      intro u v huv S _ hv hF
      have h' := hF.addParent (p := l) hlM hpM (fun {_} _ ha => hp' _ ha) huv.symm hv
      have hM : insert l M = univ := Finset.insert_erase (Finset.mem_univ l)
      rw [hM] at h'
      exact hc h'.contained)
    have hcard : M.card = k+1 := by simp [M]
    rw [hcard, Fintype.card_fin] at h
    push_cast at h H
    linarith

end Erdos548.Rank
