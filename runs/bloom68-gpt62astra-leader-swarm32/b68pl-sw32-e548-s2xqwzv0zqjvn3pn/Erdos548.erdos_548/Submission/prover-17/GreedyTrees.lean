import FormalConjecturesUtil
namespace Erdos548
open SimpleGraph Set
universe u v
theorem rootedTree_leaf_induction
    {P : (A : Type u) → SimpleGraph A → A → Prop}
    (hbase : ∀ (A : Type u) [Subsingleton A] (T : SimpleGraph A) (r : A), P A T r)
    (hstep : ∀ (A : Type u) [Finite A] (T : SimpleGraph A) (r v : A)
      (hrv : r ≠ v) (p : A) (_ : ∀ q : A, T.Adj v q ↔ q = p),
      P ({v}ᶜ : Set A) (T.induce {v}ᶜ) ⟨r, hrv⟩ → P A T r)
    (A : Type u) [Finite A] (T : SimpleGraph A) (r : A) (hT : T.IsTree) : P A T r := by
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact hbase A T r
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨a, b, hab, ha, hb⟩ := hT.exists_ne_and_degree_eq_one
  have ⟨v, hrv, hv⟩ : ∃ v : A, r ≠ v ∧ T.degree v = 1 := by
    by_cases hra : r = a
    · exact ⟨b, hra ▸ hab, hb⟩
    · exact ⟨a, hra, ha⟩
  obtain ⟨p, hp, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  exact hstep A T r v hrv p (fun q => ⟨huniq q, fun h => h.symm ▸ hp⟩) <|
    rootedTree_leaf_induction hbase hstep _ (T.induce {v}ᶜ) ⟨r, hrv⟩
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
termination_by Nat.card A
decreasing_by exact Finite.card_subtype_lt (x := v) (by simp)
noncomputable def insertCopyVertex {A : Type u} {B : Type v} {T : SimpleGraph A} {G : SimpleGraph B}
    (x : A) (c : Copy (T.induce {x}ᶜ) G) (z : B) (hz : z ∉ Set.range c)
    (hzadj : ∀ q : ({x}ᶜ : Set A), T.Adj x q → G.Adj z (c q)) : Copy T G := by
  classical
  let f (a : A) := if h : a = x then z else c ⟨a, h⟩
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro a b hab
    by_cases ha : a = x <;> by_cases hb : b = x
    · exact (hab.ne (ha.trans hb.symm)).elim
    · subst a
      simpa [f, hb] using hzadj ⟨b, hb⟩ hab
    · subst b
      simpa [f, ha] using (hzadj ⟨a, ha⟩ hab.symm).symm
    · simpa [f, ha, hb] using c.toHom.map_adj (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab
  · intro a b hab
    change f a = f b at hab
    by_cases ha : a = x <;> by_cases hb : b = x
    · exact ha.trans hb.symm
    · exact (hz ⟨⟨b, hb⟩, by simpa [f, ha, hb] using hab.symm⟩).elim
    · exact (hz ⟨⟨a, ha⟩, by simpa [f, ha, hb] using hab⟩).elim
    · exact congrArg Subtype.val <| c.injective (by simpa [f, ha, hb] using hab)
@[simp] theorem insertCopyVertex_apply_same
    {A : Type u} {B : Type v} {T : SimpleGraph A} {G : SimpleGraph B} (x : A)
    (c : Copy (T.induce {x}ᶜ) G) (z : B) (hz ha) : insertCopyVertex x c z hz ha x = z := by
  classical
  change (if h : x = x then z else c ⟨x, h⟩) = z
  simp
@[simp] theorem insertCopyVertex_apply_ne
    {A : Type u} {B : Type v} {T : SimpleGraph A} {G : SimpleGraph B} {x q : A}
    (c : Copy (T.induce {x}ᶜ) G) (z : B) (hz ha) (hq : q ≠ x) :
    insertCopyVertex x c z hz ha q = c ⟨q, hq⟩ := by
  classical
  change (if h : q = x then z else c ⟨q, h⟩) = c ⟨q, hq⟩
  simp [hq]
end Erdos548
