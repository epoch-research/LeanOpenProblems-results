import FormalConjecturesUtil

/-!
# Packing and coloring finite families of labelled objects

Greedy extraction removes boundedly many objects whenever one labelled object
is selected. A separate averaging lemma makes disjoint color classes available
for the different roles of vertices of an object.
-/

namespace Erdos571.Kernel

open Finset
open scoped BigOperators

/-- A conflict relation of closed degree at most `M` admits a conflict-free packing
of size at least the number of objects divided by `M`. -/
theorem pack_conflicts {Ω : Type*} (s : Finset Ω) (r : Ω → Ω → Prop)
    [DecidableRel r] {M : ℕ} (hrefl : ∀ x ∈ s, r x x)
    (hsymm : ∀ x ∈ s, ∀ y ∈ s, r x y → r y x)
    (hM : ∀ x ∈ s, (s.filter (r x)).card ≤ M) :
    ∃ t ⊆ s, s.card ≤ M * t.card ∧ (t : Set Ω).Pairwise (fun x y ↦ ¬ r x y) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    let b := s.filter (r a)
    let u := s \ b
    have hab : a ∈ b := Finset.mem_filter.mpr ⟨ha, hrefl a ha⟩
    have hus : u ⊆ s := sdiff_subset
    have hau : a ∉ u := fun h ↦ (Finset.mem_sdiff.mp h).2 hab
    have hup : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨hus, fun h ↦ hau (h ▸ ha)⟩
    obtain ⟨v, hvu, hvc, hvp⟩ := ih u hup (fun x hx ↦ hrefl x (hus hx))
      (fun x hx y hy ↦ hsymm x (hus hx) y (hus hy)) (fun x hx ↦
        (Finset.card_le_card (Finset.filter_subset_filter _ hus)).trans (hM x (hus hx)))
    have hav : a ∉ v := fun h ↦ hau (hvu h)
    have hcover : s ⊆ u ∪ b := fun x hx ↦ by
      by_cases hxb : x ∈ b
      · exact mem_union_right _ hxb
      · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hxb⟩)
    refine ⟨insert a v, Finset.insert_subset ha (hvu.trans hus), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hav, Nat.mul_add, Nat.mul_one]
      exact (Finset.card_le_card hcover).trans <| (Finset.card_union_le u b).trans <|
        Nat.add_le_add hvc (hM a ha)
    · intro x hx y hy hne
      simp only [Finset.coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hne rfl).elim
      · exact fun h ↦ (Finset.mem_sdiff.mp (hvu hy)).2
          (Finset.mem_filter.mpr ⟨hus (hvu hy),h⟩)
      · exact fun h ↦ (Finset.mem_sdiff.mp (hvu hx)).2
          (Finset.mem_filter.mpr ⟨hus (hvu hx),hsymm x (hus (hvu hx)) _ ha h⟩)
      · exact hvp hx hy hne

/-- Extract objects with distinct endpoint labels and pairwise disjoint interior sets.
A label may in particular be a pair of endpoints. -/
theorem extract_disjoint_pairs {Ω Λ V : Type*} [DecidableEq Λ] [DecidableEq V]
    (s : Finset Ω) (label : Ω → Λ) (interior : Ω → Finset V)
    {k D : ℕ} (hk : ∀ x ∈ s, (interior x).card ≤ k)
    (hlabel : ∀ v, (s.filter (fun x ↦ label x = v)).card ≤ D)
    (hocc : ∀ z, (s.filter (fun x ↦ z ∈ interior x)).card ≤ D) :
    ∃ t ⊆ s, s.card ≤ (D + k * D) * t.card ∧ Set.InjOn label t ∧
      (t : Set Ω).Pairwise (Function.onFun Disjoint interior) := by
  classical
  let r := fun x y ↦ label y = label x ∨ ¬ Disjoint (interior x) (interior y)
  have hM (x) (hx : x ∈ s) : (s.filter (r x)).card ≤ D + k * D := by
    let b := fun z ↦ s.filter (fun y ↦ z ∈ interior y)
    have hc : s.filter (r x) ⊆ s.filter (fun y ↦ label y = label x) ∪ (interior x).biUnion b := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hys, h | h⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hys,h⟩)
      · obtain ⟨z,hzx,hzy⟩ := Finset.not_disjoint_iff.mp h
        exact mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,hzx,Finset.mem_filter.mpr ⟨hys,hzy⟩⟩)
    exact (card_le_card hc).trans <| (card_union_le _ _).trans <| Nat.add_le_add (hlabel _) <|
      Finset.card_biUnion_le.trans <| ((Finset.sum_le_card_nsmul _ _ D
        (fun z _ ↦ hocc z)) : (∑ z ∈ interior x, (b z).card) ≤ (interior x).card * D).trans
        (Nat.mul_le_mul_right D (hk x hx))
  obtain ⟨t,ht,hc,hp⟩ := pack_conflicts s r (fun _ _ ↦ Or.inl rfl)
    (fun x _ y _ h ↦ h.elim (Or.inl ∘ Eq.symm) (fun hn ↦ Or.inr (fun hd ↦ hn hd.symm))) hM
  refine ⟨t,ht,hc,?_,?_⟩
  · intro x hx y hy he
    by_contra hxy
    exact hp hx hy hxy (Or.inl he.symm)
  · intro x hx y hy hxy
    by_contra hd
    exact hp hx hy hxy (Or.inr hd)

/-- For any injective tuple of vertices, prescribing their colors fixes precisely
`m` independent color values. -/
theorem card_extensions_mul {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {m : ℕ} (u : Fin m → V)
    (hu : Function.Injective u) (pattern : Fin m → C) :
    (Finset.univ.filter (fun c : V → C ↦ ∀ i, c (u i) = pattern i)).card *
      (Fintype.card C)^m = Fintype.card (V → C) := by
  classical
  let Out := {v : V // v ∉ Set.range u}
  let : Fintype Out := Fintype.ofFinite _
  let e : Fin m ⊕ Out ≃ V := ((Equiv.ofInjective u hu).sumCongr (Equiv.refl Out)).trans
    (Equiv.sumCompl (· ∈ Set.range u))
  let E : (V → C) ≃ ((Fin m → C) × (Out → C)) :=
    (e.symm.arrowCongr (Equiv.refl C)).trans (Equiv.sumArrowEquivProdArrow ..)
  have hproj (c : V → C) (i : Fin m) : (E c).1 i = c (u i) := rfl
  let S := {c : V → C // ∀ i, c (u i) = pattern i}
  let es : S ≃ (Out → C) :=
    { toFun := fun c ↦ (E c.1).2
      invFun := fun f ↦ ⟨E.symm (pattern,f), fun i ↦ by rw [← hproj (E.symm (pattern,f)) i, Equiv.apply_symm_apply]⟩
      left_inv := by
        intro c
        apply Subtype.ext
        apply E.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext (funext (fun i ↦ (c.2 i).symm)) rfl
      right_inv := by intro f; simp only [Equiv.apply_symm_apply] }
  calc
    _ = Fintype.card S * Fintype.card (Fin m → C) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      congr 1
      exact (Fintype.card_subtype _).symm
    _ = Fintype.card ((Fin m → C) × (Out → C)) := by
      rw [Fintype.card_congr es, Fintype.card_prod, Nat.mul_comm]
    _ = _ := Fintype.card_congr E.symm

/-- Among all colorings one preserves at least a `b ^ m`-th of the objects,
where `m` is the number of distinct vertices prescribed per object. The
prescription itself may depend on the object. -/
theorem exists_role_coloring {Ω V : Type*} [DecidableEq V] [Fintype V]
    {b : ℕ} [NeZero b] {m : ℕ} (s : Finset Ω) (u : Ω → Fin m → V)
    (pattern : Ω → Fin m → Fin b) (hu : ∀ x ∈ s, Function.Injective (u x)) :
    ∃ c : V → Fin b,
      s.card ≤ b^m * (s.filter (fun x ↦ ∀ i, c (u x i) = pattern x i)).card := by
  classical
  let good (x : Ω) (c : V → Fin b) := ∀ i, c (u x i) = pattern x i
  let wt (c : V → Fin b) := (s.filter (fun x ↦ good x c)).card
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image univ wt Finset.univ_nonempty
  let T := Fintype.card (V → Fin b)
  have extcount (x) (hx : x ∈ s) :
      (∑ c : V → Fin b, if good x c then 1 else 0) * b^m = T := by
    rw [← Finset.card_filter]
    simpa only [Fintype.card_fin] using card_extensions_mul (u x) (hu x hx) (pattern x)
  have havg : s.card * T = (∑ c : V → Fin b, wt c) * b^m := by
    calc
      s.card * T = ∑ _ ∈ s, T := by simp
      _ = ∑ x ∈ s, (∑ c : V → Fin b, if good x c then 1 else 0) * b^m :=
        Finset.sum_congr rfl (fun x hx ↦ (extcount x hx).symm)
      _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        simp only [wt, Finset.card_filter]
  refine ⟨c, Nat.le_of_mul_le_mul_right (c := T) ?_ Fintype.card_pos⟩
  rw [havg]
  calc
    _ ≤ (T * wt c) * b^m := by
      gcongr
      simpa [T] using Finset.sum_le_sum (s := (univ : Finset (V → Fin b))) (fun c' hc' ↦ hc c' hc')
    _ = (b^m * wt c) * T := by ac_rfl

end Erdos571.Kernel
