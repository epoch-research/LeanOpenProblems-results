import Submission.Project

/-! # Ranks of normalized vectors and one-dimensional extensions

A fresh scalar restores one parameter lost to normalization. For an extension
of a fixed subspace, the remaining line is normalized in a complementary plane.
-/

noncomputable section
namespace Erdos1083
open Module
variable {I K : Type} [Field K] [CharZero K] [Fintype I] {F : Subfield K}
    {A C U : Plane I K} {x : I → K} {B : LinearMap.BilinForm K (I → K)}

omit [CharZero K] in
/-- Keep the chart, the values of `p` on its basis, and any additional parameters
`u` over a countable base. The scaled point recovers both the original point
and the independent scalar, so its rank over the new base increases by one. -/
private lemma rescale_normal (hF : Uncountable F) (ha : DefOver F A) (hx : x ∈ A)
    {p : (I → K) →ₗ[K] K} (hp : ∀ y, Over F y → p y ∈ F) (hn : p x = 1)
    (u : Finset K) (hu : ∀ w ∈ u, w ∈ F) :
    ∃ (G : Subfield K) (t : K), DefOver G A ∧ (∀ w ∈ u, w ∈ G) ∧
      rk F (vals x) + 1 ≤ rk G (vals (t • x)) := by
  classical
  obtain ⟨q⟩ := exists_chart A (Fintype.card_fin _)
  let s := entries q.vec ∪ vals (p ∘ q.vec)
  have hs : ∀ w ∈ s, w ∈ F := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact q.def_entries.mp ha w h
    · obtain ⟨j, rfl⟩ := (mem_vals _ _).mp h
      exact hp _ (q.def_iff.mp ha j)
  obtain ⟨G, cG, -, hg, hr⟩ := small_base F (vals x) (s ∪ u) (by
    intro w hw; exact (Finset.mem_union.mp hw).elim (hs w) (hu w))
  have hsG : ∀ w ∈ s, w ∈ G := fun w hw ↦ hg w (Finset.mem_union_left _ hw)
  have haG : DefOver G A := q.def_entries.mpr fun w hw ↦ hsG w (Finset.mem_union_left _ hw)
  have hpG (j) : p (q.vec j) ∈ G :=
    hsG _ (Finset.mem_union_right _ ((mem_vals (p ∘ q.vec) _).mpr ⟨j, rfl⟩))
  obtain ⟨t, -, ht⟩ := fresh_ai (count_adj G cG (vals x)) hF Unit
  refine ⟨G, t (), haG, fun w hw ↦ hg w (Finset.mem_union_right _ hw), ?_⟩
  let y := t () • x
  let D := adj G (vals y)
  have hty : t () ∈ D := by
    have e : p y = t () := by simp [y, hn]
    rw [← e, ← q.reconstruct y (A.smul_mem _ hx), map_sum]
    refine D.sum_mem fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    exact D.mul_mem (adj_mem y (q.piv j)) (le_adj G _ (hpG j))
  calc
    rk F (vals x) + 1 = rk G (vals x ∪ vals t) := by
      rw [rk_union, hr, rk_vals_eq.mpr ht, Fintype.card_unit]
    _ ≤ rk G (vals y) := by
      apply rk_le_adj
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · obtain ⟨i, rfl⟩ := (mem_vals x _).mp h
        have e : y i / t () = x i := mul_div_cancel_left₀ _ (ht.linearIndependent.ne_zero ())
        rw [← e]
        exact D.div_mem (adj_mem y i) hty
      · obtain ⟨⟨⟩, rfl⟩ := (mem_vals t _).mp h
        exact hty

/-- Normalizing a vector by a nonzero linear functional costs one parameter. -/
lemma rank_normal {I K : Type} [Field K] [CharZero K] [Fintype I]
    {F : Subfield K} {A : Plane I K} {x : I → K}
    (hF : Uncountable F) (ha : DefOver F A) (hx : x ∈ A)
    {p : (I → K) →ₗ[K] K} (hp : ∀ y, Over F y → p y ∈ F) (hn : p x = 1) :
    rk F (vals x) + 1 ≤ finrank K A := by
  obtain ⟨G, t, haG, -, h⟩ := rescale_normal hF ha hx hp hn ∅ (by simp)
  exact h.trans (rank_vec haG (A.smul_mem t hx))

/-- A nontrivial quadratic relation persists under rescaling. -/
lemma rank_normal_quad (hF : Uncountable F) (ha : DefOver F A) (hx : x ∈ A)
    {p : (I → K) →ₗ[K] K} (hp : ∀ y, Over F y → p y ∈ F) (hn : p x = 1)
    (hb : BOver F B) (hs : B.IsSymm) (hq : B x x = 0) (hi : ¬IsoPlane B A) :
    rk F (vals x) + 2 ≤ finrank K A := by
  let M : I × I → K := fun ij ↦ B (Pi.basisFun K I ij.1) (Pi.basisFun K I ij.2)
  have hm : ∀ w ∈ vals M, w ∈ F := by
    intro w hw
    obtain ⟨⟨i, j⟩, rfl⟩ := (mem_vals M w).mp hw
    exact BOver_of_basis.mp hb i j
  obtain ⟨G, t, haG, hmG, h⟩ := rescale_normal hF ha hx hp hn (vals M) hm
  have hbG : BOver G B := BOver_of_basis.mpr fun i j ↦
    hmG _ ((mem_vals M _).mpr ⟨(i, j), rfl⟩)
  have hq' : B (t • x) (t • x) = 0 := by rw [B.smul_left, B.smul_right, hq, mul_zero, mul_zero]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt h (rank_quad haG hbG hs (A.smul_mem t hx) hq' hi))

omit [CharZero K] in
/-- Choose a complement to `C` inside `A` by adjoining vectors over `F`.
A maximal choice works since the vectors over `F` span `A`. -/
private lemma relative_complement (ha : DefOver F A) (hle : C ≤ A) :
    ∃ D : Plane I K, DefOver F D ∧ Disjoint C D ∧ C ⊔ D = A := by
  have hb : DefOver F (⊥ : Plane I K) :=
    le_antisymm (Submodule.span_le.mpr fun _ h ↦ h.1) bot_le
  obtain ⟨D, -, ⟨hD, hDA, hCD⟩, hmax⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun D : Plane I K ↦ DefOver F D ∧ D ≤ A ∧ Disjoint C D) ⊥ ⟨hb, bot_le, disjoint_bot_right⟩
  refine ⟨D, hD, hCD, le_antisymm (sup_le hle hDA) ?_⟩
  unfold DefOver at ha
  rw [← ha]
  apply Submodule.span_le.mpr
  rintro y ⟨hy, ho⟩
  by_contra h
  let Y := Submodule.span K {y}
  have hyY : y ∈ Y := Submodule.mem_span_singleton_self y
  have hYA : Y ≤ A := (Submodule.span_singleton_le_iff_mem _ _).mpr hy
  have hY : DefOver F Y := le_antisymm (Submodule.span_le.mpr fun _ hw ↦ hw.1)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨hyY, ho⟩))
  have hdis := hCD.disjoint_sup_right_of_disjoint_sup_left
    (Submodule.disjoint_span_singleton_of_notMem h)
  have hle' : D ⊔ Y ≤ D := hmax ⟨hD.sup hY, sup_le hDA hYA, hdis⟩ le_sup_left
  exact h (Submodule.mem_sup_right (hle' (Submodule.mem_sup_right hyY)))

omit [CharZero K] in
/-- The line cut out of `U` by the complement has a normalized generator `y`.
Since `U = C + K y`, adjoining its coordinates defines every chart of `U`. -/
private lemma extension_line (ha : DefOver F A) (hc : DefOver F C)
    (hl : C ≤ U) (hr : U ≤ A) (hd : finrank K U = finrank K C + 1)
    {J : Type} [Fintype J] (q : Chart U J) :
    ∃ (D : Plane I K) (y : I → K) (i : I), DefOver F D ∧ C ⊔ D = A ∧
      finrank K A = finrank K C + finrank K D ∧ y ∈ D ∧ y ∈ U ∧ y i = 1 ∧
      rk F (entries q.vec) ≤ rk F (vals y) := by
  obtain ⟨D, hD, hdis, he⟩ := relative_complement ha (hl.trans hr)
  have hdim := C.finrank_sup_add_finrank_inf_eq D
  rw [he, hdis.eq_bot, finrank_bot, add_zero] at hdim
  have heU : C ⊔ D ⊓ U = U := by
    rw [← sup_inf_assoc_of_le D hl, he, inf_eq_right.mpr hr]
  have hline : Fintype.card Unit = finrank K (D ⊓ U : Plane I K) := by
    have e := C.finrank_sup_add_finrank_inf_eq (D ⊓ U)
    rw [heU, (hdis.mono_right inf_le_left).eq_bot, finrank_bot, add_zero, hd] at e
    exact Fintype.card_unit.trans (Nat.add_left_cancel e)
  obtain ⟨r⟩ := exists_chart (D ⊓ U) hline
  let y := r.vec ()
  refine ⟨D, y, r.piv (), hD, he, hdim, (r.mem ()).1, (r.mem ()).2, ?_, ?_⟩
  · exact (r.coeff () ()).trans (if_pos rfl)
  · apply rk_le_adj
    apply q.def_entries.mp
    have hd' : DefOver (adj F (vals y)) (D ⊓ U) := by
      apply r.def_iff.mpr
      rintro ⟨⟩ i
      exact adj_mem y i
    rw [← heU]
    exact (hc.mono (le_adj F _)).sup hd'

/-- rank bound for an extension inside A by a single varying vector. -/
lemma rank_extension (hF : Uncountable F) (ha : DefOver F A) (hc : DefOver F C)
    (hl : C ≤ U) (hr : U ≤ A) (hd : finrank K U = finrank K C + 1)
    {J : Type} [Fintype J] (q : Chart U J) :
    rk F (entries q.vec) + finrank K C + 1 ≤ finrank K A := by
  obtain ⟨D, y, i, hD, -, hdim, hyD, -, hyi, h⟩ := extension_line ha hc hl hr hd q
  have hn := rank_normal hF hD hyD (p := LinearMap.proj i) (fun _ hy ↦ hy i) hyi
  omega

/-- The quadratic relation on `A` remains nontrivial after removing a radical subspace. -/
lemma rank_extension_quad (hF : Uncountable F) (ha : DefOver F A) (hc : DefOver F C)
    (hl : C ≤ U) (hr : U ≤ A) (hd : finrank K U = finrank K C + 1)
    (hb : BOver F B) (hs : B.IsSymm) (hu : IsoPlane B U) (hi : ¬IsoPlane B A)
    (hrd : Perp B C A)
    {J : Type} [Fintype J] (q : Chart U J) :
    rk F (entries q.vec) + finrank K C + 2 ≤ finrank K A := by
  obtain ⟨D, y, i, hD, he, hdim, hyD, hyU, hyi, h⟩ := extension_line ha hc hl hr hd q
  have hnon : ¬IsoPlane B D := by
    intro hiD
    apply hi
    intro v hv w hw
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp (he.ge hv)
    rw [B.add_left, hrd c hc w hw, zero_add]
    obtain ⟨c', hc', d', hd', rfl⟩ := Submodule.mem_sup.mp (he.ge hw)
    rw [B.add_right, (hrd.swap hs) d (he.le (Submodule.mem_sup_right hd)) c' hc',
      hiD d hd d' hd', add_zero]
  have hn := rank_normal_quad hF hD hyD (p := LinearMap.proj i) (fun _ hy ↦ hy i) hyi
    hb hs (hu y hyU y hyU) hnon
  omega

end Erdos1083
