import Submission.Lift

/-! # Geometry and occupancy of the projective lift -/
noncomputable section
namespace Erdos1083.Dist
open Inc Module Finset
open scoped EuclideanGeometry
variable {d : ℕ}

private lemma form_nd (d : ℕ) : (form d).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  funext i
  rcases i with (_ | j) | (_ | j)
  · simpa [form_apply, Pi.single_apply] using hx (Pi.single (.inr none) 1)
  · simpa [form_apply, Pi.single_apply, mul_ite] using hx (Pi.single (.inl (some j)) 1)
  · simpa [form_apply, Pi.single_apply] using hx (Pi.single (.inl none) 1)
  · simpa [form_apply, Pi.single_apply, mul_ite] using hx (Pi.single (.inr (some j)) 1)

/-- The two spatial blocks agree, the homogeneous coordinate is free, and the last is zero. -/
private def nullMap (d : ℕ) : (Option (Fin d) → ℝ) →ₗ[ℝ] (IX d → ℝ) where
  toFun x := Sum.elim x (fun i => Option.elim i 0 (fun j => x (some j)))
  map_add' x y := by
    funext i
    rcases i with i | (_ | j) <;> simp
  map_smul' a x := by
    funext i
    rcases i with i | (_ | j) <;> simp

lemma form_split (d : ℕ) : Split (form d) d := by
  refine ⟨?_, form_nd d, ⟨?_⟩, (nullMap d).range, ?_, ?_⟩
  · simp only [IX, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  · intro x y
    simp only [form_apply, mul_comm, add_comm]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp [form_apply, nullMap]
  · have hinj : Function.Injective (nullMap d) := by
      intro x y h
      funext i
      exact congrFun h (.inl i)
    rw [LinearMap.finrank_range_of_inj hinj, finrank_pi, Fintype.card_option, Fintype.card_fin]

private lemma dist_sq_expand (x y : ℝ^d) :
    dist x y ^ 2 = (∑ i, x i ^ 2) + (∑ i, y i ^ 2) - 2 * ∑ i, x i * y i := by
  rw [EuclideanSpace.dist_sq_eq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]
  ring

private lemma form_lift (p q : Pt d) :
    form d (lift p) (lift q) = dist p.1 q.1 ^ 2 - dist p.2 q.2 ^ 2 := by
  rw [form_apply, dist_sq_expand, dist_sq_expand]
  simp [lift]
  ring

private lemma perp_lift (p q : Pt d) :
    Perp (form d) (mark p) (mark q) ↔ form d (lift p) (lift q) = 0 := by
  constructor
  · intro h
    exact h _ (Submodule.mem_span_singleton_self _) _ (Submodule.mem_span_singleton_self _)
  · intro h x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [(form d).smul_left, (form d).smul_right, h, mul_zero, mul_zero]

lemma mark_label (p : Pt d) : Label (form d) (mark p) 0 := by
  have hn : lift p ≠ 0 := fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (congrFun h (.inl none))
  have hi : IsoPlane (form d) (mark p) := (perp_lift p p).mpr (by simp [form_lift])
  refine ⟨Or.inl ⟨hi, finrank_span_singleton hn⟩, le_antisymm ?_ ?_⟩
  · exact Submodule.span_le.mpr fun _ h => h.1
  · exact fun x hx => Submodule.subset_span ⟨hx, hi x hx x hx⟩

lemma mark_inj (d : ℕ) : Function.Injective (mark (d := d)) := by
  intro p q h
  have hq : lift q ∈ mark p := by
    rw [h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hq
  have hc1 : c = 1 := by
    have : c * 1 = 1 := congrFun hc (.inl none)
    simpa using this
  rw [hc1, one_smul] at hc
  apply Prod.ext
  · ext i
    exact congrFun hc (.inl (some i))
  · ext i
    exact congrFun hc (.inr (some i))

lemma mark_perp (p q : Pt d) : Perp (form d) (mark p) (mark q) ↔ dist p.1 q.1 = dist p.2 q.2 := by
  rw [perp_lift, form_lift, sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg]

lemma max_pop (s : Finset (ℝ^d)) {M : P (IX d)} (hi : IsoPlane (form d) M) :
    pop (family s) M ≤ count s := by
  classical
  rw [pop, occupants, family, filter_image]
  refine (cnt_image _ _).trans (Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_))
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p hp q hq he
    have hperp : Perp (form d) (mark p) (mark q) :=
      Perp.sub hi (mem_filter.mp hp).2 (mem_filter.mp hq).2
    have hd := (mark_perp p q).mp hperp
    exact Prod.ext he (dist_eq_zero.mp (hd.symm.trans (dist_eq_zero.mpr he)))

end Erdos1083.Dist
