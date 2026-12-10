import Submission.ReturnNodes

/-! The two budgets for linking all itinerary nodes simultaneously. -/

namespace EG.ReturnConstruction
open SimpleGraph Finset

set_option exponentiation.threshold 2000

variable {V I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {W S : Finset V} {k : ℕ}
    {R : Routers G W S k} {B : Bridges R} (P : Requests B I) (D : Blueprint B P.a P.b)

private theorem base_le {s : ℕ} (hk : Scale k s) : 16 ≤ k := calc
  16 = 2^4 := by decide
  _ ≤ 2^2000 := Nat.pow_le_pow_right (by decide) (by decide)
  _ ≤ k := hk.1

/-- Each request has at most one join per cluster in its size budget. -/
theorem node_count (hk : Scale k S.card) : Fintype.card (Node D) ≤ k^1050 := by
  classical
  have h16 := base_le hk
  calc
    Fintype.card (Node D) = ∑ i, (D.steps i + 1) := by simp [Node]
    _ ≤ ∑ _i : I, R.clusters.card := sum_le_sum fun i _ => D.size i
    _ = Fintype.card I * R.clusters.card := by simp
    _ ≤ (16*S.card) * k^45 := Nat.mul_le_mul P.count R.count
    _ ≤ (k*k^1001) * k^45 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h16 hk.2.2)
    _ = k^1047 := by rw [← pow_succ' k 1001]; exact (pow_add k 1002 45).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

/-- Bound a family covered by images of two finite sets, without requiring
the images (or even the maps on them) to be disjoint or injective. -/
private theorem cover_bound {α β γ : Type*} {F : Finset α} {U : Finset β} {H : Finset γ}
    (f : α → γ) (g : β → γ)
    (h : ∀ p ∈ H, (∃ i ∈ F, f i = p) ∨ ∃ j ∈ U, g j = p) : H.card ≤ F.card + U.card := by
  classical
  have hs : H ⊆ F.image f ∪ U.image g := by
    intro p hp
    exact mem_union.mpr ((h p hp).imp mem_image.mpr mem_image.mpr)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))

open Classical in
/-- Charge sources and sinks separately. External ends charge a request at the
vertex; internal ends charge a crossing, hence a distinct incident bridge. -/
theorem node_load (hk : Scale k S.card) (v : V) :
    (univ.filter (fun p : Node D => src D p = v ∨ dst D p = v)).card ≤ k^760 := by
  classical
  let F := univ.filter (fun i => P.a i = v ∨ P.b i = v)
  let U := univ.filter (fun j : Crossing D => v ∈ edge D j)
  have hU : U.card ≤ (B.avail.filter (fun e => v ∈ e)).card :=
    card_le_card_of_injOn (edge D) (fun j hj => mem_filter.mpr ⟨D.bridge j.1 j.2, (mem_filter.mp hj).2⟩)
      D.unique.injOn
  have hsrc : (univ.filter (fun p : Node D => src D p = v)).card ≤ F.card + U.card := by
    apply cover_bound (fun i : I => (⟨i, 0⟩ : Node D)) (fun j : Crossing D => ⟨j.1, j.2.succ⟩)
    rintro ⟨i, t⟩ hp
    have hv := (mem_filter.mp hp).2
    clear hp
    induction t using Fin.cases with
    | zero => exact .inl ⟨i, mem_filter.mpr ⟨mem_univ _, .inl hv⟩, rfl⟩
    | succ j =>
      refine .inr ⟨⟨i, j⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [← hv]; exact Sym2.mem_mk_right ..
  have hdst : (univ.filter (fun p : Node D => dst D p = v)).card ≤ F.card + U.card := by
    apply cover_bound (fun i : I => (⟨i, Fin.last _⟩ : Node D)) (fun j : Crossing D => ⟨j.1, j.2.castSucc⟩)
    rintro ⟨i, t⟩ hp
    have hv := (mem_filter.mp hp).2
    clear hp
    induction t using Fin.lastCases with
    | last => exact .inl ⟨i, mem_filter.mpr ⟨mem_univ _, .inr (by simpa only [dst_last] using hv)⟩, rfl⟩
    | cast j =>
      refine .inr ⟨⟨i, j⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [← hv, dst_castSucc]; exact Sym2.mem_mk_left ..
  have h16 := base_le hk
  have hk' : 0 < k := by omega
  have hsmall : 16 ≤ k^750 := h16.trans (Nat.le_pow (by decide : 0 < 750))
  have hF : F.card ≤ 16 := P.demand v
  have hU' := hU.trans (B.load v)
  rw [filter_or]
  calc
    _ ≤ _ := card_union_le ..
    _ ≤ 4 * k^750 := by omega
    _ ≤ k * k^750 := Nat.mul_le_mul_right _ (by omega)
    _ = k^751 := (pow_succ' k 750).symm
    _ ≤ _ := Nat.pow_le_pow_right hk' (by decide)

end EG.ReturnConstruction
