import Submission.Shifting

/-!
# One-vertex extension by an upper kernel

For an `r`-uniform family on a finite ground set `V`, the upper kernel consists
of the traces whose every `r`-completion inside `V` belongs to the family.
Adding a fresh vertex to all `(r - 1)`-traces in this kernel preserves
uniformity and, when `r * k ≤ V.card`, exclusion of a `k`-matching. The proof
lifts a matching by one global vertex transposition.

The last-vertex trace of a shifted family belongs to the kernel of its old
core. These are structural lemmas, not a general matching-conjecture bound.
No conjectural target is imported.
-/

namespace Erdos1020Aux

/-- The `s`-sets in `V` all of whose `r`-supersets in `V` belong to `F`. -/
noncomputable def upperKernel {n : ℕ} (V : Finset (Fin n))
    (F : Finset (Finset (Fin n))) (r s : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact (V.powersetCard s).filter fun T =>
    ∀ A : Finset (Fin n), A ⊆ V → A.card = r → T ⊆ A → A ∈ F

@[simp] theorem mem_upperKernel {n r s : ℕ} {V T : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} :
    T ∈ upperKernel V F r s ↔ T ⊆ V ∧ T.card = s ∧
      ∀ A : Finset (Fin n), A ⊆ V → A.card = r → T ⊆ A → A ∈ F := by
  classical
  simp [upperKernel, and_assoc]

/-- Adjoin a new vertex to each codimension-one kernel trace. -/
noncomputable def kernelExtension {n : ℕ} (V : Finset (Fin n))
    (F : Finset (Finset (Fin n))) (r : ℕ) (v : Fin n) :
    Finset (Finset (Fin n)) :=
  F ∪ (upperKernel V F r (r - 1)).image (insert v)

@[simp] theorem mem_kernelExtension {n r : ℕ} {V A : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n} :
    A ∈ kernelExtension V F r v ↔
      A ∈ F ∨ ∃ T ∈ upperKernel V F r (r - 1), insert v T = A := by
  simp [kernelExtension]

theorem subset_kernelExtension {n : ℕ} (V : Finset (Fin n))
    (F : Finset (Finset (Fin n))) (r : ℕ) (v : Fin n) :
    F ⊆ kernelExtension V F r v := fun _ h => mem_kernelExtension.mpr (Or.inl h)

/-- Every new edge has the required size, including for `r = 1`. -/
theorem kernelExtension_sized {n r : ℕ} {V : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n} (hv : v ∉ V) (hr : 0 < r)
    (hu : (F : Set (Finset (Fin n))).Sized r) :
    (kernelExtension V F r v : Set (Finset (Fin n))).Sized r := by
  intro A hA
  rcases mem_kernelExtension.mp hA with hA | ⟨T, hT, rfl⟩
  · exact hu hA
  · have hT := mem_upperKernel.mp hT
    rw [Finset.card_insert_of_notMem (fun h => hv (hT.1 h)), hT.2.1]
    omega

/-- The extension is supported on the enlarged ground set. -/
theorem kernelExtension_supported {n r : ℕ} {V : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hV : ∀ A ∈ F, A ⊆ V) :
    ∀ A ∈ kernelExtension V F r v, A ⊆ insert v V := by
  intro A hA
  rcases mem_kernelExtension.mp hA with hA | ⟨T, hT, rfl⟩
  · exact (hV A hA).trans (Finset.subset_insert _ _)
  · exact Finset.insert_subset_insert _ (mem_upperKernel.mp hT).1

/-- Any fresh old vertex completes a codimension-one kernel trace. -/
theorem upperKernel_insert_mem {n r : ℕ} {V T : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {x : Fin n} (hr : 0 < r)
    (hT : T ∈ upperKernel V F r (r - 1)) (hx : x ∈ V) (hxT : x ∉ T) :
    insert x T ∈ F := by
  have hT := mem_upperKernel.mp hT
  apply hT.2.2 _ (Finset.insert_subset hx hT.1) _ (Finset.subset_insert _ _)
  rw [Finset.card_insert_of_notMem hxT, hT.2.1]
  omega

private theorem kernel_swap_image_of_avoids {n : ℕ} {v x : Fin n}
    {A : Finset (Fin n)} (hv : v ∉ A) (hx : x ∉ A) :
    A.image (Equiv.swap v x) = A := by
  calc
    A.image (Equiv.swap v x) = A.image id := Finset.image_congr fun y hy =>
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hy hv)
        (ne_of_mem_of_not_mem hy hx)
    _ = A := Finset.image_id

/-- A matching in the extension lifts to an equally large matching in `F`
provided its vertex requirement fits inside `V`. If a new edge occurs, the
union has `r * M.card` vertices, and erasing `v` leaves exactly one fewer.
Swap `v` with an unused vertex of `V` on every edge simultaneously. -/
theorem kernelExtension_lift_matching {n r : ℕ} {V : Finset (Fin n)}
    {F M : Finset (Finset (Fin n))} {v : Fin n}
    (hv : v ∉ V) (hr : 0 < r) (hV : ∀ A ∈ F, A ⊆ V)
    (hu : (F : Set (Finset (Fin n))).Sized r)
    (hM : M ⊆ kernelExtension V F r v)
    (hd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hbound : r * M.card ≤ V.card) :
    ∃ L ⊆ F, L.card = M.card ∧ (L : Set (Finset (Fin n))).PairwiseDisjoint id := by
  classical
  by_cases hold : M ⊆ F
  · exact ⟨M, hold, rfl, hd⟩
  obtain ⟨A, hAM, hAF⟩ := Finset.not_subset.mp hold
  obtain ⟨T, hT, hTA⟩ := (mem_kernelExtension.mp (hM hAM)).resolve_left hAF
  have hvA : v ∈ A := hTA ▸ Finset.mem_insert_self v T
  let U := M.biUnion id
  have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨A, hAM, hvA⟩
  have hu' := kernelExtension_sized hv hr hu
  have hUc : U.card = r * M.card := by
    calc
      U.card = ∑ E ∈ M, E.card := Finset.card_biUnion hd
      _ = ∑ _E ∈ M, r := Finset.sum_congr rfl (fun E hE => hu' (hM hE))
      _ = r * M.card := by simp [Nat.mul_comm]
  have htrace : (U.erase v).card = r * M.card - 1 := by
    rw [Finset.card_erase_of_mem hvU, hUc]
  have htraceV : U.erase v ⊆ V := by
    intro y hy
    obtain ⟨E, hEM, hyE⟩ := Finset.mem_biUnion.mp (Finset.mem_of_mem_erase hy)
    exact (Finset.mem_insert.mp (kernelExtension_supported hV E (hM hEM) hyE)).resolve_left
      (Finset.ne_of_mem_erase hy)
  have hlt : (U.erase v).card < V.card := by
    have hpos : 0 < r * M.card := hUc ▸ Finset.card_pos.mpr ⟨v, hvU⟩
    omega
  obtain ⟨x, hxV, hxtrace⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hxv : x ≠ v := ne_of_mem_of_not_mem hxV hv
  have hxU : x ∉ U := fun h => hxtrace (Finset.mem_erase_of_ne_of_mem hxv h)
  let sw : Finset (Fin n) → Finset (Fin n) := fun E => E.image (Equiv.swap v x)
  have hinj : Function.Injective sw := Finset.image_injective (Equiv.swap v x).injective
  refine ⟨M.image sw, ?_, Finset.card_image_of_injective _ hinj, ?_⟩
  · intro B hB
    obtain ⟨E, hEM, rfl⟩ := Finset.mem_image.mp hB
    have hxE : x ∉ E := fun h => hxU (Finset.mem_biUnion.mpr ⟨E, hEM, h⟩)
    by_cases hEF : E ∈ F
    · have hvE : v ∉ E := fun h => hv (hV E hEF h)
      simpa only [sw, kernel_swap_image_of_avoids hvE hxE] using hEF
    · obtain ⟨S, hS, rfl⟩ := (mem_kernelExtension.mp (hM hEM)).resolve_left hEF
      have hvS : v ∉ S := fun h => hv ((mem_upperKernel.mp hS).1 h)
      have hxS : x ∉ S := fun h => hxE (Finset.mem_insert_of_mem h)
      dsimp [sw]
      rw [Finset.image_insert, Equiv.swap_apply_left, kernel_swap_image_of_avoids hvS hxS]
      exact upperKernel_insert_mem hr hS hxV hxS
  · intro B hB C hC hBC
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    exact (Finset.disjoint_image (Equiv.swap v x).injective).mpr
      (hd hE hD (fun h => hBC (congrArg sw h)))

/-- Kernel extension cannot create a `k`-matching. No positivity assumption on
`k` is needed: for `k = 0` the no-matching hypothesis is already impossible. -/
theorem kernelExtension_noMatching {n r k : ℕ} {V : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hv : v ∉ V) (hr : 0 < r) (hV : ∀ A ∈ F, A ⊆ V)
    (hu : (F : Set (Finset (Fin n))).Sized r) (hbound : r * k ≤ V.card)
    (hm : FinsetNoMatching F k) : FinsetNoMatching (kernelExtension V F r v) k := by
  rintro ⟨M, hM, hc, hd⟩
  obtain ⟨L, hL, hcard, hdisj⟩ := kernelExtension_lift_matching hv hr hV hu hM hd
    (by simpa only [hc] using hbound)
  exact hm ⟨L, hL, hcard.trans hc, hdisj⟩

/-- Under the ground-size condition, extension preserves the matching
exclusion predicate in both directions. -/
theorem kernelExtension_noMatching_iff {n r k : ℕ} {V : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hv : v ∉ V) (hr : 0 < r) (hV : ∀ A ∈ F, A ⊆ V)
    (hu : (F : Set (Finset (Fin n))).Sized r) (hbound : r * k ≤ V.card) :
    FinsetNoMatching (kernelExtension V F r v) k ↔ FinsetNoMatching F k := by
  constructor
  · rintro hm ⟨M, hM, hc, hd⟩
    exact hm ⟨M, hM.trans (subset_kernelExtension V F r v), hc, hd⟩
  · exact kernelExtension_noMatching hv hr hV hu hbound

/- ## The last-vertex trace of a shifted family -/

/-- A trace obtained by erasing `v` belongs to the upper kernel on any ground
set of vertices below `v` that contains the trace. Only this edge, not the
whole family, needs to have size `r`. Positivity of `r` follows from `v ∈ A`. -/
theorem shifted_erase_mem_upperKernel {n r : ℕ} {V A : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hs : IsShifted F) (hV : ∀ x ∈ V, x < v) (hA : A ∈ F)
    (hc : A.card = r) (hv : v ∈ A) (htrace : A.erase v ⊆ V) :
    A.erase v ∈ upperKernel V F r (r - 1) := by
  refine mem_upperKernel.mpr ⟨htrace, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hv, hc]
  · intro B hBV hBc hTB
    obtain ⟨x, hxT, hB⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨hTB, (Finset.card_erase_add_one hv).trans (hc.trans hBc.symm)⟩
    have hxB : x ∈ B := hB ▸ Finset.mem_insert_self x (A.erase v)
    have hxv : x < v := hV x (hBV hxB)
    have hxA : x ∉ A := fun h => hxT (Finset.mem_erase_of_ne_of_mem (ne_of_lt hxv) h)
    exact hB ▸ hs hA hxv hv hxA

/-- The same trace is in the kernel of the old core, namely the edges entirely
contained in `V`. This statement allows any `V` lying strictly below `v`. -/
theorem shifted_erase_mem_upperKernel_core {n r : ℕ} {V A : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hs : IsShifted F) (hV : ∀ x ∈ V, x < v) (hA : A ∈ F)
    (hc : A.card = r) (hv : v ∈ A) (htrace : A.erase v ⊆ V) :
    A.erase v ∈ upperKernel V (F.filter fun B => B ⊆ V) r (r - 1) := by
  have h := mem_upperKernel.mp (shifted_erase_mem_upperKernel hs hV hA hc hv htrace)
  exact mem_upperKernel.mpr ⟨h.1, h.2.1, fun B hBV hBc hTB =>
    Finset.mem_filter.mpr ⟨h.2.2 B hBV hBc hTB, hBV⟩⟩

/-- Deleting the vertex `v` also preserves every completion of the trace. -/
theorem shifted_erase_mem_upperKernel_deletion {n r : ℕ} {V A : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hs : IsShifted F) (hV : ∀ x ∈ V, x < v) (hA : A ∈ F)
    (hc : A.card = r) (hv : v ∈ A) (htrace : A.erase v ⊆ V) :
    A.erase v ∈ upperKernel V (F.filter fun B => v ∉ B) r (r - 1) := by
  have h := mem_upperKernel.mp (shifted_erase_mem_upperKernel hs hV hA hc hv htrace)
  refine mem_upperKernel.mpr ⟨h.1, h.2.1, ?_⟩
  intro B hBV hBc hTB
  exact Finset.mem_filter.mpr ⟨h.2.2 B hBV hBc hTB,
    fun hvB => (lt_irrefl v) (hV v (hBV hvB))⟩

/-- In particular, on the initial segment `{x | x < v}`, the last-vertex
trace of a shifted uniform family lies in the kernel of its deletion. -/
theorem shifted_last_vertex_trace_mem_upperKernel {n r : ℕ} {A : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {v : Fin n}
    (hs : IsShifted F) (hu : (F : Set (Finset (Fin n))).Sized r)
    (hA : A ∈ F) (hv : v ∈ A) (htrace : A.erase v ⊆ Finset.Iio v) :
    A.erase v ∈ upperKernel (Finset.Iio v) (F.filter fun B => v ∉ B) r (r - 1) :=
  shifted_erase_mem_upperKernel_deletion hs (fun _ hx => Finset.mem_Iio.mp hx)
    hA (hu hA) hv htrace

end Erdos1020Aux
