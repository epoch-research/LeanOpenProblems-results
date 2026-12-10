import FormalConjecturesUtil

/-! # Ultrafilter sampling at a prescribed density scale

On a sequence `w` of finite witness sets, choose an ultrafilter all of whose sets contain
positive-density witness subsets, with density measured relative to a prescribed positive
scale `N i`. The coefficients in all comparisons may depend on the sampled set, not on `i`.
-/

namespace Erdos104.DenseSampling
open Filter Set
open scoped Classical

variable {I M : Type*}

/-- A density-positive subset of the joint witness space. -/
noncomputable def fiber (w : I → Finset M) (s : Set (I × M)) (i : I) : Finset M :=
  (w i).filter fun m => (i,m) ∈ s

def Dense (U : Ultrafilter I) (N : I → ℕ) (w : I → Finset M) (s : Set (I × M)) : Prop :=
  ∃ k : ℕ, ∀ᶠ i in U, N i ≤ k * (fiber w s i).card

theorem dense_mono {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset M} {s t : Set (I × M)}
    (h : Dense U N w s) (hst : s ⊆ t) : Dense U N w t := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.mono fun i h => h.trans (Nat.mul_le_mul_left k (Finset.card_le_card
    (fun _ hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, hst (Finset.mem_filter.mp hm).2⟩)))⟩

theorem not_dense_iff (U : Ultrafilter I) (N : I → ℕ) (w : I → Finset M) (s : Set (I × M)) :
    ¬ Dense U N w s ↔ ∀ k : ℕ, ∀ᶠ i in U, k * (fiber w s i).card < N i := by
  simp only [Dense, not_exists, ← Ultrafilter.eventually_not, not_le]

theorem not_dense_union {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset M} {s t : Set (I × M)}
    (hs : ¬ Dense U N w s) (ht : ¬ Dense U N w t) : ¬ Dense U N w (s ∪ t) := by
  rw [not_dense_iff] at *
  intro k
  filter_upwards [hs (2*k), ht (2*k)] with i hi hj
  have hst : (fiber w (s ∪ t) i).card ≤ (fiber w s i).card + (fiber w t i).card := by
    have eq : fiber w (s ∪ t) i = fiber w s i ∪ fiber w t i := by ext; simp [fiber, and_or_left]
    rw [eq]; exact Finset.card_union_le ..
  have h := Nat.mul_le_mul_left k hst
  rw [Nat.mul_add] at h
  rw [Nat.mul_assoc] at hi hj
  omega

/-- Sets whose complements have vanishing density form a filter. It is nontrivial
whenever the initial witnesses have positive density. -/
noncomputable def coDense (U : Ultrafilter I) (N : I → ℕ) (w : I → Finset M)
    (hN : ∀ᶠ i in U, 0 < N i) : Filter (I × M) where
  sets := {s | ¬ Dense U N w sᶜ}
  univ_sets := by
    apply (not_dense_iff ..).mpr
    intro k; simpa [fiber] using hN
  sets_of_superset := fun h hst hc => h (dense_mono hc (compl_subset_compl.mpr hst))
  inter_sets := by
    intro s t hs ht; change ¬ Dense U N w (s ∩ t)ᶜ
    rw [compl_inter]; exact not_dense_union hs ht

theorem mem_coDense {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset M}
    {hN : ∀ᶠ i in U, 0 < N i} {s : Set (I × M)} : s ∈ coDense U N w hN ↔ ¬ Dense U N w sᶜ := Iff.rfl

/-- Refine within *any* positive-density event. All further events selected by `V` have
positive density, and all `U`-events pull back to `V`. -/
theorem exists_ultra {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset M}
    (hN : ∀ᶠ i in U, 0 < N i) {s : Set (I × M)} (hs : Dense U N w s) :
    ∃ V : Ultrafilter (I × M), ↑V ≤ coDense U N w hN ∧ s ∈ V := by
  have : NeBot (coDense U N w hN ⊓ 𝓟 s) := by
    rw [← frequently_mem_iff_neBot]
    intro h; exact ((mem_coDense (s := sᶜ)).mp h) (by simpa using hs)
  obtain ⟨V,hV⟩ := Ultrafilter.exists_le (coDense U N w hN ⊓ 𝓟 s)
  exact ⟨V,(le_inf_iff.mp hV).1,le_principal_iff.mp (le_inf_iff.mp hV).2⟩

theorem dense_of_mem {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset M}
    {hN : ∀ᶠ i in U, 0 < N i} {V : Ultrafilter (I × M)} (hV : ↑V ≤ coDense U N w hN)
    {s : Set (I × M)} (hs : s ∈ V) : Dense U N w s := by
  by_contra hn
  exact (compl_notMem hs) (hV (mem_coDense.mpr (by simpa using hn)))

theorem tendsto_fst {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset M}
    {hN : ∀ᶠ i in U, 0 < N i} {V : Ultrafilter (I × M)} (hV : ↑V ≤ coDense U N w hN) :
    Tendsto (Prod.fst : I × M → I) (V : Filter _) (U : Filter I) := by
  intro s hs
  apply hV; apply mem_coDense.mpr; rw [not_dense_iff]
  intro k
  change s ∈ U at hs
  filter_upwards [hN, hs] with i hi his
  simpa [fiber,his] using hi

theorem mem_witnesses {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset M}
    {hN : ∀ᶠ i in U, 0 < N i} {V : Ultrafilter (I × M)} (hV : ↑V ≤ coDense U N w hN) :
    ∀ᶠ j : I × M in V, j.2 ∈ w j.1 := by
  apply hV; apply mem_coDense.mpr; rw [not_dense_iff]
  intro k
  filter_upwards [hN] with i hi
  simpa [fiber, Finset.filter_false_of_mem] using hi

end Erdos104.DenseSampling
