import Submission.BundleCap
import Submission.NearBalls14

/-! # Comparing ordered residual wedge conventions

`BundleCap` counts only distinct leaves. `RawBalls` includes the diagonal in the
same ordered square. All estimates below hold without a degree hypothesis.
-/

open Finset SimpleGraph Filter
noncomputable section

namespace Erdos713.ResidualBridge

open BundleCap NearMoments RawBalls
variable {V : Type*} [Fintype V]

theorem roots_eq_inter [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (x y : V) :
    roots G x y = G.neighborFinset x ∩ G.neighborFinset y := by
  ext a; simp

/-- The distinct-leaf triples, grouped by their first (anchor) coordinate. -/
theorem residualWedges_card [d : DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (T : V → Finset V) (L : ℕ) :
    #(residualWedges G T L) = ∑ a, #((G.neighborFinset a).offDiag.filter
      fun p ↦ L < #((G.neighborFinset p.1 ∩ G.neighborFinset p.2) \ T a)) := by
  obtain rfl := Subsingleton.elim d (fun a b ↦ Classical.propDecidable (a = b))
  classical
  calc
    _ = ∑ a, #(univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ a ∈ roots G p.1 p.2 ∧
        L < #(roots G p.1 p.2 \ T a)) := by
      simp only [residualWedges, card_filter, Fintype.sum_prod_type]
    _ = _ := by
      refine sum_congr rfl fun a _ ↦ congrArg Finset.card ?_
      ext ⟨x,y⟩
      simp only [mem_filter, mem_univ, true_and, mem_offDiag, mem_inter,
        mem_neighborFinset, roots_eq_inter]
      constructor
      · rintro ⟨hne, ⟨hx, hy⟩, hL⟩; exact ⟨⟨hx.symm, hy.symm, hne⟩, hL⟩
      · rintro ⟨⟨hx, hy, hne⟩, hL⟩; exact ⟨hne, ⟨hx.symm, hy.symm⟩, hL⟩

/-- Exact correction: count just the flags `(a,x)` whose diagonal pair survives. -/
theorem resTotal_eq [d : DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (T : V → Finset V) (L : ℕ) :
    resTotal (fun v ↦ G.neighborFinset v) T L = #(residualWedges G T L) +
      ∑ a, #((G.neighborFinset a).filter fun x ↦ L < #(G.neighborFinset x \ T a)) := by
  obtain rfl := Subsingleton.elim d (fun a b ↦ Classical.propDecidable (a = b))
  classical
  rw [residualWedges_card, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  let s := G.neighborFinset a
  let R (p : V × V) := L < #((G.neighborFinset p.1 ∩ G.neighborFinset p.2) \ T a)
  have hd : s.diag.filter R = (s.filter fun x ↦ L < #(G.neighborFinset x \ T a)).diag := by
    ext ⟨x,y⟩; by_cases h : x = y <;> simp [h, R]
  change #((s ×ˢ s).filter R) = #(s.offDiag.filter R) + _
  rw [← diag_union_offDiag, filter_union, card_union_of_disjoint, hd, diag_card, add_comm]
  exact (disjoint_diag_offDiag s).mono (filter_subset _ _) (filter_subset _ _)

theorem resTotal_le (G : SimpleGraph V) [G.LocallyFinite] (T : V → Finset V) (L : ℕ) :
    resTotal (fun v ↦ G.neighborFinset v) T L ≤ #(residualWedges G T L) + ∑ a, G.degree a := by
  classical
  rw [resTotal_eq]
  exact Nat.add_le_add_left (sum_le_sum fun a _ ↦ card_filter_le _ _) _

/-- Enlarge the excluded lists: both residual notions can only decrease. -/
theorem residualWedges_subset (G : SimpleGraph V) {T U : V → Finset V} (h : ∀ a, T a ⊆ U a)
    (L : ℕ) : residualWedges G U L ⊆ residualWedges G T L := by
  classical
  apply monotone_filter_right
  rintro ⟨a,x,y⟩ _ ⟨hne,ha,hL⟩
  exact ⟨hne,ha,hL.trans_le (card_le_card (sdiff_subset_sdiff Subset.rfl (h a)))⟩

theorem resTotal_antitone (N : V → Finset V) {T U : V → Finset V} (h : ∀ a, T a ⊆ U a)
    (L : ℕ) : resTotal N U L ≤ resTotal N T L := by
  classical
  apply sum_le_sum; intro a _
  apply card_le_card; apply monotone_filter_right; intro p _ hL
  exact hL.trans_le (card_le_card (sdiff_subset_sdiff Subset.rfl (h a)))

theorem sum_degree_le_sq (G : SimpleGraph V) [G.LocallyFinite] : (∑ a, G.degree a) ≤ Fintype.card V ^ 2 := by
  calc _ ≤ ∑ _a : V, Fintype.card V := sum_le_sum fun a _ ↦ card_le_univ (G.neighborFinset a)
       _ = _ := by simp [sq]

theorem resTotal_le_two_sq (G : SimpleGraph V) [G.LocallyFinite] (T : V → Finset V) (L : ℕ)
    (h : #(residualWedges G T L) ≤ Fintype.card V ^ 2) :
    resTotal (fun v ↦ G.neighborFinset v) T L ≤ 2 * Fintype.card V ^ 2 := by
  rw [two_mul]; exact (resTotal_le G T L).trans (add_le_add h (sum_degree_le_sq G))

omit [Fintype V] in
/-- Expand the ball API's classically chosen intersection using the caller's equality test. -/
theorem codeg_eq_card_inter [DecidableEq V] (N : V → Finset V) (a b : V) :
    codeg N a b = #(N a ∩ N b) := by
  apply congrArg Finset.card
  ext x; simp

open Classical in
/-- Real cutoff, as in `RawBalls.finite_balls`. -/
def macroList (N : V → Finset V) (K : ℝ) (a : V) : Finset V :=
  univ.filter fun b ↦ a = b ∨ K ≤ (codeg N a b : ℝ)

@[simp] theorem mem_macroList (N : V → Finset V) (K : ℝ) (a b : V) :
    b ∈ macroList N K a ↔ a = b ∨ K ≤ (codeg N a b : ℝ) := by simp [macroList]

open Classical in
theorem macroList_eq_insert (N : V → Finset V) (K : ℝ) (a : V) :
    macroList N K a = insert a (univ.filter fun b ↦ K ≤ (codeg N a b : ℝ)) := by
  ext b
  simp only [mem_macroList, mem_insert, mem_filter, mem_univ, true_and]
  exact or_congr eq_comm Iff.rfl

open Classical in
theorem macroList_eq_insert_ceil (N : V → Finset V) (K : ℝ) (a : V) :
    macroList N K a = insert a (univ.filter fun b ↦ ⌈K⌉₊ ≤ codeg N a b) := by
  simp only [macroList_eq_insert, Nat.ceil_le]

open Classical in
def enlarge (N T : V → Finset V) (K : ℝ) (a : V) : Finset V := T a ∪ macroList N K a

theorem subset_enlarge (N T : V → Finset V) (K : ℝ) (a : V) : T a ⊆ enlarge N T K a := by
  classical
  exact subset_union_left

@[simp] theorem self_mem_enlarge (N T : V → Finset V) (K : ℝ) (a : V) : a ∈ enlarge N T K a := by
  simp [enlarge]

theorem enlarge_symm (N T : V → Finset V) (K : ℝ) (hT : ∀ a b, b ∈ T a → a ∈ T b)
    (a b : V) : b ∈ enlarge N T K a ↔ a ∈ enlarge N T K b := by
  simp only [enlarge, mem_union, mem_macroList, codeg_comm N a b]
  exact or_congr ⟨hT a b,hT b a⟩ (or_congr eq_comm Iff.rfl)

theorem card_enlarge_le (N T : V → Finset V) (K : ℝ) {b m : ℕ}
    (hT : ∀ a, #(T a) ≤ b) (hm : ∀ a, #(macroList N K a) ≤ m) (a : V) :
    #(enlarge N T K a) ≤ b + m := by
  classical
  exact (card_union_le _ _).trans (add_le_add (hT a) (hm a))

theorem enlarge_hlist (N T : V → Finset V) {K D : ℝ} (hKD : K ≤ D/2) (a b : V)
    (h : D/2 ≤ (codeg N a b : ℝ)) : b ∈ enlarge N T K a := by
  classical
  exact mem_union_right _ ((mem_macroList N K a b).2 (.inr (hKD.trans h)))

/-- `Fin n` form, including arbitrary pointwise enlargement, with the real
casts used by the ball estimates. This holds also at `n = 0`. -/
theorem resTotal_le_two_sq_of_subset {n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite]
    {T U : Fin n → Finset (Fin n)} (hTU : ∀ a, T a ⊆ U a) (L : ℕ)
    (h : (#(residualWedges G T L) : ℝ) ≤ (n : ℝ)^2) :
    (resTotal (fun v ↦ G.neighborFinset v) U L : ℝ) ≤ 2 * (n : ℝ)^2 := by
  have hn : #(residualWedges G T L) ≤ n^2 := by exact_mod_cast h
  have hU := (resTotal_antitone (fun v ↦ G.neighborFinset v) hTU L).trans
    (resTotal_le_two_sq G T L (by simpa only [Fintype.card_fin] using hn))
  simp only [Fintype.card_fin] at hU
  exact_mod_cast hU

open Classical in
/-- Uniform witness conversion. Use the distinct-wedge hypothesis at tolerance `1`;
`K` is the available list cutoff and `D/2` the required ball cutoff. The new
list-size bound is chosen before any later application of a fine tail estimate. -/
theorem eventual_lists (A : (n : ℕ) → SimpleGraph (Fin n) → Prop) (L : ℕ)
    {K D : ℕ → ℝ} (hcut : ∀ᶠ n in atTop, K n ≤ D n / 2)
    (res : ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      ∃ T : Fin n → Finset (Fin n), (∀ a, a ∈ T a) ∧ (∀ a z, z ∈ T a → a ∈ T z) ∧
        (∀ a, #(T a) ≤ b) ∧ (#(residualWedges G T L) : ℝ) ≤ (n : ℝ)^2)
    (mac : ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      ∀ a, #(macroList (fun v ↦ G.neighborFinset v) (K n) a) ≤ m) :
    ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      ∃ U : Fin n → Finset (Fin n), (∀ a, a ∈ U a) ∧ (∀ a b, b ∈ U a ↔ a ∈ U b) ∧
        (∀ a, #(U a) ≤ B) ∧
        (∀ a b, D n / 2 ≤ (codeg (fun v ↦ G.neighborFinset v) a b : ℝ) → b ∈ U a) ∧
        (resTotal (fun v ↦ G.neighborFinset v) U L : ℝ) ≤ 2 * (n : ℝ)^2 := by
  obtain ⟨b, hb⟩ := res
  obtain ⟨m, hm⟩ := mac
  refine ⟨b + m, ?_⟩
  filter_upwards [hb, hm, hcut] with n hr hm' hKD
  intro G hG
  obtain ⟨T, _, hsym, hsize, hres⟩ := hr G hG
  let N := fun v ↦ G.neighborFinset v
  exact ⟨enlarge N T (K n), self_mem_enlarge N T _, enlarge_symm N T _ hsym,
    card_enlarge_le N T _ hsize (hm' G hG), enlarge_hlist N T hKD,
    resTotal_le_two_sq_of_subset G (subset_enlarge N T _) L hres⟩

end Erdos713.ResidualBridge
