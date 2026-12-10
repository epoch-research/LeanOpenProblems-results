import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A trimmed, two-pin rectangular link in an arbitrary finite simple graph.
All estimates here use natural numbers. -/
namespace TuranCone
open Finset SimpleGraph
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbors of `v` in the specified set. -/
def nb (A : Finset V) (v : V) := A.filter (G.Adj v)

/-- Directed edges from `A` to `B`. -/
def mass (A B : Finset V) := ∑ x ∈ A, (nb G B x).card

lemma mass_comm (A B : Finset V) : mass G A B = mass G B A := by
  unfold mass nb
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := A) (t := B)
  simpa only [bipartiteAbove, bipartiteBelow, G.adj_comm] using h

/-- A column with many neighbors among the rows passing a weighted degree test. -/
private theorem rich_column (A B : Finset V) (hB : B.Nonempty) (d w k : ℕ) (hw : 0 < w)
    (he : A.card*d + (B.card*k)*w ≤ mass G A B*w) :
    ∃ y ∈ B, k ≤ (nb G (A.filter fun x ↦ d ≤ (nb G B x).card*w) y).card := by
  classical
  let P (x : V) := d ≤ (nb G B x).card*w
  let J := A.filter P
  let L := A.filter fun x ↦ ¬P x
  have hsum : mass G J B*w + mass G L B*w = mass G A B*w := by
    rw [← Nat.add_mul]; exact congrArg (·*w) (sum_filter_add_sum_filter_not A P _)
  have hlow : mass G L B*w ≤ A.card*d := calc
    _ = ∑ x ∈ L, (nb G B x).card*w := by rw [mass, sum_mul]
    _ ≤ L.card*d := L.sum_le_card_nsmul _ _ fun x hx ↦ Nat.le_of_not_ge (mem_filter.mp hx).2
    _ ≤ _ := Nat.mul_le_mul_right d (card_filter_le ..)
  by_contra! hh
  have hu : mass G J B < B.card*k := by
    rw [mass_comm, mass]
    simpa using sum_lt_sum_of_nonempty hB (f := fun y ↦ (nb G J y).card) (g := fun _ ↦ k) hh
  have := Nat.mul_lt_mul_of_pos_right hu hw
  omega

/-- Geometry of a link. `s,t` are an edge; `X,Y` are disjoint from each
other and both pins. `t` sees all of `X`, and `s` sees all of `Y`. -/
structure Pinned (s t : V) (X Y : Finset V) : Prop where
  edge : G.Adj s t
  disj : Disjoint X Y
  cleanX : ∀ x ∈ X, x ≠ s ∧ x ≠ t
  cleanY : ∀ y ∈ Y, y ≠ s ∧ y ≠ t
  left : ∀ x ∈ X, G.Adj x t
  right : ∀ y ∈ Y, G.Adj s y

/-- If `e ≥ 8nk`, find two pins and two residual sides of **exactly** `k`
vertices. The `+ k` accounts for deleting one right pin. We choose the right
side small *before* the second average, so even an unrestricted host needs
neither regularization nor a preliminary bipartite cut. -/
theorem pinned_link [Fintype V] {n k : ℕ} (hn : Fintype.card V = n) (hn₀ : 0 < n)
    (hk : 0 < k) (he : 8*n*k ≤ G.edgeFinset.card) :
    ∃ (s t : V) (X Y : Finset V), Pinned G s t X Y ∧ X.card = k ∧ Y.card = k ∧
      k^3 ≤ n*(mass G X Y + k) := by
  classical
  let U : Finset V := univ
  have hU : U.card = n := by simpa [U] using hn
  have hm : mass G U U = 2*G.edgeFinset.card := by
    simpa only [mass, nb, U, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
      using G.sum_degrees_eq_twice_card_edges
  obtain ⟨s, _, hs⟩ := rich_column G U U (card_pos.mp (hU ▸ hn₀)) (8*k) 1 (k+1) (by decide)
    (by rw [hU,hm]; have := Nat.mul_le_mul_left n (show k+1 ≤ 8*k by omega); nlinarith)
  obtain ⟨R, hR, hsize⟩ := exists_subset_card_eq hs
  have right (y) (hy : y ∈ R) : G.Adj s y := (mem_filter.mp (hR hy)).2
  have large (y) (hy : y ∈ R) : 8*k ≤ (nb G U y).card := by
    simpa only [mul_one] using (mem_filter.mp (mem_filter.mp (hR hy)).1).2
  let A := U \ insert s R
  have hA : A.card ≤ n := hU ▸ card_le_card sdiff_subset
  have remains (y) (hy : y ∈ R) : 4*k ≤ (nb G A y).card := by
    have eq : nb G A y = nb G U y \ insert s R := by ext; simp [A, nb]; tauto
    have hcut := @card_le_card_sdiff_add_card V (nb G U y) (insert s R) _
    have hi := card_insert_le s R
    rw [eq]; have := large y hy; omega
  have hmA : R.card*(4*k) ≤ mass G A R := by
    rw [mass_comm]; exact R.card_nsmul_le_sum _ _ remains
  obtain ⟨t, ht, hmany⟩ := rich_column G A R (card_pos.mp (by omega)) (2*k*R.card) n k hn₀
    (calc _ ≤ n*(2*k*R.card) + (R.card*k)*n := by gcongr
          _ ≤ (R.card*(4*k))*n := by nlinarith only [Nat.zero_le (R.card*k*n)]
          _ ≤ _ := Nat.mul_le_mul_right _ hmA)
  obtain ⟨X, hX, hxsize⟩ := exists_subset_card_eq hmany
  let Y := R.erase t
  have hysize : Y.card = k := by simp [Y, card_erase_of_mem ht, hsize]
  have good (x) (hx : x ∈ X) : x ∈ A ∧ 2*k*R.card ≤ (nb G R x).card*n :=
    mem_filter.mp (mem_filter.mp (hX hx)).1
  have fresh (x) (hx : x ∈ X) : x ≠ s ∧ x ∉ R := by
    simpa [A] using (mem_sdiff.mp (good x hx).1).2
  have sees (x) (hx : x ∈ X) : G.Adj x t := (mem_filter.mp (hX hx)).2.symm
  refine ⟨s,t,X,Y,⟨right t ht, Finset.disjoint_left.mpr (fun _ hx hy ↦ (fresh _ hx).2 (mem_of_mem_erase hy)),
    fun x hx ↦ ⟨(fresh x hx).1, fun eq ↦ (fresh x hx).2 (eq ▸ ht)⟩,
    fun _ hy ↦ ⟨(right _ (mem_of_mem_erase hy)).ne.symm, (mem_erase.mp hy).1⟩,
    sees, fun _ hy ↦ right _ (mem_of_mem_erase hy)⟩, hxsize, hysize, ?_⟩
  have sumlow : X.card*(2*k*R.card) ≤ ∑ x ∈ X, (nb G R x).card*n :=
    X.card_nsmul_le_sum _ _ fun x hx ↦ (good x hx).2
  have drop (x) (hx : x ∈ X) : (nb G R x).card = (nb G Y x).card + 1 := by
    have hmem : t ∈ nb G R x := mem_filter.mpr ⟨ht, sees x hx⟩
    have heq : nb G Y x = (nb G R x).erase t := filter_erase ..
    rw [heq, card_erase_of_mem hmem]
    have := card_pos.mpr ⟨t, hmem⟩; omega
  rw [← sum_mul, sum_congr rfl drop, sum_add_distrib] at sumlow
  simp only [sum_const, smul_eq_mul, mul_one, hxsize, hsize] at sumlow
  change k*(2*k*(k+1)) ≤ (mass G X Y + k)*n at sumlow
  nlinarith only [sumlow, Nat.zero_le (k^3), Nat.zero_le (k^2)]

end TuranCone
