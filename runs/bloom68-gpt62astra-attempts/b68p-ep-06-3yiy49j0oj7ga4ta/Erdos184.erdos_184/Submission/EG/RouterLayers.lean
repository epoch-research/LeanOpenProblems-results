import Submission.EG.Defs

/-!
# Fixed expansion layers for a router

The threshold `t` for entry into a layer is independent of the root and the
layer size. Use `t = g²/(4N)`. If a step does not finish, the exterior must
have size at least `g/2` by minimum degree. Thus expansion supplies at least
`g²/2` crossing edges, and at most `Nt` of them can go to vertices not added.
-/
namespace EG.Router

/-- The singleton cut gives the needed degree lower bound. -/
theorem degree_of_expands {R : Edges ℕ} {U : Finset ℕ} {g : ℝ} (hs : 2 ≤ U.card)
    (hex : Expands R U g) {x : ℕ} (hx : x ∈ U) : g ≤ ((adjIn R x U).card : ℝ) := by
  have hsub := Finset.singleton_subset_iff.mpr hx
  have hremain : 1 ≤ (U \ {x}).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton]; omega
  have h := hex {x} hsub
  simp only [Finset.card_singleton, min_eq_left hremain, Nat.cast_one, mul_one, cut,
    Finset.sum_singleton] at h
  exact h.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)))

/-- Exterior vertices with sufficiently many neighbors in the old ball. -/
noncomputable def additions (R : Edges ℕ) (U : Finset ℕ) (t : ℝ) (A : Finset ℕ) : Finset ℕ :=
  (U \ A).filter fun x => t ≤ ((adjIn R x A).card : ℝ)

/-- The ball indexed by zero already contains the entire neighborhood of the root. -/
noncomputable def layer (R : Edges ℕ) (U : Finset ℕ) (t : ℝ) (root : ℕ) : ℕ → Finset ℕ
  | 0 => insert root (adjIn R root U)
  | k+1 => let A := layer R U t root k; A ∪ additions R U t A

theorem layer_mono (R : Edges ℕ) (U : Finset ℕ) (t : ℝ) (root : ℕ) : Monotone (layer R U t root) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

theorem layer_subset (R : Edges ℕ) (U : Finset ℕ) (t : ℝ) {root : ℕ} (hv : root ∈ U) (k : ℕ) :
    layer R U t root k ⊆ U := by
  induction k with
  | zero => exact Finset.insert_subset hv (Finset.filter_subset _ _)
  | succ j ih => exact Finset.union_subset ih ((Finset.filter_subset _ _).trans Finset.sdiff_subset)

private theorem step_growth {R : Edges ℕ} {U A : Finset ℕ} {g t n : ℝ}
    (hex : Expands R U g) (hdeg : ∀ x ∈ U, g ≤ ((adjIn R x U).card : ℝ))
    (hn : 0 < n) (hU : (U.card : ℝ) ≤ n) (ht : 0 < t) (hhalf : 2*t ≤ g)
    (hscale : 4*n*t ≤ g*g) (hA : A ⊆ U) (hsize : g ≤ (A.card : ℝ))
    (hnot : A ∪ additions R U t A ≠ U) :
    (A.card : ℝ) + t ≤ ((A ∪ additions R U t A).card : ℝ) := by
  classical
  let D := U \ A
  let C := additions R U t A
  have hD : D ⊆ U := Finset.sdiff_subset
  have hC : C ⊆ D := Finset.filter_subset _ _
  have hsub := Finset.union_subset hA (hC.trans hD)
  obtain ⟨x, hx, hxnot⟩ := Finset.not_subset.mp (fun h => hnot (Finset.Subset.antisymm hsub h))
  have hxD : x ∈ D := Finset.mem_sdiff.mpr ⟨hx, fun ha => hxnot (Finset.mem_union_left _ ha)⟩
  have low (y : ℕ) (hy : y ∈ D \ C) : ((adjIn R y A).card : ℝ) < t := by
    obtain ⟨hyD, hyC⟩ := Finset.mem_sdiff.mp hy
    exact lt_of_not_ge fun h => hyC (Finset.mem_filter.mpr ⟨hyD, h⟩)
  have hxlow := low x (Finset.mem_sdiff.mpr ⟨hxD, fun hc => hxnot (Finset.mem_union_right _ hc)⟩)
  have hsplit : adjIn R x A ∪ adjIn R x D = adjIn R x U := by
    unfold adjIn; rw [← Finset.filter_union, Finset.union_sdiff_of_subset hA]
  have hxcount : ((adjIn R x U).card : ℝ) ≤ (adjIn R x A).card + (D.card : ℝ) := by
    rw [← hsplit]
    exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_filter_le _ _) _)
  have hmin : g/2 ≤ (min D.card A.card : ℕ) := by
    rw [Nat.cast_min]; exact le_min (by linarith only [hdeg x hx, hxcount, hxlow, hhalf])
      (by linarith only [ht, hhalf, hsize])
  have hcut := hex D hD
  rw [show U \ D = A from Finset.sdiff_sdiff_eq_self hA] at hcut
  have hlower := (mul_le_mul_of_nonneg_left hmin (by linarith only [ht, hhalf] : 0 ≤ g)).trans hcut
  have sum_le (Z : Finset ℕ) (r : ℝ) (hb : ∀ y ∈ Z, ((adjIn R y A).card : ℝ) ≤ r) :
      (cut R Z A : ℝ) ≤ Z.card * r := by
    unfold cut; rw [Nat.cast_sum]
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul Z _ r hb
  have htop := sum_le C n (fun y _ => (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
    (Finset.card_le_card hA))).trans hU)
  have hbottom := sum_le (D \ C) t (fun y hy => (low y hy).le)
  have hdcard : ((D \ C).card : ℝ) ≤ n := (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.sdiff_subset.trans hD))).trans hU
  have hcut_split : cut R D A = cut R C A + cut R (D \ C) A := calc
    cut R D A = cut R (C ∪ (D \ C)) A := congrArg (fun Z => cut R Z A) (Finset.union_sdiff_of_subset hC).symm
    _ = _ := Finset.sum_union Finset.disjoint_sdiff
  rw [hcut_split, Nat.cast_add] at hlower
  have hgain : t ≤ (C.card : ℝ) := by
    apply le_of_mul_le_mul_left (a := n) _ hn
    linarith only [hlower, htop, hbottom.trans (mul_le_mul_of_nonneg_right hdcard ht.le), hscale]
  have hd : Disjoint A C := Finset.disjoint_of_subset_right hC Finset.disjoint_sdiff
  change (A.card : ℝ) + t ≤ ((A ∪ C).card : ℝ)
  rw [Finset.card_union_of_disjoint hd, Nat.cast_add]; linarith only [hgain]

/-- After `k` stages with `k*t > n` the fixed ball of every root covers `U`. -/
theorem layer_full {R : Edges ℕ} {U : Finset ℕ} {n g t : ℝ} {root : ℕ} (hv : root ∈ U)
    (hs : 2 ≤ U.card) (hex : Expands R U g) (hn : 0 < n) (hU : (U.card : ℝ) ≤ n)
    (ht : 0 < t) (hhalf : 2*t ≤ g) (hscale : 4*n*t ≤ g*g) (k : ℕ)
    (hk : n < (k : ℝ)*t) : layer R U t root k = U := by
  let B := layer R U t root
  have hdeg : ∀ x ∈ U, g ≤ ((adjIn R x U).card : ℝ) := fun _ hx => degree_of_expands hs hex hx
  have hbase (j : ℕ) : g ≤ ((B j).card : ℝ) := (hdeg root hv).trans (Nat.cast_le.mpr
    (Finset.card_le_card ((Finset.subset_insert root (adjIn R root U)).trans
      (layer_mono R U t root (Nat.zero_le j)))))
  have growth (j : ℕ) : B j ≠ U → (j : ℝ)*t ≤ ((B j).card : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro hne
      have hstep : B j ⊆ B (j+1) := Finset.subset_union_left
      have hj : B j ≠ U := fun he => hne (Finset.Subset.antisymm (layer_subset R U t hv _)
        (he ▸ hstep))
      have hnext := step_growth hex hdeg hn hU ht hhalf hscale (layer_subset R U t hv j) (hbase j) hne
      change ((B j).card : ℝ) + t ≤ ((B (j+1)).card : ℝ) at hnext
      push_cast; linarith only [ih hj, hnext]
  by_contra hne
  exact hk.not_ge ((growth k hne).trans ((Nat.cast_le.mpr (Finset.card_le_card (layer_subset R U t hv k))).trans hU))

end EG.Router
