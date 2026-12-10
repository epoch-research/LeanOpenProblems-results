import Submission.CFSTypes

/-! # Threshold-neighborhood layers in a robust graph

The zeroth layer about a root is its full neighborhood. A new vertex joins a layer
if it sees at least `q` vertices of the preceding layer. Unless the next layer is
all of `X`, we lower-bound the number of newcomers by double-counting a cut.
-/

namespace EG.CFS.RoutingProof

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem mem_nbr {E : Finset (Sym2 V)} {x z : V} {T : Finset V} :
    z ∈ nbr E x T ↔ z ∈ T ∧ s(x,z) ∈ E := by
  classical
  exact Finset.mem_filter

omit [DecidableEq V] in
theorem nbr_sub (E : Finset (Sym2 V)) (x : V) (T : Finset V) : nbr E x T ⊆ T := by
  classical
  exact Finset.filter_subset _ _

theorem nbr_card_le_deg (F : Finset (Sym2 V)) (z : V) (X : Finset V) :
    (nbr F z X).card ≤ deg F z := by
  classical
  let f := fun x : V ↦ s(z,x)
  have hf : Function.Injective f := fun _ _ h ↦ Sym2.congr_right.mp h
  calc
    (nbr F z X).card = ((nbr F z X).image f).card := (Finset.card_image_of_injective _ hf).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(mem_nbr.mp hx).2, Sym2.mem_mk_left _ _⟩

/-- Count crossing edges by the union of the neighbor lists at their second endpoints. -/
private theorem cut_card_le (E : Finset (Sym2 V)) (A C : Finset V) (b : ℕ)
    (hb : ∀ z ∈ C, (nbr E z A).card ≤ b) : (cut E A C).card ≤ C.card * b := by
  classical
  let atVertex := fun z : V ↦ (nbr E z A).image (fun x ↦ s(x,z))
  have hs : cut E A C ⊆ C.biUnion atVertex := by
    intro e he
    obtain ⟨heE, x, hx, z, hz, rfl⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨x,
      mem_nbr.mpr ⟨hx, Sym2.eq_swap (a := x) (b := z) ▸ heE⟩, rfl⟩⟩
  exact (Finset.card_le_card hs).trans <| Finset.card_biUnion_le_card_mul _ _ _
    (fun z hz ↦ Finset.card_image_le.trans (hb z hz))

/-- The singleton cut forces the claimed minimum neighborhood size, in `X` itself. -/
theorem robust_min_nbr {E : Finset (Sym2 V)} {X : Finset V} {h : ℕ}
    (htwo : 2 ≤ X.card) (hr : Robust E X h) (z : V) (hz : z ∈ X) :
    h ≤ (nbr E z X).card := by
  classical
  have hs : {z} ⊆ X := Finset.singleton_subset_iff.mpr hz
  have hone : 1 ≤ (X \ {z}).card := by
    rw [Finset.card_sdiff_of_subset hs, Finset.card_singleton]
    omega
  have hl : h ≤ (cut E {z} (X \ {z})).card := by
    simpa only [Finset.card_singleton, min_eq_left hone, Nat.mul_one] using hr {z} hs
  apply hl.trans
  have hs' : cut E {z} (X \ {z}) ⊆ (nbr E z X).image (fun x ↦ s(z,x)) := by
    intro e he
    obtain ⟨heE, a, ha, x, hx, rfl⟩ := Finset.mem_filter.mp he
    obtain rfl := Finset.mem_singleton.mp ha
    exact Finset.mem_image.mpr ⟨x, mem_nbr.mpr ⟨(Finset.mem_sdiff.mp hx).1, heE⟩, rfl⟩
  exact (Finset.card_le_card hs').trans Finset.card_image_le

/-- Vertices outside `A` that have sufficiently many neighbors in `A`. -/
noncomputable def newcomers (E : Finset (Sym2 V)) (X : Finset V) (q : ℕ) (A : Finset V) :=
  (X \ A).filter (fun z ↦ q ≤ (nbr E z A).card)

theorem mem_newcomers {E : Finset (Sym2 V)} {X A : Finset V} {q : ℕ} {z : V} :
    z ∈ newcomers E X q A ↔ z ∈ X \ A ∧ q ≤ (nbr E z A).card := Finset.mem_filter

noncomputable def layer (E : Finset (Sym2 V)) (X : Finset V) (q : ℕ) (root : V) : ℕ → Finset V
  | 0 => nbr E root X
  | k + 1 => let A := layer E X q root k; A ∪ newcomers E X q A

theorem layer_le_succ (E : Finset (Sym2 V)) (X : Finset V) (q : ℕ) (root : V) (k : ℕ) :
    layer E X q root k ⊆ layer E X q root (k+1) := Finset.subset_union_left

theorem layer_sub (E : Finset (Sym2 V)) (X : Finset V) (q : ℕ) (root : V) (k : ℕ) :
    layer E X q root k ⊆ X := by
  induction k with
  | zero => exact nbr_sub _ _ _
  | succ k ih => exact Finset.union_subset ih ((Finset.filter_subset _ _).trans Finset.sdiff_subset)

private theorem layer_ge_zero (E : Finset (Sym2 V)) (X : Finset V) (q : ℕ) (root : V) (k : ℕ) :
    nbr E root X ⊆ layer E X q root k := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact ih.trans (layer_le_succ _ _ _ _ _)

/-- If the cut from `A` is large, many outside vertices have `q` neighbors in `A`:
otherwise at most `|X|*q` edges go to vertices outside that group and each vertex
in the group accounts for at most `|X|` further edges. -/
private theorem grow_or_full {E : Finset (Sym2 V)} {X A : Finset V} {r : ℕ}
    (hr : 4 ≤ r) (hn : X.card ≤ r^100) (hrob : Robust E X (r^98))
    (hd : ∀ z ∈ X, r^98 ≤ (nbr E z X).card) (hAX : A ⊆ X) (hA : r^98 ≤ A.card) :
    A ∪ newcomers E X (r^93) A = X ∨ r^95 ≤ (newcomers E X (r^93) A).card := by
  classical
  let C := X \ A
  let G := newcomers E X (r^93) A
  have hC : C ⊆ X := Finset.sdiff_subset
  have hGC : G ⊆ C := Finset.filter_subset _ _
  have hrpos : 0 < r := by omega
  by_cases hsmall : r^93 + C.card ≤ r^98
  · left
    apply Finset.Subset.antisymm (Finset.union_subset hAX (hGC.trans hC))
    intro z hz
    by_cases hzA : z ∈ A
    · exact Finset.mem_union_left _ hzA
    apply Finset.mem_union_right _
    apply mem_newcomers.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, hzA⟩, ?_⟩
    have hsub : nbr E z X ⊆ nbr E z A ∪ C := by
      intro w hw
      obtain ⟨hwX, hwE⟩ := mem_nbr.mp hw
      by_cases hwA : w ∈ A
      · exact Finset.mem_union_left _ (mem_nbr.mpr ⟨hwA, hwE⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwX, hwA⟩)
    have hcnt := (hd z hz).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    omega
  right
  have hq : 2 * r^93 ≤ r^98 := calc
    2 * r^93 ≤ r^93 * r := by rw [Nat.mul_comm (r^93) r]; gcongr; omega
    _ = r^94 := (pow_succ r 93).symm
    _ ≤ _ := Nat.pow_le_pow_right hrpos (by decide)
  have hmin : r^98 ≤ 2 * min A.card C.card := by omega
  have hlo : r^196 ≤ 2 * (cut E A C).card := calc
    r^196 = r^98 * r^98 := pow_add r 98 98
    _ ≤ r^98 * (2 * min A.card C.card) := Nat.mul_le_mul_left _ hmin
    _ = 2 * (r^98 * min A.card C.card) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 2 (hrob A hAX)
  have hsplit : cut E A C ⊆ cut E A (C \ G) ∪ cut E A G := by
    intro e he
    obtain ⟨heE, x, hx, z, hz, rfl⟩ := Finset.mem_filter.mp he
    by_cases hzG : z ∈ G
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE, x, hx, z, hzG, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, x, hx, z,
        Finset.mem_sdiff.mpr ⟨hz, hzG⟩, rfl⟩)
  have hbad : (cut E A (C \ G)).card ≤ r^100 * r^93 := by
    apply (cut_card_le _ _ _ (r^93) ?_).trans
    · exact Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.sdiff_subset.trans hC)).trans hn)
    · intro z hz
      obtain ⟨hzC, hzG⟩ := Finset.mem_sdiff.mp hz
      exact le_of_lt (lt_of_not_ge (fun h ↦ hzG (mem_newcomers.mpr ⟨hzC,h⟩)))
  have hgood : (cut E A G).card ≤ G.card * r^100 := cut_card_le _ _ _ _ fun z _ ↦
    (Finset.card_le_card ((nbr_sub E z A).trans hAX)).trans hn
  have hhi := (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hbad hgood))
  change r^95 ≤ G.card
  by_contra! hlt
  have hlt' : G.card * r^100 < r^95 * r^100 := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos hrpos)
  rw [← pow_add] at hhi hlt'
  change (cut E A C).card ≤ r^193 + G.card * r^100 at hhi
  change G.card * r^100 < r^195 at hlt'
  have hp : r^193 ≤ r^195 := Nat.pow_le_pow_right hrpos (by decide)
  have hscale : 4 * r^195 ≤ r^196 := calc
    4 * r^195 ≤ r * r^195 := Nat.mul_le_mul_right _ hr
    _ = r^196 := (pow_succ' r 195).symm
  omega

/-- The layers have reached all of `X` by time `r^5 + 1`. -/
theorem layer_full {E : Finset (Sym2 V)} {X : Finset V} {r : ℕ} (hr : 4 ≤ r)
    (htwo : 2 ≤ X.card) (hn : X.card ≤ r^100) (hrob : Robust E X (r^98)) (root : V)
    (hroot : root ∈ X) : layer E X (r^93) root (r^5+1) = X := by
  classical
  let L := layer E X (r^93) root
  have hd := robust_min_nbr htwo hrob
  have hprogress (k : ℕ) : L k = X ∨ k * r^95 ≤ (L k).card := by
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      rcases ih with hfull | hk
      · exact Or.inl (Finset.Subset.antisymm (layer_sub _ _ _ _ _) (hfull ▸ layer_le_succ E X (r^93) root k))
      have hlarge := (hd root hroot).trans (Finset.card_le_card (layer_ge_zero E X (r^93) root k))
      rcases grow_or_full hr hn hrob hd (layer_sub _ _ _ _ k) hlarge with h | h
      · exact Or.inl h
      right
      have hdis : Disjoint (L k) (newcomers E X (r^93) (L k)) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        exact (Finset.mem_sdiff.mp (mem_newcomers.mp hz').1).2 hz
      change (k+1) * r^95 ≤ ((L k) ∪ newcomers E X (r^93) (L k)).card
      rw [Finset.card_union_of_disjoint hdis, Nat.succ_mul]
      exact Nat.add_le_add hk h
  rcases hprogress (r^5 + 1) with hf | hl
  · exact hf
  have hup := (Finset.card_le_card (layer_sub E X (r^93) root (r^5+1))).trans hn
  change (L _).card ≤ _ at hup
  rw [Nat.succ_mul, ← pow_add] at hl
  change r^100 + r^95 ≤ (L (r^5+1)).card at hl
  have : 0 < r^95 := Nat.pow_pos (by omega)
  omega

end EG.CFS.RoutingProof
