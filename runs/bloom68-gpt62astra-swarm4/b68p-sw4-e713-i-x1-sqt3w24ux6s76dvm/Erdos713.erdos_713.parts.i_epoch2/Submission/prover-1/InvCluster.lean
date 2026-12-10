import Submission.InvBase

/-!
# Reconstruction from disjoint common-neighbor blocks

`clusterG G C` is the graph on all the blocks of `C` retaining precisely the
complete joins. `cluster_reconstruction` bounds the edge mass lost in passing
to its uniform blowup, in terms of the weighted count of exceptional wedges.
All sums, counts and error terms in the bound are natural numbers.
-/

namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- The graph of complete joins between distinct blocks. -/
def clusterG (G : SimpleGraph V) (C : Finset (Finset V)) : SimpleGraph (↥C) where
  Adj A B := A ≠ B ∧ ∀ x ∈ A.val, ∀ y ∈ B.val, G.Adj x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun _ hy _ hx ↦ (h.2 _ hx _ hy).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

omit [Fintype V] in
private theorem cluster_unique {C : Finset (Finset V)}
    (hdis : (C : Set (Finset V)).PairwiseDisjoint id)
    {A B : Finset V} (hA : A ∈ C) (hB : B ∈ C) {x : V}
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra h
  exact Finset.disjoint_left.mp (hdis hA hB h) hxA hxB

omit [Fintype V] in
/-- Use all `r` labels of every block. Disjointness gives global injectivity. -/
theorem cluster_lift_contained (G : SimpleGraph V) (C : Finset (Finset V)) (r : ℕ)
    (hsize : ∀ B ∈ C, B.card = r)
    (hdis : (C : Set (Finset V)).PairwiseDisjoint id) :
    (liftG (clusterG G C) r).IsContained G := by
  let e (B : ↥C) : Fin r ≃ B.val := (Finset.equivFinOfCardEq (hsize B.val B.property)).symm
  let f : (↥C × Fin r) ↪ V :=
    { toFun := fun z ↦ (e z.1 z.2).val
      inj' := by
        rintro ⟨A,i⟩ ⟨B,j⟩ hij
        change (e A i).val = (e B j).val at hij
        have hAB : A = B := Subtype.ext (cluster_unique hdis A.property B.property
          (e A i).property (hij ▸ (e B j).property))
        subst B
        have hij' := (e A).injective (Subtype.ext hij)
        simp [hij'] }
  refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨f, ?_⟩
  intro a b hab
  exact hab.2 _ (e a.1 a.2).property _ (e b.1 b.2).property

/-- The vertex bound for a uniform disjoint family. -/
theorem cluster_order_le (G : SimpleGraph V) (C : Finset (Finset V)) (r : ℕ)
    (hsize : ∀ B ∈ C, B.card = r)
    (hdis : (C : Set (Finset V)).PairwiseDisjoint id) : r * C.card ≤ Fintype.card V := by
  obtain ⟨f⟩ := cluster_lift_contained G C r hsize hdis
  simpa [Nat.mul_comm] using Fintype.card_le_of_embedding f.toEmbedding

/-! ## Charging failed incidences to exceptional wedges -/

private def bit (p : Prop) : ℕ := if p then 1 else 0

private theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit, hp, h hp]
  · simp [bit, hp]

private theorem sum_bit_adj (G : SimpleGraph V) (x : V) :
    (∑ v, bit (G.Adj x v)) = (nb G x).card := by
  simpa only [bit, mem_nb] using
    (Finset.card_eq_sum_ite (Finset.subset_univ (nb G x))).symm

/-- An ordered edge `x,v` fails if `v` does not see an entire block through `x`. -/
private def failed (G : SimpleGraph V) (C : Finset (Finset V)) (x v : V) : Prop :=
  G.Adj x v ∧ ¬ ∃ B ∈ C, x ∈ B ∧ B ⊆ nb G v

private def wedge (G : SimpleGraph V) (C : Finset (Finset V)) (x v w : V) : Prop :=
  (v ≠ w ∧ co G v w ∉ C) ∧ x ∈ co G v w

private theorem badMass_as_wedges (G : SimpleGraph V) (C : Finset (Finset V)) :
    badMass G univ (fun v w ↦ co G v w ∉ C) = ∑ x, ∑ v, ∑ w, bit (wedge G C x v w) := by
  calc
    _ = ∑ v, ∑ w, ∑ x, bit (wedge G C x v w) := by
      unfold badMass
      refine sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ ?_
      by_cases h : v ≠ w ∧ co G v w ∉ C
      · rw [if_pos h]
        simpa only [wedge, and_iff_right h, bit, cd] using
          (Finset.card_eq_sum_ite (Finset.subset_univ (co G v w)))
      · simp [wedge, bit, h]
    _ = ∑ v, ∑ x, ∑ w, bit (wedge G C x v w) := sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := sum_comm

/-- Every other neighbor of the center yields an exceptional wedge. -/
private theorem failed_charge (G : SimpleGraph V) (C : Finset (Finset V)) {x v : V}
    (hf : failed G C x v) {t : ℕ} (hd : t < (nb G x).card) :
    t ≤ ∑ w, bit (wedge G C x v w) := by
  have hsub : (nb G x).erase v ⊆ univ.filter (wedge G C x v) := by
    intro w hw
    obtain ⟨hwv, hwx⟩ := Finset.mem_erase.mp hw
    have hxc : x ∈ co G v w := (mem_co ..).mpr ⟨hf.1.symm, ((mem_nb ..).mp hwx).symm⟩
    refine mem_filter.mpr ⟨mem_univ _, ⟨⟨hwv.symm, ?_⟩, hxc⟩⟩
    exact fun hc ↦ hf.2 ⟨co G v w, hc, hxc, Finset.inter_subset_left⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem ((mem_nb ..).mpr hf.1)] at hcard
  simpa only [bit, sum_boole, Nat.cast_id] using (show t ≤ (univ.filter (wedge G C x v)).card by omega)

private theorem failed_count_le (G : SimpleGraph V) (C : Finset (Finset V)) (t : ℕ) (ht : 0 < t) :
    (∑ x, ∑ v, bit (failed G C x v)) ≤ Fintype.card V * t +
      badMass G univ (fun v w ↦ co G v w ∉ C) / t := by
  let hiPart (x : V) : ℕ := if t < (nb G x).card then ∑ v, bit (failed G C x v) else 0
  have hlo (x : V) : (∑ v, bit (failed G C x v)) ≤ t + hiPart x := by
    by_cases hd : t < (nb G x).card
    · simp [hiPart, hd]
    · simp only [hiPart, hd, if_false, add_zero]
      calc
        _ ≤ ∑ v, bit (G.Adj x v) := sum_le_sum fun _ _ ↦ bit_mono (fun hf ↦ hf.1)
        _ = _ := sum_bit_adj G x
        _ ≤ t := le_of_not_gt hd
  have hhi : (∑ x, hiPart x) ≤ badMass G univ (fun v w ↦ co G v w ∉ C) / t := by
    rw [Nat.le_div_iff_mul_le ht, sum_mul, badMass_as_wedges]
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hd : t < (nb G x).card
    · simp only [hiPart, hd, if_true, sum_mul]
      refine sum_le_sum fun v _ ↦ ?_
      by_cases hf : failed G C x v
      · simpa only [bit, hf, if_true, one_mul] using failed_charge G C hf hd
      · simp [bit, hf]
    · simp [hiPart, hd]
  calc
    _ ≤ ∑ x, (t + hiPart x) := sum_le_sum fun x _ ↦ hlo x
    _ = Fintype.card V * t + ∑ x, hiPart x := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left hhi _

/-! ## Keeping only complete joins -/

private def rect (A B : Finset V) (f : V → V → ℕ) : ℕ := ∑ a ∈ A, ∑ b ∈ B, f a b

private theorem mass_as_rect (G : SimpleGraph V) :
    mass G = rect univ univ (fun x y ↦ bit (G.Adj x y)) := by
  simp only [mass, rect, sum_bit_adj]

omit [Fintype V] in
private theorem rect_single {A B : Finset V} (f : V → V → ℕ) {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) : f a b ≤ rect A B f :=
  (single_le_sum (f := f a) (fun _ _ ↦ Nat.zero_le _) hb).trans
    (single_le_sum (f := fun x ↦ ∑ y ∈ B, f x y) (fun _ _ ↦ Nat.zero_le _) ha)

omit [Fintype V] in
private theorem rect_bound (A B : Finset V) (f : V → V → ℕ) {k : ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ B, f a b ≤ k) : rect A B f ≤ (A.card * B.card) * k := by
  calc
    _ ≤ ∑ _a ∈ A, ∑ _b ∈ B, k := sum_le_sum fun a ha ↦ sum_le_sum (h a ha)
    _ = _ := by simp [Nat.mul_assoc]

private theorem rect_le_univ (A B : Finset V) (f : V → V → ℕ) :
    rect A B f ≤ rect univ univ f := by
  calc
    _ ≤ ∑ a ∈ A, ∑ b, f a b :=
      sum_le_sum fun _ _ ↦ sum_le_sum_of_subset (Finset.subset_univ B)
    _ ≤ _ := sum_le_sum_of_subset (Finset.subset_univ A)

omit [Fintype V] in
private theorem rect_partition (C : Finset (Finset V))
    (hdis : (C : Set (Finset V)).PairwiseDisjoint id) (f : V → V → ℕ) :
    rect (C.biUnion id) (C.biUnion id) f = ∑ A : ↥C, ∑ B : ↥C, rect A.val B.val f := by
  unfold rect
  calc
    _ = ∑ A ∈ C, ∑ x ∈ A, ∑ B ∈ C, ∑ y ∈ B, f x y := by simp_rw [sum_biUnion hdis, id_eq]
    _ = ∑ A ∈ C, ∑ B ∈ C, ∑ x ∈ A, ∑ y ∈ B, f x y := sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      rw [← sum_coe_sort C (fun A ↦ ∑ B ∈ C, ∑ x ∈ A, ∑ y ∈ B, f x y)]
      exact sum_congr rfl fun A _ ↦ (sum_coe_sort C (fun B ↦ ∑ x ∈ A.val, ∑ y ∈ B, f x y)).symm

/-- A nonfailing edge out of `x ∈ A` extends to every other point of `A`. -/
private theorem extend_at_block (G : SimpleGraph V) (C : Finset (Finset V))
    (hdis : (C : Set (Finset V)).PairwiseDisjoint id) {A : Finset V} (hA : A ∈ C)
    {x y : V} (hx : x ∈ A) (hxy : G.Adj x y) (hnf : ¬failed G C x y) :
    A ⊆ nb G y := by
  have hex : ∃ B ∈ C, x ∈ B ∧ B ⊆ nb G y := by
    by_contra hn
    exact hnf ⟨hxy, hn⟩
  obtain ⟨B,hB,hxB,hs⟩ := hex
  rwa [cluster_unique hdis hA hB hx hxB]

/-- Every nonempty block rectangle is either a complete join, or contains a
failure in at least one orientation. This also handles diagonal rectangles. -/
private theorem block_join_or_failed (G : SimpleGraph V) (C : Finset (Finset V))
    (hdis : (C : Set (Finset V)).PairwiseDisjoint id) (A B : ↥C)
    {x y : V} (hx : x ∈ A.val) (hy : y ∈ B.val) (hxy : G.Adj x y) :
    (clusterG G C).Adj A B ∨ (∃ a ∈ A.val, ∃ b ∈ B.val, failed G C a b) ∨
      (∃ b ∈ B.val, ∃ a ∈ A.val, failed G C b a) := by
  by_cases hf : ∃ a ∈ A.val, ∃ b ∈ B.val, failed G C a b
  · exact Or.inr (Or.inl hf)
  by_cases hf' : ∃ b ∈ B.val, ∃ a ∈ A.val, failed G C b a
  · exact Or.inr (Or.inr hf')
  have hsB := extend_at_block G C hdis B.property hy hxy.symm
    (fun h ↦ hf' ⟨y,hy,x,hx,h⟩)
  have hall (a) (ha : a ∈ A.val) (b) (hb : b ∈ B.val) : G.Adj a b := by
    have hxb := (mem_nb ..).mp (hsB hb)
    have hsA := extend_at_block G C hdis A.property hx hxb (fun h ↦ hf ⟨x,hx,b,hb,h⟩)
    exact ((mem_nb ..).mp (hsA ha)).symm
  refine Or.inl ⟨?_,hall⟩
  rintro rfl
  exact G.loopless.irrefl x (hall x hx x hx)

private theorem block_mass_le (G : SimpleGraph V) (C : Finset (Finset V)) (r : ℕ)
    (hsize : ∀ B ∈ C, B.card = r) (hdis : (C : Set (Finset V)).PairwiseDisjoint id)
    (A B : ↥C) :
    rect A.val B.val (fun x y ↦ bit (G.Adj x y)) ≤ r^2 *
      (bit ((clusterG G C).Adj A B) + rect A.val B.val (fun x y ↦ bit (failed G C x y)) +
        rect B.val A.val (fun x y ↦ bit (failed G C x y))) := by
  have hprod : r * r = A.val.card * B.val.card := by rw [hsize _ A.property, hsize _ B.property]
  rw [sq, hprod]
  apply rect_bound
  intro x hx y hy
  by_cases hxy : G.Adj x y
  · rw [show bit (G.Adj x y) = 1 by simp [bit,hxy]]
    rcases block_join_or_failed G C hdis A B hx hy hxy with h | ⟨a,ha,b,hb,hf⟩ | ⟨b,hb,a,ha,hf⟩
    · simp only [bit, h, if_true]
      omega
    · have h1 := rect_single (fun x y ↦ bit (failed G C x y)) ha hb
      rw [show bit (failed G C a b) = 1 by simp [bit,hf]] at h1
      omega
    · have h1 := rect_single (fun x y ↦ bit (failed G C x y)) hb ha
      rw [show bit (failed G C b a) = 1 by simp [bit,hf]] at h1
      omega
  · simp [bit,hxy]

private theorem mask_rect (U : Finset V) (f : V → V → ℕ) :
    (∑ x, ∑ y, if x ∈ U ∧ y ∈ U then f x y else 0) = rect U U f := by
  calc
    _ = ∑ x, if x ∈ U then ∑ y ∈ U, f x y else 0 := by
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ U <;> simp [hx]
    _ = _ := sum_ite_mem_eq _ _

/-- An uncovered endpoint is itself a failing center. -/
private theorem uncovered_mass_le (G : SimpleGraph V) (C : Finset (Finset V)) :
    mass G ≤ rect (C.biUnion id) (C.biUnion id) (fun x y ↦ bit (G.Adj x y)) +
      2 * rect univ univ (fun x y ↦ bit (failed G C x y)) := by
  let U := C.biUnion id
  let F (x y : V) := bit (failed G C x y)
  have hout {x y : V} (hx : x ∉ U) (hxy : G.Adj x y) : failed G C x y := by
    refine ⟨hxy, ?_⟩
    rintro ⟨A,hA,hxA,_⟩
    exact hx (mem_biUnion.mpr ⟨A,hA,hxA⟩)
  have hpt (x y : V) : bit (G.Adj x y) ≤
      (if x ∈ U ∧ y ∈ U then bit (G.Adj x y) else 0) + F x y + F y x := by
    by_cases hxy : G.Adj x y
    · by_cases hx : x ∈ U
      · by_cases hy : y ∈ U
        · simp [hx,hy,hxy,bit]; omega
        · simp [F, bit, hxy, hout hy hxy.symm, hy]
      · simp [F, bit, hxy, hout hx hxy, hx]
    · simp [hxy,bit]
  have hswap : (∑ x, ∑ y, F y x) = ∑ x, ∑ y, F x y := sum_comm
  calc
    mass G = ∑ x, ∑ y, bit (G.Adj x y) := mass_as_rect G
    _ ≤ ∑ x, ∑ y, ((if x ∈ U ∧ y ∈ U then bit (G.Adj x y) else 0) + F x y + F y x) :=
      sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ hpt _ _
    _ = _ := by simp only [sum_add_distrib, mask_rect, hswap, two_mul, add_assoc]; rfl

private theorem cluster_mass_of_failed (G : SimpleGraph V) (C : Finset (Finset V)) (r : ℕ)
    (hsize : ∀ B ∈ C, B.card = r) (hdis : (C : Set (Finset V)).PairwiseDisjoint id) :
    mass G ≤ r^2 * mass (clusterG G C) + (2*r^2+2) * (∑ x, ∑ y, bit (failed G C x y)) := by
  let U := C.biUnion id
  let F (x y : V) := bit (failed G C x y)
  let e (x y : V) := bit (G.Adj x y)
  let D := clusterG G C
  have hD : (∑ A : ↥C, ∑ B : ↥C, bit (D.Adj A B)) = mass D := (mass_as_rect D).symm
  have hF : (∑ A : ↥C, ∑ B : ↥C, rect A.val B.val F) = rect U U F :=
    (rect_partition C hdis F).symm
  have hF' : (∑ A : ↥C, ∑ B : ↥C, rect B.val A.val F) = rect U U F := sum_comm.trans hF
  have hU : rect U U e ≤ r^2 * (mass D + rect U U F + rect U U F) := by
    calc
      _ = ∑ A : ↥C, ∑ B : ↥C, rect A.val B.val e := rect_partition C hdis e
      _ ≤ ∑ A : ↥C, ∑ B : ↥C, r^2 * (bit (D.Adj A B) + rect A.val B.val F + rect B.val A.val F) :=
        sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ block_mass_le G C r hsize hdis _ _
      _ = _ := by simp only [← Finset.mul_sum, sum_add_distrib, hD, hF, hF']
  have hle := rect_le_univ U U F
  calc
    mass G ≤ rect U U e + 2 * rect univ univ F := uncovered_mass_le G C
    _ ≤ r^2 * (mass D + rect U U F + rect U U F) + 2 * rect univ univ F := Nat.add_le_add_right hU _
    _ ≤ r^2 * (mass D + rect univ univ F + rect univ univ F) + 2 * rect univ univ F := by gcongr
    _ = r^2 * mass D + (2*r^2+2) * rect univ univ F := by ring

/-- Finite reconstruction. Choose any positive integer degree threshold `t`.
The exceptional mass counts ordered wedges with distinct endpoints whose
actual common-neighbor list does not belong to `C`. No covering hypothesis
or maximum-degree bound is needed. -/
theorem cluster_reconstruction (G : SimpleGraph V) (C : Finset (Finset V)) (r t : ℕ)
    (_hr : 0 < r) (ht : 0 < t)
    (hsize : ∀ B ∈ C, B.card = r) (hdis : (C : Set (Finset V)).PairwiseDisjoint id) :
    (liftG (clusterG G C) r).IsContained G ∧ r * C.card ≤ Fintype.card V ∧
    mass G ≤ r^2 * mass (clusterG G C) + (2*r^2+2) *
      (Fintype.card V * t + badMass G univ (fun v w ↦ co G v w ∉ C) / t) := by
  refine ⟨cluster_lift_contained G C r hsize hdis, cluster_order_le G C r hsize hdis, ?_⟩
  exact (cluster_mass_of_failed G C r hsize hdis).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (failed_count_le G C t ht)) _)

end
end Inv713
