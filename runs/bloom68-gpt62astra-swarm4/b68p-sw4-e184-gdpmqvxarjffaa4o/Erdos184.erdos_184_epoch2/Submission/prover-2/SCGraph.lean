import Submission.SCDefs

/-! # Reducing a covered graph to even rows -/

namespace EG.SC

variable {V : Type*} [DecidableEq V]

/-- A matching on each row accounts for every edge in its star exactly once.
Edges from different rows cannot coincide, since only their column ends lie in `Y`. -/
theorem inventory_leg_edges (R Y : Finset V) (U : V → Finset V) (M : V → Finset (Sym2 V))
    (hRY : Disjoint R Y) (hU : ∀ r ∈ R, U r ⊆ Y) (hm : ∀ r ∈ R, On (U r) (M r)) :
    (inventory R M).biUnion legs = R.biUnion (fun r ↦ star r (U r)) ∧
      (inventory R M : Set (V × Sym2 V)).PairwiseDisjoint legs := by
  constructor
  · rw [inventory, Finset.biUnion_biUnion]
    refine Finset.biUnion_congr rfl fun r hr ↦ ?_
    simp only [Finset.image_biUnion, legs, star, ← (hm r hr).cover, Finset.biUnion_image]
  · rintro ⟨r, p⟩ ha ⟨r', q⟩ hb hne
    obtain ⟨hr, hp⟩ := mem_inventory.mp ha
    obtain ⟨hr', hq⟩ := mem_inventory.mp hb
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp he'
    change s(r', y) = s(r, x) at heq
    rcases Sym2.eq_iff.mp heq with ⟨hrow, hcol⟩ | ⟨hswap, _⟩
    · subst r'
      subst y
      have hpq : p ≠ q := by rintro rfl; exact hne rfl
      exact Finset.disjoint_left.mp ((hm r hr).separate hp hq hpq) hx hy
    · have hxU : x ∈ U r := by
        rw [← (hm r hr).cover]
        exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
      exact Finset.disjoint_left.mp hRY hr' (hswap ▸ hU r hr hxU)

/-- Discard a row of size at most three. In every larger row keep the largest
possible even size, losing at most one entry. -/
private theorem trim_row (S : Finset V) :
    ∃ T ⊆ S, (S \ T).card ≤ 3 ∧ (T.Nonempty → 4 ≤ T.card ∧ Even T.card) := by
  by_cases h : 4 ≤ S.card
  · obtain ⟨T, hsub, hcard⟩ := Finset.exists_subset_card_eq (s := S) (n := 2 * (S.card / 2)) (by omega)
    refine ⟨T, hsub, ?_, fun _ ↦ ?_⟩
    · rw [Finset.card_sdiff_of_subset hsub, hcard]
      omega
    · rw [hcard]
      exact ⟨by omega, ⟨S.card / 2, two_mul _⟩⟩
  · exact ⟨∅, Finset.empty_subset _, by simpa using (show S.card ≤ 3 by omega), by simp⟩

/-- Extract even stars from a graph with vertex cover `Y`. The unused edges
are charged either to a row (at most three per row) or to a pair in `Y × Y`.
No simplicity assumption is needed: any loop must lie inside the cover. -/
theorem even_rows (E : Finset (Sym2 V)) (Y : Finset V)
    (hcov : ∀ e ∈ E, ∃ y ∈ Y, y ∈ e) :
    ∃ R : Finset V, ∃ U : V → Finset V, Disjoint R Y ∧ R.card ≤ (verts E).card ∧
      (∀ r ∈ R, U r ⊆ Y ∧ 4 ≤ (U r).card ∧ Even (U r).card) ∧
      cost E ≤ cost (R.biUnion (fun r ↦ star r (U r))) + 3 * (verts E).card + Y.card ^ 2 := by
  classical
  let X := verts E \ Y
  let N (r : V) := Y.filter (fun y ↦ s(r,y) ∈ E)
  choose U hsub hsmall hlarge using fun r : V ↦ trim_row (N r)
  let R := X.filter (fun r ↦ (U r).Nonempty)
  let F := R.biUnion (fun r ↦ star r (U r))
  let B := X.biUnion (fun r ↦ star r (N r \ U r))
  let K := (Y ×ˢ Y).image (fun a : V × V ↦ s(a.1,a.2))
  have hRX : R ⊆ X := Finset.filter_subset _ _
  have hX : X ⊆ verts E := Finset.sdiff_subset
  refine ⟨R, U, Finset.sdiff_disjoint.mono_left hRX, Finset.card_le_card (hRX.trans hX), ?_, ?_⟩
  · intro r hr
    exact ⟨(hsub r).trans (Finset.filter_subset _ _), hlarge r (Finset.mem_filter.mp hr).2⟩
  · have hFE : F ⊆ E := by
      intro e he
      obtain ⟨r, _, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp (hsub r hy)).2
    have hrest : E \ F ⊆ B ∪ K := by
      intro e he
      obtain ⟨heE, heF⟩ := Finset.mem_sdiff.mp he
      obtain ⟨y, hy, hye⟩ := hcov e heE
      obtain ⟨r, her⟩ := Sym2.mem_iff_exists.mp hye
      rw [Sym2.eq_swap (a := y) (b := r)] at her
      subst e
      by_cases hrY : r ∈ Y
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(r,y), Finset.mem_product.mpr ⟨hrY, hy⟩, rfl⟩)
      · have hrX : r ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
            ⟨s(r,y), heE, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left r y)⟩, hrY⟩
        have hyN : y ∈ N r := Finset.mem_filter.mpr ⟨hy, heE⟩
        have hyU : y ∉ U r := fun h ↦ heF (Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_filter.mpr ⟨hrX, ⟨y, h⟩⟩, Finset.mem_image.mpr ⟨y, h, rfl⟩⟩)
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, hrX,
          Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyN, hyU⟩, rfl⟩⟩)
    have hB : B.card ≤ 3 * (verts E).card := calc
      B.card ≤ X.card * 3 := Finset.card_biUnion_le_card_mul X _ 3 fun r _ ↦
        Finset.card_image_le.trans (hsmall r)
      _ ≤ (verts E).card * 3 := Nat.mul_le_mul_right _ (Finset.card_le_card hX)
      _ = _ := Nat.mul_comm _ _
    have hK : K.card ≤ Y.card ^ 2 := calc
      K.card ≤ (Y ×ˢ Y).card := Finset.card_image_le
      _ = _ := by rw [Finset.card_product, pow_two]
    have herr : (E \ F).card ≤ 3 * (verts E).card + Y.card ^ 2 :=
      (Finset.card_le_card hrest).trans ((Finset.card_union_le B K).trans (Nat.add_le_add hB hK))
    calc
      cost E = cost (F ∪ (E \ F)) := congrArg cost (Finset.union_sdiff_of_subset hFE).symm
      _ ≤ cost F + cost (E \ F) := cost_union_le Finset.disjoint_sdiff
      _ ≤ cost F + (3 * (verts E).card + Y.card ^ 2) :=
        Nat.add_le_add_left ((cost_le_card _).trans herr) _
      _ = _ := (Nat.add_assoc _ _ _).symm

end EG.SC
