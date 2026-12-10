import Submission.WallDense
noncomputable section
namespace WallPrep
open WallStrands WallCuts WallCircles WallScene WallTrace Finset
attribute [local instance low] Classical.propDecidable
structure Drawing (μ : Type*) where
  A : Finset Pt
  V : Finset Pt
  E : Finset μ
  a : μ → Pt
  b : μ → Pt
  w : μ → Pt
  q : μ → Pt
  sites : ∀ e ∈ E, a e ∈ A ∧ b e ∈ V ∧ w e ∈ V
  proper : ∀ e ∈ E, a e ≠ b e ∧ a e ≠ w e ∧ b e ≠ w e
  bars : ∀ e ∈ E, On (a e) (q e) ∧ On (b e) (q e) ∧ On (w e) (q e)
  inj : Set.InjOn q E
namespace Drawing
variable {μ : Type*} (Y : Drawing μ)
structure Slice (c : Chart) (D : ℕ) where
  S : Scene c D
  inp : Input S μ
  V_eq : inp.V = Y.V
  E_sub : inp.E ⊆ Y.E
  anchor : ∀ e ∈ inp.E, c.γ (inp.t e) = Y.a e
  b_eq : inp.b = Y.b
  w_eq : inp.w = Y.w
  q_eq : inp.q = Y.q
  T_cap : inp.T.card ≤ Y.A.card
  T_maps : ∀ t ∈ inp.T, t ∈ c.I ∧ c.γ t ∈ Y.A
def cap (D : ℕ) := D*chartBound D
private def hits (c : Chart) (z : Pt) : Prop := c.Covers z.1 z.2
private def param (c : Chart) (z : Pt) : ℝ := if h : hits c z then h.choose else 0
private theorem param_spec {c : Chart} {z : Pt} (h : hits c z) : param c z ∈ c.I ∧ c.γ (param c z) = z := by
  simpa only [param,dif_pos h] using h.choose_spec
private def buildSlice {c : Chart} {D : ℕ} (S : Scene c D) : Y.Slice c D := by
  let L := Y.A.filter (hits c)
  let H := Y.E.filter (fun e => hits c (Y.a e) ∧ Y.q e ∉ S.excl.bad ∧ NotPole (Y.a e) (Y.q e))
  let C : Input S μ := {
    V := Y.V, T := L.image (param c), E := H, t := param c ∘ Y.a, b := Y.b, w := Y.w, q := Y.q
    at_sample := fun e he => mem_image_of_mem _ (mem_filter.mpr
      ⟨(Y.sites e (mem_filter.mp he).1).1,(mem_filter.mp he).2.1⟩)
    in_chart := fun e he => (param_spec (mem_filter.mp he).2.1).1
    sites := fun e he => (Y.sites e (mem_filter.mp he).1).2
    proper := fun e he => (param_spec (mem_filter.mp he).2.1).2 ▸ Y.proper e (mem_filter.mp he).1
    bars := fun e he => (param_spec (mem_filter.mp he).2.1).2 ▸ Y.bars e (mem_filter.mp he).1
    good := fun e he => (param_spec (mem_filter.mp he).2.1).2 ▸ (mem_filter.mp he).2.2
    inj := Y.inj.mono (filter_subset ..) }
  refine ⟨S,C,rfl,filter_subset ..,fun e he => (param_spec (mem_filter.mp he).2.1).2,
    rfl,rfl,rfl,card_image_le.trans (card_filter_le ..), ?_⟩
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨hz,hh⟩ := mem_filter.mp hz
  exact ⟨(param_spec hh).1, by rwa [(param_spec hh).2]⟩
theorem sweep_cover (p : Poly) {D : ℕ} (hp : p ≠ 0) (hD : p.totalDegree ≤ D)
    (hw : ∀e∈Y.E, WallCuts.read p (Y.a e) = 0) : ∃ C : Finset Chart, C.card ≤ cap D ∧
    ∃ L : (i : C) → Y.Slice i.1 D, Y.E.card ≤ Y.A.card + C.card + ∑ i, (L i).inp.E.card := by
  obtain ⟨C,hC,hdata,hcov⟩ := polynomial_sweep p hp hD
  let S (i : C) := (hdata i.1 i.2).2.some
  let L (i : C) := Y.buildSlice (S i)
  let pole := Y.E.filter (fun e => ¬NotPole (Y.a e) (Y.q e))
  let excl := univ.biUnion (fun i : C => (S i).excl.bad)
  let bad := Y.E.filter (fun e => Y.q e ∈ excl)
  have hPole : pole.card ≤ Y.A.card := by
    refine card_le_card_of_injOn Y.a (fun e he => (Y.sites e (mem_filter.mp he).1).1) ?_
    intro e he f hf h
    obtain ⟨he,hep⟩ := mem_filter.mp he; obtain ⟨hf,hfp⟩ := mem_filter.mp hf
    apply Y.inj he hf
    rw [center_of_pole (Y.bars e he).1 hep, h, ←center_of_pole (Y.bars f hf).1 hfp]
  have hBad : bad.card ≤ C.card := calc
    bad.card ≤ excl.card := card_le_card_of_injOn Y.q (fun _ he => (mem_filter.mp he).2) (Y.inj.mono (filter_subset ..))
    _ ≤ univ.card * 1 := card_biUnion_le_card_mul _ _ _ (fun i _ => (S i).excl.card_bad)
    _ = _ := by simp
  let all := univ.biUnion (fun i : C => (L i).inp.E)
  have hsub : Y.E ⊆ pole ∪ bad ∪ all := by
    intro e he
    by_cases het : NotPole (Y.a e) (Y.q e)
    · by_cases heb : Y.q e ∈ excl
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,heb⟩))
      · obtain ⟨g,hg,hh⟩ := hcov (Y.a e).1 (Y.a e).2 (hw e he)
        let i : C := ⟨g,hg⟩
        have hng : Y.q e ∉ (S i).excl.bad := fun h => heb (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
        exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨he,hh,hng,het⟩⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,het⟩))
  refine ⟨C,hC,L, (card_le_card hsub).trans ((card_union_le ..).trans ?_)⟩
  exact Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add hPole hBad)) (card_biUnion_le ..)
theorem small_or_sweep (p : Poly) {D : ℕ} (hp : p ≠ 0) (hD : p.totalDegree ≤ D)
    (hw : ∀ e ∈ Y.E, WallCuts.read p (Y.a e) = 0) : Y.E.card ≤ Y.A.card + cap D ∨
    ∃ (c : Chart) (L : Y.Slice c D), Y.E.card ≤ Y.A.card + cap D + cap D * L.inp.E.card := by
  obtain ⟨C,hC,L,h⟩ := Y.sweep_cover p hp hD hw
  rcases isEmpty_or_nonempty C with hem | hne
  · exact Or.inl (by simpa using h.trans (Nat.add_le_add_right (Nat.add_le_add_left hC _) _))
  · obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i : C => (L i).inp.E.card) univ_nonempty
    refine Or.inr ⟨i.1,L i,h.trans (Nat.add_le_add (Nat.add_le_add_left hC _) ?_)⟩
    exact ((sum_le_card_nsmul _ _ _ hi).trans_eq (by simp)).trans
      (Nat.mul_le_mul_right _ hC)
end Drawing
end WallPrep
