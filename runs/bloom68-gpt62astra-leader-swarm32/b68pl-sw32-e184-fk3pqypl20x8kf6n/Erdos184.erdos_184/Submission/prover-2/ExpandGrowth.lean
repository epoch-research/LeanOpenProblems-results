import FormalConjecturesUtil

/-! # Growing an edge expander by adjoining vertices with many neighbors in the core.
In a nested growth process, each expanded core has strong internal cuts, while any vertex
outside the next core has small degree into the preceding one. -/

open SimpleGraph Finset
namespace Erdos184.Growth
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The cut expansion inequality on the induced graph on `C`. -/
def CutExpands (C : Finset V) (s : ℕ) : Prop :=
  ∀ A ⊆ C, s * min A.card (C \ A).card ≤ (G.interedges A (C \ A)).card

lemma CutExpands.cut {s} {C A B : Finset V} (h : CutExpands G C s) (hd : Disjoint A B)
    (hu : A ∪ B = C) : s * min A.card B.card ≤ (G.interedges A B).card := by
  subst C
  simpa [Finset.union_sdiff_cancel_left hd] using h A Finset.subset_union_left

lemma interedges_rows (A B : Finset V) :
    (G.interedges A B).card = ∑ x ∈ A, (B.filter (G.Adj x)).card := by
  classical
  change (Rel.interedges G.Adj A B).card = _
  rw [Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · simp
  · intro x hx y hy hne
    refine Finset.disjoint_left.mpr ?_
    rintro _ hp hq
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b', _, hb⟩ := Finset.mem_map.mp hq
    exact hne (congrArg Prod.fst hb).symm

/-- Growing a strongly expanding induced graph. Every new vertex has ≥`t` neighbors in
the original core, so the old expansion survives with loss at most a `2N/t` factor. -/
theorem cutExpands_of_attach [Fintype V] {C T : Finset V} (hCT : C ⊆ T) {s t r : ℕ}
    (h : CutExpands G C s)
    (hnew : ∀ p ∈ T \ C, t ≤ (C.filter (G.Adj p)).card)
    (hrs : r ≤ s) (hrt : 2 * r ≤ t)
    (hscale : 2 * (r * Fintype.card V) ≤ s * t) : CutExpands G T r := by
  classical
  -- By symmetry of the cut, take the side `X` containing fewer of the old core vertices.
  have step (X Y : Finset V) (hdisj : Disjoint X Y) (hXY : X ∪ Y = T)
      (hord : (X ∩ C).card ≤ (Y ∩ C).card) :
      r * min X.card Y.card ≤ (G.interedges X Y).card := by
    let A := X ∩ C
    let B := Y ∩ C
    have hd : Disjoint A B := hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hu : A ∪ B = C := by
      rw [show A = _ from rfl, show B = _ from rfl, ← Finset.union_inter_distrib_right, hXY,
          Finset.inter_eq_right.mpr hCT]
    have hAB : s * A.card ≤ (G.interedges A B).card := by
      simpa only [min_eq_left (show A.card ≤ B.card from hord)] using h.cut G hd hu
    have hmono := Finset.card_mono <| G.interedges_mono (show A ⊆ X by exact Finset.inter_subset_left)
      (show B ⊆ Y by exact Finset.inter_subset_left)
    by_cases hlarge : t ≤ 2 * A.card
    · have hh := Nat.mul_le_mul_left s hlarge
      rw [Nat.mul_left_comm s 2] at hh
      have hmin := Nat.mul_le_mul_left r ((min_le_left X.card Y.card).trans X.card_le_univ)
      omega
    · let N := X \ C
      have hdecomp : A.card + N.card = X.card := Finset.card_inter_add_card_sdiff ..
      have hn (p) (hp : p ∈ N) : r ≤ (B.filter (G.Adj p)).card := by
        have hmask : p ∈ T \ C := Finset.mem_sdiff.mpr ⟨hXY ▸ Finset.mem_union_left Y
             (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
        have ht := hnew p hmask
        have hrow : (C.filter (G.Adj p)).card ≤ (A.filter (G.Adj p)).card + (B.filter (G.Adj p)).card := by
          rw [← hu, Finset.filter_union]; exact Finset.card_union_le ..
        have haa := Finset.card_filter_le A (G.Adj p)
        omega
      have hncard : r * N.card ≤ (G.interedges N B).card := by
        rw [interedges_rows]
        simpa [mul_comm] using Finset.sum_le_sum hn
      have hdN : Disjoint A N := Finset.disjoint_left.mpr (fun z hz hno ↦
          (Finset.mem_sdiff.mp hno).2 (Finset.mem_inter.mp hz).2)
      have hparts : (G.interedges A B).card + (G.interedges N B).card ≤ (G.interedges X Y).card := by
        rw [← Finset.card_union_of_disjoint (G.interedges_disjoint_left hdN _)]
        exact Finset.card_mono <| Finset.union_subset
          (G.interedges_mono Finset.inter_subset_left Finset.inter_subset_left)
          (G.interedges_mono Finset.sdiff_subset Finset.inter_subset_left)
      calc
        r * min X.card Y.card ≤ r * X.card := Nat.mul_le_mul_left _ (min_le_left ..)
        _ = r * A.card + r * N.card := by rw [← hdecomp, Nat.mul_add]
        _ ≤ _ := (Nat.add_le_add ((Nat.mul_le_mul_right _ hrs).trans hAB) hncard).trans hparts
  intro X hX
  let Y := T \ X
  have hd : Disjoint X Y := disjoint_sdiff_self_right
  have hu : X ∪ Y = T := Finset.union_sdiff_of_subset hX
  rcases le_total (X ∩ C).card (Y ∩ C).card with hx | hy
  · exact step X Y hd hu hx
  · let : Std.Symm G.Adj := ⟨fun _ _ h ↦ h.symm⟩
    change r * min X.card Y.card ≤ (G.interedges X Y).card
    rw [min_comm X.card Y.card, show (G.interedges X Y).card = (G.interedges Y X).card from
      Rel.card_interedges_comm X Y]
    exact step Y X hd.symm ((Finset.union_comm ..).trans hu) hy

/-- Enlarge the core by all exterior vertices that have at least `t` neighbors into it. -/
def attach [Fintype V] (t : ℕ) (C : Finset V) : Finset V :=
  C ∪ univ.filter fun x ↦ t ≤ (C.filter (G.Adj x)).card

lemma subset_attach [Fintype V] (t) (C : Finset V) : C ⊆ attach G t C :=
  Finset.subset_union_left

lemma outside_attach [Fintype V] {t} {C : Finset V} {x : V} (hx : x ∉ attach G t C) :
    (C.filter (G.Adj x)).card < t := by
  simpa [attach] using (show x ∉ univ.filter fun x ↦ t ≤ (C.filter (G.Adj x)).card from
    fun h ↦ hx (Finset.mem_union_right C h))

lemma CutExpands.attach [Fintype V] {C : Finset V} {s t r : ℕ} (h : CutExpands G C s)
    (hrs : r ≤ s) (hrt : 2 * r ≤ t) (hscale : 2 * (r * Fintype.card V) ≤ s * t) :
    CutExpands G (attach G t C) r := by
  apply cutExpands_of_attach G (subset_attach ..) h _ hrs hrt hscale
  intro p hp
  obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hp
  exact (Finset.mem_filter.mp ((Finset.mem_union.mp hi).resolve_left hn)).2

/-- The increasing sequence of cores at successive neighbor-count thresholds. -/
def grow [Fintype V] (C : Finset V) (t : ℕ → ℕ) : ℕ → Finset V
  | 0 => C
  | i+1 => attach G (t i) (grow C t i)

lemma grow_monotone [Fintype V] (C : Finset V) (t : ℕ → ℕ) : Monotone (grow G C t) :=
  monotone_nat_of_le_succ fun _ ↦ subset_attach ..

/-- A bounded multiplicative plateau of the growing expander family. `P` is the grey region:
it is disjoint from `C` and small relative to `C`, and all other exterior vertices have few
neighbors in `C`. The expansion denominator and degree thresholds can be supplied separately. -/
theorem expander_plateau [Fintype V] (C₀ : Finset V) (s t : ℕ → ℕ) (M J : ℕ)
    (hseed : CutExpands G C₀ (s 0)) (hfull : Fintype.card V < M ^ J * C₀.card)
    (hstep : ∀ i < J, s (i+1) ≤ s i ∧ 2*s (i+1) ≤ t i ∧
      2*(s (i+1)*Fintype.card V) ≤ s i * t i) :
    ∃ i < J, ∃ (C P : Finset V), C₀ ⊆ C ∧ Disjoint C P ∧ P.card ≤ M*C.card ∧
      CutExpands G C (s i) ∧ ∀ x ∉ C ∪ P, (C.filter (G.Adj x)).card < t i := by
  let H := grow G C₀ t
  have hH (i) (hi : i ≤ J) : CutExpands G (H i) (s i) := by
    induction i with
    | zero => exact hseed
    | succ i ih =>
      obtain ⟨h₁,h₂,h₃⟩ := hstep i hi
      exact (ih (Nat.le_of_succ_le hi)).attach G h₁ h₂ h₃
  have hplat : ∃ i < J, (H (i+1)).card ≤ M*(H i).card := by
    by_contra! hn
    have hbound (i) (hi : i ≤ J) : M^i * C₀.card ≤ (H i).card := by
      induction i with
      | zero => simp [H, grow]
      | succ i ih =>
        rw [pow_succ', Nat.mul_assoc]
        exact (Nat.mul_le_mul_left M (ih (Nat.le_of_succ_le hi))).trans (hn i hi).le
    exact hfull.not_ge ((hbound J le_rfl).trans (Finset.card_le_univ _))
  obtain ⟨i, hi, hcard⟩ := hplat
  refine ⟨i, hi, H i, H (i+1) \ H i, grow_monotone G C₀ t (Nat.zero_le i),
    disjoint_sdiff_self_right, (Finset.card_mono Finset.sdiff_subset).trans hcard,
    hH i hi.le, ?_⟩
  rw [Finset.union_sdiff_of_subset (show H i ⊆ H (i+1) from subset_attach ..)]
  exact fun _ hx ↦ outside_attach G hx

end Erdos184.Growth
