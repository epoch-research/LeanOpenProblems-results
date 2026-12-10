import Submission.Interfaces

/-! # From almost-regular graphs to an unrestricted edge bound

We count ordered edges on vertex subsets of the original graph. In a smallest
counterexample, the edges at the high-degree vertices can be estimated by
partitioning all vertices into small, nearly equal parts. After deleting the
high-degree vertices we maximize a linear penalty functional to prune the
low-degree vertices as well.
-/

namespace E571
noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace Regular
variable {W : Type} (G : SimpleGraph W)

/-- Degree into `t`, with the vertex still in the original vertex type. -/
def degIn (t : Finset W) (x : W) : ℕ := (t.filter (G.Adj x)).card

/-- Number of ordered edges from `s` to `t`. -/
def mass (s t : Finset W) : ℝ := (G.interedges s t).card

theorem mass_rows (s t : Finset W) : mass G s t = ∑ x ∈ s, (degIn G t x : ℝ) := by
  unfold mass degIn
  norm_cast
  simp only [interedges_def, card_eq_sum_ones, sum_filter, sum_product]

theorem mass_comm (s t : Finset W) : mass G s t = mass G t s := by
  have := G.symm
  exact congrArg ((↑) : ℕ → ℝ) (Rel.card_interedges_comm (r := G.Adj) s t)

theorem mass_mono {s s' t t' : Finset W} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' := Nat.cast_le.mpr (card_le_card (G.interedges_mono hs ht))

theorem mass_le_mul (s t : Finset W) : mass G s t ≤ s.card * (t.card : ℝ) := by
  unfold mass
  exact_mod_cast G.card_interedges_le_mul s t

theorem degIn_mono {s t : Finset W} (hst : s ⊆ t) (x : W) : degIn G s x ≤ degIn G t x :=
  card_le_card (filter_subset_filter _ hst)

theorem mass_sdiff_add {s b : Finset W} (hb : b ⊆ s) (t : Finset W) :
    mass G (s \ b) t + mass G b t = mass G s t := by
  simp only [mass_rows]; exact sum_sdiff hb

/-- Removing vertices costs at most twice the sum of their degrees (ordered edges). -/
theorem mass_remove {s b : Finset W} (hb : b ⊆ s) :
    mass G s s ≤ mass G (s \ b) (s \ b) + 2 * mass G b s := by
  have h₁ := mass_sdiff_add G hb s
  have h₂ := mass_sdiff_add G hb (s \ b)
  rw [mass_comm G s (s \ b)] at h₂
  have h₃ := mass_mono G (Subset.refl b) (sdiff_subset : s \ b ⊆ s)
  linarith

theorem mass_erase (s : Finset W) {x : W} (hx : x ∈ s) :
    mass G s s ≤ mass G (s.erase x) (s.erase x) + 2 * (degIn G s x : ℝ) := by
  have h := mass_remove G (singleton_subset_iff.mpr hx)
  simpa only [sdiff_singleton_eq_erase, mass_rows G {x} s, sum_singleton] using h

theorem mass_partition (b : Finset W) {s : Finset W} (Q : Finpartition s) :
    mass G b s = ∑ t ∈ Q.parts, mass G b t := by
  unfold mass SimpleGraph.interedges
  exact_mod_cast Rel.card_interedges_finpartition_right G.Adj b Q

theorem degIn_eq_degree (t : Finset W) (x : t) [Fintype ((G.induce (t : Set W)).neighborSet x)] :
    degIn G t x = (G.induce (t : Set W)).degree x := by
  symm
  unfold SimpleGraph.degree degIn
  apply card_bij (fun (y : t) _ => (y : W))
  · intro y hy
    exact mem_filter.mpr ⟨y.property, ((G.induce (t : Set W)).mem_neighborFinset x y).mp hy⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro y hy
    obtain ⟨hyt,hxy⟩ := mem_filter.mp hy
    exact ⟨⟨y,hyt⟩, (mem_neighborFinset _ _ _).mpr hxy, rfl⟩

theorem mass_univ [Fintype W] : mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  rw [mass_rows]
  have hd (x : W) : degIn G univ x = G.degree x := by
    have he : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
    rw [degIn, he, card_neighborFinset_eq_degree]
  simp only [hd]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The scale depends only on the excess exponent. -/
theorem exists_scale {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, 3 < L ∧ 4 * (3 : ℝ)^(1+η) ≤ (L : ℝ)^η := by
  have h := ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 * (3 : ℝ)^(1+η))
  exact ((Filter.eventually_gt_atTop (3 : ℕ)).and h).exists

theorem scale_estimate {L n η : ℝ} (hL : 0 < L) (hn : 0 ≤ n)
    (hscale : 4 * (3 : ℝ)^(1+η) ≤ L^η) :
    L * (3*n/L)^(1+η) ≤ n^(1+η) / 4 := by
  have hpow := Real.rpow_pos_of_pos hL η
  calc
    _ = (3^(1+η) / L^η) * n^(1+η) := by
      rw [Real.div_rpow (by positivity) hL.le, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hn,
        Real.rpow_add hL 1 η, Real.rpow_one]
      field_simp
    _ ≤ (1 / 4 : ℝ) * n^(1+η) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn _)
      apply (div_le_iff₀ hpow).mpr
      linarith
    _ = _ := by ring

/-- In a smallest counterexample, the ordered edges with one end in a set of
at most `n/L` vertices are controlled: pair that set with each part of an
equipartition. Each union is a proper subset to which the edge bound applies. -/
theorem mass_small_left {s b : Finset W} {L : ℕ} {C η : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hL : 3 < L) (hn : L ≤ s.card)
    (hscale : 4 * (3 : ℝ)^(1+η) ≤ (L : ℝ)^η)
    (hb : b ⊆ s) (hbc : (b.card : ℝ) ≤ s.card / (L : ℝ))
    (ih : ∀ t ⊂ s, mass G t t ≤ C*(t.card : ℝ)^(1+η)) :
    mass G b s ≤ C*(s.card : ℝ)^(1+η) / 4 := by
  have hL' : (3 : ℝ) < L := by exact_mod_cast hL
  have hL₀ : 0 < (L : ℝ) := by linarith
  have hn' : (L : ℝ) ≤ s.card := by exact_mod_cast hn
  have hn₀ : 0 < (s.card : ℝ) := hL₀.trans_le hn'
  obtain ⟨Q, hQ, hQc⟩ := Finpartition.exists_equipartition_card_eq s (by omega : L ≠ 0) hn
  have hu (t : Finset W) (ht : t ∈ Q.parts) :
      ((b ∪ t).card : ℝ) ≤ 3*(s.card : ℝ)/L := by
    have hp := hQ.card_part_le_average_add_one ht
    rw [hQc] at hp
    have hp' : (t.card : ℝ) ≤ (↑(s.card / L) : ℝ) + 1 := by exact_mod_cast hp
    have havg : (1 : ℝ) ≤ s.card / (L : ℝ) := (le_div_iff₀ hL₀).mpr (by simpa using hn')
    have hdiv := Nat.cast_div_le (α := ℝ) (m := s.card) (n := L)
    have hun : ((b ∪ t).card : ℝ) ≤ b.card + (t.card : ℝ) := by exact_mod_cast card_union_le b t
    rw [mul_div_assoc]
    linarith only [hun, hbc, hp', hdiv, havg]
  have hlt : 3*(s.card : ℝ)/L < s.card := by
    apply (div_lt_iff₀ hL₀).mpr
    nlinarith only [mul_lt_mul_of_pos_right hL' hn₀]
  have hm (t : Finset W) (ht : t ∈ Q.parts) :
      mass G b t ≤ C * (3*(s.card : ℝ)/L)^(1+η) := by
    have hcard := (hu t ht).trans_lt hlt
    have hne : b ∪ t ≠ s := fun h => by rw [h] at hcard; exact hcard.false
    calc
      _ ≤ mass G (b ∪ t) (b ∪ t) := mass_mono G subset_union_left subset_union_right
      _ ≤ _ := ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨union_subset hb (Q.subset ht), hne⟩)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hu t ht) (by linarith)) hC
  calc
    _ = ∑ t ∈ Q.parts, mass G b t := mass_partition G b Q
    _ ≤ ∑ _t ∈ Q.parts, C * (3*(s.card : ℝ)/L)^(1+η) := sum_le_sum hm
    _ = C * ((L : ℝ) * (3*(s.card : ℝ)/L)^(1+η)) := by simp [hQc]; ring
    _ ≤ C * ((s.card : ℝ)^(1+η)/4) :=
      mul_le_mul_of_nonneg_left (scale_estimate hL₀ (Nat.cast_nonneg _) hscale) hC
    _ = _ := by ring

/-- Delete vertices whose degree exceeds `L` times the average. The size bound
on that exceptional set makes `mass_small_left` applicable. -/
theorem delete_high {s : Finset W} {L : ℕ} {C η : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hL : 3 < L) (hn : L ≤ s.card)
    (hscale : 4 * (3 : ℝ)^(1+η) ≤ (L : ℝ)^η)
    (ih : ∀ t ⊂ s, mass G t t ≤ C*(t.card : ℝ)^(1+η))
    (hm : C*(s.card : ℝ)^(1+η) < mass G s s) :
    ∃ g ⊆ s, mass G s s / 2 ≤ mass G g g ∧
      ∀ x ∈ g, (degIn G s x : ℝ) ≤ L * (mass G s s / s.card) := by
  let a := mass G s s / s.card
  have hn₀ : 0 < (s.card : ℝ) := by exact_mod_cast (show 0 < s.card by omega)
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hm₀ : 0 < mass G s s := (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_lt hm
  have ha : 0 < a := div_pos hm₀ hn₀
  have hprod : a * s.card = mass G s s := div_mul_cancel₀ _ hn₀.ne'
  let b := s.filter fun x => L * a < (degIn G s x : ℝ)
  have hb : b ⊆ s := filter_subset _ _
  have hbc : (b.card : ℝ) ≤ s.card / (L : ℝ) := by
    apply (le_div_iff₀ hL₀).mpr
    apply (mul_le_mul_iff_left₀ ha).mp
    calc
      _ = ∑ _x ∈ b, L * a := by simp; ring
      _ ≤ mass G b s := by
        rw [mass_rows]; exact sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ ≤ mass G s s := mass_mono G hb (Subset.refl _)
      _ = _ := by rw [← hprod]; ring
  have hsmall := mass_small_left G hη hC hL hn hscale hb hbc ih
  refine ⟨s \ b, sdiff_subset, ?_, ?_⟩
  · linarith only [mass_remove G hb, hsmall, hm]
  · intro x hx
    exact not_lt.mp fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)

/-- A positive maximum of `mass(t,t) - v*|t|` is attained on a nonempty
subset. Deleting any one vertex from a maximizer proves the minimum degree
bound, with no need to follow the sequence of deletions. -/
theorem prune {g : Finset W} {v : ℝ} (h : v * g.card < mass G g g) :
    ∃ t ⊆ g, t.Nonempty ∧ ∀ x ∈ t, v ≤ 2 * (degIn G t x : ℝ) := by
  let f (t : Finset W) := mass G t t - v * t.card
  obtain ⟨t,ht,htmax⟩ := g.powerset.exists_max_image f (powerset_nonempty _)
  have htg := mem_powerset.mp ht
  have hpos : 0 < f t := (sub_pos.mpr h).trans_le (htmax g (mem_powerset.mpr (Subset.refl g)))
  refine ⟨t, htg, ?_, ?_⟩
  · apply nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [f, mass_rows] at hpos
  · intro x hx
    have herase := htmax (t.erase x) (mem_powerset.mpr ((erase_subset _ _).trans htg))
    have hcard : ((t.erase x).card : ℝ) + 1 = t.card := by exact_mod_cast card_erase_add_one hx
    dsimp only [f] at herase
    rw [← hcard, mul_add, mul_one] at herase
    linarith only [herase, mass_erase G t hx]

/-- Under the minimal counterexample hypothesis there is a nonempty induced
subgraph whose degrees lie in `[d, 8*L*d]`, with `8*d` at least the average
degree on `s`. Rounding the real lower bound *up* also works at small degrees. -/
theorem regular_subset [Fintype W] {s : Finset W} {L : ℕ} {C η : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C) (hL : 3 < L) (hn : L ≤ s.card)
    (hscale : 4 * (3 : ℝ)^(1+η) ≤ (L : ℝ)^η)
    (ih : ∀ t ⊂ s, mass G t t ≤ C*(t.card : ℝ)^(1+η))
    (hm : C*(s.card : ℝ)^(1+η) < mass G s s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∃ d : ℕ, mass G s s / s.card ≤ 8*(d : ℝ) ∧
      bounds (G.induce (t : Set W)) (8*L) d := by
  let a := mass G s s / s.card
  have hn₀ : 0 < (s.card : ℝ) := by exact_mod_cast (show 0 < s.card by omega)
  have hm₀ : 0 < mass G s s := (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_lt hm
  have ha : 0 < a := div_pos hm₀ hn₀
  have hprod : a * s.card = mass G s s := div_mul_cancel₀ _ hn₀.ne'
  obtain ⟨g,hgs,hg,hh⟩ := delete_high G hη hC hL hn hscale ih hm
  have hpen : (a/4) * g.card < mass G g g := calc
    _ ≤ (a/4) * s.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hgs)) (by positivity)
    _ = mass G s s / 4 := by rw [← hprod]; ring
    _ < mass G s s / 2 := by linarith only [hm₀]
    _ ≤ _ := hg
  obtain ⟨t,htg,ht,hl⟩ := prune G hpen
  let d := ⌈a/8⌉₊
  have hd : a/8 ≤ (d : ℝ) := Nat.le_ceil _
  have h8 : a ≤ 8*(d : ℝ) := by linarith only [hd]
  have hts := htg.trans hgs
  refine ⟨t, hts, ht, d, h8, ?_⟩
  intro x
  rw [← @degIn_eq_degree _ G t x]
  constructor
  · apply Nat.ceil_le.mpr
    linarith only [hl x x.property]
  · have hupper : (degIn G t x : ℝ) ≤ (8*L : ℕ) * (d : ℝ) := calc
      _ ≤ (degIn G s x : ℝ) := Nat.cast_le.mpr (degIn_mono G hts x)
      _ ≤ L * a := hh x (htg x.property)
      _ ≤ (L : ℝ) * (8*d) := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
    exact_mod_cast hupper

end Regular

open Regular

/-- For every positive excess exponent, bounding the minimum degree of
almost-regular, properly colored `J`-free graphs suffices for `UpperJ`. -/
theorem upperJ {V E : Type} (P : Pat V E) (k : ℕ) (η : ℝ) (hη : 0 < η) :
    RegJ P k η → UpperJ P k η := by
  intro hr
  obtain ⟨L,hL,hscale⟩ := exists_scale hη
  obtain ⟨A,hA,hreg⟩ := hr (8*L)
  let C : ℝ := max L (8*A)
  have hLC : (L : ℝ) ≤ C := le_max_left ..
  have hAC : 8*A ≤ C := le_max_right ..
  have hC : 0 ≤ C := (Nat.cast_nonneg _).trans hLC
  refine ⟨C,hC,?_⟩
  intro W _ G c hc hf
  have all_sets (s : Finset W) : mass G s s ≤ C*(s.card : ℝ)^(1+η) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hn : L ≤ s.card
      · by_contra! hm
        obtain ⟨t,hts,ht,d,havg,hb⟩ := regular_subset G hη hC hL hn hscale ih hm
        have : Nonempty t := nonempty_coe_sort.mpr ht
        have hp : Proper (G.induce (t : Set W)) (fun x => c x.1) := fun {_ _} hxy => hc hxy
        have hf' : ¬ P.JFound k (G.induce (t : Set W)) := by
          rintro ⟨f,hside,hpath⟩
          exact hf ⟨f.trans (Function.Embedding.subtype _), hside, hpath⟩
        have hreg' := hreg t (G.induce (t : Set W)) (fun x => c x.1) d hp hb hf'
        rw [Fintype.card_coe] at hreg'
        have hd : (d : ℝ) ≤ A * (s.card : ℝ)^η := hreg'.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hts)) hη.le) hA)
        have hn₀ : 0 < (s.card : ℝ) := by exact_mod_cast (show 0 < s.card by omega)
        apply hm.not_ge
        calc
          _ ≤ (8*(d : ℝ)) * s.card := (div_le_iff₀ hn₀).mp havg
          _ ≤ (8*(A*(s.card : ℝ)^η)) * s.card := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd (by norm_num)) (Nat.cast_nonneg _)
          _ = (8*A)*(s.card : ℝ)^(1+η) := by rw [Real.rpow_add hn₀, Real.rpow_one]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · have hnC : (s.card : ℝ) ≤ C := (Nat.cast_le.mpr (le_of_not_ge hn)).trans hLC
        have hp : (s.card : ℝ) ≤ (s.card : ℝ)^(1+η) := by
          by_cases hz : s.card = 0
          · rw [hz, Nat.cast_zero]; exact Real.rpow_nonneg le_rfl _
          · exact Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hz))
              (by linarith)
        exact (mass_le_mul G s s).trans (mul_le_mul hnC hp (Nat.cast_nonneg _) hC)
  have htot := all_sets univ
  rw [mass_univ, card_univ] at htot
  linarith only [htot, Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]

end
end E571
