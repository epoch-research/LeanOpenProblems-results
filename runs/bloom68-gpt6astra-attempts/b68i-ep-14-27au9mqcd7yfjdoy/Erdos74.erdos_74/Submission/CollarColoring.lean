import Submission.BallCover

/-!
# Four-colorings with clean two-layer collars

A local binary coloring outside a sufficiently small finite deletion set gives
four-colorings of slightly enlarged balls, with a prescribed two-color palette
on their outer two layers. All distances and thresholds are natural numbers.
The distance need only be a pseudometric, and graph edges have distance at most
one. No finiteness or connectedness is needed for the collar theorem.

The construction uses the uniform-radius cover from `Submission.BallCover`.
Separated child balls are colored recursively with their palettes exchanged;
the remaining frame uses the local binary coloring. In particular, no extension
of arbitrary precolorings is asserted or used.
-/

namespace Erdos74Aux

universe u

variable {V : Type u}

private def swapPalette (p : Bool × Fin 2) : Bool × Fin 2 := (!p.1, p.2)

private theorem swapPalette_injective : Function.Injective swapPalette := by
  have h : Function.LeftInverse swapPalette swapPalette := by
    intro p
    simp [swapPalette]
  exact h.injective

/-- Glue separated child balls to a binary-colored frame. The children lie
strictly inside the parent's collar, and their boundary palettes are exchanged.
This helper makes all four kinds of edges in the glued coloring explicit. -/
private theorem glue_collar_coloring
    (G : SimpleGraph V) (d : V → V → ℕ)
    (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (hedge : ∀ x y, G.Adj x y → d x y ≤ 1)
    (v : V) (t a : ℕ) (S C : Finset V) (c₀ : V → Fin 2)
    (q : V → ℕ) (k : V → V → Bool × Fin 2)
    (hupper : ∀ i ∈ C, q i ≤ 2 * a)
    (hsep : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → 4 * a + 2 < d i j)
    (hselected : ∀ i ∈ C, d v i + 2 * a + 2 < t)
    (hcover : ∀ x, x ∈ S → d v x ≤ t → ∃ i ∈ C, d i x ≤ q i)
    (hframe : ∀ x y, G.Adj x y → d v x ≤ t → d v y ≤ t →
      x ∉ S → y ∉ S → c₀ x ≠ c₀ y)
    (hkproper : ∀ i ∈ C, ∀ x y, G.Adj x y →
      d i x ≤ q i → d i y ≤ q i → k i x ≠ k i y)
    (hkcollar : ∀ i ∈ C, ∀ x,
      q i ≤ d i x + 1 → d i x ≤ q i → (k i x).1 = false) :
    ∃ c : V → Bool × Fin 2,
      (∀ x y, G.Adj x y → d v x ≤ t → d v y ≤ t → c x ≠ c y) ∧
      (∀ x, t ≤ d v x + 1 → d v x ≤ t → (c x).1 = false) := by
  classical
  let P : V → Prop := fun x ↦ ∃ i ∈ C, d i x ≤ q i
  let f : V → Bool × Fin 2 := fun x ↦
    if h : P x then swapPalette (k h.choose x) else (false, c₀ x)
  -- An edge cannot have endpoints in two distinct children.
  have hsame : ∀ {x y : V}, G.Adj x y → ∀ (hx : P x) (hy : P y),
      hx.choose = hy.choose := by
    intro x y hxy hx hy
    by_contra hne
    have hsep' := hsep hx.choose hx.choose_spec.1 hy.choose hy.choose_spec.1 hne
    have ht₁ := htriangle hx.choose x hy.choose
    have ht₂ := htriangle x y hy.choose
    have hsym := hsymm y hy.choose
    have hq₁ := hupper hx.choose hx.choose_spec.1
    have hq₂ := hupper hy.choose hy.choose_spec.1
    have hx' := hx.choose_spec.2
    have hy' := hy.choose_spec.2
    have he := hedge x y hxy
    omega
  have hnotS : ∀ {x : V}, d v x ≤ t → ¬P x → x ∉ S := by
    intro x hxt hx hxs
    exact hx (hcover x hxs hxt)
  -- A child endpoint of an edge to the frame is on its outermost layer.
  have hboundary : ∀ {x y : V}, G.Adj x y → ∀ (hx : P x), ¬P y →
      (swapPalette (k hx.choose x)).1 = true := by
    intro x y hxy hx hy
    have hyout : ¬d hx.choose y ≤ q hx.choose := by
      intro hyin
      exact hy ⟨hx.choose, hx.choose_spec.1, hyin⟩
    have ht := htriangle hx.choose x y
    have he := hedge x y hxy
    have hx' := hx.choose_spec.2
    have hdist : d hx.choose x = q hx.choose := by omega
    have hc := hkcollar hx.choose hx.choose_spec.1 x (by omega) hx'
    simp [swapPalette, hc]
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy hxt hyt
    by_cases hx : P x <;> by_cases hy : P y
    · intro heq
      simp only [f, dif_pos hx, dif_pos hy] at heq
      have heq' := swapPalette_injective heq
      have hi := hsame hxy hx hy
      have hyin : d hx.choose y ≤ q hx.choose := by
        simpa only [hi] using hy.choose_spec.2
      apply hkproper hx.choose hx.choose_spec.1 x y hxy hx.choose_spec.2 hyin
      simpa only [hi] using heq'
    · intro heq
      have hf := congrArg Prod.fst heq
      simp only [f, dif_pos hx, dif_neg hy] at hf
      rw [hboundary hxy hx hy] at hf
      cases hf
    · intro heq
      have hf := congrArg Prod.fst heq
      simp only [f, dif_neg hx, dif_pos hy] at hf
      rw [hboundary hxy.symm hy hx] at hf
      cases hf
    · intro heq
      have hf := congrArg Prod.snd heq
      simp only [f, dif_neg hx, dif_neg hy] at hf
      exact hframe x y hxy hxt hyt (hnotS hxt hx) (hnotS hyt hy) hf
  · intro x hxlower _
    have hx : ¬P x := by
      rintro ⟨i, hi, hix⟩
      have hs := hselected i hi
      have hq := hupper i hi
      have ht := htriangle v i x
      omega
    simp only [f, dif_neg hx]

/-- Local binary colorings outside finite deletion sets with the natural-number
bound `100 * (|S| + 1) * 8 ^ |S| ≤ R` yield four-colorings of some ball of radius
`t ∈ [r, 2r]`. The outer two layers use only the palette with first coordinate
`false`. The empty deletion set is allowed without a numerical bound.

The induction is uniform in the center. Distinct points may have distance zero,
and neither finiteness nor connectedness of the graph is assumed. -/
theorem exists_collar_coloring
    (G : SimpleGraph V) (d : V → V → ℕ)
    (hzero : ∀ x, d x x = 0)
    (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (hedge : ∀ x y, G.Adj x y → d x y ≤ 1)
    (hlocal : ∀ v R, 1 ≤ R → ∃ (S : Finset V) (c : V → Fin 2),
      (∀ x y, G.Adj x y → d v x ≤ R → d v y ≤ R →
        x ∉ S → y ∉ S → c x ≠ c y) ∧
      (S = ∅ ∨ 100 * (S.card + 1) * 8 ^ S.card ≤ R))
    (r : ℕ) (hr : 1 ≤ r) (v : V) :
    ∃ (t : ℕ) (c : V → Bool × Fin 2),
      r ≤ t ∧ t ≤ 2 * r ∧
      (∀ x y, G.Adj x y → d v x ≤ t → d v y ≤ t → c x ≠ c y) ∧
      (∀ x, t ≤ d v x + 1 → d v x ≤ t → (c x).1 = false) := by
  classical
  induction r using Nat.strong_induction_on generalizing v with
  | h r ih =>
    obtain ⟨S, c₀, hc₀, hsize⟩ := hlocal v (2 * r) (by omega)
    by_cases hS : S = ∅
    · refine ⟨r, fun x ↦ (false, c₀ x), le_rfl, by omega, ?_, ?_⟩
      · intro x y hxy hx hy heq
        exact hc₀ x y hxy (by omega) (by omega) (by simp [hS]) (by simp [hS])
          (congrArg Prod.snd heq)
      · intro x _ _
        rfl
    · have hbound := hsize.resolve_left hS
      have hSnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      have hbpos : 0 < S.card := Finset.card_pos.mpr hSnonempty
      have hpowpos : 0 < (8 : ℕ) ^ S.card := pow_pos (by norm_num) _
      have hr_exclusion : 9 * S.card * 8 ^ S.card < r := by nlinarith
      have hr_power : 8 ^ S.card < r := by nlinarith
      obtain ⟨C, a, _hC, hCS, ha, ha_bound, hcover, hsep⟩ :=
        separated_ball_cover d hsymm hzero htriangle S hSnonempty
      obtain ⟨t, ht, havoid⟩ :=
        radial_exclusion d v C S.card a r (Finset.card_le_card hCS)
          ha_bound ha hr_exclusion
      obtain ⟨hrt, htr⟩ := Finset.mem_Icc.mp ht
      have har : a < r := lt_of_le_of_lt ha_bound hr_power
      have hchildren : ∀ w : V, ∃ (q : ℕ) (k : V → Bool × Fin 2),
          a ≤ q ∧ q ≤ 2 * a ∧
          (∀ x y, G.Adj x y → d w x ≤ q → d w y ≤ q → k x ≠ k y) ∧
          (∀ x, q ≤ d w x + 1 → d w x ≤ q → (k x).1 = false) := by
        intro w
        exact ih a har ha w
      choose q k hqa hq_upper hkproper hkcollar using hchildren
      let D : Finset V := C.filter fun i ↦ d v i + 2 * a + 2 < t
      have hDC : D ⊆ C := Finset.filter_subset _ _
      have hselected : ∀ i ∈ D, d v i + 2 * a + 2 < t := by
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      have hcoverD : ∀ x, x ∈ S → d v x ≤ t → ∃ i ∈ D, d i x ≤ q i := by
        intro x hx hxt
        obtain ⟨i, hi, hix⟩ := hcover x hx
        have hsel : d v i + 2 * a + 2 < t := by
          rcases havoid i hi with hin | hout
          · exact hin
          · have ht := htriangle v x i
            have hsym := hsymm x i
            omega
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hsel⟩, hix.trans (hqa i)⟩
      obtain ⟨c, hc, hcollar⟩ :=
        glue_collar_coloring G d hsymm htriangle hedge v t a S D c₀ q k
          (fun i _ ↦ hq_upper i)
          (fun i hi j hj hij ↦ hsep i (hDC hi) j (hDC hj) hij)
          hselected hcoverD
          (fun x y hxy hx hy hxs hys ↦
            hc₀ x y hxy (hx.trans htr) (hy.trans htr) hxs hys)
          (fun i _ ↦ hkproper i) (fun i _ ↦ hkcollar i)
      exact ⟨t, c, hrt, htr, hc, hcollar⟩

/-- A finite graph is four-colorable if every positive-radius ball has a local
binary coloring outside a finite set satisfying the stated natural threshold.
This applies to any natural-valued pseudometric in which edges have length at
most one; it does not require separation or a connectedness hypothesis. -/
theorem colorable_four_of_local_bipartite_deletion [Finite V]
    (G : SimpleGraph V) (d : V → V → ℕ)
    (hzero : ∀ x, d x x = 0)
    (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (hedge : ∀ x y, G.Adj x y → d x y ≤ 1)
    (hlocal : ∀ v R, 1 ≤ R → ∃ (S : Finset V) (c : V → Fin 2),
      (∀ x y, G.Adj x y → d v x ≤ R → d v y ≤ R →
        x ∉ S → y ∉ S → c x ≠ c y) ∧
      (S = ∅ ∨ 100 * (S.card + 1) * 8 ^ S.card ≤ R)) :
    G.Colorable 4 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    let : IsEmpty V := h
    exact SimpleGraph.Colorable.of_isEmpty 4
  | inr h =>
    let : Fintype V := Fintype.ofFinite V
    let v : V := Classical.choice h
    let r : ℕ := max 1 (Finset.univ.sup (d v))
    have hr : 1 ≤ r := le_max_left _ _
    have hd : ∀ x, d v x ≤ r := by
      intro x
      exact (Finset.le_sup (f := d v) (Finset.mem_univ x)).trans (le_max_right _ _)
    obtain ⟨t, c, hrt, _htr, hc, _hcollar⟩ :=
      exists_collar_coloring G d hzero hsymm htriangle hedge hlocal r hr v
    let C : G.Coloring (Bool × Fin 2) := SimpleGraph.Coloring.mk c
      (fun {x y} hxy ↦ hc x y hxy ((hd x).trans hrt) ((hd y).trans hrt))
    simpa using C.colorable

end Erdos74Aux
