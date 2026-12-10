import Submission.Core

/-! Thinning a prepared set by averaging over independent vertex colors. -/

namespace EG

open Finset
open scoped Classical

namespace Thin

private abbrev Color := Fin 1024

/-- Exactly one in 1024 colorings agrees on any given pair of distinct indices. -/
private theorem collisions {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : ι} (hne : y ≠ x) :
    1024 * (univ.filter fun f : ι → Color => f y = f x).card = Fintype.card (ι → Color) := by
  let e := Equiv.funSplitAt x Color
  have hsum : (∑ f : ι → Color, if f y = f x then 1 else 0 : ℕ) =
      ∑ q : Color × ({j : ι // j ≠ x} → Color), if q.2 ⟨y, hne⟩ = q.1 then 1 else 0 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [card_filter, hsum, Fintype.sum_prod_type_right, Fintype.card_congr e]
  simp [Color]

private theorem swap_counts {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] :
    (∑ a ∈ s, (t.filter (r a)).card) = ∑ b ∈ t, (s.filter fun a => r a b).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

/-- If each neighbor collides in one in 1024 samples, at least half of the samples
have at most `d/8` collisions. Charging `d+1` for a bad sample avoids dividing by `d`. -/
private theorem good_half {Ω α : Type*} [Fintype Ω] (N : Finset α) (d : ℕ)
    (r : Ω → α → Prop) [∀ f y, Decidable (r f y)] (hN : N.card ≤ 17 * d)
    (hr : ∀ y ∈ N, 1024 * (univ.filter fun f => r f y).card = Fintype.card Ω) :
    Fintype.card Ω ≤ 2 * (univ.filter fun f => 8 * (N.filter (r f)).card ≤ d).card := by
  let k (f : Ω) := (N.filter (r f)).card
  let bad := univ.filter fun f => ¬ 8 * k f ≤ d
  have htotal : 1024 * (∑ f, k f) ≤ 17 * (Fintype.card Ω * d) := calc
    1024 * (∑ f, k f) = 1024 * ∑ y ∈ N, (univ.filter fun f => r f y).card := by
      rw [← swap_counts univ N r]
    _ = ∑ y ∈ N, 1024 * (univ.filter fun f => r f y).card := mul_sum ..
    _ = N.card * Fintype.card Ω := sum_const_nat hr
    _ ≤ (17 * d) * Fintype.card Ω := Nat.mul_le_mul_right _ hN
    _ = _ := by ring
  have hcharge : bad.card * (d + 1) ≤ 8 * ∑ f, k f := calc
    bad.card * (d + 1) = ∑ _f ∈ bad, (d + 1) := by simp
    _ ≤ ∑ f ∈ bad, 8 * k f := by
      apply sum_le_sum
      intro f hf
      have h : ¬ 8 * k f ≤ d := (mem_filter.mp hf).2
      omega
    _ ≤ ∑ f, 8 * k f := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := (mul_sum ..).symm
  have hbad : 2 * bad.card ≤ Fintype.card Ω := by
    apply Nat.le_of_mul_le_mul_right (c := d + 1) _ (Nat.succ_pos _)
    calc
      2 * bad.card * (d + 1) = 2 * (bad.card * (d + 1)) := Nat.mul_assoc ..
      _ ≤ 2 * (8 * ∑ f, k f) := Nat.mul_le_mul_left _ hcharge
      _ ≤ Fintype.card Ω * d := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hparts := card_filter_add_card_filter_not (s := (univ : Finset Ω)) (fun f => 8 * k f ≤ d)
  change (univ.filter fun f => 8 * k f ≤ d).card + bad.card = Fintype.card Ω at hparts
  change Fintype.card Ω ≤ 2 * (univ.filter fun f => 8 * k f ≤ d).card
  omega

/-- Choose one coloring, and then one color in it, retaining many good candidates. -/
private theorem sparse (C : Finset ℕ) (N : ℕ → Finset ℕ) (d : ℕ → ℕ)
    (hN : ∀ x ∈ C, (N x).card ≤ 17 * d x) (hloop : ∀ x ∈ C, x ∉ N x) :
    ∃ U ⊆ C, C.card ≤ 2048 * U.card ∧ ∀ x ∈ U, 8 * (N x ∩ U).card ≤ d x := by
  -- Candidate vertices have separate color coordinates. Noncandidates share one extra coordinate.
  let idx (x : ℕ) : Option C := if hx : x ∈ C then some ⟨x, hx⟩ else none
  let Ω := Option C → Color
  let paint (f : Ω) (x : ℕ) := f (idx x)
  let good (f : Ω) (x : ℕ) : Prop := 8 * ((N x).filter fun y => paint f y = paint f x).card ≤ d x
  have heach (x : ℕ) (hx : x ∈ C) :
      Fintype.card Ω ≤ 2 * (univ.filter fun f => good f x).card := by
    apply good_half (N x) (d x) (fun f y => paint f y = paint f x) (hN x hx)
    intro y hy
    have hyx : y ≠ x := fun h => hloop x hx (h ▸ hy)
    apply collisions (x := idx x) (y := idx y)
    by_cases h : y ∈ C <;> simp [idx, h, hx, hyx, Subtype.ext_iff]
  have havg : (∑ _f : Ω, C.card) ≤ ∑ f : Ω, 2 * (C.filter (good f)).card := calc
    (∑ _f : Ω, C.card) = ∑ _x ∈ C, Fintype.card Ω := by simp [mul_comm]
    _ ≤ ∑ x ∈ C, 2 * (univ.filter fun f => good f x).card := sum_le_sum heach
    _ = 2 * ∑ f : Ω, (C.filter (good f)).card := by
      rw [← mul_sum, swap_counts univ C good]
    _ = _ := mul_sum ..
  obtain ⟨f, _, hf⟩ := exists_le_of_sum_le univ_nonempty havg
  let G := C.filter (good f)
  let fiber (c : Color) := G.filter fun x => paint f x = c
  have hsplit : G.card = ∑ c : Color, (fiber c).card :=
    card_eq_sum_card_fiberwise (f := paint f) (fun _ _ => mem_univ _)
  have hcolor : (∑ _ : Color, G.card) ≤ ∑ c : Color, 1024 * (fiber c).card := by
    rw [← mul_sum, ← hsplit]
    simp [Color]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hcolor
  have hsub : fiber c ⊆ G := filter_subset ..
  refine ⟨fiber c, hsub.trans (filter_subset ..), ?_, ?_⟩
  · change C.card ≤ 2 * G.card at hf
    omega
  · intro x hx
    have hxgood : good f x := (mem_filter.mp (hsub hx)).2
    have hcol : paint f x = c := (mem_filter.mp hx).2
    apply le_trans (Nat.mul_le_mul_left 8 (card_le_card ?_)) hxgood
    intro y hy
    obtain ⟨hn, hs⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨hn, ((mem_filter.mp hs).2 : paint f y = c).trans hcol.symm⟩

private theorem mem_out {A : Arcs} {x y : ℕ} : y ∈ outN A x ↔ (x, y) ∈ A := by
  simp [outN, Prod.exists]

end Thin

/-- Thin a prepared set to targets of small internal load without changing their levels. -/
theorem thin {V : Finset ℕ} {E : Edges} (ho : On E V) (p : Prepared V E) :
    Nonempty (Targets V E) := by
  let N (x : ℕ) := outN p.A x ∪ p.opts x
  have hsize (x : ℕ) (hx : x ∈ p.T) : (N x).card ≤ 17 * p.d x := by
    have hu := card_union_le (outN p.A x) (p.opts x)
    have ha := p.avail x hx
    have hl := p.load x hx
    change (outN p.A x ∪ p.opts x).card ≤ _
    omega
  have hloop (x : ℕ) (hx : x ∈ p.T) : x ∉ N x := by
    intro h
    have he : s(x,x) ∈ E := by
      rcases mem_union.mp h with ha | hl
      · exact (p.ori.1 x x (Thin.mem_out.mp ha)).2.2.1
      · exact (p.supply x hx x hl).2.1
    exact (ho x x he).2.2 rfl
  obtain ⟨T, hT, hlarge, hdeg⟩ := Thin.sparse p.T N p.d hsize hloop
  let A := p.A.filter fun e => e.1 ∈ T ∧ e.2 ∈ T
  have arc {x y : ℕ} : (x,y) ∈ A ↔ (x,y) ∈ p.A ∧ x ∈ T ∧ y ∈ T := mem_filter
  refine ⟨{ T := T, d := p.d, opts := fun x => p.opts x \ T, A := A,
            sub := hT.trans p.sub, ori := ?_, supply := ?_, large := ?_,
            avail := ?_, blue := ?_, load := ?_ }⟩
  · constructor
    · intro x y h
      obtain ⟨ha, hx, hy⟩ := arc.mp h
      obtain ⟨_, _, he, hn⟩ := p.ori.1 x y ha
      exact ⟨hx, hy, he, fun h' => hn (arc.mp h').1⟩
    · intro x hx y hy he
      rcases p.ori.2 x (hT hx) y (hT hy) he with h | h
      · exact Or.inl (arc.mpr ⟨h, hx, hy⟩)
      · exact Or.inr (arc.mpr ⟨h, hy, hx⟩)
  · intro x hx y hy
    exact p.supply x (hT hx) y (mem_sdiff.mp hy).1
  · have := p.large
    omega
  · intro x hx
    have hi : (p.opts x ∩ T).card ≤ (N x ∩ T).card := by
      apply card_le_card
      intro y hy
      obtain ⟨hl, ht⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨mem_union_right _ hl, ht⟩
    have ha := p.avail x (hT hx)
    have hd := hdeg x hx
    have hs := card_sdiff_add_card_inter (p.opts x) T
    omega
  · exact fun _ _ => disjoint_sdiff.symm
  · intro x hx
    refine le_trans (Nat.mul_le_mul_left 8 (card_le_card ?_)) (hdeg x hx)
    intro y hy
    obtain ⟨ha, _, ht⟩ := arc.mp (Thin.mem_out.mp hy)
    exact mem_inter.mpr ⟨mem_union_left _ (Thin.mem_out.mpr ha), ht⟩

end EG
