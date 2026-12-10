import Submission.FarSupport
import Submission.WorldBranch

/-! # Counting realized far summands by active raw edges

For a fixed target, `x ↦ (x, n-x)` embeds the realized points of a single
ordered raw-context pair into the representations counted by its sampled edge.
Grouping by context pair therefore costs only the maximum edge weight, not the
number of possible palettes. The finset of points can already have been
restricted by any operand, era or complementary-context tests.
-/

namespace Erdos66.FarCount

open Finset Window

variable {W : World}

/-- Membership in the sampled set places the operand in its *trimmed* fiber
for the supplied palette. The low and top coordinates come from its context. -/
theorem mem_fiber_of_mem_A {ω : W.Ω} {x : ℕ} {v : Raw} {k : W.Palette v}
    (hx : x ∈ W.A ω) (hv : W.ctx x = v) (hk : ω v = some k) : x ∈ W.fiber v k := by
  subst v
  obtain ⟨hx0, hpass, hobs⟩ := (W.mem_A ω x).mp hx
  apply ((W.tab (W.ctx x) k).fiber_iff _ _ _ _ x (W.layout.ctx_valid hx0).1).mpr
  exact ⟨rfl, (W.tests_iff _ _ _).mpr ⟨hpass, Option.some.inj (hk.symm.trans hobs)⟩, rfl⟩

/-- The actual ordered pair belongs to the representation finset for these
specific sampled palettes, with incoming and outgoing carry both zero. -/
theorem mem_frameReps_of_mem_A {ω : W.Ω} {n x : ℕ} {v w : Raw} {k : W.Palette v} {l : W.Palette w}
    (hx : x ∈ W.A ω) (hy : n-x ∈ W.A ω) (hv : W.ctx x = v) (hw : W.ctx (n-x) = w)
    (hk : ω v = some k) (hl : ω w = some l) : (x, n-x) ∈ W.frameReps n v w k l := by
  have hxlt := Nat.sub_pos_iff_lt.mp ((W.mem_A ω (n-x)).mp hy).1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_fiber_of_mem_A hx hv hk, mem_fiber_of_mem_A hy hw hl⟩,
    Nat.add_sub_of_le hxlt.le⟩

/-- On one ordered context pair, the injection `x ↦ (x,n-x)` bounds any
finset of realized first operands by the actual edge, including on the diagonal. -/
theorem card_le_edge {ω : W.Ω} {S : Finset ℕ} {n : ℕ} {v w : Raw}
    (hS : ∀ x ∈ S, x ∈ W.A ω ∧ n-x ∈ W.A ω ∧ W.ctx x = v ∧ W.ctx (n-x) = w) :
    S.card ≤ W.edge n v w (ω v) (ω w) := by
  obtain h | ⟨a, ha⟩ := S.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨ha₁, ha₂, rfl, rfl⟩ := hS a ha
  have hk := ((W.mem_A ω a).mp ha₁).2.2
  have hl := ((W.mem_A ω (n-a)).mp ha₂).2.2
  rw [hk, hl, World.edge, W.frameWeight_eq_card]
  refine card_le_card_of_injOn (fun x ↦ (x,n-x)) ?_ (fun _ _ _ _ he ↦ congrArg Prod.fst he)
  intro x hx
  obtain ⟨hx₁, hx₂, hv, hw⟩ := hS x hx
  exact mem_frameReps_of_mem_A hx₁ hx₂ hv hw hk hl

open scoped Classical in
/-- Count a realized piece by the number of active ordered edges of any
cover `E`. This applies to any subset of `FarSupport.candidates W n`; in fact no
subset hypothesis is needed. Only positive pairs can be realized, so a cap on
*valid* endpoints suffices even if the cover has extra invalid vertices. -/
theorem card_realized_le (W : World) (ω : W.Ω) {n Wcap : ℕ} {P : Finset ℕ} {E : Finset (Raw × Raw)}
    (hE : P.image (fun x ↦ (W.ctx x, W.ctx (n-x))) ⊆ E)
    (hcap : ∀ e ∈ E, W.layout.valid e.1 → W.layout.valid e.2 →
      W.edge n e.1 e.2 (ω e.1) (ω e.2) ≤ Wcap) :
    (P.filter (fun x ↦ x ∈ W.A ω ∧ n-x ∈ W.A ω)).card ≤
      Wcap * (E.filter (fun e ↦ (ω e.1).isSome ∧ (ω e.2).isSome)).card := by
  let S := P.filter (fun x ↦ x ∈ W.A ω ∧ n-x ∈ W.A ω)
  let f (x : ℕ) := (W.ctx x, W.ctx (n-x))
  have hact : S.image f ⊆ E.filter (fun e ↦ (ω e.1).isSome ∧ (ω e.2).isSome) := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    obtain ⟨haP, ha₁, ha₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hE (mem_image_of_mem f haP),
      FarSupport.isSome_of_mem_A ha₁, FarSupport.isSome_of_mem_A ha₂⟩
  refine (card_le_mul_card_image (f := f) S Wcap ?_).trans
    (Nat.mul_le_mul_left Wcap (card_le_card hact))
  intro e he
  obtain ⟨a, ha, rfl⟩ := mem_image.mp he
  obtain ⟨haP, ha₁, ha₂⟩ := mem_filter.mp ha
  apply le_trans (card_le_edge (W := W) (ω := ω) (n := n) (v := W.ctx a) (w := W.ctx (n-a)) ?_)
    (hcap (f a) (hE (mem_image_of_mem f haP)) (W.layout.ctx_valid ((W.mem_A ω a).mp ha₁).1)
      (W.layout.ctx_valid ((W.mem_A ω (n-a)).mp ha₂).1))
  intro x hx
  obtain ⟨hxS, heq⟩ := mem_filter.mp hx
  exact ⟨(mem_filter.mp hxS).2.1, (mem_filter.mp hxS).2.2, Prod.mk.inj heq⟩

open scoped Classical in
/-- Each shared active slot of a good design can at most double the trimmed
weight. Thus a bound `D` on the shorter window gives the cap `2^D`; neither
unshared slots nor invalid pairs of the edge cover need design hypotheses. -/
theorem card_realized_le_pow (W : World) (ω : W.Ω) {n D : ℕ} {P : Finset ℕ} {E : Finset (Raw × Raw)}
    {err rare : ℕ → ℝ} (hE : P.image (fun x ↦ (W.ctx x, W.ctx (n-x))) ⊆ E)
    (hgood : ∀ e ∈ E, W.layout.valid e.1 → W.layout.valid e.2 →
      ∀ j ∈ W.activeSlots e.1.era ∩ W.activeSlots e.2.era, (W.D j).Good (err j) (rare j))
    (hlen : ∀ e ∈ E, W.layout.valid e.1 → W.layout.valid e.2 →
      min (W.len e.1.era) (W.len e.2.era) ≤ D) :
    (P.filter (fun x ↦ x ∈ W.A ω ∧ n-x ∈ W.A ω)).card ≤
      2 ^ D * (E.filter (fun e ↦ (ω e.1).isSome ∧ (ω e.2).isSome)).card := by
  apply card_realized_le W ω hE
  intro e he hv hw
  exact (W.edge_le_pow hv hw (hgood e he hv hw) n (ω e.1) (ω e.2)).trans
    (Nat.pow_le_pow_right (by decide) (hlen e he hv hw))

end Erdos66.FarCount
