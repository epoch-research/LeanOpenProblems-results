import FormalConjecturesUtil

/-!
# Algebraic four-layer collar gluing

The level function is arbitrary apart from its edgewise one-step bound.  No
metric, connected component, finiteness, or vertex subtype is needed.  The two
binary colorings and the inner three-coloring are required to be proper only
on their stated domains.

The opposite-phase collar uses the pairs `(1,0), (2,0), (2,1), (0,1)` on
successive levels.  The first level agrees with the inner binary coloring and
the last level agrees with the outer binary coloring.

Only the general utility library is imported; no conjecture specification or
problem theorem is used.
-/

namespace Erdos74Repair

/-- The standard inclusion of the two binary colors into three colors. -/
def lift (b : Fin 2) : Fin 3 := ⟨b.val, by omega⟩

lemma lift_injective : Function.Injective lift := by
  intro a b hab
  apply Fin.ext
  exact congrArg (fun c : Fin 3 => c.val) hab

@[simp] lemma lift_eq_iff {a b : Fin 2} : lift a = lift b ↔ a = b :=
  lift_injective.eq_iff

/-- Proper binary colorings have the same agreement phase at the ends of an
edge.  In particular no connected-component choices are needed for gluing. -/
lemma binary_agreement_iff {b₁ b₂ g₁ g₂ : Fin 2}
    (hb : b₁ ≠ b₂) (hg : g₁ ≠ g₂) : (b₁ = g₁ ↔ b₂ = g₂) := by
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases g₁ <;> fin_cases g₂ <;> simp_all

/-- Four-layer interpolation.  The first argument is the offset from the
inner boundary.  Equal binary colors are kept fixed; opposite binary colors
use the pairs `(1,0), (2,0), (2,1), (0,1)` at offsets `0,1,2,3`.
Offsets beyond `3` also use the outer color. -/
def blend (i : ℕ) (b g : Fin 2) : Fin 3 :=
  if b = g then lift b else
    match i with
    | 0 => if b = 0 then 1 else 0
    | 1 => if b = 0 then 2 else 0
    | 2 => if b = 0 then 2 else 1
    | _ => lift b

@[simp] lemma blend_same (i : ℕ) (b : Fin 2) : blend i b b = lift b := by
  simp [blend]

@[simp] lemma blend_zero (b g : Fin 2) : blend 0 b g = lift g := by
  fin_cases b <;> fin_cases g <;> decide

@[simp] lemma blend_three (b g : Fin 2) : blend 3 b g = lift b := by
  fin_cases b <;> fin_cases g <;> decide

/-- Same or consecutive collar levels are cross-compatible on every edge
on which both binary colorings are proper.  This is a finite palette check. -/
lemma blend_compatible {i j : ℕ} {b₁ b₂ g₁ g₂ : Fin 2}
    (hi : i ≤ 3) (hj : j ≤ 3) (hij : i ≤ j + 1) (hji : j ≤ i + 1)
    (hb : b₁ ≠ b₂) (hg : g₁ ≠ g₂) :
    blend i b₁ g₁ ≠ blend j b₂ g₂ := by
  have hf : ∀ (i j : Fin 4) (b₁ b₂ g₁ g₂ : Fin 2),
      i.val ≤ j.val + 1 → j.val ≤ i.val + 1 → b₁ ≠ b₂ → g₁ ≠ g₂ →
      blend i.val b₁ g₁ ≠ blend j.val b₂ g₂ := by decide
  exact hf ⟨i, by omega⟩ ⟨j, by omega⟩ b₁ b₂ g₁ g₂ hij hji hb hg

variable {V : Type*}

/-- The explicit glued color map: inner coloring, four-layer blend, then the
outer binary coloring. -/
def collarColor (h : V → ℕ) (z : ℕ) (β γ : V → Fin 2) (α : V → Fin 3)
    (v : V) : Fin 3 :=
  if h v < z then α v
  else if h v ≤ z + 3 then blend (h v - z) (β v) (γ v)
  else lift (β v)

lemma collarColor_eq_blend (h : V → ℕ) (z : ℕ)
    (β γ : V → Fin 2) (α : V → Fin 3) {v : V}
    (hv₀ : z ≤ h v) (hv₁ : h v ≤ z + 3) :
    collarColor h z β γ α v = blend (h v - z) (β v) (γ v) := by
  simp [collarColor, show ¬ h v < z by omega, hv₁]

/-- The first collar layer always equals the inner binary coloring. -/
lemma collarColor_eq_first (h : V → ℕ) (z : ℕ)
    (β γ : V → Fin 2) (α : V → Fin 3) {v : V} (hv : h v = z) :
    collarColor h z β γ α v = lift (γ v) := by
  simp [collarColor, hv]

/-- Agreement with the inner coloring includes the first collar layer. -/
lemma collarColor_eq_alpha (h : V → ℕ) (z : ℕ)
    (β γ : V → Fin 2) (α : V → Fin 3)
    (hαγ : ∀ v, z ≤ h v → h v ≤ z + 3 → α v = lift (γ v))
    {v : V} (hv : h v ≤ z) : collarColor h z β γ α v = α v := by
  by_cases hlt : h v < z
  · simp [collarColor, hlt]
  · have heq : h v = z := by omega
    rw [collarColor_eq_first h z β γ α heq]
    exact (hαγ v (by omega) (by omega)).symm

/-- Agreement with the outer coloring includes the last collar layer. -/
lemma collarColor_eq_beta (h : V → ℕ) (z : ℕ)
    (β γ : V → Fin 2) (α : V → Fin 3) {v : V} (hv : z + 3 ≤ h v) :
    collarColor h z β γ α v = lift (β v) := by
  by_cases heq : h v = z + 3
  · simp [collarColor, heq]
  · simp [collarColor, show ¬ h v < z by omega,
      show ¬ h v ≤ z + 3 by omega]

/-- Correctness of the explicit collar map.  Symmetry of adjacency supplies
the reverse one-step bound; the hypotheses impose no validity outside the
specified domains. -/
theorem collarColor_valid (G : SimpleGraph V) (h : V → ℕ) (z : ℕ)
    (β γ : V → Fin 2) (α : V → Fin 3) (hz : 0 < z)
    (hstep : ∀ ⦃u v⦄, G.Adj u v → h u ≤ h v + 1)
    (hβ : ∀ ⦃u v⦄, G.Adj u v → (0 < h u ∨ 0 < h v) → β u ≠ β v)
    (hα : ∀ ⦃u v⦄, G.Adj u v → h u ≤ z + 3 → h v ≤ z + 3 → α u ≠ α v)
    (hγ : ∀ ⦃u v⦄, G.Adj u v → z ≤ h u → h u ≤ z + 3 →
      z ≤ h v → h v ≤ z + 3 → γ u ≠ γ v)
    (hαγ : ∀ v, z ≤ h v → h v ≤ z + 3 → α v = lift (γ v)) :
    ∀ ⦃u v⦄, G.Adj u v → collarColor h z β γ α u ≠ collarColor h z β γ α v := by
  intro u v huv
  have huvstep := hstep huv
  have hvustep := hstep huv.symm
  by_cases hin : h u < z ∨ h v < z
  · have hu : h u ≤ z := by omega
    have hv : h v ≤ z := by omega
    rw [collarColor_eq_alpha h z β γ α hαγ hu,
      collarColor_eq_alpha h z β γ α hαγ hv]
    exact hα huv (by omega) (by omega)
  by_cases hout : z + 3 < h u ∨ z + 3 < h v
  · have hu : z + 3 ≤ h u := by omega
    have hv : z + 3 ≤ h v := by omega
    rw [collarColor_eq_beta h z β γ α hu, collarColor_eq_beta h z β γ α hv]
    exact lift_injective.ne (hβ huv (Or.inl (by omega)))
  have hu₀ : z ≤ h u := by omega
  have hu₁ : h u ≤ z + 3 := by omega
  have hv₀ : z ≤ h v := by omega
  have hv₁ : h v ≤ z + 3 := by omega
  rw [collarColor_eq_blend h z β γ α hu₀ hu₁,
    collarColor_eq_blend h z β γ α hv₀ hv₁]
  exact blend_compatible (by omega) (by omega) (by omega) (by omega)
    (hβ huv (Or.inl (by omega))) (hγ huv hu₀ hu₁ hv₀ hv₁)

/-- Algebraic collar-gluing API.  The result is a proper three-coloring,
agreeing with `α` through level `z` and with the embedded `β` from level
`z + 3` onward.  Only the collar must have `α = lift ∘ γ`.

The construction is `collarColor h z β γ α`. -/
theorem glue (G : SimpleGraph V) (h : V → ℕ) (z : ℕ)
    (β γ : V → Fin 2) (α : V → Fin 3) (hz : 0 < z)
    (hstep : ∀ ⦃u v⦄, G.Adj u v → h u ≤ h v + 1)
    (hβ : ∀ ⦃u v⦄, G.Adj u v → (0 < h u ∨ 0 < h v) → β u ≠ β v)
    (hα : ∀ ⦃u v⦄, G.Adj u v → h u ≤ z + 3 → h v ≤ z + 3 → α u ≠ α v)
    (hγ : ∀ ⦃u v⦄, G.Adj u v → z ≤ h u → h u ≤ z + 3 →
      z ≤ h v → h v ≤ z + 3 → γ u ≠ γ v)
    (hαγ : ∀ v, z ≤ h v → h v ≤ z + 3 → α v = lift (γ v)) :
    ∃ δ : G.Coloring (Fin 3),
      (∀ v, h v ≤ z → δ v = α v) ∧
      (∀ v, z + 3 ≤ h v → δ v = lift (β v)) := by
  refine ⟨SimpleGraph.Coloring.mk (collarColor h z β γ α)
    (fun {u v} huv => collarColor_valid G h z β γ α hz hstep hβ hα hγ hαγ huv),
    ?_, ?_⟩
  · intro v hv
    exact collarColor_eq_alpha h z β γ α hαγ hv
  · intro v hv
    exact collarColor_eq_beta h z β γ α hv

/-- Among the `2 * c + 1` disjoint positive level blocks of width `w`,
one avoids every vertex of `T` if `T.card ≤ 2 * c`.  No finiteness of the
ambient vertex type and no graph or metric assumptions are needed.

The proof counts the occupied indices `(h v - 1) / w`.  Vertices at level
zero may also occupy index zero in this count; this only overcounts and does
not affect the conclusion. -/
theorem exists_empty_level_block (T : Finset V) (h : V → ℕ) (c w : ℕ)
    (hT : T.card ≤ 2 * c) (hw : 0 < w) :
    ∃ j ≤ 2 * c, ∀ v ∈ T, ¬ (1 + j * w ≤ h v ∧ h v ≤ (j + 1) * w) := by
  classical
  have hcard : (T.image (fun v => (h v - 1) / w)).card <
      (Finset.range (2 * c + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt (Finset.card_image_le.trans hT) (by omega)
  obtain ⟨j, hj, hjfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨j, by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj, ?_⟩
  intro v hv ⟨hv₀, hv₁⟩
  apply hjfree
  refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    change h v - 1 < (j + 1) * w
    omega
  · apply (Nat.le_div_iff_mul_le hw).mpr
    omega

end Erdos74Repair
