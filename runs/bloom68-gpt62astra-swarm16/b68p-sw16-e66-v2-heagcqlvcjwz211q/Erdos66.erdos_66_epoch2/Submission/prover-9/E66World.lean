import Submission.E66Layer
import Submission.GlobalRaw

/-! # The field-indexed mixed-radix model -/

noncomputable section
namespace Erdos66
open Window Layer Finset

/-- Every field has one immutable local design, independent of the summand's era. -/
structure World where
  D : ℕ → Layer.Family
  lo : ℕ → ℕ
  len : ℕ → ℕ
  ends_le (i : ℕ) : lo i + len i ≤ i

namespace World
variable (G : World)

abbrev p (j : ℕ) := (G.D j).p
abbrev hi (i : ℕ) := G.lo i + G.len i

abbrev radix : Window.Radix where
  base j := G.p j ^ 2
  pos j := pow_pos (by change 0 < (G.D j).p; have := (G.D j).hp; omega) _

abbrev layout : Window.Layout where
  radix := G.radix
  big j := (G.D j).hp.trans (Nat.le_self_pow (by decide : 2 ≠ 0) (G.p j))
  lo := G.lo
  len := G.len
  ends_le := G.ends_le

abbrev P := G.radix.period
abbrev L := G.layout.L
abbrev U := G.layout.U
abbrev ctx := G.layout.ctx
abbrev digit := G.radix.digit
abbrev activeSlots (i : ℕ) := Ico (G.lo i) (G.hi i)

/-- Unthinned weight per eligible digit is p, the square root of its radix. -/
def scale (i : ℕ) := ∏ j ∈ G.activeSlots i, G.p j
lemma scale_pos (i : ℕ) : 0 < G.scale i := Finset.prod_pos (fun j _ ↦ by change 0 < (G.D j).p; have := (G.D j).hp; omega)

lemma mul_scale_sq (i : ℕ) : G.L i * (G.scale i)^2 = G.U i := by
  change G.L i * (G.scale i)^2 = G.radix.period (G.lo i + G.len i)
  rw [G.radix.period_add]; congr 1
  unfold scale activeSlots hi Window.Radix.width
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, ← Finset.prod_pow]

/-- An ancient *scalar* digit encodes all the tags of a later square radix. -/
def port (x j : ℕ) : ℕ := (x / (G.P (j/2) * G.p (j/2) ^ (j%2))) % G.p (j/2)

def tag (v : Window.Raw) (j : ℕ) : Fin (G.D j).t := (G.D j).tag (G.port v.low j)

/-- One sampled palette vector for each raw context. -/
abbrev Palette (v : Window.Raw) := (j : ↑(G.activeSlots v.era)) → Fin (G.D j).K

theorem card_palette (v : Window.Raw) : Fintype.card (G.Palette v) = ∏ j ∈ G.activeSlots v.era, (G.D j).K := by
  classical
  rw [Fintype.card_pi]; simp [Finset.prod_attach _ (fun j ↦ (G.D j).K)]

/-- Trimmed table. Values outside the active window are never used. -/
def tab (v : Window.Raw) (k : G.Palette v) : Window.Table G.radix where
  digits j := if h : j ∈ G.activeSlots v.era then (G.D j).cell (G.tag v j) (k ⟨j,h⟩) else ∅
  digit_lt {j a} h := by
    split at h
    · exact (G.D j).cell_lt _ _ _ h
    · simp at h

@[simp] lemma tab_digits (v : Window.Raw) (k : G.Palette v) {j : ℕ} (h : j ∈ G.activeSlots v.era) :
    (G.tab v k).digits j = (G.D j).cell (G.tag v j) (k ⟨j,h⟩) := dif_pos h

/-- Untrimmed table. -/
def fullTab (v : Window.Raw) : Window.Table G.radix where
  digits j := (G.D j).raw (G.tag v j)
  digit_lt {j _a} h := (G.D j).raw_lt _ _ h

/-- The color vector required to retain x at the indicated raw vertex. -/
def observed (v : Window.Raw) (x : ℕ) : G.Palette v :=
  fun j ↦ (G.D j).mark (G.tag v j) (G.digit x j)

/-- Untrimmed graph membership tests for x, with tags from the supplied vertex. -/
def passes (v : Window.Raw) (x : ℕ) : Prop :=
  ∀ j ∈ G.activeSlots v.era, G.digit x j ∈ (G.D j).raw (G.tag v j)

lemma tests_iff (v : Window.Raw) (x : ℕ) (k : G.Palette v) :
    (∀ j, G.lo v.era ≤ j → j < G.hi v.era → G.digit x j ∈ (G.tab v k).digits j) ↔
      G.passes v x ∧ k = G.observed v x := by
  constructor
  · intro h
    have hp (j : ℕ) (hj : j ∈ G.activeSlots v.era) := by
      have hh := h j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
      rw [G.tab_digits _ _ hj] at hh
      exact Layer.Family.mem_cell.mp hh
    exact ⟨fun j hj ↦ (hp j hj).1, funext fun j ↦ (hp j j.2).2.symm⟩
  · rintro ⟨hp,rfl⟩ j hl hh
    have hj : j ∈ G.activeSlots v.era := mem_Ico.mpr ⟨hl,hh⟩
    rw [G.tab_digits _ _ hj, Layer.Family.mem_cell]
    exact ⟨hp j hj,rfl⟩

abbrev Ω := (v : Window.Raw) → Option (G.Palette v)

/-- Assign an actual subset of naturals to every outcome. -/
def A (ω : G.Ω) : Set ℕ :=
  G.layout.actual (fun v ↦ (ω v).isSome) (fun v ↦ G.tab v ((ω v).getD 0))

lemma mem_A (ω : G.Ω) (x : ℕ) : x ∈ G.A ω ↔
    0 < x ∧ G.passes (G.ctx x) x ∧ ω (G.ctx x) = some (G.observed (G.ctx x) x) := by
  change (0 < x ∧ (ω (G.ctx x)).isSome ∧
      ∀ j, G.lo (G.ctx x).era ≤ j → j < G.hi (G.ctx x).era →
        G.digit x j ∈ (G.tab (G.ctx x) ((ω (G.ctx x)).getD 0)).digits j) ↔ _
  rw [G.tests_iff]
  cases h : ω (G.ctx x) <;> simp

abbrev fiber (v : Window.Raw) (k : G.Palette v) :=
  (G.tab v k).fiber (G.lo v.era) (G.len v.era) v.low v.top
abbrev fullFiber (v : Window.Raw) := Window.rawSet G.lo G.len G.fullTab v

/-- Ordered multiplicity of two specified, active, colored frames (no selection probabilities). -/
def frameWeight (n : ℕ) (v w : Window.Raw) (k : G.Palette v) (l : G.Palette w) : ℕ :=
  Carry.kernel 1 (G.fiber v k) (G.fiber w l) n 0 0

/-- Observable contribution of two frames. -/
def edge (n : ℕ) (v w : Window.Raw) (op : Option (G.Palette v)) (op' : Option (G.Palette w)) : ℕ :=
  match op, op' with
  | some k, some l => G.frameWeight n v w k l
  | _, _ => 0

/-- Exact finite expansion of the representation function. -/
lemma sumRep_A (ω : G.Ω) {n M : ℕ} (hn : n ≤ M) :
    AdditiveCombinatorics.sumRep (G.A ω) n = ∑ v ∈ G.layout.frames M, ∑ w ∈ G.layout.frames M,
      G.edge n v w (ω v) (ω w) := by
  classical
  rw [A, G.layout.sumRep_actual _ _ hn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Finset.sum_filter]
  cases hv : ω v <;> simp [hv, edge, frameWeight, fiber, Window.rawSet]
  all_goals
    apply Finset.sum_congr rfl
    intro w _
    cases ω w <;> simp

end World
end Erdos66
