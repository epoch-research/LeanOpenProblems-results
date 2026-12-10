import Submission.E571.GrowthTest
import Submission.E571.GrowthSplice
import Submission.E571.SamplingDefs

/-! # The two fiber bounds for strict growth

The first count fixes all ordinary side roots **and the first center**. In
an environment only the roots are fixed. A large environment fiber would
therefore give many different first-center colors, so the second selection
has a free first center. Both selections retain actual row indices.
-/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel.Growth

private theorem exists_two_rows {b : ℕ} (hb : 2 ≤ b) : ∃ i j : Fin b, i ≠ j :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩

/-- Choose actual representatives of `N` different colors, even when the
fibers of the color map have different sizes. -/
private theorem exists_distinct_colors {X V : Type*} [Finite X] (color : X → V) {D N : ℕ}
    (bound : ∀ w, Nat.card {x // color x = w} ≤ D) (large : D * N < Nat.card X) :
    ∃ rep : Fin N → X, Injective (color ∘ rep) := by
  classical
  let := Fintype.ofFinite X
  let colors := univ.image color
  have size : Nat.card X ≤ D * colors.card := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    exact card_le_mul_card_image univ D fun w _ => by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using bound w
  have enough : N ≤ colors.card := by
    by_contra! small
    exact large.not_ge (size.trans (Nat.mul_le_mul_left D small.le))
  obtain ⟨c, hc⟩ := Embedding.exists_of_card_le_finset (α := Fin N) (s := colors)
    (by simpa only [Fintype.card_fin] using enough)
  have present (j : Fin N) : ∃ x, color x = c j := by
    obtain ⟨x, _, hx⟩ := mem_image.mp (hc ⟨j, rfl⟩)
    exact ⟨x, hx⟩
  choose rep hrep using present
  exact ⟨rep, fun i j hij => c.injective ((hrep i).symm.trans (hij.trans (hrep j)))⟩

variable {K : Kernel} {k : ℕ} {I S : Finset K.A} {v u : K.A} {σ : K.A → K.A}
variable {β : ℝ} {H : HostSeq β} (g : K.Growth I S v u)
local notation "T" => K.GraphOn k (K.side k S)

/-- The boundary center as a coordinate of the ordinary side. -/
abbrev firstCenter (k : ℕ) : ↥(K.side k S) := ⟨K.center k v, g.boundary.inside⟩

/-- Side maps at specified values of the roots and of the first center. -/
abbrev FirstFiber {V : Type*} (G : SimpleGraph V) (P : (↥(K.side k S) → V) → Prop)
    (roots : ↥S → V) (w : V) :=
  {q : T →g G // P q ∧ (∀ x, q (K.sideRoot k S x) = roots x) ∧ q (g.firstCenter k) = w}

variable (selection : HasSelection (K.side k S)) {B : ℕ}
variable {P : ∀ i, (↥(K.side k S) → H.V i) → Prop}
variable (closes : ∀ (i b : ℕ), B < b → ∀ (f : Fin b → K.GraphOn k (K.side k S) →g H.G i) (pin : Set (K.Role k)),
  (∀ j, P i (f j)) → Aligned (K.side k S) pin (fun j => f j) → K.PathClosed k S pin)
include selection closes

/-- Uniform first-center fiber bound after the short-path and ordinary child
tests. The side need not have any eligible child; a family large enough for
selection would itself produce one. -/
theorem exists_firstFiber_bound (n : K.GrowthChild S v → ℕ)
    (inj : ∀ i f, P i f → Injective f) :
    ∃ D : ℕ, ∀ i roots w,
      Nat.card (g.FirstFiber (H.G i) (g.SideKept n (H.G i) (P i)) roots w) ≤ D := by
  classical
  let b := max B (univ.sup n) + 2
  obtain ⟨D, select⟩ := selection b
  refine ⟨D, ?_⟩
  intro i roots w
  let F := g.FirstFiber (H.G i) (g.SideKept n (H.G i) (P i)) roots w
  change Nat.card F ≤ D
  by_contra! large
  let maps (q : F) : ↥(K.side k S) → H.V i := q.val
  have distinct : Injective maps := fun _ _ he => Subtype.ext (DFunLike.coe_injective he)
  obtain ⟨pin, ix, outside, aligned⟩ := select maps distinct large.le
  let rows (j : Fin b) := (ix j).val
  obtain ⟨j₀, j₁, hne⟩ := exists_two_rows (b := b) (by dsimp only [b]; omega)
  have anchors (x : K.A) (hx : x ∈ S) : K.anchor k x ∈ pin :=
    aligned.pin_of_eq (x := K.sideRoot k S ⟨x, hx⟩) hne
      (((ix j₀).prop.2.1 _).trans ((ix j₁).prop.2.1 _).symm)
  have fixed : K.center k v ∈ pin := aligned.pin_of_eq (x := g.firstCenter k) hne
    ((ix j₀).prop.2.2.trans (ix j₁).prop.2.2.symm)
  have pass (j : Fin b) : P i (rows j) := (ix j).prop.1.1
  have closed := closes i b (by dsimp only [b]; omega) rows pin pass aligned
  obtain ⟨J, tile, miss, event⟩ := closed.exists_cut_flagEvent anchors outside g.boundary fixed rows
    (fun j => inj i _ (pass j)) aligned
  let child : K.GrowthChild S v := ⟨J, tile.region, tile.sub, miss⟩
  have small : n child < b := by
    have : n child ≤ univ.sup n := le_sup (mem_univ child)
    dsimp only [b]; omega
  exact (ix j₀).prop.1.2 ⟨child, event (n child) small j₀⟩

/-- Uniform environment bound. From a fiber larger than `D * N` take one
map per distinct first color, then select by the ordinary side restrictions.
Splicing at the tile through `v` contradicts successor pruning on that row. -/
theorem exists_envFiber_bound (hk : 2 ≤ k) (hσ : K.Decoration I σ) (m : K.GrowthPart S v → ℕ)
    {L D : ℕ} (budget : ∀ J, m J + Nat.card (K.Role k) ≤ L)
    (first : ∀ i roots w, Nat.card (g.FirstFiber (H.G i) (P i) roots w) ≤ D) :
    ∃ C : ℕ, ∀ i p r, Nat.card (K.EnvFiber k I σ S v u (G := H.G i)
      (g.ExtKept hk hσ m L (H.G i) (P i)) p r) ≤ C := by
  classical
  let b := max B (univ.sup m) + 2
  obtain ⟨N, select⟩ := selection b
  refine ⟨D * N, ?_⟩
  intro i p r
  let Good := g.ExtKept hk hσ m L (H.G i) (P i)
  let X := K.EnvFiber k I σ S v u (G := H.G i) Good p r
  change Nat.card X ≤ D * N
  by_contra! large
  let color (x : X) := x.val (g.sideCopy hk σ (g.firstCenter k))
  have bound (w : H.V i) : Nat.card {x : X // color x = w} ≤ D :=
    (g.envFiber_color_card_le Good p r hk (P i) (fun x => x.prop.1.side) w).trans (first i _ w)
  obtain ⟨rep, diff⟩ := exists_distinct_colors color bound large
  let side (j : Fin N) := (rep j).val.comp (g.sideCopy hk σ).toHom
  have distinct : Injective (fun j x => side j x) := fun _ _ he => diff (congrFun he (g.firstCenter k))
  obtain ⟨pin, ix, _, aligned⟩ := select (fun j x => side j x) distinct (by simp)
  let x (j : Fin b) : X := rep (ix j)
  let rows (j : Fin b) := (x j).val
  obtain ⟨j₀, j₁, hne⟩ := exists_two_rows (b := b) (by dsimp only [b]; omega)
  have anchors (z : K.A) (hz : z ∈ S) : K.anchor k z ∈ pin :=
    aligned.pin_of_eq (x := K.sideRoot k S ⟨z, hz⟩) hne
      ((g.envFiber_roots Good p r hk (x j₀) _).trans (g.envFiber_roots Good p r hk (x j₁) _).symm)
  have free : K.center k v ∉ pin := fun hp =>
    hne (ix.injective (diff (aligned.fixed j₀ j₁ (g.firstCenter k) hp)))
  have closed := closes i b (by dsimp only [b]; omega) (fun j => side (ix j)) pin
    (fun j => (x j).prop.1.side) aligned
  obtain ⟨J, hv, tile⟩ := closed.exists_tile anchors g.boundary.inside free
  let next : K.GrowthPart S v := ⟨J, tile.region, tile.sub, hv⟩
  have small : m next < b := by
    have : m next ≤ univ.sup m := le_sup (mem_univ next)
    dsimp only [b]; omega
  have frozen (j : Fin b) (a) : rows j (K.remainderCopy k I σ S v u a) = p a :=
    ((envKey_eq_iff ..).mp (x j).prop.2).1 a
  have ample := g.splice_flagAmple hk hσ tile hv rows (fun j => (x j).prop.1.inj)
    (fun l j a => (frozen l a).trans (frozen j a).symm) (fun j => (x j).prop.1.old)
    aligned anchors small (budget next) j₀
  exact (x j₀).prop.1.noSuccessor ⟨next, ample⟩

end Erdos571.Upper.Kernel.Growth
