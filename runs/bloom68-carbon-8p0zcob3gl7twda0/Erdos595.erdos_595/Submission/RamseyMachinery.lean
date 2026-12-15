import FormalConjecturesUtil
import Submission.ConeGraph

/-!
# Ramsey & Structural Machinery for Erdős Problem 595

Verified pure-ZFC building blocks (`0` `sorry`s) connecting `ConeGraph` to
`Erdos595.IsCountableUnionOfTriangleFree`:
1. Exact equivalence between `¬(∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i)`
   and monochromatic triangle forcing under every `ℕ`-coloring of `Sym2 V`.
2. Universal Cone Obstruction Criterion reducing `Erdos595` on `coneGraph Γ` to bounded
   triangle-free sets `B` with empty cone-extension space `𝒜_ℕ(B, c) = ∅`.
3. Shift graph `shiftGraph α` (`Sh_2(α)`): `CliqueFree 3` and the 6-line Pigeonhole proof that no
   proper `C`-vertex-coloring exists whenever `α` does not inject into `Set C`.
4. Universal Binary-Projection Theorem: if a binary partition `π : ℕ → Bool` is constant on backward
   edge-colors at every vertex of an ordered subgraph `B`, then `𝒜_ℕ(B, c) ≠ ∅`.
-/

open SimpleGraph Set

universe u v

namespace Erdos595

namespace RamseyMachinery

open ConeGraph

/-- Helper: `G.CliqueFree 3` iff `G` has no 3 pairwise-adjacent vertices. -/
theorem cliqueFree_three_iff {V : Type u} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ¬ ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z := by
  classical
  constructor
  · intro h ⟨x, y, z, hxy, hyz, hxz⟩
    refine h ({x, y, z} : Finset V) ?_
    rw [SimpleGraph.is3Clique_iff]
    exact ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  · intro h t ht
    rw [SimpleGraph.is3Clique_iff] at ht
    rcases ht with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    exact h ⟨x, y, z, hxy, hyz, hxz⟩

/-- Exact Ramsey characterization: `G` is NOT a countable union of triangle-free graphs iff
every `ℕ`-coloring of `Sym2 V` produces a monochromatic triangle in `G`. -/
theorem not_countableUnion_triangleFree_iff {V : Type u} (G : SimpleGraph V) :
    (¬ ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) ↔
      ∀ c : Sym2 V → ℕ, ∃ x y z : V,
        G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
          c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z) := by
  classical
  constructor
  · intro hnot c
    by_contra hno
    refine hnot ⟨fun i =>
      { Adj := fun u w => G.Adj u w ∧ c s(u, w) = i
        symm := ⟨fun _ _ ⟨hadj, hc⟩ => ⟨G.symm hadj, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun _ ⟨hadj, _⟩ => G.ne_of_adj hadj rfl⟩ }, ?_, ?_⟩
    · intro i
      rw [cliqueFree_three_iff]
      rintro ⟨x, y, z, ⟨hxy, cxy⟩, ⟨hyz, cyz⟩, ⟨hxz, cxz⟩⟩
      exact hno ⟨x, y, z, hxy, hyz, hxz, cxy.trans cyz.symm, cyz.trans cxz.symm⟩
    · ext u w
      simp only [SimpleGraph.iSup_adj]
      exact ⟨fun h => ⟨c s(u, w), h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  · intro hramsey ⟨H, hcf, hG⟩
    let c : Sym2 V → ℕ := fun e =>
      if h : ∃ i, e ∈ (H i).edgeSet then Classical.choose h else 0
    obtain ⟨x, y, z, hxy, hyz, hxz, hc1, hc2⟩ := hramsey c
    have mem_iSup : ∀ {u w : V}, G.Adj u w → ∃ i, (H i).Adj u w := by
      intro u w hadj
      rw [hG, SimpleGraph.iSup_adj] at hadj
      exact hadj
    have edge_spec : ∀ {u w : V}, G.Adj u w → (H (c s(u, w))).Adj u w := by
      intro u w hadj
      have hex' : ∃ i, s(u, w) ∈ (H i).edgeSet := by
        obtain ⟨i, hi⟩ := mem_iSup hadj
        exact ⟨i, hi⟩
      dsimp [c]
      rw [dif_pos hex']
      exact Classical.choose_spec hex'
    let k := c s(x, y)
    have hkxy : (H k).Adj x y := edge_spec hxy
    have hkyz : (H k).Adj y z := by
      have := edge_spec hyz
      rwa [← hc1] at this
    have hkxz : (H k).Adj x z := by
      have := edge_spec hxz
      rwa [← hc2, ← hc1] at this
    exact (cliqueFree_three_iff (H k)).mp (hcf k) ⟨x, y, z, hkxy, hkyz, hkxz⟩

/-- Universal Cone Obstruction Criterion: if under every monochromatic-triangle-free coloring `c`
of `coneGraph Γ` there is a stage-bounded triangle-free set `B` admitting no valid cone-extension
`d : ConeVert Γ → ℕ`, then `coneGraph Γ` is not a countable union of triangle-free graphs. -/
theorem coneGraph_not_countableUnion_of_obstruction {Γ : Type u} [LinearOrder Γ] [WellFoundedLT Γ]
    (hobs : ∀ c : Sym2 (ConeVert Γ) → ℕ,
      (¬ ∃ x y z : ConeVert Γ,
        (coneGraph Γ).Adj x y ∧ (coneGraph Γ).Adj y z ∧
        (coneGraph Γ).Adj x z ∧ c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z)) →
      ∃ (a : Γ) (B : Set (ConeVert Γ)),
        (∀ u ∈ B, u.1 < a) ∧
        (¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B,
          (coneGraph Γ).Adj p q ∧ (coneGraph Γ).Adj q r ∧
          (coneGraph Γ).Adj p r) ∧
        (∀ d : ConeVert Γ → ℕ,
          ∃ x ∈ B, ∃ y ∈ B, (coneGraph Γ).Adj x y ∧
            d x = c s(x, y) ∧ d y = c s(x, y))) :
    ¬ ∃ H : ℕ → SimpleGraph (ConeVert Γ),
        (∀ i, (H i).CliqueFree 3) ∧ coneGraph Γ = ⨆ i, H i := by
  rw [not_countableUnion_triangleFree_iff]
  intro c
  by_contra hno
  obtain ⟨a, B, hlt, htri, hkill⟩ := hobs c hno
  let w := coneOver a B
  obtain ⟨x, hxB, y, hyB, hxy, hdx, hdy⟩ := hkill (fun u => c s(u, w))
  have hxw : (coneGraph Γ).Adj x w :=
    (coneOver_adj_iff a B htri (hlt x hxB)).mpr hxB
  have hyw : (coneGraph Γ).Adj y w :=
    (coneOver_adj_iff a B htri (hlt y hyB)).mpr hyB
  exact hno ⟨x, y, w, hxy, hyw, hxw, hdx.symm.trans hdy, hdy.trans hdx.symm⟩

/-- Vertices of the order-2 shift graph `Sh_2(α)` are strictly increasing pairs `(x, y)` (`x < y`). -/
abbrev ShiftVert (α : Type u) [Preorder α] : Type u :=
  {p : α × α // p.1 < p.2}

/-- Order-2 Specker–Erdős–Hajnal shift graph `Sh_2(α)`. -/
def shiftGraph (α : Type u) [Preorder α] : SimpleGraph (ShiftVert α) where
  Adj u w := u.1.2 = w.1.1 ∨ w.1.2 = u.1.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by
    rcases h with heq | heq <;> exact lt_irrefl u.1.1 (heq ▸ u.2)⟩

/-- `shiftGraph α` is strictly triangle-free (`CliqueFree 3`) for every linear order `α`. -/
theorem shiftGraph_cliqueFree_three (α : Type u) [LinearOrder α] :
    (shiftGraph α).CliqueFree 3 := by
  rw [cliqueFree_three_iff]
  rintro ⟨u, v, w, huv, hvw, huw⟩
  change u.1.2 = v.1.1 ∨ v.1.2 = u.1.1 at huv
  change v.1.2 = w.1.1 ∨ w.1.2 = v.1.1 at hvw
  change u.1.2 = w.1.1 ∨ w.1.2 = u.1.1 at huw
  rcases huv with huv1 | huv2 <;> rcases hvw with hvw1 | hvw2 <;> rcases huw with huw1 | huw2
  · have : u.1.2 < w.1.1 := by rw [← hvw1, huv1]; exact v.2
    exact ne_of_lt this huw1
  · have hlt : u.1.1 < w.1.2 :=
      lt_trans (lt_trans u.2 (by rw [huv1]; exact v.2)) (by rw [hvw1]; exact w.2)
    exact ne_of_lt hlt huw2.symm
  · have : u.1.2 = w.1.2 := huv1.trans hvw2.symm
    exact ne_of_lt w.2 (huw1.symm.trans this).symm
  · exact ne_of_lt v.2 (hvw2.trans (huw2.symm.trans huv1)).symm
  · exact ne_of_lt v.2 (huv2.symm.trans (huw1.trans hvw1.symm))
  · have : u.1.1 = w.1.1 := huv2.symm.trans hvw1
    exact ne_of_lt w.2 (this.symm.trans huw2).symm
  · have hlt : w.1.2 < u.1.1 :=
      lt_trans (by rw [← hvw2]; exact v.2) (by rw [← huv2]; exact u.2)
    exact ne_of_lt (lt_trans w.2 (lt_trans hlt u.2)) huw1.symm
  · have : w.1.2 < u.1.1 := by rw [← huv2, hvw2]; exact v.2
    exact ne_of_lt this huw2

/-- 6-line Pigeonhole Chromatic Uncountability Theorem: if `α` does not inject into `Set C`,
then `shiftGraph α` has no proper vertex coloring by `C`. -/
theorem shiftGraph_not_colorable_of_not_injective {α : Type u} [LinearOrder α] {C : Type v}
    (hcard : ¬ ∃ F : α → Set C, Function.Injective F) (g : ShiftVert α → C) :
    ∃ u w : ShiftVert α, (shiftGraph α).Adj u w ∧ g u = g w := by
  by_contra hproper
  have hproper' : ∀ u w : ShiftVert α, (shiftGraph α).Adj u w → g u ≠ g w :=
    fun u w hadj heq => hproper ⟨u, w, hadj, heq⟩
  let S : α → Set C := fun b => {c : C | ∃ (a : α) (h : a < b), g ⟨(a, b), h⟩ = c}
  refine hcard ⟨S, ?_⟩
  intro b₁ b₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : g ⟨(b₁, b₂), hlt⟩ ∈ S b₂ := ⟨b₁, hlt, rfl⟩
    rw [← heq] at hmem
    rcases hmem with ⟨a, hab₁, hga⟩
    exact hproper' ⟨(a, b₁), hab₁⟩ ⟨(b₁, b₂), hlt⟩ (Or.inl rfl) hga
  · have hmem : g ⟨(b₂, b₁), hgt⟩ ∈ S b₁ := ⟨b₂, hgt, rfl⟩
    rw [heq] at hmem
    rcases hmem with ⟨a, hab₂, hga⟩
    exact hproper' ⟨(a, b₂), hab₂⟩ ⟨(b₂, b₁), hgt⟩ (Or.inl rfl) hga

/-- Universal Binary-Projection Theorem: if `π : ℕ → Bool` is surjective (`π a₀ = false`,
`π a₁ = true`) and at every vertex `v ∈ B` all backward edge colors in `B` have the same
`π`-image `ε v`, then `B` admits a 2-valued cone-extension `d : V → ℕ` avoiding monochromatic
triangles. -/
theorem binary_projection_cone_extension {V : Type u} [LinearOrder V] (G : SimpleGraph V)
    (B : Set V) (c : Sym2 V → ℕ) (π : ℕ → Bool) (a₀ a₁ : ℕ)
    (ha₀ : π a₀ = false) (ha₁ : π a₁ = true)
    (ε : V → Bool)
    (hmono : ∀ ⦃u v : V⦄, u ∈ B → v ∈ B → u < v → G.Adj u v → π (c s(u, v)) = ε v) :
    ∃ d : V → ℕ, ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → ¬ (d x = c s(x, y) ∧ d y = c s(x, y)) := by
  refine ⟨fun v => if ε v then a₀ else a₁, ?_⟩
  intro x hx y hy hxy ⟨hdx, hdy⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hπ := hmono hx hy hlt hxy
    rw [← hdy] at hπ
    cases hε : ε y <;> simp [hε, ha₀, ha₁] at hπ
  · exact G.ne_of_adj hxy rfl
  · have hπ := hmono hy hx hgt (G.symm hxy)
    rw [Sym2.eq_swap, ← hdx] at hπ
    cases hε : ε x <;> simp [hε, ha₀, ha₁] at hπ

end RamseyMachinery

end Erdos595
