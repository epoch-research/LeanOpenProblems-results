import FormalConjecturesUtil
import Submission.PCFTheory.ClubGuessing

/-!
# Universal `K₄`-Free Graph with Lower Cutoffs
-/

open SimpleGraph Set Cardinal Ordinal

namespace Erdos595

/-- Raw vertices of the universal `K₄`-free graph with lower cutoffs and `Type 0`-indexed neighborhoods. -/
inductive RawV : Type 1
  | mk (lvl : Ordinal.{0}) (eps : Ordinal.{0}) (ι : Type 0) (nbrs : ι → RawV) : RawV

namespace RawV

def lvl : RawV → Ordinal.{0}
  | mk l _ _ _ => l

def eps : RawV → Ordinal.{0}
  | mk _ e _ _ => e

def ι : RawV → Type 0
  | mk _ _ I _ => I

def nbrs : (v : RawV) → v.ι → RawV
  | mk _ _ _ f => f

def nbrSet (v : RawV) : Set RawV :=
  range v.nbrs

@[simp]
theorem lvl_mk (l e : Ordinal.{0}) (I : Type 0) (f : I → RawV) :
    (mk l e I f).lvl = l := rfl

@[simp]
theorem eps_mk (l e : Ordinal.{0}) (I : Type 0) (f : I → RawV) :
    (mk l e I f).eps = e := rfl

theorem mem_nbrSet_iff {u v : RawV} : u ∈ v.nbrSet ↔ ∃ σ : v.ι, v.nbrs σ = u := Iff.rfl

/-- Raw adjacency relation on `RawV`. -/
def RawAdj (u v : RawV) : Prop :=
  u ≠ v ∧ (u ∈ v.nbrSet ∨ v ∈ u.nbrSet)

theorem rawAdj_symm : Std.Symm RawAdj :=
  ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩

theorem rawAdj_loopless : Std.Irrefl RawAdj :=
  ⟨fun _ h => h.1 rfl⟩

def rawG : SimpleGraph RawV where
  Adj := RawAdj
  symm := rawAdj_symm
  loopless := rawAdj_loopless

/-- A raw vertex is `Valid` if all its backward neighbors are valid, have level in `[eps, lvl)`,
and form a triangle-free set in `rawG`. -/
inductive Valid : RawV → Prop
  | intro {l e : Ordinal.{0}} {I : Type 0} {f : I → RawV}
      (hval : ∀ σ : I, Valid (f σ))
      (hb : ∀ σ : I, e ≤ (f σ).lvl ∧ (f σ).lvl < l)
      (htf : ∀ σ₁ σ₂ σ₃ : I,
        ¬(rawG.Adj (f σ₁) (f σ₂) ∧ rawG.Adj (f σ₂) (f σ₃) ∧ rawG.Adj (f σ₁) (f σ₃))) :
      Valid (mk l e I f)

theorem Valid.nbr_valid {v u : RawV} (hv : Valid v) (hu : u ∈ v.nbrSet) : Valid u := by
  cases hv with
  | intro hval _ _ =>
    obtain ⟨σ, rfl⟩ := hu
    exact hval σ

theorem Valid.eps_le_lvl {v u : RawV} (hv : Valid v) (hu : u ∈ v.nbrSet) : v.eps ≤ u.lvl := by
  cases hv with
  | intro _ hb _ =>
    obtain ⟨σ, rfl⟩ := hu
    exact (hb σ).1

theorem Valid.lvl_lt_lvl {v u : RawV} (hv : Valid v) (hu : u ∈ v.nbrSet) : u.lvl < v.lvl := by
  cases hv with
  | intro _ hb _ =>
    obtain ⟨σ, rfl⟩ := hu
    exact (hb σ).2

theorem Valid.not_triangle {v u₁ u₂ u₃ : RawV} (hv : Valid v)
    (h₁ : u₁ ∈ v.nbrSet) (h₂ : u₂ ∈ v.nbrSet) (h₃ : u₃ ∈ v.nbrSet) :
    ¬(rawG.Adj u₁ u₂ ∧ rawG.Adj u₂ u₃ ∧ rawG.Adj u₁ u₃) := by
  cases hv with
  | intro _ _ htf =>
    obtain ⟨σ₁, rfl⟩ := h₁
    obtain ⟨σ₂, rfl⟩ := h₂
    obtain ⟨σ₃, rfl⟩ := h₃
    exact htf σ₁ σ₂ σ₃

theorem Valid.lvl_ne_of_adj {u v : RawV} (hu : Valid u) (hv : Valid v) (h : rawG.Adj u v) :
    u.lvl ≠ v.lvl := by
  rcases h.2 with huv | hvu
  · exact (hv.lvl_lt_lvl huv).ne
  · exact (hu.lvl_lt_lvl hvu).ne.symm

theorem Valid.mem_nbrSet_of_adj_of_lt {u v : RawV} (hu : Valid u) (_hv : Valid v)
    (h : rawG.Adj u v) (hlt : u.lvl < v.lvl) : u ∈ v.nbrSet := by
  rcases h.2 with huv | hvu
  · exact huv
  · exact absurd (hu.lvl_lt_lvl hvu) hlt.asymm

end RawV

/-- The type of valid vertices of our `K₄`-free graph. -/
abbrev V : Type 1 := {v : RawV // v.Valid}

/-- The universal `K₄`-free graph on `V`. -/
def G : SimpleGraph V := RawV.rawG.induce {v : RawV | v.Valid}

namespace V

def lvl (v : V) : Ordinal.{0} := v.1.lvl
def eps (v : V) : Ordinal.{0} := v.1.eps
def nbrSet (v : V) : Set V := {u : V | u.1 ∈ v.1.nbrSet}

/-- Construct a vertex in `V` at level `l` with lower cutoff `e` and backward neighbors `f`. -/
def mk (l e : Ordinal.{0}) (I : Type 0) (f : I → V)
    (hb : ∀ σ : I, e ≤ (f σ).lvl ∧ (f σ).lvl < l)
    (htf : ∀ σ₁ σ₂ σ₃ : I,
      ¬(G.Adj (f σ₁) (f σ₂) ∧ G.Adj (f σ₂) (f σ₃) ∧ G.Adj (f σ₁) (f σ₃))) : V :=
  ⟨RawV.mk l e I (fun σ => (f σ).1),
    RawV.Valid.intro (fun σ => (f σ).2) hb htf⟩

@[simp]
theorem lvl_mk (l e : Ordinal.{0}) (I : Type 0) (f : I → V) (hb htf) :
    (mk l e I f hb htf).lvl = l := rfl

@[simp]
theorem eps_mk (l e : Ordinal.{0}) (I : Type 0) (f : I → V) (hb htf) :
    (mk l e I f hb htf).eps = e := rfl

theorem mem_nbrSet_mk {u : V} {l e : Ordinal.{0}} {I : Type 0} {f : I → V}
    {hb htf} : u ∈ (mk l e I f hb htf).nbrSet ↔ ∃ σ : I, f σ = u := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, Subtype.ext hσ⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩

theorem eps_le_lvl {v u : V} (hu : u ∈ v.nbrSet) : v.eps ≤ u.lvl :=
  v.2.eps_le_lvl hu

theorem lvl_lt_lvl {v u : V} (hu : u ∈ v.nbrSet) : u.lvl < v.lvl :=
  v.2.lvl_lt_lvl hu

theorem adj_of_mem_nbrSet {u v : V} (hu : u ∈ v.nbrSet) : G.Adj u v := by
  refine ⟨?_, Or.inl hu⟩
  intro h
  have hlt := lvl_lt_lvl hu
  have huv : u = v := Subtype.ext h
  rw [huv] at hlt
  exact hlt.false

theorem lvl_ne_of_adj {u v : V} (h : G.Adj u v) : u.lvl ≠ v.lvl :=
  u.2.lvl_ne_of_adj v.2 h

theorem mem_nbrSet_of_adj_of_lt {u v : V} (h : G.Adj u v) (hlt : u.lvl < v.lvl) :
    u ∈ v.nbrSet :=
  u.2.mem_nbrSet_of_adj_of_lt v.2 h hlt

theorem adj_iff_mem_nbrSet_of_lt {u v : V} (hlt : u.lvl < v.lvl) :
    G.Adj u v ↔ u ∈ v.nbrSet :=
  ⟨fun h => mem_nbrSet_of_adj_of_lt h hlt, adj_of_mem_nbrSet⟩

/-- Empty-neighborhood vertex at level `l`. -/
def empty (l : Ordinal.{0}) : V :=
  mk l l PEmpty PEmpty.elim (fun x => x.elim) (fun x => x.elim)

instance : Infinite V :=
  Infinite.of_injective (fun n : ℕ => empty n) (fun a b h => by
    have := congrArg lvl h
    simpa [empty] using this)

/-- `v` has no backward neighbors with level in `[a, b)`. -/
def HasNoNbrIn (v : V) (a b : Ordinal.{0}) : Prop :=
  ∀ u ∈ v.nbrSet, ¬(a ≤ u.lvl ∧ u.lvl < b)

theorem HasNoNbrIn.refl (v : V) (a : Ordinal.{0}) : HasNoNbrIn v a a :=
  fun _ _ ⟨h1, h2⟩ => (h1.trans_lt h2).false

theorem HasNoNbrIn.of_le {v : V} {a b : Ordinal.{0}} (hab : b ≤ a) : HasNoNbrIn v a b :=
  fun _ _ ⟨h1, h2⟩ => ((hab.trans h1).trans_lt h2).false

theorem HasNoNbrIn.trans {v : V} {a b c : Ordinal.{0}}
    (h1 : HasNoNbrIn v a b) (h2 : HasNoNbrIn v b c) : HasNoNbrIn v a c :=
  fun u hu ⟨hau, huc⟩ =>
    if hbu : u.lvl < b then h1 u hu ⟨hau, hbu⟩ else h2 u hu ⟨not_lt.mp hbu, huc⟩

theorem HasNoNbrIn.mono {v : V} {a a' b' b : Ordinal.{0}}
    (ha : a ≤ a') (hb : b' ≤ b) (h : HasNoNbrIn v a b) : HasNoNbrIn v a' b' :=
  fun u hu ⟨h1, h2⟩ => h u hu ⟨ha.trans h1, h2.trans_le hb⟩

theorem HasNoNbrIn.of_le_eps {v : V} {a b : Ordinal.{0}} (hb : b ≤ v.eps) :
    HasNoNbrIn v a b :=
  fun _ hu ⟨_, h2⟩ => ((hb.trans (eps_le_lvl hu)).trans_lt h2).false

theorem HasNoNbrIn.of_lvl_le {v : V} {a b : Ordinal.{0}} (ha : v.lvl ≤ a) :
    HasNoNbrIn v a b :=
  fun _ hu ⟨h1, _⟩ => ((lvl_lt_lvl hu).trans_le (ha.trans h1)).false

/-- Every proper initial segment of `v`'s backward neighborhood has cardinality at most `μ`. -/
def BoundedBelow (μ : Cardinal.{0}) (v : V) : Prop :=
  ∀ α < v.lvl, #{σ : v.1.ι // (v.1.nbrs σ).lvl < α} ≤ μ

theorem BoundedBelow.empty (μ : Cardinal.{0}) (l : Ordinal.{0}) :
    BoundedBelow μ (V.empty l) := by
  intro α _
  have : IsEmpty {σ : (V.empty l).1.ι // ((V.empty l).1.nbrs σ).lvl < α} := ⟨fun x => x.1.elim⟩
  rw [Cardinal.mk_eq_zero]
  exact zero_le

/-- Direct Cofinality Dead-Zone Lemma (single vertex): If `v.BoundedBelow μ`, `1 < μ`, `μ < a.cof`,
and `v.lvl ≠ a`, then there is `ξ < a` such that `v.HasNoNbrIn ξ a` and `v.lvl < a → v.lvl < ξ`. -/
theorem exists_hasNoNbrIn_of_lt_cof {μ : Cardinal.{0}} {v : V} {a : Ordinal.{0}}
    (hb : v.BoundedBelow μ) (h1 : 1 ≤ μ) (hcof : μ < a.cof) (hne : v.lvl ≠ a) :
    ∃ ξ < a, v.HasNoNbrIn ξ a ∧ (v.lvl < a → v.lvl < ξ) := by
  have haLim : Order.IsSuccLimit a :=
    Ordinal.one_lt_cof_iff.mp (h1.trans_lt hcof)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨v.lvl + 1, haLim.succ_lt hlt,
      HasNoNbrIn.of_lvl_le (lt_add_one _).le, fun _ => lt_add_one _⟩
  · let S := {σ : v.1.ι // (v.1.nbrs σ).lvl < a}
    have hS : #S ≤ μ := hb a hgt
    have hS_lt : #S < a.cof := hS.trans_lt hcof
    have hsup : (⨆ σ : S, (v.1.nbrs σ).lvl) < a :=
      Ordinal.iSup_lt_of_lt_cof hS_lt (fun σ => σ.2)
    refine ⟨(⨆ σ : S, (v.1.nbrs σ).lvl) + 1, haLim.succ_lt hsup, ?_, fun h => (hgt.asymm h).elim⟩
    intro u ⟨σ, hσ⟩ ⟨h1, h2⟩
    have hu : (v.1.nbrs σ).lvl = u.lvl := congrArg RawV.lvl hσ
    have hle : (v.1.nbrs σ).lvl ≤ ⨆ τ : S, (v.1.nbrs τ).lvl :=
      le_ciSup (f := fun τ : S => (v.1.nbrs τ).lvl) Ordinal.bddAbove_of_small ⟨σ, hu.trans_lt h2⟩
    exact (hle.trans_lt (lt_add_one _)).not_ge (hu.symm ▸ h1)

/-- Direct Cofinality Dead-Zone Lemma (family of vertices): For any family `f : I → V` with
`#I < a.cof`, `1 ≤ μ`, and `μ < a.cof` such that each `f i` is `BoundedBelow μ` with `(f i).lvl ≠ a`,
there exists a common `ξ < a` such that `(f i).HasNoNbrIn ξ a` and `(f i).lvl < a → (f i).lvl < ξ`
for all `i : I`. -/
theorem exists_hasNoNbrIn_family_of_lt_cof {I : Type 0} {μ : Cardinal.{0}} {f : I → V}
    {a : Ordinal.{0}} (hI : #I < a.cof) (h1 : 1 ≤ μ) (hcof : μ < a.cof)
    (hb : ∀ i : I, (f i).BoundedBelow μ) (hne : ∀ i : I, (f i).lvl ≠ a) :
    ∃ ξ < a, ∀ i : I, (f i).HasNoNbrIn ξ a ∧ ((f i).lvl < a → (f i).lvl < ξ) := by
  choose ξ hξ_lt hξ_no hξ_lvl using fun i => exists_hasNoNbrIn_of_lt_cof (hb i) h1 hcof (hne i)
  have hsup : (⨆ i : I, ξ i) < a := Ordinal.iSup_lt_of_lt_cof hI hξ_lt
  refine ⟨⨆ i : I, ξ i, hsup, fun i => ?_⟩
  have hle : ξ i ≤ ⨆ j : I, ξ j := le_ciSup Ordinal.bddAbove_of_small i
  exact ⟨(hξ_no i).mono hle le_rfl, fun h => (hξ_lvl i h).trans_le hle⟩

/-- If `u.lvl < v.eps` and `u.lvl ≤ v.lvl`, then `u` and `v` are not adjacent in `G`. -/
theorem not_adj_of_lvl_lt_eps {u v : V} (h1 : u.lvl < v.eps) (h2 : u.lvl ≤ v.lvl) :
    ¬G.Adj u v := by
  intro hadj
  have hlt : u.lvl < v.lvl := h2.lt_of_ne (lvl_ne_of_adj hadj)
  have hmem : u ∈ v.nbrSet := mem_nbrSet_of_adj_of_lt hadj hlt
  exact (eps_le_lvl hmem).not_gt h1

/-- Support-Avoidance Common-Neighbor Wipeout: If `x.HasNoNbrIn u.eps u.lvl`, then `u` and `x` share no backward neighbors. -/
theorem disjoint_nbrSet_of_hasNoNbrIn {u x w : V} (hx : x.HasNoNbrIn u.eps u.lvl)
    (hwu : w ∈ u.nbrSet) (hwx : w ∈ x.nbrSet) : False :=
  hx w hwx ⟨eps_le_lvl hwu, lvl_lt_lvl hwu⟩

/-- Intersection-Independence Triangle-Freeness Criterion: If for every `i₃ : I`, the backward neighbors of `f i₃` in `range f` form an independent set in `G`, then `f` is triangle-free in `G`. -/
theorem not_triangle_of_indep_nbrSet {I : Type 0} {f : I → V}
    (hind : ∀ i₁ i₂ i₃ : I, f i₁ ∈ (f i₃).nbrSet → f i₂ ∈ (f i₃).nbrSet → ¬G.Adj (f i₁) (f i₂))
    (i₁ i₂ i₃ : I) :
    ¬(G.Adj (f i₁) (f i₂) ∧ G.Adj (f i₂) (f i₃) ∧ G.Adj (f i₁) (f i₃)) := by
  rintro ⟨h12, h23, h13⟩
  rcases lt_or_gt_of_ne (lvl_ne_of_adj h12) with hlt12 | hgt12
  · rcases lt_or_gt_of_ne (lvl_ne_of_adj h23) with hlt23 | hgt23
    · exact hind i₁ i₂ i₃ (mem_nbrSet_of_adj_of_lt h13 (hlt12.trans hlt23))
        (mem_nbrSet_of_adj_of_lt h23 hlt23) h12
    · exact hind i₁ i₃ i₂ (mem_nbrSet_of_adj_of_lt h12 hlt12)
        (mem_nbrSet_of_adj_of_lt h23.symm hgt23) h13
  · rcases lt_or_gt_of_ne (lvl_ne_of_adj h13) with hlt13 | hgt13
    · exact hind i₂ i₁ i₃ (mem_nbrSet_of_adj_of_lt h23 (hgt12.trans hlt13))
        (mem_nbrSet_of_adj_of_lt h13 hlt13) h12.symm
    · exact hind i₂ i₃ i₁ (mem_nbrSet_of_adj_of_lt h12.symm hgt12)
        (mem_nbrSet_of_adj_of_lt h13.symm hgt13) h23

/-- Disjoint-Support Intersection Triangle-Freeness Criterion: If for every `i₃ : I`, any two backward neighbors `f i₁, f i₂ ∈ (f i₃).nbrSet` with `(f i₁).lvl < (f i₂).lvl` satisfy `(f i₁).lvl < (f i₂).eps`, then `f` is triangle-free in `G`. -/
theorem not_triangle_of_disjoint_support {I : Type 0} {f : I → V}
    (hsupp : ∀ i₁ i₂ i₃ : I, f i₁ ∈ (f i₃).nbrSet → f i₂ ∈ (f i₃).nbrSet →
      (f i₁).lvl < (f i₂).lvl → (f i₁).lvl < (f i₂).eps)
    (i₁ i₂ i₃ : I) :
    ¬(G.Adj (f i₁) (f i₂) ∧ G.Adj (f i₂) (f i₃) ∧ G.Adj (f i₁) (f i₃)) := by
  refine not_triangle_of_indep_nbrSet (fun j₁ j₂ j₃ hj₁ hj₂ hadj => ?_) i₁ i₂ i₃
  rcases lt_or_gt_of_ne (lvl_ne_of_adj hadj) with hlt | hgt
  · exact not_adj_of_lvl_lt_eps (hsupp j₁ j₂ j₃ hj₁ hj₂ hlt) hlt.le hadj
  · exact not_adj_of_lvl_lt_eps (hsupp j₂ j₁ j₃ hj₂ hj₁ hgt) hgt.le hadj.symm

/-- Monochromatic-Triangle-Free Neighborhood Criterion: Under `hNoMono`, any family `f : I → V` in which every triangle is `c`-monochromatic is automatically triangle-free in `G`. -/
theorem not_triangle_of_noMono {I : Type 0} {f : I → V} {c : V → V → ℕ}
    (hNoMono : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z → ¬(c x y = c y z ∧ c x y = c x z))
    (hMono : ∀ i₁ i₂ i₃ : I, G.Adj (f i₁) (f i₂) → G.Adj (f i₂) (f i₃) → G.Adj (f i₁) (f i₃) →
      c (f i₁) (f i₂) = c (f i₂) (f i₃) ∧ c (f i₁) (f i₂) = c (f i₁) (f i₃))
    (i₁ i₂ i₃ : I) :
    ¬(G.Adj (f i₁) (f i₂) ∧ G.Adj (f i₂) (f i₃) ∧ G.Adj (f i₁) (f i₃)) := by
  rintro ⟨h12, h23, h13⟩
  exact hNoMono (f i₁) (f i₂) (f i₃) h12 h23 h13 (hMono i₁ i₂ i₃ h12 h23 h13)

/-- Construct a vertex in `V` directly from a `Small.{0}` triangle-free subset `S : Set V`. -/
noncomputable def mkOfSet (l e : Ordinal.{0}) (S : Set V) [Small.{0} S]
    (hb : ∀ u ∈ S, e ≤ u.lvl ∧ u.lvl < l)
    (htf : ∀ u₁ ∈ S, ∀ u₂ ∈ S, ∀ u₃ ∈ S,
      ¬(G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ ∧ G.Adj u₁ u₃)) : V :=
  mk l e (Shrink.{0} S) (fun σ => ((equivShrink S).symm σ).1)
    (fun σ => hb _ ((equivShrink S).symm σ).2)
    (fun σ₁ σ₂ σ₃ => htf _ ((equivShrink S).symm σ₁).2 _ ((equivShrink S).symm σ₂).2
      _ ((equivShrink S).symm σ₃).2)

@[simp]
theorem lvl_mkOfSet (l e : Ordinal.{0}) (S : Set V) [Small.{0} S] (hb htf) :
    (mkOfSet l e S hb htf).lvl = l := rfl

@[simp]
theorem eps_mkOfSet (l e : Ordinal.{0}) (S : Set V) [Small.{0} S] (hb htf) :
    (mkOfSet l e S hb htf).eps = e := rfl

@[simp]
theorem nbrSet_mkOfSet (l e : Ordinal.{0}) (S : Set V) [Small.{0} S] (hb htf) :
    (mkOfSet l e S hb htf).nbrSet = S := by
  ext u
  rw [mkOfSet, mem_nbrSet_mk]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ((equivShrink S).symm σ).2
  · intro hu
    exact ⟨equivShrink S ⟨u, hu⟩, by simp⟩

theorem boundedBelow_mkOfSet_of_le {μ : Cardinal.{0}} (l e : Ordinal.{0}) (S : Set V) [Small.{0} S]
    (hb htf) (hcard : #(Shrink.{0} S) ≤ μ) :
    (mkOfSet l e S hb htf).BoundedBelow μ := by
  intro α _
  exact (Cardinal.mk_subtype_le _).trans hcard

/-- Construct a vertex in `V` from a `Type 0`-indexed family `g : J → V` filtered by `P : J → Prop`. -/
def mkSub (l e : Ordinal.{0}) {J : Type 0} (g : J → V) (P : J → Prop)
    (hb : ∀ j : J, P j → e ≤ (g j).lvl ∧ (g j).lvl < l)
    (htf : ∀ j₁ j₂ j₃ : J, P j₁ → P j₂ → P j₃ →
      ¬(G.Adj (g j₁) (g j₂) ∧ G.Adj (g j₂) (g j₃) ∧ G.Adj (g j₁) (g j₃))) : V :=
  mk l e {j : J // P j} (fun x => g x.1)
    (fun x => hb x.1 x.2)
    (fun x₁ x₂ x₃ => htf x₁.1 x₂.1 x₃.1 x₁.2 x₂.2 x₃.2)

@[simp]
theorem lvl_mkSub (l e : Ordinal.{0}) {J : Type 0} (g : J → V) (P : J → Prop) (hb htf) :
    (mkSub l e g P hb htf).lvl = l := rfl

@[simp]
theorem eps_mkSub (l e : Ordinal.{0}) {J : Type 0} (g : J → V) (P : J → Prop) (hb htf) :
    (mkSub l e g P hb htf).eps = e := rfl

theorem mem_nbrSet_mkSub {u : V} {l e : Ordinal.{0}} {J : Type 0} {g : J → V} {P : J → Prop}
    {hb htf} : u ∈ (mkSub l e g P hb htf).nbrSet ↔ ∃ j : J, P j ∧ g j = u := by
  rw [mkSub, mem_nbrSet_mk]
  exact ⟨fun ⟨⟨j, hj⟩, h⟩ => ⟨j, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩⟩

theorem boundedBelow_mkSub_of_le {μ : Cardinal.{0}} (l e : Ordinal.{0}) {J : Type 0}
    (g : J → V) (P : J → Prop) (hb htf) (hJ : #J ≤ μ) :
    (mkSub l e g P hb htf).BoundedBelow μ := by
  intro _ _
  exact ((Cardinal.mk_subtype_le _).trans (Cardinal.mk_subtype_le _)).trans hJ

/-- Master Countable-Reflection Reduction Lemma (`578.tex` `(*)_ζ`): If `W ⊆ V_{<δ}` is a `Small.{0}`
triangle-free set such that for every countable `X ⊆ W`, `v_δ = mkOfSet δ 0 W hb htf` reflects to
some `γ ∈ W` over `X`, then `hNoMono` yields `False`. -/
theorem false_of_countable_reflection {δ : Ordinal.{0}} {W : Set V} [Small.{0} W]
    (hb : ∀ u ∈ W, 0 ≤ u.lvl ∧ u.lvl < δ)
    (htf : ∀ u₁ ∈ W, ∀ u₂ ∈ W, ∀ u₃ ∈ W, ¬(G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ ∧ G.Adj u₁ u₃))
    {c : V → V → ℕ}
    (hNoMono : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z → ¬(c x y = c y z ∧ c x y = c x z))
    (hrefl : ∀ X : Set V, X ⊆ W → X.Countable →
      ∃ γ ∈ W, ∀ x ∈ X, x ∈ γ.nbrSet ∧ c x γ = c x (mkOfSet δ 0 W hb htf)) :
    False := by
  set vδ := mkOfSet δ 0 W hb htf
  have hvδ_nbr : vδ.nbrSet = W := nbrSet_mkOfSet δ 0 W hb htf
  have hstar : ∃ ζ : ℕ, ∀ X : Set V, X ⊆ W → X.Countable →
      ∃ γ ∈ W, c γ vδ = ζ ∧ ∀ x ∈ X, x ∈ γ.nbrSet ∧ c x γ = c x vδ := by
    by_contra! h
    choose X hXW hXcnt hXno using h
    have hU_sub : (⋃ ζ : ℕ, X ζ) ⊆ W := iUnion_subset hXW
    have hU_cnt : (⋃ ζ : ℕ, X ζ).Countable := countable_iUnion hXcnt
    obtain ⟨γ, hγW, hγ⟩ := hrefl (⋃ ζ : ℕ, X ζ) hU_sub hU_cnt
    obtain ⟨x, hx, hx_ne⟩ := hXno (c γ vδ) γ hγW rfl
    obtain ⟨h1, h2⟩ := hγ x (mem_iUnion.mpr ⟨c γ vδ, hx⟩)
    exact hx_ne h1 h2
  obtain ⟨ζ, hζ⟩ := hstar
  obtain ⟨γ₀, hγ₀W, hγ₀c, -⟩ := hζ ∅ (empty_subset _) countable_empty
  obtain ⟨γ₁, hγ₁W, hγ₁c, hγ₁⟩ := hζ {γ₀} (singleton_subset_iff.mpr hγ₀W) (countable_singleton _)
  obtain ⟨h01_nbr, h01_c⟩ := hγ₁ γ₀ (mem_singleton _)
  have hadj01 : G.Adj γ₀ γ₁ := adj_of_mem_nbrSet h01_nbr
  have hadj1δ : G.Adj γ₁ vδ := adj_of_mem_nbrSet (hvδ_nbr.symm ▸ hγ₁W)
  have hadj0δ : G.Adj γ₀ vδ := adj_of_mem_nbrSet (hvδ_nbr.symm ▸ hγ₀W)
  exact hNoMono γ₀ γ₁ vδ hadj01 hadj1δ hadj0δ
    ⟨by rw [h01_c, hγ₀c, hγ₁c], by rw [h01_c]⟩

/-- Cantor Set-of-Colors Window Reflection Lemma: If `W = ⋃ α, W α` is a `Small.{0}` triangle-free
union of `#I > 2 ^ ℵ₀` windows below `δ` such that for all `α < β` and every countable `X ⊆ W α`,
`v_δ = mkOfSet δ b₀ (⋃ α, W α) hb htf` reflects to some `γ₁ ∈ W β` over `X`, then `hNoMono` yields `False`. -/
theorem false_of_window_reflection {I : Type 0} [LinearOrder I]
    (hI : (2 : Cardinal.{0}) ^ ℵ₀ < #I) {δ b₀ : Ordinal.{0}}
    {W : I → Set V} [∀ α, Small.{0} (W α)]
    (hb : ∀ u ∈ (⋃ α, W α), b₀ ≤ u.lvl ∧ u.lvl < δ)
    (htf : ∀ u₁ ∈ (⋃ α, W α), ∀ u₂ ∈ (⋃ α, W α), ∀ u₃ ∈ (⋃ α, W α),
      ¬(G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ ∧ G.Adj u₁ u₃))
    {c : V → V → ℕ}
    (hNoMono : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z → ¬(c x y = c y z ∧ c x y = c x z))
    (hrefl : ∀ α β : I, α < β →
      ∀ X : Set V, X ⊆ W α → X.Countable →
        ∃ γ₁ ∈ W β, ∀ x ∈ X, x ∈ γ₁.nbrSet ∧ c x γ₁ = c x (mkOfSet δ b₀ (⋃ α, W α) hb htf)) :
    False := by
  set vδ := mkOfSet δ b₀ (⋃ α, W α) hb htf
  have hvδ_nbr : vδ.nbrSet = ⋃ α, W α := nbrSet_mkOfSet δ b₀ (⋃ α, W α) hb htf
  let S : I → Set ℕ := fun α => {k : ℕ | ∃ u ∈ W α, c u vδ = k}
  have hnot_inj : ¬Function.Injective S := by
    intro hinj
    have hle : #I ≤ #(Set ℕ) := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_set, Cardinal.mk_nat] at hle
    exact hI.not_ge hle
  obtain ⟨α, β, hS_eq, hne⟩ := Function.not_injective_iff.mp hnot_inj
  wlog hlt : α < β generalizing α β
  · exact this β α hS_eq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  choose x hxW hxc using fun k : S α => k.2
  let X : Set V := range x
  have hXW : X ⊆ W α := by
    rintro _ ⟨k, rfl⟩
    exact hxW k
  have hXcnt : X.Countable := countable_range x
  obtain ⟨γ₁, hγ₁W, hγ₁⟩ := hrefl α β hlt X hXW hXcnt
  have hk_mem_β : c γ₁ vδ ∈ S β := ⟨γ₁, hγ₁W, rfl⟩
  have hk_mem_α : c γ₁ vδ ∈ S α := hS_eq.symm ▸ hk_mem_β
  let kStar : S α := ⟨c γ₁ vδ, hk_mem_α⟩
  have hxStar_mem : x kStar ∈ X := mem_range_self kStar
  obtain ⟨h01_nbr, h01_c⟩ := hγ₁ (x kStar) hxStar_mem
  have hadj01 : G.Adj (x kStar) γ₁ := adj_of_mem_nbrSet h01_nbr
  have hadj1δ : G.Adj γ₁ vδ := adj_of_mem_nbrSet (hvδ_nbr.symm ▸ mem_iUnion.mpr ⟨β, hγ₁W⟩)
  have hadj0δ : G.Adj (x kStar) vδ := adj_of_mem_nbrSet (hvδ_nbr.symm ▸ mem_iUnion.mpr ⟨α, hxW kStar⟩)
  exact hNoMono (x kStar) γ₁ vδ hadj01 hadj1δ hadj0δ
    ⟨by rw [h01_c, hxc kStar], by rw [h01_c]⟩

end V

/-- The least element of `C` strictly greater than `a`. -/
noncomputable def nextClub (C : Set Ordinal.{0}) (a : Ordinal.{0}) : Ordinal.{0} :=
  sInf (C ∩ Ioi a)

theorem nextClub_mem {C : Set Ordinal.{0}} {δ a : Ordinal.{0}}
    (hC : IsClub C δ) (ha : a < δ) :
    nextClub C a ∈ C ∧ a < nextClub C a ∧ nextClub C a < δ := by
  obtain ⟨x, hxC, hax, hxδ⟩ := hC.forall_lt a ha
  have hne : (C ∩ Ioi a).Nonempty := ⟨x, hxC, hax⟩
  have hmem := csInf_mem hne
  have hle : sInf (C ∩ Ioi a) ≤ x := csInf_le (OrderBot.bddBelow _) ⟨hxC, hax⟩
  exact ⟨hmem.1, hmem.2, hle.trans_lt hxδ⟩

theorem nextClub_le_of_lt {C : Set Ordinal.{0}} {a b : Ordinal.{0}}
    (hb : b ∈ C) (hab : a < b) : nextClub C a ≤ b :=
  csInf_le (OrderBot.bddBelow _) ⟨hb, hab⟩

theorem not_mem_Ioo_nextClub {C : Set Ordinal.{0}} {a x : Ordinal.{0}}
    (hx : x ∈ C) : ¬(a < x ∧ x < nextClub C a) := by
  rintro ⟨hax, hxn⟩
  exact (nextClub_le_of_lt hx hax).not_gt hxn

/-- Single-window ladder vertices in `[a₂, nextClub C a₂)` above lower cutoff `b₀`. -/
def LadderWindow (μ : Cardinal.{0}) (C : Set Ordinal.{0}) (b₀ a₂ : Ordinal.{0}) : Set V :=
  {γ : V | a₂ ≤ γ.lvl ∧ γ.lvl < nextClub C a₂ ∧
    γ.BoundedBelow μ ∧
    γ.HasNoNbrIn a₂ (nextClub C a₂) ∧
    (γ.HasNoNbrIn b₀ (nextClub C a₂) ∨
      ∃ a₁ ∈ C, b₀ ≤ a₁ ∧ a₁ < a₂ ∧
        γ.HasNoNbrIn b₀ a₁ ∧ γ.HasNoNbrIn (nextClub C a₁) (nextClub C a₂))}

theorem ladderWindow_indep {μ : Cardinal.{0}} {C : Set Ordinal.{0}} {b₀ a₂ : Ordinal.{0}}
    {x y : V} (hx : x ∈ LadderWindow μ C b₀ a₂) (hy : y ∈ LadderWindow μ C b₀ a₂) :
    ¬G.Adj x y := by
  intro hadj
  rcases lt_or_gt_of_ne (V.lvl_ne_of_adj hadj) with hlt | hgt
  · have hmem : x ∈ y.nbrSet := V.mem_nbrSet_of_adj_of_lt hadj hlt
    exact hy.2.2.2.1 x hmem ⟨hx.1, hx.2.1⟩
  · have hmem : y ∈ x.nbrSet := V.mem_nbrSet_of_adj_of_lt hadj.symm hgt
    exact hx.2.2.2.1 y hmem ⟨hy.1, hy.2.1⟩

theorem ladderWindow_not_triangle_ordered {μ : Cardinal.{0}} {C : Set Ordinal.{0}}
    {b₀ b₁ b₂ b₃ : Ordinal.{0}} {u₁ u₂ u₃ : V}
    (_hb₁C : b₁ ∈ C) (hb₂C : b₂ ∈ C) (hb₃C : b₃ ∈ C)
    (hb₀₁ : b₀ ≤ b₁)
    (hu₁ : u₁ ∈ LadderWindow μ C b₀ b₁)
    (hu₂ : u₂ ∈ LadderWindow μ C b₀ b₂)
    (hu₃ : u₃ ∈ LadderWindow μ C b₀ b₃)
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h13 : G.Adj u₁ u₃)
    (hle12 : b₁ ≤ b₂) (hle23 : b₂ ≤ b₃) : False := by
  have hne12 : b₁ ≠ b₂ := by
    rintro rfl
    exact ladderWindow_indep hu₁ hu₂ h12
  have hne23 : b₂ ≠ b₃ := by
    rintro rfl
    exact ladderWindow_indep hu₂ hu₃ h23
  have hlt12 : b₁ < b₂ := hle12.lt_of_ne hne12
  have hlt23 : b₂ < b₃ := hle23.lt_of_ne hne23
  have hn12 : nextClub C b₁ ≤ b₂ := nextClub_le_of_lt hb₂C hlt12
  have hn23 : nextClub C b₂ ≤ b₃ := nextClub_le_of_lt hb₃C hlt23
  have hlvl12 : u₁.lvl < u₂.lvl := (hu₁.2.1.trans_le hn12).trans_le hu₂.1
  have hlvl23 : u₂.lvl < u₃.lvl := (hu₂.2.1.trans_le hn23).trans_le hu₃.1
  have hlvl13 : u₁.lvl < u₃.lvl := hlvl12.trans hlvl23
  have hmem13 : u₁ ∈ u₃.nbrSet := V.mem_nbrSet_of_adj_of_lt h13 hlvl13
  have hmem23 : u₂ ∈ u₃.nbrSet := V.mem_nbrSet_of_adj_of_lt h23 hlvl23
  have hb0_u1 : b₀ ≤ u₁.lvl := hb₀₁.trans hu₁.1
  have hu1_lt_n3 : u₁.lvl < nextClub C b₃ := hlvl13.trans hu₃.2.1
  have hu2_lt_n3 : u₂.lvl < nextClub C b₃ := hlvl23.trans hu₃.2.1
  rcases hu₃.2.2.2.2 with hno | ⟨a₁, ha₁C, _, _, hno1, hno2⟩
  · exact hno u₁ hmem13 ⟨hb0_u1, hu1_lt_n3⟩
  · have ha1_le_u1 : a₁ ≤ u₁.lvl := by
      by_contra! hlt
      exact hno1 u₁ hmem13 ⟨hb0_u1, hlt⟩
    have ha1_lt_n1 : a₁ < nextClub C b₁ := ha1_le_u1.trans_lt hu₁.2.1
    have ha1_le_b1 : a₁ ≤ b₁ := by
      by_contra! hlt
      exact (nextClub_le_of_lt ha₁C hlt).not_gt ha1_lt_n1
    have ha1_lt_b2 : a₁ < b₂ := ha1_le_b1.trans_lt hlt12
    have hn_a1_le_b2 : nextClub C a₁ ≤ b₂ := nextClub_le_of_lt hb₂C ha1_lt_b2
    have hn_a1_le_u2 : nextClub C a₁ ≤ u₂.lvl := hn_a1_le_b2.trans hu₂.1
    exact hno2 u₂ hmem23 ⟨hn_a1_le_u2, hu2_lt_n3⟩

/-- Universal Ladder Triangle-Freeness Theorem: Any union of subsets of `LadderWindow μ C b₀ b`
for `b ∈ C ∩ Ici b₀` is unconditionally triangle-free in `G`. -/
theorem ladderWindow_iUnion_not_triangle {μ : Cardinal.{0}} {C : Set Ordinal.{0}}
    {b₀ b₁ b₂ b₃ : Ordinal.{0}} {u₁ u₂ u₃ : V}
    (hb₁C : b₁ ∈ C) (hb₂C : b₂ ∈ C) (hb₃C : b₃ ∈ C)
    (hb₀₁ : b₀ ≤ b₁) (hb₀₂ : b₀ ≤ b₂) (hb₀₃ : b₀ ≤ b₃)
    (hu₁ : u₁ ∈ LadderWindow μ C b₀ b₁)
    (hu₂ : u₂ ∈ LadderWindow μ C b₀ b₂)
    (hu₃ : u₃ ∈ LadderWindow μ C b₀ b₃) :
    ¬(G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ ∧ G.Adj u₁ u₃) := by
  rintro ⟨h12, h23, h13⟩
  rcases le_total b₁ b₂ with h12_le | h21_le
  · rcases le_total b₂ b₃ with h23_le | h32_le
    · exact ladderWindow_not_triangle_ordered hb₁C hb₂C hb₃C hb₀₁ hu₁ hu₂ hu₃ h12 h23 h13 h12_le h23_le
    · rcases le_total b₁ b₃ with h13_le | h31_le
      · exact ladderWindow_not_triangle_ordered hb₁C hb₃C hb₂C hb₀₁ hu₁ hu₃ hu₂ h13 h23.symm h12 h13_le h32_le
      · exact ladderWindow_not_triangle_ordered hb₃C hb₁C hb₂C hb₀₃ hu₃ hu₁ hu₂ h13.symm h12 h23.symm h31_le h12_le
  · rcases le_total b₁ b₃ with h13_le | h31_le
    · exact ladderWindow_not_triangle_ordered hb₂C hb₁C hb₃C hb₀₂ hu₂ hu₁ hu₃ h12.symm h13 h23 h21_le h13_le
    · rcases le_total b₂ b₃ with h23_le | h32_le
      · exact ladderWindow_not_triangle_ordered hb₂C hb₃C hb₁C hb₀₂ hu₂ hu₃ hu₁ h23 h13.symm h12.symm h23_le h31_le
      · exact ladderWindow_not_triangle_ordered hb₃C hb₂C hb₁C hb₀₃ hu₃ hu₂ hu₁ h23.symm h12.symm h13.symm h32_le h21_le

/-- The union of `LadderWindow μ C b₀ b` over all `b ∈ C` with `b₀ ≤ b` and `nextClub C b ≤ δ`. -/
def LadderUnion (μ : Cardinal.{0}) (C : Set Ordinal.{0}) (b₀ δ : Ordinal.{0}) : Set V :=
  {u : V | ∃ b ∈ C, b₀ ≤ b ∧ nextClub C b ≤ δ ∧ u ∈ LadderWindow μ C b₀ b}

theorem ladderUnion_bounds {μ : Cardinal.{0}} {C : Set Ordinal.{0}} {b₀ δ : Ordinal.{0}}
    {u : V} (hu : u ∈ LadderUnion μ C b₀ δ) : b₀ ≤ u.lvl ∧ u.lvl < δ := by
  obtain ⟨b, _, hb₀, hnδ, hub⟩ := hu
  exact ⟨hb₀.trans hub.1, hub.2.1.trans_le hnδ⟩

theorem ladderUnion_not_triangle {μ : Cardinal.{0}} {C : Set Ordinal.{0}} {b₀ δ : Ordinal.{0}}
    {u₁ u₂ u₃ : V}
    (hu₁ : u₁ ∈ LadderUnion μ C b₀ δ)
    (hu₂ : u₂ ∈ LadderUnion μ C b₀ δ)
    (hu₃ : u₃ ∈ LadderUnion μ C b₀ δ) :
    ¬(G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ ∧ G.Adj u₁ u₃) := by
  obtain ⟨b₁, hb₁C, hb₀₁, _, h₁⟩ := hu₁
  obtain ⟨b₂, hb₂C, hb₀₂, _, h₂⟩ := hu₂
  obtain ⟨b₃, hb₃C, hb₀₃, _, h₃⟩ := hu₃
  exact ladderWindow_iUnion_not_triangle hb₁C hb₂C hb₃C hb₀₁ hb₀₂ hb₀₃ h₁ h₂ h₃

/-- Construct a ladder vertex at level `δ` with cutoff `b₀` from a `Type 0`-indexed family `g : J → V`
with zero proof obligations. -/
def mkLadderSub (μ : Cardinal.{0}) (C : Set Ordinal.{0}) (b₀ δ : Ordinal.{0})
    {J : Type 0} (g : J → V) (P : J → Prop) : V :=
  V.mkSub δ b₀ g (fun j => P j ∧ g j ∈ LadderUnion μ C b₀ δ)
    (fun _ ⟨_, hj⟩ => ladderUnion_bounds hj)
    (fun _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ⟨_, h₃⟩ => ladderUnion_not_triangle h₁ h₂ h₃)

@[simp]
theorem lvl_mkLadderSub (μ : Cardinal.{0}) (C : Set Ordinal.{0}) (b₀ δ : Ordinal.{0})
    {J : Type 0} (g : J → V) (P : J → Prop) :
    (mkLadderSub μ C b₀ δ g P).lvl = δ := rfl

@[simp]
theorem eps_mkLadderSub (μ : Cardinal.{0}) (C : Set Ordinal.{0}) (b₀ δ : Ordinal.{0})
    {J : Type 0} (g : J → V) (P : J → Prop) :
    (mkLadderSub μ C b₀ δ g P).eps = b₀ := rfl

theorem mem_nbrSet_mkLadderSub {u : V} {μ : Cardinal.{0}} {C : Set Ordinal.{0}} {b₀ δ : Ordinal.{0}}
    {J : Type 0} {g : J → V} {P : J → Prop} :
    u ∈ (mkLadderSub μ C b₀ δ g P).nbrSet ↔ (∃ j : J, P j ∧ g j = u) ∧ u ∈ LadderUnion μ C b₀ δ := by
  rw [mkLadderSub, V.mem_nbrSet_mkSub]
  exact ⟨fun ⟨j, ⟨hjP, hjL⟩, hju⟩ => ⟨⟨j, hjP, hju⟩, hju ▸ hjL⟩,
    fun ⟨⟨j, hjP, hju⟩, huL⟩ => ⟨j, ⟨hjP, hju.symm ▸ huL⟩, hju⟩⟩

theorem boundedBelow_mkLadderSub {μ : Cardinal.{0}} (C : Set Ordinal.{0}) (b₀ δ : Ordinal.{0})
    {J : Type 0} (g : J → V) (P : J → Prop) (hJ : #J ≤ μ) :
    (mkLadderSub μ C b₀ δ g P).BoundedBelow μ :=
  V.boundedBelow_mkSub_of_le _ _ _ _ _ _ hJ

/-- `G` is `K₄`-free. -/
theorem cliqueFree_G : G.CliqueFree 4 := by
  rw [cliqueFree_iff]
  refine ⟨fun f => ?_⟩
  have hne : (Finset.univ : Finset (Fin 4)).Nonempty := Finset.univ_nonempty
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i => (f i).lvl) hne
  have hex : ∃ i₁ i₂ i₃ : Fin 4, i₁ ≠ m ∧ i₂ ≠ m ∧ i₃ ≠ m ∧ i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ := by
    fin_cases m <;> decide
  obtain ⟨i₁, i₂, i₃, hm₁, hm₂, hm₃, h12, h23, h13⟩ := hex
  have hadj1 : G.Adj (f i₁) (f m) := f.toHom.map_rel hm₁
  have hadj2 : G.Adj (f i₂) (f m) := f.toHom.map_rel hm₂
  have hadj3 : G.Adj (f i₃) (f m) := f.toHom.map_rel hm₃
  have hlt1 : (f i₁).lvl < (f m).lvl :=
    (hm i₁ (Finset.mem_univ _)).lt_of_ne (V.lvl_ne_of_adj hadj1)
  have hlt2 : (f i₂).lvl < (f m).lvl :=
    (hm i₂ (Finset.mem_univ _)).lt_of_ne (V.lvl_ne_of_adj hadj2)
  have hlt3 : (f i₃).lvl < (f m).lvl :=
    (hm i₃ (Finset.mem_univ _)).lt_of_ne (V.lvl_ne_of_adj hadj3)
  have hnbr1 : f i₁ ∈ (f m).nbrSet := V.mem_nbrSet_of_adj_of_lt hadj1 hlt1
  have hnbr2 : f i₂ ∈ (f m).nbrSet := V.mem_nbrSet_of_adj_of_lt hadj2 hlt2
  have hnbr3 : f i₃ ∈ (f m).nbrSet := V.mem_nbrSet_of_adj_of_lt hadj3 hlt3
  exact (f m).2.not_triangle hnbr1 hnbr2 hnbr3
    ⟨f.toHom.map_rel h12, f.toHom.map_rel h23, f.toHom.map_rel h13⟩

theorem exists_noMono_of_countableUnion
    (h : ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) :
    ∃ c : V → V → ℕ,
      ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z → ¬(c x y = c y z ∧ c x y = c x z) := by
  obtain ⟨H, hcf, hG⟩ := h
  have hadj_iff : ∀ u v : V, G.Adj u v ↔ ∃ i, (H i).Adj u v := by
    intro u v
    rw [hG, SimpleGraph.iSup_adj]
  refine ⟨fun u v => sInf {i : ℕ | (H i).Adj u v}, ?_⟩
  intro x y z hxy hyz hxz ⟨h1, h2⟩
  dsimp only at h1 h2
  have hi_xy : (H (sInf {i : ℕ | (H i).Adj x y})).Adj x y :=
    Nat.sInf_mem ((hadj_iff x y).mp hxy)
  have hi_yz : (H (sInf {i : ℕ | (H i).Adj x y})).Adj y z := by
    rw [h1]
    exact Nat.sInf_mem ((hadj_iff y z).mp hyz)
  have hi_xz : (H (sInf {i : ℕ | (H i).Adj x y})).Adj x z := by
    rw [h2]
    exact Nat.sInf_mem ((hadj_iff x z).mp hxz)
  set i := sInf {i : ℕ | (H i).Adj x y}
  refine (cliqueFree_iff.mp (hcf i)).false ⟨⟨![x, y, z], ?_⟩, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp at hab ⊢ <;>
      first | exact (hab rfl).elim | exact hi_xy | exact hi_xy.symm | exact hi_yz | exact hi_yz.symm | exact hi_xz | exact hi_xz.symm
  · intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp at hab ⊢ <;>
      first | rfl | exact (hi_xy.ne hab).elim | exact (hi_xy.ne.symm hab).elim | exact (hi_yz.ne hab).elim | exact (hi_yz.ne.symm hab).elim | exact (hi_xz.ne hab).elim | exact (hi_xz.ne.symm hab).elim

end Erdos595
