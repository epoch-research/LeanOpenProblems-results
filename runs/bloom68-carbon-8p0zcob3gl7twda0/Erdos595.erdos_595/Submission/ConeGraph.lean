import FormalConjecturesUtil

/-!
# Universal Transfinite Cone Graph

For any well-ordered type `Γ`, we construct the universal transfinite cone graph `coneGraph Γ`
in the same universe as `Γ` (in particular, in `Type 0` when `Γ : Type 0`), prove it is `CliqueFree 4`,
and provide the cone-extension API used to refute countable unions of triangle-free graphs.
-/

namespace Erdos595

section ConeGraph

universe u

/-- Stage-indexed raw backward-neighborhood sets built by well-founded recursion on `Γ`. -/
def ConeRaw (Γ : Type u) [LT Γ] [WellFoundedLT Γ] : Γ → Type u :=
  WellFounded.fix wellFounded_lt fun a ih => Set (Σ b : {b : Γ // b < a}, ih b.1 b.2)

/-- Vertices of the universal transfinite cone graph over `Γ`. -/
def ConeVert (Γ : Type u) [LT Γ] [WellFoundedLT Γ] : Type u :=
  Σ a : Γ, ConeRaw Γ a

/-- Helper equivalence unpacking sigma over `ConeRaw` into strictly earlier `ConeVert`s. -/
def coneStepEquiv {Γ : Type u} [LT Γ] [WellFoundedLT Γ] (a : Γ) :
    (Σ b : {b : Γ // b < a}, ConeRaw Γ b.1) ≃ {u : ConeVert Γ // u.1 < a} where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun y := ⟨⟨y.1.1, y.2⟩, y.1.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Unfold `ConeRaw Γ a` to a set of strictly earlier `ConeVert Γ` vertices. -/
def coneRawEquiv {Γ : Type u} [LT Γ] [WellFoundedLT Γ] (a : Γ) :
    ConeRaw Γ a ≃ Set {u : ConeVert Γ // u.1 < a} :=
  (Equiv.cast (WellFounded.fix_eq wellFounded_lt
    (fun x ih => Set (Σ b : {b : Γ // b < x}, ih b.1 b.2)) a)).trans
    (Equiv.Set.congr (coneStepEquiv a))

/-- Construct a `ConeVert Γ` at stage `a` from a set of strictly earlier vertices. -/
def mkConeVert {Γ : Type u} [LT Γ] [WellFoundedLT Γ] (a : Γ)
    (s : Set {u : ConeVert Γ // u.1 < a}) : ConeVert Γ :=
  ⟨a, (coneRawEquiv a).symm s⟩

/-- Extract the raw backward set of strictly earlier vertices of `v`. -/
def rawBack {Γ : Type u} [LT Γ] [WellFoundedLT Γ] (v : ConeVert Γ) :
    Set {u : ConeVert Γ // u.1 < v.1} :=
  coneRawEquiv v.1 v.2

@[simp]
theorem rawBack_mkConeVert {Γ : Type u} [LT Γ] [WellFoundedLT Γ] (a : Γ)
    (s : Set {u : ConeVert Γ // u.1 < a}) :
    rawBack (mkConeVert a s) = s :=
  (coneRawEquiv a).apply_symm_apply s

@[simp]
theorem fst_mkConeVert {Γ : Type u} [LT Γ] [WellFoundedLT Γ] (a : Γ)
    (s : Set {u : ConeVert Γ // u.1 < a}) :
    (mkConeVert a s).1 = a :=
  rfl

/-- Step function for `coneDirAdj`. -/
def coneDirAdjStep {Γ : Type u} [LT Γ] [WellFoundedLT Γ]
    (w : ConeVert Γ)
    (ih : ∀ z : ConeVert Γ, z.1 < w.1 → ConeVert Γ → Prop)
    (x : ConeVert Γ) : Prop :=
  ∃ hxw : x.1 < w.1,
    (⟨x, hxw⟩ : {z : ConeVert Γ // z.1 < w.1}) ∈ rawBack w ∧
    ¬ ∃ (p q r : {z : ConeVert Γ // z.1 < w.1}),
        p ∈ rawBack w ∧ q ∈ rawBack w ∧ r ∈ rawBack w ∧
        ih q.1 q.2 p.1 ∧ ih r.1 r.2 q.1 ∧ ih r.1 r.2 p.1

/-- Directed adjacency `u → v` (`u.1 < v.1`), defined by well-founded recursion on `v.1`:
`u` belongs to `rawBack v` and `rawBack v` contains no directed triangle. -/
def coneDirAdj {Γ : Type u} [LT Γ] [WellFoundedLT Γ] (u v : ConeVert Γ) : Prop :=
  @WellFounded.fix (ConeVert Γ) (fun _ => ConeVert Γ → Prop)
    (fun z w => z.1 < w.1) (InvImage.wf (fun x : ConeVert Γ => x.1) wellFounded_lt)
    coneDirAdjStep v u

theorem coneDirAdj_iff {Γ : Type u} [LT Γ] [WellFoundedLT Γ] (u v : ConeVert Γ) :
    coneDirAdj u v ↔
      ∃ huv : u.1 < v.1,
        (⟨u, huv⟩ : {z : ConeVert Γ // z.1 < v.1}) ∈ rawBack v ∧
        ¬ ∃ (p q r : {z : ConeVert Γ // z.1 < v.1}),
            p ∈ rawBack v ∧ q ∈ rawBack v ∧ r ∈ rawBack v ∧
            coneDirAdj p.1 q.1 ∧ coneDirAdj q.1 r.1 ∧ coneDirAdj p.1 r.1 := by
  unfold coneDirAdj
  rw [WellFounded.fix_eq]
  rfl

theorem coneDirAdj_lt {Γ : Type u} [LT Γ] [WellFoundedLT Γ] {u v : ConeVert Γ}
    (h : coneDirAdj u v) : u.1 < v.1 :=
  ((coneDirAdj_iff u v).mp h).1

/-- The universal transfinite cone graph over a well-ordered type `Γ`. -/
def coneGraph (Γ : Type u) [Preorder Γ] [WellFoundedLT Γ] : SimpleGraph (ConeVert Γ) where
  Adj u v := coneDirAdj u v ∨ coneDirAdj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    rcases h with h | h <;> exact lt_irrefl v.1 (coneDirAdj_lt h)⟩

theorem coneGraph_adj_of_lt {Γ : Type u} [Preorder Γ] [WellFoundedLT Γ]
    {u v : ConeVert Γ} (huv : u.1 < v.1) :
    (coneGraph Γ).Adj u v ↔ coneDirAdj u v := by
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd (lt_trans huv (coneDirAdj_lt h)) (lt_irrefl _)
  · exact Or.inl

theorem coneGraph_fst_ne_of_adj {Γ : Type u} [Preorder Γ] [WellFoundedLT Γ]
    {u v : ConeVert Γ} (h : (coneGraph Γ).Adj u v) : u.1 ≠ v.1 := by
  rcases h with h | h
  · exact ne_of_lt (coneDirAdj_lt h)
  · exact ne_of_gt (coneDirAdj_lt h)

/-- Cone-extension API: if `B : Set (ConeVert Γ)` lies strictly before stage `a` and contains no
triangle in `coneGraph Γ`, then `mkConeVert a ...` is adjacent in `coneGraph Γ` to every `u ∈ B`
(and to no other earlier vertices). -/
def coneOver {Γ : Type u} [LT Γ] [WellFoundedLT Γ] (a : Γ)
    (B : Set (ConeVert Γ)) : ConeVert Γ :=
  mkConeVert a {u : {z : ConeVert Γ // z.1 < a} | u.1 ∈ B}

@[simp]
theorem fst_coneOver {Γ : Type u} [LT Γ] [WellFoundedLT Γ] (a : Γ)
    (B : Set (ConeVert Γ)) : (coneOver a B).1 = a :=
  rfl

theorem coneOver_adj_iff {Γ : Type u} [Preorder Γ] [WellFoundedLT Γ]
    (a : Γ) (B : Set (ConeVert Γ))
    (hB_tri : ¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B,
      (coneGraph Γ).Adj p q ∧ (coneGraph Γ).Adj q r ∧ (coneGraph Γ).Adj p r)
    {u : ConeVert Γ} (hua : u.1 < a) :
    (coneGraph Γ).Adj u (coneOver a B) ↔ u ∈ B := by
  rw [coneGraph_adj_of_lt hua, coneDirAdj_iff]
  simp only [coneOver, rawBack_mkConeVert, fst_mkConeVert]
  constructor
  · rintro ⟨_, huB, _⟩
    exact huB
  · intro huB
    refine ⟨hua, huB, ?_⟩
    rintro ⟨p, q, r, hp, hq, hr, hpq, hqr, hpr⟩
    exact hB_tri ⟨p.1, hp, q.1, hq, r.1, hr, Or.inl hpq, Or.inl hqr, Or.inl hpr⟩

/-- `coneGraph Γ` is `K_4`-free (`CliqueFree 4`) for every well-ordered `Γ`. -/
theorem coneGraph_cliqueFree_four (Γ : Type u) [LinearOrder Γ] [WellFoundedLT Γ] :
    (coneGraph Γ).CliqueFree 4 := by
  classical
  intro t ht
  rw [SimpleGraph.isNClique_iff] at ht
  obtain ⟨hclique, hcard⟩ := ht
  have hinj : Set.InjOn (fun v : ConeVert Γ => v.1) (t : Set (ConeVert Γ)) := by
    intro u hu v hv heq
    by_contra hne
    exact coneGraph_fst_ne_of_adj (hclique hu hv hne) heq
  let s : Finset Γ := t.image (fun v => v.1)
  have hscard : s.card = 4 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  let e : Fin 4 ≃o s := s.orderIsoOfFin hscard
  have hmem : ∀ i : Fin 4, ∃ v ∈ t, v.1 = (e i).1 := by
    intro i
    exact Finset.mem_image.mp (e i).2
  choose g hg_mem hg_fst using hmem
  have hg_lt : ∀ {i j : Fin 4}, i < j → (g i).1 < (g j).1 := by
    intro i j hij
    rw [hg_fst i, hg_fst j]
    exact e.strictMono hij
  have hg_dir : ∀ {i j : Fin 4}, i < j → coneDirAdj (g i) (g j) := by
    intro i j hij
    have hlt := hg_lt hij
    have hne : g i ≠ g j := fun h => ne_of_lt hlt (congrArg Sigma.fst h)
    exact (coneGraph_adj_of_lt hlt).mp (hclique (hg_mem i) (hg_mem j) hne)
  have h03 := (coneDirAdj_iff (g 0) (g 3)).mp (hg_dir (by decide : (0 : Fin 4) < 3))
  have h13 := (coneDirAdj_iff (g 1) (g 3)).mp (hg_dir (by decide : (1 : Fin 4) < 3))
  have h23 := (coneDirAdj_iff (g 2) (g 3)).mp (hg_dir (by decide : (2 : Fin 4) < 3))
  rcases h03 with ⟨h03_lt, h03_mem, hnotri⟩
  rcases h13 with ⟨h13_lt, h13_mem, _⟩
  rcases h23 with ⟨h23_lt, h23_mem, _⟩
  exact hnotri ⟨⟨g 0, h03_lt⟩, ⟨g 1, h13_lt⟩, ⟨g 2, h23_lt⟩,
    h03_mem, h13_mem, h23_mem,
    hg_dir (by decide : (0 : Fin 4) < 1),
    hg_dir (by decide : (1 : Fin 4) < 2),
    hg_dir (by decide : (0 : Fin 4) < 2)⟩

/-- If `Γ` is infinite, then `ConeVert Γ` is infinite (via empty cones at each stage). -/
instance coneVert_infinite (Γ : Type u) [LT Γ] [WellFoundedLT Γ] [Infinite Γ] :
    Infinite (ConeVert Γ) :=
  Infinite.of_injective (fun a : Γ => mkConeVert a ∅) fun _ _ h =>
    congrArg Sigma.fst h

end ConeGraph

end Erdos595
