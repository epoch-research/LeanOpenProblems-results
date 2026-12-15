import Submission.HittingSet
import Submission.BallBipartite

/-!
# Concentric Shell 3-Coloring Theorem

Proves that any graph `H` admitting multi-scale odd-walk transversals `T_0, T_1, ..., T_D`
(`|T_k| ≤ k`, `T_0 = ∅`, `H \ T_D` bipartite, and `H \ T_m` having no closed odd walks of length
`≤ M(m)` for `m < D`) is `3`-colorable (`H.Colorable 3`).
-/

namespace Erdos74Proof

open SimpleGraph

section EdgeVerts

/-- The 1- or 2-element `Finset` of endpoints of a `Sym2` pair. -/
def sym2Verts {W : Type*} [DecidableEq W] (e : Sym2 W) : Finset W :=
  Sym2.lift ⟨fun u v ↦ {u, v}, fun u v ↦ Finset.pair_comm u v⟩ e

lemma mem_sym2Verts {W : Type*} [DecidableEq W] {e : Sym2 W} {z : W} :
    z ∈ sym2Verts e ↔ z ∈ e := by
  induction e using Sym2.ind with
  | _ u v => simp [sym2Verts]

lemma card_sym2Verts_le_two {W : Type*} [DecidableEq W] (e : Sym2 W) :
    (sym2Verts e).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ u v => exact Finset.card_le_two

/-- Vertices incident to a finite set of edges `E : Finset (Sym2 W)`. -/
def edgeFinsetVerts {W : Type*} [DecidableEq W] (E : Finset (Sym2 W)) : Finset W :=
  E.biUnion sym2Verts

lemma mem_edgeFinsetVerts {W : Type*} [DecidableEq W] {E : Finset (Sym2 W)} {z : W} :
    z ∈ edgeFinsetVerts E ↔ ∃ e ∈ E, z ∈ e := by
  simp [edgeFinsetVerts, mem_sym2Verts]

lemma card_edgeFinsetVerts_le {W : Type*} [DecidableEq W] (E : Finset (Sym2 W)) :
    (edgeFinsetVerts E).card ≤ 2 * E.card := by
  unfold edgeFinsetVerts
  calc
    (E.biUnion sym2Verts).card ≤ ∑ e ∈ E, (sym2Verts e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum (fun e _ ↦ card_sym2Verts_le_two e)
    _ = 2 * E.card := by simp [Nat.mul_comm]

/-- Cumulative core vertex set `X_m = ⋃_{j = 0}^{m + 1} V(T_j)`. -/
def coreSet {W : Type*} [DecidableEq W] (T : ℕ → Finset (Sym2 W)) (m : ℕ) : Finset W :=
  (Finset.range (m + 2)).biUnion (fun j ↦ edgeFinsetVerts (T j))

lemma mem_coreSet_of_mem_edge {W : Type*} [DecidableEq W]
    {T : ℕ → Finset (Sym2 W)} {j m : ℕ} (hj : j ≤ m + 1) {e : Sym2 W} (he : e ∈ T j)
    {z : W} (hz : z ∈ e) :
    z ∈ coreSet T m := by
  unfold coreSet
  rw [Finset.mem_biUnion]
  refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
  exact mem_edgeFinsetVerts.mpr ⟨e, he, hz⟩

lemma coreSet_mono {W : Type*} [DecidableEq W] (T : ℕ → Finset (Sym2 W))
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    coreSet T m₁ ⊆ coreSet T m₂ := by
  unfold coreSet
  intro z hz
  rw [Finset.mem_biUnion] at hz ⊢
  obtain ⟨j, hj, hz'⟩ := hz
  rw [Finset.mem_range] at hj
  exact ⟨j, Finset.mem_range.mpr (by omega), hz'⟩

private lemma sum_range_two_mul (n : ℕ) :
    (∑ j ∈ Finset.range (n + 2), 2 * j) = (n + 1) * (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ (f := fun j ↦ 2 * j) (n + 2), ih]
    ring

lemma card_coreSet_le {W : Type*} [DecidableEq W]
    {T : ℕ → Finset (Sym2 W)} {D m : ℕ} (hm : m < D)
    (hTcard : ∀ k ≤ D, (T k).card ≤ k) :
    (coreSet T m).card ≤ (m + 1) * (m + 2) := by
  unfold coreSet
  calc
    ((Finset.range (m + 2)).biUnion (fun j ↦ edgeFinsetVerts (T j))).card
        ≤ ∑ j ∈ Finset.range (m + 2), (edgeFinsetVerts (T j)).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (m + 2), 2 * j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      exact (card_edgeFinsetVerts_le (T j)).trans (Nat.mul_le_mul_left 2 (hTcard j (by omega)))
    _ = (m + 1) * (m + 2) := sum_range_two_mul m

end EdgeVerts

section LayerTransition

/-- Embed `Bool` into `{0, 1} ⊂ Fin 3`, reserving `2 : Fin 3` as the buffer color. -/
def ofBool3 (b : Bool) : Fin 3 := if b then 1 else 0

lemma ofBool3_ne_iff {b₁ b₂ : Bool} : ofBool3 b₁ ≠ ofBool3 b₂ ↔ b₁ ≠ b₂ := by
  cases b₁ <;> cases b₂ <;> decide

/-- Pointwise 4-layer transition rule from 2-coloring `b₀` (`r = 0`) to `b₁` (`r = 3`). -/
def layerColor (r : Fin 4) (b₀ b₁ : Bool) : Fin 3 :=
  match r with
  | 0 => ofBool3 b₀
  | 1 => if b₀ && !b₁ then 2 else ofBool3 b₀
  | 2 => if b₀ && !b₁ then 2 else ofBool3 b₁
  | 3 => ofBool3 b₁

/-- Verified by finite exhaustion (`4 × 4 × 2^4 = 256` cases): any edge between same or adjacent
layers `r₁, r₂ ∈ Fin 4` across which both `b₀` and `b₁` flip receives distinct colors in `Fin 3`. -/
lemma layerColor_ne :
    ∀ (r₁ r₂ : Fin 4) (u₀ u₁ v₀ v₁ : Bool),
      r₁.val ≤ r₂.val + 1 → r₂.val ≤ r₁.val + 1 →
      u₀ ≠ v₀ → u₁ ≠ v₁ →
      layerColor r₁ u₀ u₁ ≠ layerColor r₂ v₀ v₁ := by
  decide

end LayerTransition

section MainShellTheorem

private lemma enat_not_le_coe_iff {x : ℕ∞} {n : ℕ} :
    ¬ (x ≤ (n : ℕ∞)) ↔ ((n + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => simp
  | coe m =>
    norm_cast
    omega

private lemma colorable_two_to_bool {α : Type*} {G : SimpleGraph α} (h : G.Colorable 2) :
    ∃ f : α → Bool, ∀ {u v : α}, G.Adj u v → f u ≠ f v := by
  obtain ⟨c⟩ := h
  refine ⟨fun x ↦ decide ((c x).val = 1), fun {u v} hadj heq ↦ ?_⟩
  have hne : (c u).val ≠ (c v).val := fun hval ↦ c.valid hadj (Fin.ext hval)
  have hu := (c u).isLt
  have hv := (c v).isLt
  simp only [decide_eq_decide] at heq
  omega

/-- **Concentric Shell 3-Coloring Theorem**:
If `H` admits edge transversals `T 0, T 1, ..., T D` with `T 0 = ∅`, `(T k).card ≤ k`,
`H \ T D` bipartite, and `H \ T m` having no closed odd walks of length `≤ M m` for all `m < D`,
then `H` is `3`-colorable. -/
theorem colorable_three_of_transversals {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) (D : ℕ) (T : ℕ → Finset (Sym2 W))
    (hT0 : T 0 = ∅)
    (hTcard : ∀ k ≤ D, (T k).card ≤ k)
    (hTD : (H.deleteEdges (T D : Set (Sym2 W))).Colorable 2)
    (hTodd : ∀ m < D, ∀ (u : W) (w : (H.deleteEdges (T m : Set (Sym2 W))).Walk u u),
      Odd w.length → M m < w.length) :
    H.Colorable 3 := by
  classical
  let Hdel : ℕ → SimpleGraph W := fun k ↦ H.deleteEdges (T k : Set (Sym2 W))
  let X : ℕ → Finset W := fun m ↦ coreSet T m
  let d : ℕ → W → ℕ∞ := fun m w ↦ distToSet (Hdel m) (X m : Set W) w
  let R : ℕ → ℕ := fun m ↦ 4 * m + 4
  let ball : ℕ → Set W := fun k ↦
    if k < D then {z : W | d k z ≤ (R k : ℕ∞)} else Set.univ

  -- Step 1: Every ball_m (m < D) is bipartite in Hdel m by ball_bipartite, and ball_D in Hdel D
  have hball_col : ∀ k ≤ D, ((Hdel k).induce (ball k)).Colorable 2 := by
    intro k hk
    by_cases hklt : k < D
    · have hball_eq : ball k = {z : W | distToSet (Hdel k) (X k : Set W) z ≤ (R k : ℕ∞)} :=
        if_pos hklt
      rw [hball_eq]
      apply ball_bipartite (Hdel k) (X k) (R k)
      intro u w hwOdd
      have hM : M k < w.length := hTodd k hklt u w hwOdd
      have hXcard : (X k).card ≤ (k + 1) * (k + 2) := card_coreSet_le hklt hTcard
      have hbound : ((X k).card + 1) * (2 * R k + 1) ≤ ((k + 1) * (k + 2) + 1) * (8 * k + 9) := by
        have hR : 2 * R k + 1 = 8 * k + 9 := by dsimp [R]; omega
        rw [hR]
        exact Nat.mul_le_mul_right _ (by omega)
      have hltM := shell_bound_lt_M k
      omega
    · have hkD : k = D := by omega
      subst hkD
      have hball_eq : ball k = Set.univ := if_neg (lt_irrefl k)
      rw [hball_eq]
      obtain ⟨c⟩ := hTD
      exact ⟨c.comp (Embedding.induce Set.univ).toHom⟩

  -- Step 2: Extract Bool-valued 2-colorings α k : W → Bool for all k ≤ D
  let α : ℕ → W → Bool := fun k w ↦
    if hk : k ≤ D then
      let f := (colorable_two_to_bool (hball_col k hk)).choose
      if hw : w ∈ ball k then f ⟨w, hw⟩ else false
    else false

  have hα_adj : ∀ {k : ℕ} (hk : k ≤ D) {u v : W}
      (hu : u ∈ ball k) (hv : v ∈ ball k) (hadj : H.Adj u v) (hnotT : s(u, v) ∉ T k),
      α k u ≠ α k v := by
    intro k hk u v hu hv hadj hnotT
    simp only [α, dif_pos hk, dif_pos hu, dif_pos hv]
    have hadj_ind : ((Hdel k).induce (ball k)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      change (H.deleteEdges (T k : Set (Sym2 W))).Adj u v
      rw [deleteEdges_adj]
      exact ⟨hadj, hnotT⟩
    exact (colorable_two_to_bool (hball_col k hk)).choose_spec hadj_ind

  -- Step 3: Lipschitz and Monotonicity properties of d
  have hd_lip : ∀ (m : ℕ) {u v : W}, H.Adj u v → d m u ≤ d m v + 1 := by
    intro m u v hadj
    apply distToSet_deleteEdges_le_add_one_of_adj _ hadj
    intro e he z hz
    simp only [Finset.mem_coe] at he
    exact mem_coreSet_of_mem_edge (by omega) he hz

  have hd_mono : ∀ (m : ℕ) (w : W), d (m + 1) w ≤ d m w := by
    intro m w
    apply distToSet_deleteEdges_mono
    · exact Finset.coe_subset.mpr (coreSet_mono T (by omega))
    · intro e he z hz
      simp only [Finset.mem_coe] at he
      exact mem_coreSet_of_mem_edge (by omega) he hz

  have hd_pos_not_T : ∀ {m j : ℕ} (hj : j ≤ m + 1) {u v : W},
      ((1 : ℕ) : ℕ∞) ≤ d m u → s(u, v) ∉ T j := by
    intro m j hj u v hpos he
    have huX : u ∈ (X m : Set W) := mem_coreSet_of_mem_edge hj he (by simp)
    have hd0 : d m u = 0 := distToSet_eq_zero_of_mem huX
    rw [hd0] at hpos
    norm_cast at hpos

  -- Step 4: Shell assignment shellIdx w = min {k | k = D ∨ (k < D ∧ d k w ≤ 4k + 3)}
  have hshell_ex : ∀ w : W, ∃ k : ℕ, k = D ∨ (k < D ∧ d k w ≤ ((4 * k + 3 : ℕ) : ℕ∞)) :=
    fun _ ↦ ⟨D, Or.inl rfl⟩
  let shellIdx : W → ℕ := fun w ↦ Nat.find (hshell_ex w)

  have hshell_le_D : ∀ w : W, shellIdx w ≤ D :=
    fun w ↦ Nat.find_min' (hshell_ex w) (Or.inl rfl)
  have hshell_spec : ∀ w : W,
      shellIdx w = D ∨ (shellIdx w < D ∧ d (shellIdx w) w ≤ ((4 * shellIdx w + 3 : ℕ) : ℕ∞)) :=
    fun w ↦ Nat.find_spec (hshell_ex w)
  have hlt_shell : ∀ {w : W} {k : ℕ}, k < shellIdx w →
      k < D ∧ ((4 * k + 4 : ℕ) : ℕ∞) ≤ d k w := by
    intro w k hk
    have hkD : k < D := lt_of_lt_of_le hk (hshell_le_D w)
    have hnot := Nat.find_min (hshell_ex w) hk
    have hnot_le : ¬ (d k w ≤ ((4 * k + 3 : ℕ) : ℕ∞)) := fun hle ↦ hnot (Or.inr ⟨hkD, hle⟩)
    exact ⟨hkD, enat_not_le_coe_iff.mp hnot_le⟩

  -- Step 5: Define vertex 3-coloring c : W → Fin 3
  let c : W → Fin 3 := fun w ↦
    let m := shellIdx w
    if m < D then
      if d m w ≤ ((4 * m + 1 : ℕ) : ℕ∞) then
        layerColor 0 (α m w) (α (m + 1) w)
      else if d m w = ((4 * m + 2 : ℕ) : ℕ∞) then
        layerColor 1 (α m w) (α (m + 1) w)
      else
        layerColor 2 (α m w) (α (m + 1) w)
    else
      ofBool3 (α D w)

  -- Helper: when d m w ≤ 4m + 4 and m < D, w ∈ ball m and w ∈ ball (m + 1)
  have hmem_ball : ∀ {m : ℕ} (hm : m < D) {w : W}
      (hdw : d m w ≤ ((4 * m + 4 : ℕ) : ℕ∞)), w ∈ ball m := by
    intro m hm w hdw
    have hball_eq : ball m = {z : W | d m z ≤ (R m : ℕ∞)} := if_pos hm
    rw [hball_eq]
    exact hdw

  have hmem_next_ball : ∀ {m : ℕ} (hm : m < D) {w : W}
      (hdw : d m w ≤ ((4 * m + 4 : ℕ) : ℕ∞)), w ∈ ball (m + 1) := by
    intro m hm w hdw
    by_cases hm1 : m + 1 < D
    · have hball_eq : ball (m + 1) = {z : W | d (m + 1) z ≤ (R (m + 1) : ℕ∞)} := if_pos hm1
      rw [hball_eq]
      have h1 : d (m + 1) w ≤ d m w := hd_mono m w
      have h2 : ((4 * m + 4 : ℕ) : ℕ∞) ≤ ((4 * (m + 1) + 4 : ℕ) : ℕ∞) := by norm_cast; omega
      exact h1.trans (hdw.trans h2)
    · have hball_eq : ball (m + 1) = Set.univ := if_neg hm1
      rw [hball_eq]
      trivial

  -- Helper: layer index in {0, 1, 2} for w when shellIdx w = m < D
  have hlayer_eq : ∀ {w : W} {m : ℕ} (hsm : shellIdx w = m) (hm : m < D),
      (d m w ≤ ((4 * m + 1 : ℕ) : ℕ∞) ∧ c w = layerColor 0 (α m w) (α (m + 1) w)) ∨
      (d m w = ((4 * m + 2 : ℕ) : ℕ∞) ∧ c w = layerColor 1 (α m w) (α (m + 1) w)) ∨
      (d m w = ((4 * m + 3 : ℕ) : ℕ∞) ∧ c w = layerColor 2 (α m w) (α (m + 1) w)) := by
    intro w m hsm hm
    have hspec := hshell_spec w
    rw [hsm] at hspec
    have hdm_le : d m w ≤ ((4 * m + 3 : ℕ) : ℕ∞) := by
      rcases hspec with rfl | ⟨_, hle⟩
      · omega
      · exact hle
    have hcw : c w =
        if d m w ≤ ((4 * m + 1 : ℕ) : ℕ∞) then layerColor 0 (α m w) (α (m + 1) w)
        else if d m w = ((4 * m + 2 : ℕ) : ℕ∞) then layerColor 1 (α m w) (α (m + 1) w)
        else layerColor 2 (α m w) (α (m + 1) w) := by
      dsimp [c]
      rw [hsm, if_pos hm]
    by_cases h1 : d m w ≤ ((4 * m + 1 : ℕ) : ℕ∞)
    · left
      rw [hcw, if_pos h1]
      exact ⟨h1, rfl⟩
    · have hge2 : ((4 * m + 2 : ℕ) : ℕ∞) ≤ d m w := enat_not_le_coe_iff.mp h1
      lift d m w to ℕ using (lt_of_le_of_lt hdm_le (ENat.natCast_lt_top _)).ne with n
      norm_cast at hge2 hdm_le
      by_cases h2 : n = 4 * m + 2
      · right; left
        have heq2 : (n : ℕ∞) = ((4 * m + 2 : ℕ) : ℕ∞) := by exact_mod_cast h2
        rw [hcw, if_neg h1, if_pos heq2]
        exact ⟨heq2, rfl⟩
      · right; right
        have hn3 : n = 4 * m + 3 := by omega
        have heq2_ne : (n : ℕ∞) ≠ ((4 * m + 2 : ℕ) : ℕ∞) := by
          intro hcontra
          norm_cast at hcontra
        have heq3 : (n : ℕ∞) = ((4 * m + 3 : ℕ) : ℕ∞) := by exact_mod_cast hn3
        rw [hcw, if_neg h1, if_neg heq2_ne]
        exact ⟨heq3, rfl⟩

  -- Step 6: Verify c u ≠ c v for every edge H.Adj u v
  have hc_valid : ∀ {u v : W}, H.Adj u v → c u ≠ c v := by
    intro u v hadj
    wlog hle_shell : shellIdx u ≤ shellIdx v generalizing u v
    · exact (this hadj.symm (by omega)).symm
    by_cases huD : shellIdx u = D
    · -- Case 1: Both u and v have shellIdx = D
      have hvD : shellIdx v = D := le_antisymm (hshell_le_D v) (huD ▸ hle_shell)
      have hcu : c u = ofBool3 (α D u) := by simp [c, huD]
      have hcv : c v = ofBool3 (α D v) := by simp [c, hvD]
      rw [hcu, hcv, ofBool3_ne_iff]
      have hnotTD : s(u, v) ∉ T D := by
        cases D with
        | zero => simp [hT0]
        | succ D' =>
          have hklt : D' < shellIdx u := by omega
          have ⟨_, hdpos⟩ := hlt_shell hklt
          have h1 : ((1 : ℕ) : ℕ∞) ≤ d D' u :=
            le_trans (by norm_cast; omega) hdpos
          exact hd_pos_not_T (le_refl (D' + 1)) h1
      have hu_ball : u ∈ ball D := by simp [ball]
      have hv_ball : v ∈ ball D := by simp [ball]
      exact hα_adj le_rfl hu_ball hv_ball hadj hnotTD
    · -- Here m := shellIdx u < D
      set m := shellIdx u with hm_def
      have hm : m < D := lt_of_le_of_ne (hshell_le_D u) huD
      have hu_spec := hshell_spec u
      rw [← hm_def] at hu_spec
      have hdu_le : d m u ≤ ((4 * m + 3 : ℕ) : ℕ∞) := by
        rcases hu_spec with h_eqD | ⟨_, hle⟩
        · omega
        · exact hle
      by_cases hsame : shellIdx v = m
      · -- Case 2: Same shell m = shellIdx u = shellIdx v < D
        have hv_spec := hshell_spec v
        rw [hsame] at hv_spec
        have hdv_le : d m v ≤ ((4 * m + 3 : ℕ) : ℕ∞) := by
          rcases hv_spec with h_eqD | ⟨_, hle⟩
          · omega
          · exact hle
        have hu_bm : u ∈ ball m := hmem_ball hm (hdu_le.trans (by norm_cast; omega))
        have hv_bm : v ∈ ball m := hmem_ball hm (hdv_le.trans (by norm_cast; omega))
        -- Neither u nor v can span an edge in T m (for m=0, T 0 = ∅; for m>0, d (m-1) u ≥ 4)
        have hnotTm : s(u, v) ∉ T m := by
          by_cases hm0 : m = 0
          · simp [hm0, hT0]
          · have hklt : m - 1 < shellIdx u := by omega
            have ⟨_, hdpos⟩ := hlt_shell hklt
            have h1 : ((1 : ℕ) : ℕ∞) ≤ d (m - 1) u :=
              le_trans (by norm_cast; omega) hdpos
            exact hd_pos_not_T (by omega) h1
        have hαm_ne : α m u ≠ α m v := hα_adj (le_of_lt hm) hu_bm hv_bm hadj hnotTm
        -- Split into Subcase 2a (both ≤ 4m + 1) and Subcase 2b (at least one ≥ 4m + 2)
        by_cases hboth1 : d m u ≤ ((4 * m + 1 : ℕ) : ℕ∞) ∧ d m v ≤ ((4 * m + 1 : ℕ) : ℕ∞)
        · have hcu : c u = ofBool3 (α m u) := by
            dsimp [c]
            rw [← hm_def, if_pos hm, if_pos hboth1.1]
            rfl
          have hcv : c v = ofBool3 (α m v) := by
            dsimp [c]
            rw [hsame, if_pos hm, if_pos hboth1.2]
            rfl
          rw [hcu, hcv, ofBool3_ne_iff]
          exact hαm_ne
        · -- Subcase 2b: at least one of d m u, d m v is ≥ 4m + 2, so by 1-Lipschitz both ≥ 4m + 1 ≥ 1
          have hpos_u : ((1 : ℕ) : ℕ∞) ≤ d m u := by
            by_cases hu1 : d m u ≤ ((4 * m + 1 : ℕ) : ℕ∞)
            · have hv_not1 : ¬ (d m v ≤ ((4 * m + 1 : ℕ) : ℕ∞)) := fun hv1 ↦ hboth1 ⟨hu1, hv1⟩
              have hv_ge2 : ((4 * m + 2 : ℕ) : ℕ∞) ≤ d m v := enat_not_le_coe_iff.mp hv_not1
              have hlip := hd_lip m hadj.symm
              have hge : ((4 * m + 2 : ℕ) : ℕ∞) ≤ d m u + 1 := hv_ge2.trans hlip
              lift d m u to ℕ using (lt_of_le_of_lt hdu_le (ENat.natCast_lt_top _)).ne with nu
              have hge' : 4 * m + 2 ≤ nu + 1 := by exact_mod_cast hge
              exact_mod_cast (by omega : 1 ≤ nu)
            · have hu_ge2 : ((4 * m + 2 : ℕ) : ℕ∞) ≤ d m u := enat_not_le_coe_iff.mp hu1
              exact le_trans (by norm_cast; omega) hu_ge2
          have hnotTm1 : s(u, v) ∉ T (m + 1) := hd_pos_not_T (le_refl (m + 1)) hpos_u
          have hu_bm1 : u ∈ ball (m + 1) := hmem_next_ball hm (hdu_le.trans (by norm_cast; omega))
          have hv_bm1 : v ∈ ball (m + 1) := hmem_next_ball hm (hdv_le.trans (by norm_cast; omega))
          have hαm1_ne : α (m + 1) u ≠ α (m + 1) v :=
            hα_adj (by omega) hu_bm1 hv_bm1 hadj hnotTm1
          -- Extract finite distances nu, nv and apply layerColor_ne
          have hlip_uv := hd_lip m hadj
          have hlip_vu := hd_lip m hadj.symm
          rcases hlayer_eq hm_def.symm hm with ⟨hu0, hcu⟩ | ⟨hu1, hcu⟩ | ⟨hu2, hcu⟩ <;>
          rcases hlayer_eq hsame hm with ⟨hv0, hcv⟩ | ⟨hv1, hcv⟩ | ⟨hv2, hcv⟩
          · exact False.elim (hboth1 ⟨hu0, hv0⟩)
          · rw [hcu, hcv]
            exact layerColor_ne 0 1 _ _ _ _ (by decide) (by decide) hαm_ne hαm1_ne
          · -- Impossible: d m u ≤ 4m + 1 and d m v = 4m + 3 violates d m v ≤ d m u + 1
            have : ((4 * m + 3 : ℕ) : ℕ∞) ≤ ((4 * m + 1 : ℕ) : ℕ∞) + 1 := by
              calc
                ((4 * m + 3 : ℕ) : ℕ∞) = d m v := hv2.symm
                _ ≤ d m u + 1 := hlip_vu
                _ ≤ ((4 * m + 1 : ℕ) : ℕ∞) + 1 := add_le_add hu0 le_rfl
            norm_cast at this; omega
          · rw [hcu, hcv]
            exact layerColor_ne 1 0 _ _ _ _ (by decide) (by decide) hαm_ne hαm1_ne
          · rw [hcu, hcv]
            exact layerColor_ne 1 1 _ _ _ _ (by decide) (by decide) hαm_ne hαm1_ne
          · rw [hcu, hcv]
            exact layerColor_ne 1 2 _ _ _ _ (by decide) (by decide) hαm_ne hαm1_ne
          · -- Impossible: d m u = 4m + 3 and d m v ≤ 4m + 1 violates d m u ≤ d m v + 1
            have : ((4 * m + 3 : ℕ) : ℕ∞) ≤ ((4 * m + 1 : ℕ) : ℕ∞) + 1 := by
              calc
                ((4 * m + 3 : ℕ) : ℕ∞) = d m u := hu2.symm
                _ ≤ d m v + 1 := hlip_uv
                _ ≤ ((4 * m + 1 : ℕ) : ℕ∞) + 1 := add_le_add hv0 le_rfl
            norm_cast at this; omega
          · rw [hcu, hcv]
            exact layerColor_ne 2 1 _ _ _ _ (by decide) (by decide) hαm_ne hαm1_ne
          · rw [hcu, hcv]
            exact layerColor_ne 2 2 _ _ _ _ (by decide) (by decide) hαm_ne hαm1_ne
      · -- Case 3: Different shells m = shellIdx u < shellIdx v
        have hm_lt_sv : m < shellIdx v := lt_of_le_of_ne hle_shell (Ne.symm hsame)
        have ⟨_, hdv_ge4⟩ := hlt_shell hm_lt_sv
        have hlip_vu := hd_lip m hadj.symm
        -- Since d m u ≤ 4m + 3 and d m v ≥ 4m + 4 and d m v ≤ d m u + 1, we get d m u = 4m + 3 and d m v = 4m + 4
        have hdu_eq : d m u = ((4 * m + 3 : ℕ) : ℕ∞) := by
          have hdu_fin := (lt_of_le_of_lt hdu_le (ENat.natCast_lt_top _)).ne
          obtain ⟨nu, hnu⟩ := ENat.ne_top_iff_exists.mp hdu_fin
          rw [← hnu] at hdu_le hlip_vu ⊢
          have hnu_le : nu ≤ 4 * m + 3 := by exact_mod_cast hdu_le
          have hdv_le4 : d m v ≤ ((nu + 1 : ℕ) : ℕ∞) := by exact_mod_cast hlip_vu
          have hdv_fin := (lt_of_le_of_lt hdv_le4 (ENat.natCast_lt_top _)).ne
          obtain ⟨nv, hnv⟩ := ENat.ne_top_iff_exists.mp hdv_fin
          rw [← hnv] at hdv_ge4 hdv_le4
          have : 4 * m + 4 ≤ nv := by exact_mod_cast hdv_ge4
          have : nv ≤ nu + 1 := by exact_mod_cast hdv_le4
          have : nu = 4 * m + 3 := by omega
          exact_mod_cast this
        have hdv_eq : d m v = ((4 * m + 4 : ℕ) : ℕ∞) := by
          have hdv_le4 : d m v ≤ ((4 * m + 4 : ℕ) : ℕ∞) := by
            calc
              d m v ≤ d m u + 1 := hlip_vu
              _ = ((4 * m + 3 : ℕ) : ℕ∞) + 1 := by rw [hdu_eq]
              _ = ((4 * m + 4 : ℕ) : ℕ∞) := by norm_cast
          exact le_antisymm hdv_le4 hdv_ge4
        -- Color of u is layerColor 2 (α m u) (α (m + 1) u)
        have hcu : c u = layerColor 2 (α m u) (α (m + 1) u) := by
          rcases hlayer_eq hm_def.symm hm with ⟨hu0, _⟩ | ⟨hu1, _⟩ | ⟨_, hcu⟩
          · rw [hdu_eq] at hu0; norm_cast at hu0; omega
          · rw [hdu_eq] at hu1; norm_cast at hu1; omega
          · exact hcu
        -- Color of v is layerColor 3 (α m v) (α (m + 1) v) = ofBool3 (α (m + 1) v)
        have hcv : c v = layerColor 3 (α m v) (α (m + 1) v) := by
          have hd_m1_v : d (m + 1) v ≤ ((4 * m + 4 : ℕ) : ℕ∞) :=
            (hd_mono m v).trans (le_of_eq hdv_eq)
          by_cases hm1 : m + 1 < D
          · have hd_m1_le1 : d (m + 1) v ≤ ((4 * (m + 1) + 1 : ℕ) : ℕ∞) :=
              hd_m1_v.trans (by norm_cast; omega)
            have hd_m1_le3 : d (m + 1) v ≤ ((4 * (m + 1) + 3 : ℕ) : ℕ∞) :=
              hd_m1_le1.trans (by norm_cast; omega)
            have hsv_le : shellIdx v ≤ m + 1 :=
              Nat.find_min' (hshell_ex v) (Or.inr ⟨hm1, hd_m1_le3⟩)
            have hsv_eq : shellIdx v = m + 1 := by omega
            dsimp [c]
            rw [hsv_eq, if_pos hm1, if_pos hd_m1_le1]
            rfl
          · have hm1D : m + 1 = D := by omega
            have hsv_eq : shellIdx v = D := le_antisymm (hshell_le_D v) (by omega)
            dsimp [c]
            rw [hsv_eq, if_neg (lt_irrefl D), hm1D]
            rfl
        -- Both α m and α (m + 1) flip across u ~ v
        have hpos_u : ((1 : ℕ) : ℕ∞) ≤ d m u := by
          rw [hdu_eq]; norm_cast; omega
        have hnotTm : s(u, v) ∉ T m := hd_pos_not_T (by omega) hpos_u
        have hnotTm1 : s(u, v) ∉ T (m + 1) := hd_pos_not_T (le_refl (m + 1)) hpos_u
        have hu_bm : u ∈ ball m := hmem_ball hm (by rw [hdu_eq]; norm_cast; omega)
        have hv_bm : v ∈ ball m := hmem_ball hm (by rw [hdv_eq])
        have hu_bm1 : u ∈ ball (m + 1) := hmem_next_ball hm (by rw [hdu_eq]; norm_cast; omega)
        have hv_bm1 : v ∈ ball (m + 1) := hmem_next_ball hm (by rw [hdv_eq])
        have hαm_ne : α m u ≠ α m v := hα_adj (le_of_lt hm) hu_bm hv_bm hadj hnotTm
        have hαm1_ne : α (m + 1) u ≠ α (m + 1) v := hα_adj (by omega) hu_bm1 hv_bm1 hadj hnotTm1
        rw [hcu, hcv]
        exact layerColor_ne 2 3 _ _ _ _ (by decide) (by decide) hαm_ne hαm1_ne

  exact ⟨Coloring.mk c (fun {u v} hadj ↦ hc_valid hadj)⟩

end MainShellTheorem

end Erdos74Proof
