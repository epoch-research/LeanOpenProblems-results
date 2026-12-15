import Submission.TransferRawLightPaths

/-!
# Fixed-role shadows with globally disjoint path interiors

For fixed outer vertices `a,b`, a selected shadow witness is a simple path
`a-u-z₁-...-zₖ₋₁-v-b`.  This module obtains the per-position load directly
from raw *whole-host* lightness of the two relevant subpaths, and then
prunes to globally disjoint central interiors.  The integer thresholds make
the bound `(Mₗ-1)(Mᵣ-1)` valid.  A role-coloring lemma separately ensures
that every retained interior avoids *all* shadow endpoints and apices.
No shadow-to-target lifting or extremal transfer is claimed here.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571TransferShadowPruning

open E571ThetaFamily E571TransferRawLightPaths E571TransferSupportPruning

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `i`th central interior, counting `a` at position zero. -/
def centerPosition (k : ℕ) (hk : 2 ≤ k) (i : Fin (k-1)) : Fin (k+3) :=
  ⟨i.val+2, by have := i.isLt; omega⟩

/-- Physical central interiors of one full `(k+2)`-edge path. -/
noncomputable def centerImage (k : ℕ) (hk : 2 ≤ k) (f : Fin (k+3) → V) : Finset V :=
  Finset.univ.image fun i : Fin (k-1) => f (centerPosition k hk i)

/-- The ordered `u,v` labelling the shadow edge. -/
def shadowEnds (k : ℕ) (f : Fin (k+3) → V) : V × V :=
  (f ⟨1, by omega⟩, f ⟨k+1, by omega⟩)

/-- Raw lightness of exactly the two cuts needed at each central interior.
It imposes no lightness condition on the paths of length `k+1`. -/
def ShadowCutsLight (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (a b : V) (f : Fin (k+3) → V) : Prop :=
  ∀ i : Fin (k-1),
    (rawPaths G (i.val+2) a (f (centerPosition k hk i))).card < M (i.val+2) ∧
    (rawPaths G (k-i.val) (f (centerPosition k hk i)) b).card < M (k-i.val)

/-- The position-by-position shadow load, exactly as in (11), for integer
thresholds.  Candidates are distinct labelled full paths. -/
theorem shadow_position_load (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (a b : V) (F : Finset (Fin (k+3) → V))
    (hdata : ∀ f ∈ F, RootedPathData G (k+2) (by omega) a b f)
    (hcut : ∀ f ∈ F, ShadowCutsLight G M k hk a b f)
    (i : Fin (k-1)) (z : V) :
    (F.filter fun f => f (centerPosition k hk i) = z).card ≤
      (M (i.val+2)-1) * (M (k-i.val)-1) := by
  let j : Fin ((k+2)-1) := ⟨i.val+1, by have := i.isLt; omega⟩
  have hj : innerPosition (k+2) (by omega) j = centerPosition k hk i := by
    apply Fin.ext
    rfl
  have hleft : j.val+1 = i.val+2 := by dsimp [j]
  have hright : k+2-(j.val+1) = k-i.val := by
    have hi := i.isLt
    dsimp [j]
    omega
  have hp : ∀ f ∈ F, 2 ≤ j.val+1 →
      (rawPaths G (j.val+1) a (f (innerPosition (k+2) (by omega) j))).card < M (j.val+1) := by
    intro f hf _
    simpa only [hj, hleft] using (hcut f hf i).1
  have hs : ∀ f ∈ F, 2 ≤ k+2-(j.val+1) →
      (rawPaths G (k+2-(j.val+1)) (f (innerPosition (k+2) (by omega) j)) b).card <
        M (k+2-(j.val+1)) := by
    intro f hf _
    rw [hj, hright]
    exact (hcut f hf i).2
  have h := card_paths_at_position_le_of_cut G M (k+2) (by omega) a b F hdata j hp hs z
  have hright' : k+2-(i.val+2) = k-i.val := by have hi := i.isLt; omega
  rw [hj, hleft, hright'] at h
  have hneL : i.val+2 ≠ 1 := by omega
  have hneR : k-i.val ≠ 1 := by have hi := i.isLt; omega
  simpa only [strictMu, if_neg hneL, if_neg hneR] using h

/-- Sum of the per-position loads in the fixed shadow. -/
def shadowLoad (M : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin (k-1), (M (i.val+2)-1) * (M (k-i.val)-1)

/-- Prune a fixed shadow's selected full-path witnesses to a positive
fraction with globally pairwise-disjoint physical central interiors. -/
theorem prune_shadow_witnesses (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (a b : V) (F : Finset (Fin (k+3) → V))
    (hdata : ∀ f ∈ F, RootedPathData G (k+2) (by omega) a b f)
    (hcut : ∀ f ∈ F, ShadowCutsLight G M k hk a b f) :
    ∃ S : Finset (Fin (k+3) → V), S ⊆ F ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (centerImage k hk f) (centerImage k hk g)) ∧
      F.card ≤ S.card * (1 + (k-1) * shadowLoad M k) := by
  let pos (f : Fin (k+3) → V) (i : Fin (k-1)) := f (centerPosition k hk i)
  let B (i : Fin (k-1)) := (M (i.val+2)-1) * (M (k-i.val)-1)
  have hp : ∀ z i, (F.filter fun f => pos f i = z).card ≤ B i := by
    intro z i
    exact shadow_position_load G M k hk a b F hdata hcut i z
  obtain ⟨S, hsub, hdisj, hcard⟩ := exists_disjoint_indexed_subfamily F pos B hp
  refine ⟨S, hsub, ?_, ?_⟩
  · simpa only [pos, centerImage] using hdisj
  · simpa only [Fintype.card_fin, B, shadowLoad] using hcard

/-- When exactly one witness has been selected per ordered shadow edge,
the quantitative pruning is a bound on the *numbers of shadow edges* as
well as on the numbers of selected paths. -/
theorem prune_shadow_edges (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (a b : V) (F : Finset (Fin (k+3) → V))
    (hdata : ∀ f ∈ F, RootedPathData G (k+2) (by omega) a b f)
    (hcut : ∀ f ∈ F, ShadowCutsLight G M k hk a b f)
    (hunique : ∀ f ∈ F, ∀ g ∈ F, shadowEnds k f = shadowEnds k g → f = g) :
    ∃ S : Finset (Fin (k+3) → V), S ⊆ F ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (centerImage k hk f) (centerImage k hk g)) ∧
      (F.image (shadowEnds k)).card ≤
        (S.image (shadowEnds k)).card * (1 + (k-1) * shadowLoad M k) := by
  obtain ⟨S, hsub, hdisj, hcard⟩ := prune_shadow_witnesses G M k hk a b F hdata hcut
  have hF : (F.image (shadowEnds k)).card = F.card := by
    apply Finset.card_image_iff.mpr
    intro f hf g hg he
    exact hunique f hf g hg he
  have hS : (S.image (shadowEnds k)).card = S.card := by
    apply Finset.card_image_iff.mpr
    intro f hf g hg he
    exact hunique f (hsub hf) g (hsub hg) he
  exact ⟨S, hsub, hdisj, by simpa only [hF, hS] using hcard⟩

/-- All subpaths of lengths `2,...,L` are raw-light, including those that
start and end in different roles. -/
def LightUpTo (G : SimpleGraph V) (M : ℕ → ℕ) (n L : ℕ)
    (f : Fin (n+1) → V) : Prop :=
  ∀ x y : Fin (n+1), x.val+2 ≤ y.val → y.val-x.val ≤ L →
    (rawPaths G (y.val-x.val) (f x) (f y)).card < M (y.val-x.val)

/-- The note's assumption that every subpath of length `2,...,k` is light
implies precisely the two cut bounds used for shadow pruning. -/
theorem shadowCutsLight_of_lightUpTo (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (a b : V) (f : Fin (k+3) → V)
    (hdata : RootedPathData G (k+2) (by omega) a b f)
    (hlight : LightUpTo G M (k+2) k f) : ShadowCutsLight G M k hk a b f := by
  intro i
  have hi := i.isLt
  have hpre := hlight ⟨0, by omega⟩ (centerPosition k hk i) (by
    change 0+2 ≤ i.val+2
    omega) (by change i.val+2-0 ≤ k; omega)
  have hsuf := hlight (centerPosition k hk i) ⟨k+2, by omega⟩ (by
    change i.val+2+2 ≤ k+2
    omega) (by change (k+2)-(i.val+2) ≤ k; omega)
  have he : k+2-(i.val+2) = k-i.val := by omega
  constructor
  · simpa only [centerPosition, Nat.sub_zero, hdata.2.1] using hpre
  · simp only [centerPosition] at hsuf
    rw [he, hdata.2.2.1] at hsuf
    exact hsuf

/-- If the paths respect pairwise-disjoint positional roles, a central
interior from one path is physically distinct from the two apices and both
shadow endpoints of *any* selected path. -/
theorem center_avoids_all_shadow_roles (k : ℕ) (hk : 2 ≤ k)
    (F : Finset (Fin (k+3) → V)) (role : V → Fin (k+3))
    (hrole : ∀ f ∈ F, ∀ j, role (f j) = j)
    (f g : Fin (k+3) → V) (hf : f ∈ F) (hg : g ∈ F)
    (z : V) (hz : z ∈ centerImage k hk f) :
    z ≠ g ⟨0, by omega⟩ ∧ z ≠ g ⟨1, by omega⟩ ∧
    z ≠ g ⟨k+1, by omega⟩ ∧ z ≠ g ⟨k+2, by omega⟩ := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
  have hnot (j : Fin (k+3)) (hj : j.val < 2 ∨ k+1 ≤ j.val) : z ≠ g j := by
    intro he
    have hr : centerPosition k hk i = j := by
      calc
        centerPosition k hk i = role (f (centerPosition k hk i)) := (hrole f hf _).symm
        _ = role z := congrArg role hi
        _ = role (g j) := congrArg role he
        _ = j := hrole g hg j
    have hval := congrArg Fin.val hr
    have hlt := i.isLt
    dsimp [centerPosition] at hval
    omega
  exact ⟨hnot _ (by simp), hnot _ (by simp), hnot _ (by simp), hnot _ (by simp)⟩


/-- End-to-end fixed-shadow pruning in the setting of Section 5: the full
paths have all subpaths of lengths `2,...,k` raw-light, there is one witness
per ordered shadow edge, and every path respects the same disjoint positional
roles.  No assumption is made that the physical host itself is bipartite. -/
theorem prune_raw_light_shadow_with_roles (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (a b : V) (F : Finset (Fin (k+3) → V))
    (hdata : ∀ f ∈ F, RootedPathData G (k+2) (by omega) a b f)
    (hlight : ∀ f ∈ F, LightUpTo G M (k+2) k f)
    (hunique : ∀ f ∈ F, ∀ g ∈ F, shadowEnds k f = shadowEnds k g → f = g)
    (role : V → Fin (k+3)) (hrole : ∀ f ∈ F, ∀ j, role (f j) = j) :
    ∃ S : Finset (Fin (k+3) → V), S ⊆ F ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (centerImage k hk f) (centerImage k hk g)) ∧
      (∀ f ∈ S, ∀ g ∈ F, ∀ z ∈ centerImage k hk f,
        z ≠ g ⟨0, by omega⟩ ∧ z ≠ g ⟨1, by omega⟩ ∧
        z ≠ g ⟨k+1, by omega⟩ ∧ z ≠ g ⟨k+2, by omega⟩) ∧
      (F.image (shadowEnds k)).card ≤
        (S.image (shadowEnds k)).card * (1 + (k-1) * shadowLoad M k) := by
  have hcut : ∀ f ∈ F, ShadowCutsLight G M k hk a b f := by
    intro f hf
    exact shadowCutsLight_of_lightUpTo G M k hk a b f (hdata f hf) (hlight f hf)
  obtain ⟨S, hsub, hdisj, hcard⟩ :=
    prune_shadow_edges G M k hk a b F hdata hcut hunique
  refine ⟨S, hsub, hdisj, ?_, hcard⟩
  intro f hf g hg z hz
  exact center_avoids_all_shadow_roles k hk F role hrole f g (hsub hf) hg z hz

/-- At `k=2` the shadow load reduces to the familiar squared codegree bound. -/
theorem shadowLoad_two (M : ℕ → ℕ) :
    shadowLoad M 2 = (M 2-1)^2 := by
  simp [shadowLoad, Nat.pow_two]

end E571TransferShadowPruning
