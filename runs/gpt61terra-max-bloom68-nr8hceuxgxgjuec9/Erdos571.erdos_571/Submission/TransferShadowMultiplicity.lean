import Submission.TransferShadowPruning

/-!
# Raw-light multiplicity of fixed shadow edges

For fixed outer endpoints, deleting them from a witness path is injective.
If its central `k`-path is raw-light, at most `M k - 1` witnesses have the
same ordered shadow endpoints.  Thus the actual set of ordered shadow
edges retains a fixed fraction of the witness count.  This is the
per-outer-pair part of equation (10), not its global summation.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571TransferShadowMultiplicity

open E571ThetaFamily E571TransferRawLightPaths E571TransferShadowPruning

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The central `u-z₁-...-zₖ₋₁-v` subpath of an `(k+2)`-path. -/
def centralPath (k : ℕ) (f : Fin (k+3) → V) : Fin (k+1) → V :=
  fun i => f ⟨i.val+1, by have := i.isLt; omega⟩

/-- With the outer vertices fixed, the central subpath determines the
entire labelled path. -/
theorem centralPath_injOn (k : ℕ) (hk : 2 ≤ k) (a b : V)
    (G : SimpleGraph V) (F : Finset (Fin (k+3) → V))
    (hdata : ∀ f ∈ F, RootedPathData G (k+2) (by omega) a b f) :
    Set.InjOn (centralPath k : (Fin (k+3) → V) → (Fin (k+1) → V))
      (↑F : Set (Fin (k+3) → V)) := by
  intro f hf g hg he
  have hfdata := hdata f hf
  have hgdata := hdata g hg
  funext u
  by_cases h0 : u.val = 0
  · have hu : u = ⟨0, by omega⟩ := Fin.ext h0
    rw [hu, hfdata.2.1, hgdata.2.1]
  · by_cases hn : u.val = k+2
    · have hu : u = ⟨k+2, by omega⟩ := Fin.ext hn
      rw [hu, hfdata.2.2.1, hgdata.2.2.1]
    · let t : Fin (k+1) := ⟨u.val-1, by have := u.isLt; omega⟩
      have ht : (⟨t.val+1, by have := t.isLt; omega⟩ : Fin (k+3)) = u := by
        apply Fin.ext
        dsimp [t]
        omega
      have hc := congrFun he t
      change f ⟨t.val+1, by have := t.isLt; omega⟩ =
        g ⟨t.val+1, by have := t.isLt; omega⟩ at hc
      simpa only [ht] using hc

/-- The central restriction of an injective path is itself a simple
whole-host path with the ordered shadow endpoints. -/
theorem centralPath_mem_rawPaths (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (a b : V) (f : Fin (k+3) → V)
    (hf : RootedPathData G (k+2) (by omega) a b f) :
    centralPath k f ∈ rawPaths G k (shadowEnds k f).1 (shadowEnds k f).2 := by
  apply (mem_rawPaths _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply Fin.ext
    have h := congrArg Fin.val (hf.1 hxy)
    dsimp only at h
    omega
  · rfl
  · rfl
  · intro x y hxy
    apply hf.2.2.2
    simp only [pathGraph_adj] at hxy ⊢
    omega

/-- Every represented shadow edge has at most `M k - 1` full-path
witnesses.  The count defining lightness is the complete physical-host
simple-path count. -/
theorem fixed_shadow_edge_multiplicity (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (a b : V) (F : Finset (Fin (k+3) → V))
    (hdata : ∀ f ∈ F, RootedPathData G (k+2) (by omega) a b f)
    (hlight : ∀ f ∈ F, LightUpTo G M (k+2) k f) (u v : V) :
    (F.filter fun f => shadowEnds k f = (u,v)).card ≤ M k - 1 := by
  classical
  let S := F.filter fun f => shadowEnds k f = (u,v)
  change S.card ≤ M k - 1
  by_cases hs : S.Nonempty
  · obtain ⟨f, hf⟩ := hs
    have hfF : f ∈ F := (Finset.mem_filter.mp hf).1
    have hfend : shadowEnds k f = (u,v) := (Finset.mem_filter.mp hf).2
    have hsub : S.image (centralPath k) ⊆ rawPaths G k u v := by
      intro q hq
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hgF, hgends⟩ := Finset.mem_filter.mp hg
      have h := centralPath_mem_rawPaths G k hk a b g (hdata g hgF)
      rw [hgends] at h
      exact h
    have hcenter := hlight f hfF ⟨1, by omega⟩ ⟨k+1, by omega⟩ (by
      change 1+2 ≤ k+1
      omega) (by change k+1-1 ≤ k; omega)
    have he : (k+1)-1 = k := by omega
    rw [he] at hcenter
    have hu : f ⟨1, by omega⟩ = u := congrArg Prod.fst hfend
    have hv : f ⟨k+1, by omega⟩ = v := congrArg Prod.snd hfend
    rw [hu, hv] at hcenter
    have hcard : (S.image (centralPath k)).card = S.card := by
      apply Finset.card_image_iff.mpr
      intro g hg g' hg' heq
      exact centralPath_injOn k hk a b G F hdata
        (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg').1 heq
    have hb := Finset.card_le_card hsub
    rw [hcard] at hb
    omega
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

/-- At fixed `a,b`, selecting one shadow edge per represented ordered pair
loses at most the stated integer factor relative to the full-path count. -/
theorem card_paths_le_shadow_edges (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (a b : V) (F : Finset (Fin (k+3) → V))
    (hdata : ∀ f ∈ F, RootedPathData G (k+2) (by omega) a b f)
    (hlight : ∀ f ∈ F, LightUpTo G M (k+2) k f) :
    F.card ≤ (M k - 1) * (F.image (shadowEnds k)).card := by
  classical
  apply Finset.card_le_mul_card_image F (M k - 1)
  intro p hp
  obtain ⟨u,v⟩ := p
  exact fixed_shadow_edge_multiplicity G M k hk a b F hdata hlight u v


/-- Select exactly one path per represented ordered shadow edge.  This is
finite choice, not a structural assumption on the original candidate family. -/
theorem exists_one_witness_per_shadow_edge (k : ℕ)
    (F : Finset (Fin (k+3) → V)) :
    ∃ R : Finset (Fin (k+3) → V), R ⊆ F ∧
      R.image (shadowEnds k) = F.image (shadowEnds k) ∧
      ∀ f ∈ R, ∀ g ∈ R, shadowEnds k f = shadowEnds k g → f = g := by
  classical
  let E := F.image (shadowEnds k)
  have hwitness (e : ↥E) : ∃ f ∈ F, shadowEnds k f = e.val :=
    Finset.mem_image.mp e.property
  let pick (e : ↥E) : Fin (k+3) → V := Classical.choose (hwitness e)
  have hpick (e : ↥E) : pick e ∈ F ∧ shadowEnds k (pick e) = e.val :=
    Classical.choose_spec (hwitness e)
  let R := Finset.univ.image pick
  have hsub : R ⊆ F := by
    intro f hf
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hf
    exact (hpick e).1
  have himage : R.image (shadowEnds k) = E := by
    ext p
    constructor
    · intro hp
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hf
      rw [(hpick e).2]
      exact e.property
    · intro hp
      let e : ↥E := ⟨p, hp⟩
      refine Finset.mem_image.mpr ⟨pick e, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
      · exact (hpick e).2
  refine ⟨R, hsub, himage, ?_⟩
  intro f hf g hg heq
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hg
  have he : e = e' := by
    apply Subtype.ext
    exact (hpick e).2.symm.trans (heq.trans (hpick e').2)
  exact congrArg pick he

/-- The complete finite pruning pipeline for a fixed outer pair: start with
all role-respecting light witnesses, select one per shadow edge, and prune
so central interiors are globally disjoint and avoid every original shadow
endpoint and apex role.  The inequality includes both multiplicity losses. -/
theorem prune_all_light_shadow_witnesses (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (a b : V) (F : Finset (Fin (k+3) → V))
    (hdata : ∀ f ∈ F, RootedPathData G (k+2) (by omega) a b f)
    (hlight : ∀ f ∈ F, LightUpTo G M (k+2) k f)
    (role : V → Fin (k+3)) (hrole : ∀ f ∈ F, ∀ j, role (f j) = j) :
    ∃ S : Finset (Fin (k+3) → V), S ⊆ F ∧
      (∀ f ∈ S, ∀ g ∈ S, shadowEnds k f = shadowEnds k g → f = g) ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (centerImage k hk f) (centerImage k hk g)) ∧
      (∀ f ∈ S, ∀ g ∈ F, ∀ z ∈ centerImage k hk f,
        z ≠ g ⟨0, by omega⟩ ∧ z ≠ g ⟨1, by omega⟩ ∧
        z ≠ g ⟨k+1, by omega⟩ ∧ z ≠ g ⟨k+2, by omega⟩) ∧
      F.card ≤ (M k - 1) * ((S.image (shadowEnds k)).card *
        (1 + (k-1)*shadowLoad M k)) := by
  obtain ⟨R, hRF, himage, hunique⟩ := exists_one_witness_per_shadow_edge k F
  have hdataR : ∀ f ∈ R, RootedPathData G (k+2) (by omega) a b f :=
    fun f hf => hdata f (hRF hf)
  have hcutR : ∀ f ∈ R, ShadowCutsLight G M k hk a b f := by
    intro f hf
    exact shadowCutsLight_of_lightUpTo G M k hk a b f (hdataR f hf) (hlight f (hRF hf))
  obtain ⟨S, hSR, hdisj, hcard⟩ :=
    prune_shadow_edges G M k hk a b R hdataR hcutR hunique
  have hSF : S ⊆ F := hSR.trans hRF
  refine ⟨S, hSF, ?_, hdisj, ?_, ?_⟩
  · intro f hf g hg he
    exact hunique f (hSR hf) g (hSR hg) he
  · intro f hf g hg z hz
    exact center_avoids_all_shadow_roles k hk F role hrole f g (hSF hf) hg z hz
  · have hF := card_paths_le_shadow_edges G M k hk a b F hdata hlight
    rw [himage] at hcard
    exact hF.trans (Nat.mul_le_mul_left (M k-1) hcard)

end E571TransferShadowMultiplicity

#print axioms E571TransferShadowMultiplicity.prune_all_light_shadow_witnesses
