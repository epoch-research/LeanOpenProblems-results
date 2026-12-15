import Submission.TransferSupportPruning
import Submission.ThetaFamilySubpaths
import Submission.TreeCountBasic

/-!
# Raw-light path packing

All path multiplicities in this file count injective labelled paths in the
*entire host graph*, with no restriction to roles, colors, or the candidate
family.  We prove the finite packing ingredient of the proposed two-apex
transfer, not the reservoir lemma or the transfer theorem itself.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571TransferRawLightPaths

open E571ThetaFamily E571TransferSupportPruning

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every injective, adjacency-preserving ordered `m`-edge path in the host
with the specified endpoints; this is a raw whole-host count. -/
noncomputable def rawPaths (G : SimpleGraph V) (m : ℕ) (x y : V) :
    Finset (Fin (m+1) → V) :=
  (E571TreeCount.copies (pathGraph (m+1)) G).filter fun f =>
    f ⟨0, by omega⟩ = x ∧ f ⟨m, by omega⟩ = y

@[simp] theorem mem_rawPaths (G : SimpleGraph V) (m : ℕ) (x y : V)
    (f : Fin (m+1) → V) : f ∈ rawPaths G m x y ↔
      Function.Injective f ∧ f ⟨0, by omega⟩ = x ∧ f ⟨m, by omega⟩ = y ∧
      ∀ u v, (pathGraph (m+1)).Adj u v → G.Adj (f u) (f v) := by
  simp only [rawPaths, Finset.mem_filter, E571TreeCount.mem_copies]
  tauto

/-- Between fixed ordered endpoints there is at most one one-edge path. -/
theorem rawPaths_one_card_le (G : SimpleGraph V) (x y : V) :
    (rawPaths G 1 x y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro f hf g hg
  have hf' := (mem_rawPaths G 1 x y f).mp hf
  have hg' := (mem_rawPaths G 1 x y g).mp hg
  funext i
  fin_cases i
  · exact hf'.2.1.trans hg'.2.1.symm
  · exact hf'.2.2.1.trans hg'.2.2.1.symm

/-- Every proper contiguous subpath of length at least two has raw endpoint
multiplicity strictly below its integer threshold. -/
def ProperLight (G : SimpleGraph V) (M : ℕ → ℕ) (k : ℕ)
    (f : Fin (k+1) → V) : Prop :=
  ∀ a b : Fin (k+1), a.val + 2 ≤ b.val → b.val - a.val < k →
    (rawPaths G (b.val-a.val) (f a) (f b)).card < M (b.val-a.val)

/-- The bound for a piece of length one is exactly one; longer pieces use
the stipulated raw-light threshold (which is an integer). -/
def mu (M : ℕ → ℕ) (m : ℕ) : ℕ := if m = 1 then 1 else M m

/-- The sharper bound for integer thresholds: a raw-light multiplicity is
at most `M m - 1`.  Length one remains bounded by one. -/
def strictMu (M : ℕ → ℕ) (m : ℕ) : ℕ := if m = 1 then 1 else M m - 1

theorem strictMu_le_mu (M : ℕ → ℕ) (m : ℕ) : strictMu M m ≤ mu M m := by
  by_cases h : m = 1 <;> simp [strictMu, mu, h]

/-- The physical vertex load obtained by summing the position bounds. -/
def loadBound (M : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin (k-1), mu M (i.val+1) * mu M (k-(i.val+1))

/-- A rooted simple path restricts to a raw simple prefix. -/
theorem prefix_mem_rawPaths (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (x y : V) (f : Fin (k+1) → V) (hf : RootedPathData G k hk x y f)
    (i : Fin (k-1)) : pathPrefix k hk i f ∈
      rawPaths G (i.val+1) x (f (innerPosition k hk i)) := by
  apply (mem_rawPaths _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply Fin.ext
    have hh := hf.1 hab
    simpa using congrArg Fin.val hh
  · simpa only [pathPrefix] using hf.2.1
  · rfl
  · intro a b hab
    apply hf.2.2.2
    simpa only [pathGraph_adj] using hab

/-- A rooted simple path restricts to a raw simple suffix. -/
theorem suffix_mem_rawPaths (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (x y : V) (f : Fin (k+1) → V) (hf : RootedPathData G k hk x y f)
    (i : Fin (k-1)) : pathSuffix k hk i f ∈
      rawPaths G (k-(i.val+1)) (f (innerPosition k hk i)) y := by
  apply (mem_rawPaths _ _ _ _ _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply Fin.ext
    have hh := hf.1 hab
    have hval := congrArg Fin.val hh
    dsimp only at hval
    omega
  · rfl
  · have hi := i.isLt
    have he : (⟨i.val+1 + (k-(i.val+1)), by omega⟩ : Fin (k+1)) =
        ⟨k, by omega⟩ := Fin.ext (by change i.val+1 + (k-(i.val+1)) = k; omega)
    simpa only [pathSuffix, he] using hf.2.2.1
  · intro a b hab
    apply hf.2.2.2
    simp only [pathGraph_adj] at hab ⊢
    omega

/-- Lightness of a proper prefix, directly from the all-subpaths condition. -/
theorem prefix_raw_light (G : SimpleGraph V) (M : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k)
    (x y : V) (f : Fin (k+1) → V) (hf : RootedPathData G k hk x y f)
    (hc : ProperLight G M k f) (i : Fin (k-1)) (h₂ : 2 ≤ i.val+1) :
    (rawPaths G (i.val+1) x (f (innerPosition k hk i))).card < M (i.val+1) := by
  have hi := i.isLt
  have h := hc ⟨0, by omega⟩ (innerPosition k hk i) (by
    change 0+2 ≤ i.val+1
    exact h₂) (by change i.val+1-0 < k; omega)
  simpa only [innerPosition, Nat.sub_zero, hf.2.1] using h

/-- Lightness of a proper suffix, directly from the all-subpaths condition. -/
theorem suffix_raw_light (G : SimpleGraph V) (M : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k)
    (x y : V) (f : Fin (k+1) → V) (hf : RootedPathData G k hk x y f)
    (hc : ProperLight G M k f) (i : Fin (k-1)) (h₂ : 2 ≤ k-(i.val+1)) :
    (rawPaths G (k-(i.val+1)) (f (innerPosition k hk i)) y).card <
      M (k-(i.val+1)) := by
  have hi := i.isLt
  have h := hc (innerPosition k hk i) ⟨k, by omega⟩ (by
    change i.val+1+2 ≤ k
    omega) (by change k-(i.val+1) < k; omega)
  simpa only [innerPosition, hf.2.2.1] using h

/-- For paths through `z` at a fixed position, there are at most `μ_i`
possible prefixes.  Lightness is measured in the whole host. -/
theorem card_prefixes_at_position_le_of_cut (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f)
    (i : Fin (k-1))
    (hshort : ∀ f ∈ F, 2 ≤ i.val+1 →
      (rawPaths G (i.val+1) x (f (innerPosition k hk i))).card < M (i.val+1))
    (z : V) :
    ((F.filter fun f => f (innerPosition k hk i) = z).image
      (pathPrefix k hk i)).card ≤ strictMu M (i.val+1) := by
  classical
  let S := F.filter fun f => f (innerPosition k hk i) = z
  change (S.image (pathPrefix k hk i)).card ≤ _
  by_cases hs : S.Nonempty
  · obtain ⟨f, hf⟩ := hs
    have hfF : f ∈ F := (Finset.mem_filter.mp hf).1
    have hfz : f (innerPosition k hk i) = z := (Finset.mem_filter.mp hf).2
    have hsub : S.image (pathPrefix k hk i) ⊆ rawPaths G (i.val+1) x z := by
      intro q hq
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hgF, hgz⟩ := Finset.mem_filter.mp hg
      simpa only [hgz] using prefix_mem_rawPaths G k hk x y g (hdata g hgF) i
    have hbound : (rawPaths G (i.val+1) x z).card ≤ strictMu M (i.val+1) := by
      by_cases h1 : i.val+1 = 1
      · unfold strictMu
        rw [if_pos h1, h1]
        exact rawPaths_one_card_le G x z
      · have htwo : 2 ≤ i.val+1 := by omega
        have hl := hshort f hfF htwo
        rw [hfz] at hl
        have hb : (rawPaths G (i.val+1) x z).card ≤ M (i.val+1)-1 := by omega
        simpa only [strictMu, if_neg h1] using hb
    exact (Finset.card_le_card hsub).trans hbound
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [hempty, Finset.image_empty, Finset.card_empty, Nat.zero_le]

/-- The corresponding bound for suffixes. -/
theorem card_suffixes_at_position_le_of_cut (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f)
    (i : Fin (k-1))
    (hshort : ∀ f ∈ F, 2 ≤ k-(i.val+1) →
      (rawPaths G (k-(i.val+1)) (f (innerPosition k hk i)) y).card < M (k-(i.val+1)))
    (z : V) :
    ((F.filter fun f => f (innerPosition k hk i) = z).image
      (pathSuffix k hk i)).card ≤ strictMu M (k-(i.val+1)) := by
  classical
  let S := F.filter fun f => f (innerPosition k hk i) = z
  change (S.image (pathSuffix k hk i)).card ≤ _
  by_cases hs : S.Nonempty
  · obtain ⟨f, hf⟩ := hs
    have hfF : f ∈ F := (Finset.mem_filter.mp hf).1
    have hfz : f (innerPosition k hk i) = z := (Finset.mem_filter.mp hf).2
    have hsub : S.image (pathSuffix k hk i) ⊆ rawPaths G (k-(i.val+1)) z y := by
      intro q hq
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hgF, hgz⟩ := Finset.mem_filter.mp hg
      simpa only [hgz] using suffix_mem_rawPaths G k hk x y g (hdata g hgF) i
    have hbound : (rawPaths G (k-(i.val+1)) z y).card ≤ strictMu M (k-(i.val+1)) := by
      by_cases h1 : k-(i.val+1) = 1
      · unfold strictMu
        rw [if_pos h1, h1]
        exact rawPaths_one_card_le G z y
      · have hi := i.isLt
        have htwo : 2 ≤ k-(i.val+1) := by omega
        have hl := hshort f hfF htwo
        rw [hfz] at hl
        have hb : (rawPaths G (k-(i.val+1)) z y).card ≤ M (k-(i.val+1))-1 := by omega
        simpa only [strictMu, if_neg h1] using hb
    exact (Finset.card_le_card hsub).trans hbound
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [hempty, Finset.image_empty, Finset.card_empty, Nat.zero_le]


/-- The prefix bound under the stronger all-proper-subpaths assumption. -/
theorem card_prefixes_at_position_le (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f)
    (hclean : ∀ f ∈ F, ProperLight G M k f)
    (i : Fin (k-1)) (z : V) :
    ((F.filter fun f => f (innerPosition k hk i) = z).image
      (pathPrefix k hk i)).card ≤ mu M (i.val+1) := by
  have h := card_prefixes_at_position_le_of_cut G M k hk x y F hdata i
    (fun f hf htwo => prefix_raw_light G M k hk x y f (hdata f hf) (hclean f hf) i htwo) z
  exact h.trans (strictMu_le_mu M (i.val+1))

/-- The suffix bound under the stronger all-proper-subpaths assumption. -/
theorem card_suffixes_at_position_le (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f)
    (hclean : ∀ f ∈ F, ProperLight G M k f)
    (i : Fin (k-1)) (z : V) :
    ((F.filter fun f => f (innerPosition k hk i) = z).image
      (pathSuffix k hk i)).card ≤ mu M (k-(i.val+1)) := by
  have h := card_suffixes_at_position_le_of_cut G M k hk x y F hdata i
    (fun f hf htwo => suffix_raw_light G M k hk x y f (hdata f hf) (hclean f hf) i htwo) z
  exact h.trans (strictMu_le_mu M (k-(i.val+1)))

/-- At a single cut it suffices for just the prefix and suffix to be
raw-light; no other subpath of the witness is constrained. -/
theorem card_paths_at_position_le_of_cut (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f)
    (i : Fin (k-1))
    (hprefix : ∀ f ∈ F, 2 ≤ i.val+1 →
      (rawPaths G (i.val+1) x (f (innerPosition k hk i))).card < M (i.val+1))
    (hsuffix : ∀ f ∈ F, 2 ≤ k-(i.val+1) →
      (rawPaths G (k-(i.val+1)) (f (innerPosition k hk i)) y).card < M (k-(i.val+1)))
    (z : V) :
    (F.filter fun f => f (innerPosition k hk i) = z).card ≤
      strictMu M (i.val+1) * strictMu M (k-(i.val+1)) := by
  exact (card_paths_at_position_le_prefix_mul_suffix k hk F i z).trans
    (Nat.mul_le_mul (card_prefixes_at_position_le_of_cut G M k hk x y F hdata i hprefix z)
      (card_suffixes_at_position_le_of_cut G M k hk x y F hdata i hsuffix z))

/-- Section 2.2's per-position product bound, now proved from actual raw
whole-host simple-path counts. -/
theorem card_paths_at_position_le (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f)
    (hclean : ∀ f ∈ F, ProperLight G M k f)
    (i : Fin (k-1)) (z : V) :
    (F.filter fun f => f (innerPosition k hk i) = z).card ≤
      mu M (i.val+1) * mu M (k-(i.val+1)) := by
  exact (card_paths_at_position_le_prefix_mul_suffix k hk F i z).trans
    (Nat.mul_le_mul (card_prefixes_at_position_le G M k hk x y F hdata hclean i z)
      (card_suffixes_at_position_le G M k hk x y F hdata hclean i z))

/-- Any given physical vertex occurs internally in at most `loadBound`
paths in the family, summing over all possible internal positions. -/
theorem card_paths_through_vertex_le (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f)
    (hclean : ∀ f ∈ F, ProperLight G M k f) (z : V) :
    (F.filter fun f => z ∈ internalImage k hk f).card ≤ loadBound M k := by
  have h := position_load_sum F (fun f (i : Fin (k-1)) => f (innerPosition k hk i))
    (fun i => mu M (i.val+1) * mu M (k-(i.val+1)))
    (fun z i => card_paths_at_position_le G M k hk x y F hdata hclean i z) z
  simp only [internalImage, loadBound] at *
  convert h using 1
  congr 1

/-- Quantitative packing of raw-light paths: all paths are fixed-endpoint,
simple, and all proper contiguous subpaths of length at least two are
raw-light.  The conclusion is a subfamily with pairwise disjoint *physical*
interiors, and the loss is exactly the stated fixed constant. -/
theorem exists_raw_light_path_packing (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f)
    (hclean : ∀ f ∈ F, ProperLight G M k f) :
    ∃ S : Finset (Fin (k+1) → V), S ⊆ F ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (internalImage k hk f) (internalImage k hk g)) ∧
      F.card ≤ S.card * (1 + (k-1) * loadBound M k) := by
  apply exists_disjoint_support_subfamily F (internalImage k hk) (k-1) (loadBound M k)
  · intro f _; exact internalImage_card_le k hk f
  · exact card_paths_through_vertex_le G M k hk x y F hdata hclean

/-- A clean witness can be chosen avoiding any fixed physical forbidden set;
the two prescribed endpoints are not part of the interior and therefore may
lie in that forbidden set. -/
theorem exists_raw_light_path_avoiding (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f)
    (hclean : ∀ f ∈ F, ProperLight G M k f) (C : Finset V)
    (hlarge : C.card * loadBound M k < F.card) :
    ∃ f ∈ F, Disjoint (internalImage k hk f) C := by
  exact exists_support_avoiding F (internalImage k hk) C (loadBound M k)
    (card_paths_through_vertex_le G M k hk x y F hdata hclean) hlarge

/-- In particular, a large enough family contains any prescribed finite
number of internally disjoint witnesses. -/
theorem exists_raw_light_p_paths (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f)
    (hclean : ∀ f ∈ F, ProperLight G M k f) (p : ℕ) (hp : 0 < p)
    (hlarge : (p-1) * (1 + (k-1) * loadBound M k) < F.card) :
    ∃ S : Finset (Fin (k+1) → V), S ⊆ F ∧ p ≤ S.card ∧
      ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (internalImage k hk f) (internalImage k hk g) := by
  obtain ⟨S, hsub, hdisj, hcard⟩ :=
    exists_raw_light_path_packing G M k hk x y F hdata hclean
  refine ⟨S, hsub, ?_, hdisj⟩
  by_contra h
  have hsmall : S.card ≤ p-1 := by omega
  have hm := Nat.mul_le_mul_right (1 + (k-1)*loadBound M k) hsmall
  omega

/-- The canonical family consists of *all* whole-host simple rooted paths
whose proper subpaths are raw-light. -/
noncomputable def cleanPaths (G : SimpleGraph V) (M : ℕ → ℕ) (k : ℕ) (x y : V) :
    Finset (Fin (k+1) → V) :=
  (rawPaths G k x y).filter (ProperLight G M k)

@[simp] theorem mem_cleanPaths (G : SimpleGraph V) (M : ℕ → ℕ) (k : ℕ)
    (x y : V) (f : Fin (k+1) → V) :
    f ∈ cleanPaths G M k x y ↔ f ∈ rawPaths G k x y ∧ ProperLight G M k f := by
  simp only [cleanPaths, Finset.mem_filter]

/-- Packing theorem for the canonical finite set of every clean rooted path,
with no assumed bound on a restricted or role-dependent path count. -/
theorem canonical_clean_path_packing (G : SimpleGraph V) (M : ℕ → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (x y : V) :
    ∃ S : Finset (Fin (k+1) → V), S ⊆ cleanPaths G M k x y ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (internalImage k hk f) (internalImage k hk g)) ∧
      (cleanPaths G M k x y).card ≤ S.card * (1 + (k-1) * loadBound M k) := by
  apply exists_raw_light_path_packing G M k hk x y (cleanPaths G M k x y)
  · intro f hf
    exact (mem_rawPaths G k x y f).mp ((mem_cleanPaths G M k x y f).mp hf).1
  · intro f hf
    exact ((mem_cleanPaths G M k x y f).mp hf).2

/-- At length two there are no proper contiguous subpaths of length ≥ 2. -/
theorem properLight_two (G : SimpleGraph V) (M : ℕ → ℕ) (f : Fin 3 → V) :
    ProperLight G M 2 f := by
  intro a b hab hproper
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- The length-two load bound has the expected value one. -/
theorem loadBound_two (M : ℕ → ℕ) : loadBound M 2 = 1 := by
  simp [loadBound, mu]

end E571TransferRawLightPaths
