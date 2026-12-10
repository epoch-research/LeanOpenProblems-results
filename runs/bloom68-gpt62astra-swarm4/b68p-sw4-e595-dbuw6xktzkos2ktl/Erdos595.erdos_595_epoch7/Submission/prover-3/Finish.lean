import Submission.Base
import Submission.Mode
import Submission.Flag

/-!
# A masked binary graph that arrows a triangle

The ending index orders the descriptors of the binary comb. Its end-homogeneous
colors are whole matrices of edge labels, so the mode configuration can pick its
rows and columns *after* the comb has been found.
-/

namespace Erdos595.Finish
universe u
open SimpleGraph

private theorem no_cover_of_triangles {W : Type u} (F : SimpleGraph W)
    (hit : ∀ c : W → W → ℕ, ∃ a b z : W, F.Adj a b ∧ F.Adj a z ∧ F.Adj b z ∧
      c a b = c a z ∧ c a z = c b z) :
    ¬ ∃ H : ℕ → SimpleGraph W, (∀ n, (H n).CliqueFree 3) ∧ F = ⨆ n, H n := by
  classical
  rintro ⟨H, free, cover⟩
  let c (a b : W) := if e : ∃ n, (H n).Adj a b then e.choose else 0
  have colored {a b : W} (h : F.Adj a b) : (H (c a b)).Adj a b := by
    rw [cover, SimpleGraph.iSup_adj] at h
    simpa only [c, dif_pos h] using h.choose_spec
  obtain ⟨a, b, z, hab, haz, hbz, eab, eaz⟩ := hit c
  have ab := colored hab
  have az := colored haz
  rw [eab, eaz] at ab
  rw [eaz] at az
  exact free (c b z) {a, b, z} (is3Clique_triple_iff.2 ⟨ab, az, colored hbz⟩)

private theorem graph_of_index (I : Type u) [LinearOrder I] [WellFoundedLT I] [Infinite I]
    (big : ∀ f : I → Set (Set ℕ), ¬ Function.Injective f) :
    ∃ (W : Type u) (_ : Infinite W) (F : SimpleGraph W), F.CliqueFree 4 ∧
      ¬ ∃ H : ℕ → SimpleGraph W, (∀ n, (H n).CliqueFree 3) ∧ F = ⨆ n, H n := by
  classical
  obtain ⟨M, R, unique, irr, mode⟩ := Mask.exists_modes big
  have : Nonempty M := by
    obtain ⟨_, _, _, _, _, p, _⟩ := mode (fun _ _ _ _ _ => 0)
    exact ⟨p⟩
  -- Only the first component of the lexicographic descriptor matters to the triangle.
  obtain ⟨loT, wfT⟩ := exists_wellFoundedLT (I × M × Set M)
  let J := I ×ₗ (I × M × Set M)
  let doc (h i : I) (p : M) (U : Set M) : J := toLex (i, h, p, U)
  have : Infinite J := by change Infinite (I × (I × M × Set M)); infer_instance
  obtain ⟨L, loL, wfL, lab, base⟩ := Base.exists_base J (M → M → ℕ)
  -- Even the constant coloring embeds all descriptors as distinct split levels.
  obtain ⟨_, _, l₀, mono₀, _⟩ := base (fun _ _ _ _ => 0)
  have : Infinite L := Infinite.of_injective l₀ mono₀.injective
  let src (s : L) := (ofLex (lab s)).2.1
  let dst (s : L) := (ofLex (lab s)).1
  let token (s : L) := (ofLex (lab s)).2.2.1
  let line (s : L) := (ofLex (lab s)).2.2.2
  let F := Flag.graph R src dst token line
  refine ⟨(L → Bool) × M, inferInstance, F, Flag.free4 R src dst token line unique irr,
    no_cover_of_triangles F ?_⟩
  intro c
  obtain ⟨Z, xb, l, mono, bits, sync⟩ := base (fun a b p q => c (a, p) (b, q))
  let d (h i : I) (p y : M) (U : Set M) := c (xb (doc h i p U), p) (Z, y)
  obtain ⟨h, i, j, hhi, hij, p, q, z, U, V, hpq, hpz, hqz, pairU, pairV,
    hqU, hzU, hzV, same₁, same₂⟩ := mode d
  let a := doc h i p U
  let b := doc i j q V
  have hab : a < b := Prod.Lex.left _ _ hij
  have before : l a < l b := mono hab
  -- A comb branch points to any eligible vertex agreeing with the apex up to its split.
  have arc (g k : I) (v : M) (T : Set M) (Y : L → Bool) (w : M)
      (preY : ∀ t < l (doc g k v T), Y t = Z t) (one : Y (l (doc g k v T)) = true)
      (hgk : g < k) (hw : w ∈ T) (pair : T.Pairwise (R k)) (rel : R g v w) :
      F.Adj (xb (doc g k v T), v) (Y, w) := by
    obtain ⟨lab_eq, pre, zero, _⟩ := bits (doc g k v T)
    refine Or.inl ⟨l (doc g k v T), fun t ht => (pre t ht).trans (preY t ht).symm,
      zero, one, ?_⟩
    dsimp only [src, dst, token, line]
    rw [lab_eq]
    exact ⟨hgk, rfl, hw, pair, rel⟩
  have to_b := arc h i p U (xb b) q (fun t ht => (bits b).2.1 t (ht.trans before))
    (((bits b).2.1 (l a) before).trans (bits a).2.2.2) hhi hqU pairU hpq
  have to_z₀ := arc h i p U Z z (fun _ _ => rfl) (bits a).2.2.2 hhi hzU pairU hpz
  have to_z₁ := arc i j q V Z z (fun _ _ => rfl) (bits b).2.2.2 hij hzV pairV hqz
  refine ⟨(xb a, p), (xb b, q), (Z, z), to_b, to_z₀, to_z₁, ?_, same₂⟩
  exact (congrFun (congrFun (sync a b hab) p) q).trans same₁

/-- An infinite `K₄`-free graph with no countable cover by triangle-free graphs. -/
theorem exists_graph :
    ∃ (W : Type u) (_ : Infinite W) (F : SimpleGraph W), F.CliqueFree 4 ∧
      ¬ ∃ H : ℕ → SimpleGraph W, (∀ n, (H n).CliqueFree 3) ∧ F = ⨆ n, H n := by
  classical
  let I := ULift.{u} (Set (Set (Set ℕ)))
  obtain ⟨loI, wfI⟩ := exists_wellFoundedLT I
  apply graph_of_index I
  intro f hf
  exact Function.cantor_injective (fun s => f (ULift.up s)) (hf.comp Equiv.ulift.symm.injective)

end Erdos595.Finish
