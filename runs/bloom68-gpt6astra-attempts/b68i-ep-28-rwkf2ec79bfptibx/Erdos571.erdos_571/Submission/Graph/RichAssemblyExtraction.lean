import Submission.Graph.RichAssemblyPaths

/-! A convenient integral-density form of the fixed complete-tree extraction
interface.  Every restriction is made before selecting any connector. -/
namespace Erdos571Proof
namespace RichAssembly

open Finset SimpleGraph

variable {V : Type*}
attribute [local instance] Classical.propDecidable

noncomputable def treeThreshold (j K z m h f : ℕ) : ℕ :=
  extractionPathThreshold j K z (extractionBranching m h ((f : ℝ)^2)⁻¹) h
    ((f : ℝ)^2)⁻¹ ((f : ℝ)^2)⁻¹

noncomputable def treeOrder (z m h f B : ℕ) : ℕ :=
  max (extractionOrderThreshold z (extractionBranching m h ((f : ℝ)^2)⁻¹) h
    (treeSize m h) ((f : ℝ)^2)⁻¹)
    ⌈(B : ℝ) / extractionProportion (extractionBranching m h ((f : ℝ)^2)⁻¹) h
      (treeSize m h) ((f : ℝ)^2)⁻¹⌉₊

lemma extract_tree [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {j K z m h f B M d : ℕ} (X Y Z : Finset V)
    (hh : 1 ≤ h) (hhj : h ≤ j) (hf : 2 ≤ f) (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ K * d)
    (hM : treeThreshold j K z m h f ≤ M)
    (hX : treeOrder z m h f B ≤ X.card)
    (hY : d^(j-1) ≤ f^2 * Y.card) (hZ : Z.card ≤ z)
    (hrows : ∀ x ∈ X, Y.card ≤ f^2 * (Y.filter (Rich G j M x)).card) :
    ∃ (T : TreeEmbedding G m h) (X' : Finset V),
      Disjoint T.support Z ∧ T.LeavesIn Y ∧
      X' ⊆ X \ (Z ∪ T.support) ∧ B ≤ X'.card ∧
      ∀ x ∈ X', ∀ l : TreeLeaf m h, Rich G j M x (T (treeLeafNode m h l)) := by
  classical
  have hf0 : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  let c : ℝ := ((f : ℝ)^2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let R : Finset (TreeNode m h) := univ.image (treeLeafNode m h)
  have hmodel : ∀ r ∈ R, ∃ l : TreeLeaf m h,
      (TreeEmbedding.canonical m h).toCopy r = treeLeafNode m h l := by
    intro r hr
    obtain ⟨l, _, rfl⟩ := mem_image.mp hr
    exact ⟨l, rfl⟩
  have hY' : c * (d : ℝ)^(j-1) ≤ Y.card := by
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hf0)]
    exact_mod_cast (by simpa only [mul_comm] using hY : d^(j-1) ≤ Y.card * f^2)
  have hrows' : ∀ x ∈ X, c * (Y.card : ℝ) ≤ (Y.filter (Rich G j M x)).card := by
    intro x hx
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hf0)]
    exact_mod_cast (by simpa only [mul_comm] using hrows x hx : Y.card ≤ (Y.filter (Rich G j M x)).card * f^2)
  obtain ⟨F, X', hFZ, hFY, hsub, hsize, hQ⟩ :=
    extract_relation_pattern_explicit G (completeTreeGraph m h)
      (TreeEmbedding.canonical m h).toCopy R hmodel (Rich G j M) X Y Z
      hh hhj hd hc hc hdeg hM
      (by simpa only [card_treeNode] using (le_max_left _ _).trans hX)
      hY' hZ hrows' (fun _ _ _ _ hr => rich_paths_card hr)
  let T : TreeEmbedding G m h := (TreeEmbedding.canonical m h).map F
  have hs : T.support = copySupport F := rfl
  refine ⟨T, X', ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hs] using hFZ
  · intro l
    exact hFY _ (mem_image.mpr ⟨l, mem_univ _, rfl⟩)
  · simpa only [hs] using hsub
  · let ε := extractionProportion (extractionBranching m h c) h (treeSize m h) c
    have hε : 0 < ε := extractionProportion_pos _ _ _ hc
    have hbNat : ⌈(B : ℝ) / ε⌉₊ ≤ X.card := (le_max_right _ _).trans hX
    have hb : (B : ℝ) / ε ≤ X.card :=
      (Nat.le_ceil _).trans (by exact_mod_cast hbNat)
    have hb' := (div_le_iff₀ hε).mp hb
    have hhsize : ε * (X.card : ℝ) ≤ X'.card := by
      simpa only [card_treeNode] using hsize
    have hBR : (B : ℝ) ≤ X'.card := hb'.trans (by simpa only [mul_comm] using hhsize)
    exact_mod_cast hBR
  · intro x hx l
    exact hQ x hx _ (mem_image.mpr ⟨l, mem_univ _, rfl⟩)

end RichAssembly
end Erdos571Proof
