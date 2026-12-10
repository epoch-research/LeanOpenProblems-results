import Submission.RegularLayout
import Submission.CoarseBound
noncomputable section
namespace Erdos104.PhysicalCoarse
open MvPolynomial
attribute [local instance low] Classical.propDecidable
variable {E : Type*}
def PhysicalWall (es : Finset E) (a b c : E → ℂ) (b₀ J R₀ : ℕ) : Prop :=
  ∀ R ≥ R₀, ∀ k ≥ R^b₀, ∀ S ⊆ es,
    (S.image a).card ≤ k → (S.image b).card ≤ k → (S.image c).card ≤ k →
    ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → f.totalDegree ≤ 16*(R-1) →
      (∀ e ∈ S, eval ![(a e).re, (a e).im] f = 0) → J*S.card < k^2
def PhysicalLeaf (es : Finset E) (a b c : E → ℂ) (init : Finset ℂ) (L d T k₀ : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ X : ℂ → Finset ℂ, (∀ z ∈ init, (X z).card ≤ L*k) →
    ∃ hit : Finset E, hit.card ≤ T*init.card*(L*k)^d ∧
      ∀ S ⊆ es, ∀ W : Finset ℂ,
        (S.image b).card ≤ L*k → (S.image c).card ≤ L*k → W.card ≤ L*k →
        S.image a ⊆ W → k^2 ≤ L*S.card →
        (∀ e ∈ S, W ⊆ X (a e)) → (S ∩ hit).Nonempty
open CircleRadChart TransverseCharts Coarse
abbrev cp : ℂ ≃ RP := Complex.equivRealProd
theorem regular_cap [Finite E] (bisect : E104Partition.Bisector) (es : Finset E)
    (a b c q : E → ℂ) (q' : E → CP) (gB gC : ℂ → CP) (b₀ d J K T R₀ k₀ n : ℕ)
    (hb₀ : 3 ≤ b₀)
    (old : ∀ e, Regular (cp (a e)) (inc (cp (q e))) (inc (cp (b e))) (inc (cp (c e))))
    (new : ∀ e, Regular (cp (a e)) (q' e) (gB (b e)) (gC (c e)))
    (moved : ∀ e, q' e ≠ inc (cp (q e)))
    (nonanti : ∀ e, q' e ≠ inc (cp (a e)) + (inc (cp (a e)) - inc (cp (q e))))
    (ha : (es.image a).card ≤ n) (hb : (es.image b).card ≤ n) (hc : (es.image c).card ≤ n)
    (hd : n^2 ≤ J*es.card) (hpair : ∀ p : ℂ × ℂ, (es.filter fun e ↦ (b e, c e) = p).card ≤ K)
    (hw : PhysicalWall es a b c b₀ (4*(Layout.lastWeight b₀ d (256*J) K)^3) R₀)
    (hl : PhysicalLeaf es a b c (es.image a) (Layout.lastWeight b₀ d (256*J) K) d T k₀) :
    n ≤ Layout.cutoff b₀ d (256*J) K T R₀ k₀ := by
  let x := fun e ↦ cp (a e)
  let y := fun e ↦ cp (q e)
  let site := fun z ↦ inc (cp z)
  let D := Layout.ofRegular x y q' site gB site gC b c old new moved nonanti
  let init := es.image x
  let L := Layout.lastWeight b₀ d (256*J) K
  have rows (S : Finset E) :=
    Layout.ofRegular_row_bounds x y q' site gB site gC b c old new moved nonanti S
  have cols (S : Finset E) :=
    Layout.ofRegular_col_bounds x y q' site gB site gC b c old new moved nonanti S
  have hinit : init.card = (es.image a).card := calc
    _ = ((es.image a).image cp).card := congrArg Finset.card Finset.image_image.symm
    _ = _ := Finset.card_image_of_injective _ cp.injective
  have anchors {S : Finset E} {W : Finset RP} {k : ℕ} (fit : D.Fits S W k) :
      S.image a ⊆ W.map cp.symm.toEmbedding :=
    Finset.image_subset_iff.mpr fun e he ↦ Finset.mem_map_equiv.mpr (fit.mem e he)
  have wall : D.WallLaw es b₀ (4*L^3) R₀ := by
    intro R hR k hk S hS W fit f hf hdeg hz
    have hA := (Finset.card_le_card (anchors fit)).trans ((Finset.card_map _).le.trans fit.width)
    exact hw R hR k hk S hS hA ((rows S).1.trans fit.rows) ((cols S).1.trans fit.cols)
      f hf hdeg hz
  have leaf : D.LeafLaw es init L d T k₀ := by
    intro k hk X width
    let Y (z : ℂ) := (X (cp z)).map cp.symm.toEmbedding
    obtain ⟨hit, cost, meet⟩ := hl k hk Y (by
      intro z hz
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
      simpa only [Y, Finset.card_map] using width (x e) (Finset.mem_image_of_mem x he))
    refine ⟨hit, hinit ▸ cost, ?_⟩
    intro S hS W fit den cover
    apply meet S hS (W.map cp.symm.toEmbedding) ((rows S).1.trans fit.rows)
      ((cols S).1.trans fit.cols) ((Finset.card_map _).le.trans fit.width) (anchors fit) den
    exact fun e he ↦ Finset.map_subset_map.mpr (cover e he)
  have fit : D.Fits es init (16*n) := {
    mem := fun e he ↦ Finset.mem_image_of_mem x he
    width := hinit.le.trans (ha.trans (Nat.le_mul_of_pos_left n (by decide : 0 < 16)))
    rows := (rows es).2.trans (Nat.mul_le_mul_left 16 hb)
    cols := (cols es).2.trans (Nat.mul_le_mul_left 16 hc) }
  have den : (16*n)^2 ≤ (256*J)*es.card := by
    simpa only [mul_pow, show (16 : ℕ)^2 = 256 from rfl, Nat.mul_assoc] using
      Nat.mul_le_mul_left 256 hd
  have pairs : D.Fibers es K :=
    Layout.ofRegular_fibers_of_pair x y q' site gB site gC b c old new moved nonanti es hpair
  exact (Nat.le_mul_of_pos_left n (by decide : 0 < 16)).trans <|
    Layout.cap_of_laws bisect b₀ d (256*J) K T R₀ k₀ hb₀ D es init (16*n) fit den pairs wall leaf
end Erdos104.PhysicalCoarse
