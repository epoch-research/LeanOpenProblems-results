import Submission.NearNums
import Submission.Pools
import Submission.RichSetup
import Submission.RichOracle

/-!
# Simultaneous sampling for both rich routers

`EG.Rich.sampleTwoPools` applies the finite edge-budget sampler once to all
cluster tests and ordered cuts. Both disjoint pools come with a full route
oracle and the minimum degrees for reserving four entries. All capacities
are the rounded `NearNums` capacities; there is no additional size cutoff.
-/

namespace EG.Rich
open Finset
open NearNums (ell Z1 d1 T)

/-- The residual cut-density parameter, in the form used by a rich packet. -/
theorem residual_density_eq (z : ℕ) : NearNums.d' z = 1 / (4 * (z : ℝ)) := by
  unfold NearNums.d' NearNums.d
  rw [div_div]
  congr 1
  ring

/-- The common lower bound on the cluster order may be real. At density
`1/(4z)` the test-size inequality is equivalent to `u ≤ 64*z²*f`, with an
integer right-hand side, so rounding `u` **up** preserves that inequality. -/
private theorem test_ceil {z f : ℕ} {u : ℝ} (hz : 0 < z)
    (hf : NearNums.d' z ^ 2 * u / 4 ≤ f) : NearNums.d' z ^ 2 * ⌈u⌉₊ / 4 ≤ f := by
  have hzr : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hden : (0 : ℝ) < 64 * (z : ℝ)^2 := by positivity
  have eqv (v : ℝ) : NearNums.d' z ^ 2 * v / 4 ≤ f ↔ v ≤ (64*z^2*f : ℕ) := by
    have hs : NearNums.d' z ^ 2 * v / 4 = v / (64 * (z : ℝ)^2) := by
      rw [residual_density_eq]
      field_simp
      ring
    rw [hs, div_le_iff₀ hden]
    push_cast
    rw [mul_comm (f : ℝ)]
  exact (eqv _).mpr (Nat.cast_le.mpr (Nat.ceil_le.mpr ((eqv _).mp hf)))

variable {V : Type*} [DecidableEq V]

/-- The routing and four-entry guarantees on a single sampled pool. -/
structure SampledCtx (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) (B : Finset V) (R : SimpleGraph (Finset V)) (z : ℕ) : Prop where
  oracle : RouteOracle G P B R (S.card * ell z) (Z1 S.card z) (d1 S.card z) (ell z)
  degree : ∀ x ∈ S, 4 + 2*S.card*4/T z + T z + 2*4 ≤ degreeOn G (P.part x ∩ B) x

/-- The literal degree premise of `richTwoPools`; the stronger `.degree` applies on all of `S`. -/
theorem SampledCtx.entry {G : SimpleGraph V} [DecidableRel G.Adj] {S B : Finset V}
    {P : Finpartition S} {R : SimpleGraph (Finset V)} {z : ℕ} (c : SampledCtx G P B R z) :
    ∀ x ∈ S \ B, 4 + 2*S.card*4/T z + T z + 2*4 ≤ degreeOn G (P.part x ∩ B) x :=
  fun x hx ↦ c.degree x (mem_sdiff.mp hx).1

/-- Sample a single pair of disjoint pools, preserving enough of *every* rich cut and
*every* cluster test in each pool for routing and entry, already at `z^1000 ≤ |S|`.
No decidability or finiteness assumption on the cluster graph `R` is needed. -/
theorem sampleTwoPools (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (P : Finpartition S) (R : SimpleGraph (Finset V)) {q z : ℕ}
    (hq : 2 ≤ q) (hqz : q ≤ z) (hz : 200 ≤ z) (hlarge : z^1000 ≤ S.card)
    (hparts : P.parts.card ≤ 2*z) (horders : ∀ C ∈ P.parts, S.card ≤ 2*z*C.card)
    (hdense : ∀ C ∈ P.parts, CutDense G C (NearNums.d' z))
    (hR : ∀ ⦃C D⦄, R.Adj C D → C ∈ P.parts ∧ D ∈ P.parts)
    (hcut : ∀ ⦃C D⦄, R.Adj C D → S.card*z^40 ≤ cut G C D) :
    ∃ B0 B1 : Finset V, B0 ⊆ S ∧ B1 ⊆ S ∧ Disjoint B0 B1 ∧
      q * (B0.card + B1.card) ≤ 2*S.card ∧ SampledCtx G P B0 R z ∧ SampledCtx G P B1 R z := by
  classical
  let b := NearNums.bounds hq hqz hz hlarge
  let u : ℝ := (S.card : ℝ) / (2 * z)
  have hzr : (0 : ℝ) < z := Nat.cast_pos.mpr b.z_pos
  have hden : (0 : ℝ) < 2 * z := by positivity
  have hu : 2 ≤ u := by
    have hz2 : z^2 ≤ S.card := by
      simpa only [NearNums.slice, pow_zero, Nat.div_one] using
        NearNums.pow_le_slice (a := 2) (b := 0) b.z_pos hlarge (by decide)
    have hn : 4*z ≤ S.card := calc
      _ ≤ z*z := Nat.mul_le_mul_right z ((by decide : 4 ≤ 200).trans hz)
      _ = z^2 := (pow_two _).symm
      _ ≤ S.card := hz2
    apply (le_div_iff₀ hden).mpr
    linarith only [show (4 : ℝ)*z ≤ S.card by exact_mod_cast hn]
  have hsize (C : Finset V) (hC : C ∈ P.parts) : u ≤ C.card := by
    apply (div_le_iff₀ hden).mpr
    exact_mod_cast (horders C hC).trans_eq (Nat.mul_comm (2*z) C.card)
  obtain ⟨Fs, hnum, hgood, hneigh, makeHits⟩ := clusterTests G P b.residual_density.1
    b.residual_density.2 hu hdense hsize
  have huN : S.card ≤ 2*z*⌈u⌉₊ := by
    rw [Nat.mul_comm (2*z)]
    exact_mod_cast (div_le_iff₀ hden).mp (show (S.card : ℝ)/(2*z) ≤ (⌈u⌉₊ : ℕ) from Nat.le_ceil u)
  have goodN (F : Finset V) (hF : F ∈ Fs) : NearNums.d' z ^ 2 * ⌈u⌉₊ / 4 ≤ F.card :=
    test_ceil b.z_pos (hgood F hF).2
  have hnum' : Fs.card ≤ S.card^5 := hnum.trans (by
    simpa using b.test_count (t := 1) (Nat.mul_pos (by decide) b.z_pos))
  have hsum := b.sampler_sum Fs Finset.card hnum' (fun F hF ↦ b.test_nat_sqrt huN (goodN F hF))
  -- Index all ordered pairs; the edge-budget condition is used only at R-edges.
  let I := P.parts ×ˢ P.parts
  let rows (p : Finset V × Finset V) := Rel.interedges G.Adj p.1 p.2
  have hI : I.card ≤ 4*z^2 := by simpa only [I, card_product, pow_two] using b.pair_count hparts
  have hrows (p) (hp : p ∈ I) : rows p ⊆ S ×ˢ S := by
    obtain ⟨hpC, hpD⟩ := mem_product.mp hp
    intro xy hxy
    obtain ⟨hx, hy, _⟩ := Rel.mem_interedges_iff.mp hxy
    exact mem_product.mpr ⟨P.subset hpC hx, P.subset hpD hy⟩
  obtain ⟨B0, B1, sub0, sub1, dis, size, vertices, edges⟩ :=
    Pools.sample_with_edge_budget S Fs I rows hq (fun F hF ↦ (hgood F hF).1) hrows hsum
  have cuts ⦃C D⦄ (h : R.Adj C D) :
      cut G C D ≤ (8*q^2)*cut G (C ∩ B0) (D ∩ B0) ∧
      cut G C D ≤ (8*q^2)*cut G (C ∩ B1) (D ∩ B1) := by
    obtain ⟨hC,hD⟩ := hR h
    have he := edges (C,D) (mk_mem_product hC hD) ((b.sampler_edges hI).trans (hcut h))
    simpa only [rows, cut, Rel.interedges, Pools.restrict_cut] using he
  have certify (B : Finset V) (sub : B ⊆ S)
      (hh : ∀ F ∈ Fs, F.card ≤ 2*q*(F ∩ B).card)
      (he : ∀ ⦃C D⦄, R.Adj C D → cut G C D ≤ (8*q^2)*cut G (C ∩ B) (D ∩ B)) :
      SampledCtx G P B R z := by
    have hits := makeHits B (NearNums.hit S.card z q)
      (fun F hF ↦ b.sampled_hit huN (goodN F hF) (hh F hF))
    refine ⟨oracle_of_clusters G P B R sub hR b.residual_density.1 (b.cluster_length hparts)
      (fun {_ _} h ↦ b.bridge_room (hcut h) (he h)) (hits.for_oracle b.rich_room), ?_⟩
    intro x hx
    have hN := hneigh x hx
    simpa only [degreeOn, filter_inter] using b.four_entries huN (goodN _ hN) (hh _ hN)
  exact ⟨B0, B1, sub0, sub1, dis, size,
    certify B0 sub0 (fun F hF ↦ (vertices F hF).1) (fun {_ _} h ↦ (cuts h).1),
    certify B1 sub1 (fun F hF ↦ (vertices F hF).2) (fun {_ _} h ↦ (cuts h).2)⟩

end EG.Rich
