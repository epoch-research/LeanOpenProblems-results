import Submission.DensificationLocal
import Submission.CompleteBipartiteUpper

/-!
# Local density estimate for the Erdős–Simonovits reduction

For a minimum-degree vertex `u` and an edge `uv`, the smaller side of the
patch has exactly `d-1` vertices.  Partition the other side into blocks of
at most `d-1` vertices and apply the assumed extremal estimate on each
induced block.  The two deleted endpoints are restored explicitly.
-/

open Finset SimpleGraph
open scoped BigOperators Classical
open E571DensificationCounting E571DensificationRectangular

namespace E571Densification

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (F : SimpleGraph W) (c : W → Bool)
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- This elementary power inequality is the sole scaling calculation in
the rectangular bound. -/
theorem patch_power_bound (k : ℕ) (hk : 0 < k) (α : ℝ) (hα : 0 ≤ α) :
    (k : ℝ)^α * ((2 : ℝ)*k)^(2-α) ≤ 4*(k : ℝ)^2 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have htwo : (2 : ℝ)^(2-α) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show 2-α ≤ (2 : ℝ) by linarith)
    norm_num at h
    exact h
  rw [Real.mul_rpow (by norm_num) (le_of_lt hkpos)]
  have hpow : (k : ℝ)^α * (k : ℝ)^(2-α) = (k : ℝ)^2 := by
    rw [← Real.rpow_add hkpos]
    norm_num
  calc
    (k : ℝ)^α * ((2:ℝ)^(2-α) * (k : ℝ)^(2-α)) =
        (2:ℝ)^(2-α) * ((k : ℝ)^α * (k : ℝ)^(2-α)) := by ring
    _ = (2:ℝ)^(2-α) * (k : ℝ)^2 := by rw [hpow]
    _ ≤ 4*(k : ℝ)^2 := mul_le_mul_of_nonneg_right htwo (sq_nonneg _)

/-- Every small block of the local patch has at most the extremal number at
its actual order.  The order is positive and at most `2k`. -/
theorem patch_block_bound
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hbip : G.IsBipartite) (hfree : (graph F c 1).Free G)
    (C α : ℝ) (hC : 0 ≤ C) (hα₂ : 0 ≤ 2-α)
    (hbase : ∀ m : ℕ, 1 ≤ m → (SimpleGraph.extremalNumber m F : ℝ) ≤
      C*(m : ℝ)^(2-α))
    {u v : V} (huv : G.Adj u v) (k : ℕ)
    (hA : ((G.neighborFinset u).erase v).card = k) (hk : 0 < k)
    (T : Finset V) (hT : T ⊆ (G.neighborFinset v).erase u) (hTsize : T.card ≤ k) :
    (#(G.interedges ((G.neighborFinset u).erase v) T) : ℝ) ≤
      C*((2:ℝ)*k)^(2-α) := by
  classical
  let A := (G.neighborFinset u).erase v
  let S := A ∪ T
  have hdisj : Disjoint A T := by
    have hneigh := neighbors_disjoint_of_bipartite G hbip huv
    exact hneigh.mono (Finset.erase_subset v _) (hT.trans (Finset.erase_subset u _))
  have hSsub : (S : Set V) ⊆ (patch G u v : Set V) := by
    intro x hx
    change x ∈ A ∪ T at hx
    change x ∈ (G.neighborFinset u).erase v ∪ (G.neighborFinset v).erase u
    rcases Finset.mem_union.mp hx with ha | ht
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ (hT ht)
  let H : SimpleGraph S := G.induce (S : Set V)
  have hfreePatch : F.Free (G.induce (patch G u v : Set V)) :=
    patch_free F c G hconn hc hbip hfree huv
  have hfreeH : F.Free H := by
    intro hf
    exact hfreePatch (hf.trans ⟨(G.induceHomOfLE hSsub).toCopy⟩)
  have hsize : S.card ≤ 2*k := by
    calc
      S.card ≤ A.card + T.card := Finset.card_union_le _ _
      _ ≤ k + k := by rw [hA]; omega
      _ = 2*k := by omega
  have hSpos : 1 ≤ S.card := by
    have : A.card ≤ S.card := Finset.card_le_card (Finset.subset_union_left)
    rw [hA] at this
    omega
  have hinter : #(G.interedges A T) ≤ #H.edgeFinset := by
    simpa only [H, S] using interedges_le_edges_induce G A T hdisj
  have hext : #H.edgeFinset ≤ SimpleGraph.extremalNumber S.card F := by
    simpa only [Fintype.card_coe] using SimpleGraph.card_edgeFinset_le_extremalNumber hfreeH
  have hsizeR : (S.card : ℝ) ≤ (2 : ℝ)*k := by exact_mod_cast hsize
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg S.card) hsizeR hα₂
  calc
    (#(G.interedges A T) : ℝ) ≤ #H.edgeFinset := by exact_mod_cast hinter
    _ ≤ (SimpleGraph.extremalNumber S.card F : ℝ) := by exact_mod_cast hext
    _ ≤ C*(S.card : ℝ)^(2-α) := hbase S.card hSpos
    _ ≤ C*((2:ℝ)*k)^(2-α) := mul_le_mul_of_nonneg_left hp hC

/-- Local density bound at a minimum-degree vertex.  Its full-neighborhood
form includes all diagonal four-walks and includes the cost of the removed
endpoints. -/
theorem local_density_of_free
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hbip : G.IsBipartite) (hfree : (graph F c 1).Free G)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hbase : ∀ m : ℕ, 1 ≤ m → (SimpleGraph.extremalNumber m F : ℝ) ≤
      C*(m : ℝ)^(2-α))
    (u : V) (d : ℕ) (hd : 2 ≤ d) (hu : G.degree u = d)
    (hmin : ∀ v, d ≤ G.degree v) {v : V} (hv : v ∈ G.neighborFinset u) :
    ((d-1 : ℕ) : ℝ)^α * (localEdges G u v : ℝ) ≤
      (8*C+2) * (d : ℝ) * (G.degree v : ℝ) := by
  classical
  let k := d-1
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  let D : ℝ := (k : ℝ)^α
  let L : ℝ := #(G.interedges A B)
  let q : ℝ := G.degree v
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  have hvu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
  have hA : A.card = k := by
    have h := Finset.card_erase_add_one hv
    rw [G.card_neighborFinset_eq_degree, hu] at h
    dsimp [A, k]
    omega
  have hk : 0 < k := by dsimp [k]; omega
  have hB : k ≤ B.card := by
    have h := Finset.card_erase_add_one hvu
    rw [G.card_neighborFinset_eq_degree] at h
    have hvmin := hmin v
    dsimp [B, k]
    omega
  have hblock : ∀ T ⊆ B, T.card ≤ k → (#(Rel.interedges G.Adj A T) : ℝ) ≤
      C*((2:ℝ)*k)^(2-α) := by
    intro T hT ht
    exact patch_block_bound F c G hconn hc hbip hfree C α hC (by linarith)
      hbase huv k hA hk T hT ht
  have hK : 0 ≤ C*((2:ℝ)*k)^(2-α) :=
    mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  have hrect := block_bound_large G.Adj A k hk _ hK B hB hblock
  have hBk : (B.card : ℝ) ≤ q := by
    dsimp [B, q]
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset u (G.neighborFinset v))).trans_eq
      (G.card_neighborFinset_eq_degree v)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hdk : (k : ℝ) ≤ d := by dsimp [k]; exact_mod_cast (Nat.sub_le d 1)
  have hdq : (d : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hmin v
  have hD : 0 ≤ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hDle : D ≤ d := by
    have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hh := Real.rpow_le_rpow_of_exponent_le hkone hα₁
    rw [Real.rpow_one] at hh
    exact hh.trans hdk
  have hscale := patch_power_bound k hk α hα
  have hrect' : (k : ℝ)*L ≤ 2*C*((2:ℝ)*k)^(2-α)*q := by
    calc
      (k : ℝ)*L ≤ 2*(C*((2:ℝ)*k)^(2-α))*(B.card : ℝ) := hrect
      _ ≤ 2*(C*((2:ℝ)*k)^(2-α))*q :=
        mul_le_mul_of_nonneg_left hBk (by positivity)
      _ = 2*C*((2:ℝ)*k)^(2-α)*q := by ring
  have hgood : D*L ≤ 8*C*(d : ℝ)*q := by
    have hh := mul_le_mul_of_nonneg_left hrect' hD
    have hscaled := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 2*C*q)
    have h1 : (k : ℝ)*(D*L) ≤ (k : ℝ)*(8*C*(k : ℝ)*q) := by
      dsimp only [D] at hh ⊢
      nlinarith
    have h2 : D*L ≤ 8*C*(k : ℝ)*q := le_of_mul_le_mul_left h1 hkR
    have h3 := mul_le_mul_of_nonneg_left hdk (by positivity : 0 ≤ 8*C*q)
    nlinarith
  have hfull := localEdges_le_patch_add G u v
  have hfullR : (localEdges G u v : ℝ) ≤ L + (d : ℝ) + q := by
    dsimp [L, A, B, q]
    rw [← hu]
    exact_mod_cast hfull
  have hbad1 : D*(d : ℝ) ≤ (d : ℝ)*q := by
    have hh := mul_le_mul_of_nonneg_left (hDle.trans hdq) hdR
    nlinarith
  have hbad2 : D*q ≤ (d : ℝ)*q := mul_le_mul_of_nonneg_right hDle hq
  have htotal := mul_le_mul_of_nonneg_left hfullR hD
  change D * (localEdges G u v : ℝ) ≤ (8*C+2) * (d : ℝ) * q
  nlinarith

end E571Densification
