import Submission.SphericalStars
import Submission.LowRankTest
import Submission.PalettePrune
import Submission.PlanarSTFinal

/-! # Almost-linear chord-distance palette bound on the two-sphere -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Finset BigOperators
open Finset
open Erdos1083.SphericalMotion Erdos1083.SphericalSection
namespace Erdos1083.SphericalInstance

/-- Low motion multiplicities: the hereditary degree-`4n` tests on the lines
of any one target frame control the ordered graph throughout the chart. -/
theorem low_edges (P : Finset Site) (hP : ∀x∈P,‖x‖=1) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P,action h (site b)≠ -site a) (r : ℕ) :
    (SegmentEnergy.lowEdges (P ×ˢ P) (pBase h) (pDir h) r).card ≤ 50*(r+1)*P.card^3 := by
  classical
  by_cases h0 : P=∅
  · simp [h0, SegmentEnergy.lowEdges]
  have hn : 1 ≤ P.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  let n := P.card
  have hD : n+n+2*n+1 ≤ 5*n := by dsimp only [n]; omega
  have hDR : (n+n+2*n)*r+1 ≤ n*(4*r+1) := by dsimp only [n] at *; nlinarith only [hn]
  have hK : (n+n+2*n+1)*((n+n+2*n)*r+1) ≤ n*(25*(r+1)*n) := by
    calc _ ≤ (5*n)*(n*(4*r+1)) := Nat.mul_le_mul hD hDR
         _ ≤ _ := by nlinarith only [Nat.zero_le (n*n*r), Nat.zero_le (n*n)]
  have hl := LowLineEdges.low_edges_bound_of_affine_rank (P ×ˢ P) (pBase h) (pDir h) hn
    (fun E hE => rank_rotated P hP hh hST E hE n) hK
  change (SegmentEnergy.lowEdges (P ×ˢ P) (pBase h) (pDir h) r).card ≤ _ at hl
  exact hl.trans_eq (by simp only [Finset.card_product,n]; ring)

/-- Energy of all retained spherical chords, with no geometric hypotheses
besides the unit norm and the absence of duplicate antipodes. -/
theorem chord_energy (P : Finset Site) (hP : ∀x∈P,‖x‖=1) (hanti : ∀x∈P,-x∉P) (T:ℕ) :
    (P.offDiag \ ProjectivePrune.prDiscarded P T).card^2 ≤ distinctDistances P *
      (50*(4*T+1)*P.card^3 + ((Nat.log 2 P.card+1)*(Nat.log 2 (P.card^2)+1))*(80000*P.card^3)) := by
  classical
  let D := P.offDiag \ ProjectivePrune.prDiscarded P T
  have hD : D ⊆ P.offDiag := sdiff_subset
  obtain ⟨h,hh,hST,hcov⟩ := exists_label_frame P hP (fun a ha _ hb he => hanti a ha (he ▸ hb))
  have hE := SegmentEnergy.good_energy P D hD (fun z => dist z.1 z.2) (distanceSet P)
    (fun _ hz => mem_image_of_mem _ (hD hz)) (pBase h) (pDir h) T (fun u hu w hw he => by
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (hD hu); obtain ⟨hc,hd,_⟩ := mem_offDiag.mp (hD hw)
      exact hcov u.1 ha w.1 hc u.2 hb w.2 hd he)
    (star_card P hP hh hST) (uniq_labels P hP hanti hh hST) (clip_star P hP hanti hh hST T)
  exact hE.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (low_edges P hP hh hST (4*T)) _))

/-- Spherical chord palette bound for a hemisphere (or any choice of
antipodal representatives). -/
theorem bound_noAntipodes {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : Finset Site, (∀x∈P,‖x‖=1) → (∀x∈P,-x∉P) →
      (P.card:ℝ) ≤ C*((distinctDistances P:ℝ)+1)^(1+ε) := by
  classical
  let T : ℕ := 100000000
  let K := 50*(4*T+1)
  obtain ⟨C,hC,H⟩ := SegmentEnergy.uniform_palette K hε
  refine ⟨C,hC,?_⟩
  intro P hP hanti
  let B := ProjectivePrune.prDiscarded P T
  have hB : B ⊆ P.offDiag := Finset.filter_subset ..
  have hb := PalettePrune.projective_discarded_bound PlanarST.partition2D P hP hanti (t:=T) (by decide)
  have hb' : (B.card:ℝ) ≤ 3000000*(P.card:ℝ)^2/100000000 + 4*P.card*((2*distinctDistances P+1:ℕ):ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,T] using hb
  apply H
  apply (SegmentEnergy.many_good_or_small_finset P B hB (distinctDistances P) (2*distinctDistances P+1) (by omega) hb').imp_right
  intro hgood
  exact SegmentEnergy.palette_linear_log _ _ _ _ K hgood le_rfl (chord_energy P hP hanti T)

/-- Unrestricted finite subsets of the unit two-sphere with the ambient
Euclidean chord metric. Constants do not depend on the configuration. -/
theorem sphere_bound {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : Finset Site, (∀x∈P,‖x‖=1) → (P.card:ℝ) ≤ C*((distinctDistances P:ℝ)+1)^(1+ε) := by
  classical
  obtain ⟨C,hC,H⟩ := bound_noAntipodes hε
  refine ⟨2*C,by linarith,?_⟩
  intro P hP
  obtain ⟨Q,hQ,hhalf,hanti⟩ := ProjectivePrune.exists_noAntipodes_subset P (fun h => by simpa using hP 0 h)
  have hQp := H Q (fun x hx => hP x (hQ hx)) hanti
  have hPal : distinctDistances Q ≤ distinctDistances P :=
    card_le_card (image_subset_image (offDiag_mono hQ))
  calc (P.card:ℝ) ≤ 2 * (Q.card:ℝ) := by exact_mod_cast hhalf
       _ ≤ 2 * (C * ((distinctDistances Q:ℝ)+1)^(1+ε)) := by gcongr
       _ ≤ 2 * (C * ((distinctDistances P:ℝ)+1)^(1+ε)) := by gcongr
       _ = _ := by ring

end Erdos1083.SphericalInstance
