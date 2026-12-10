import Submission.R970.SlabSeedRoute12
import Submission.R970.SlabSeedBundle12

/-! # Absolute mass of physically seeded, marked macro products

The union runs over both seed bands and uses the **entire** marked-prefix
product image at each regular child. Only after taking the union do we select
endpoint witnesses indexed by the distinct integer products.
-/
namespace Slab12
open Finset Real Filter MarkedBox12 Forced12 Flow6 LowerFlow12 Seeding
open scoped Classical
noncomputable section

/-- Seed-to-macro mass. The coefficient is absolute; only the threshold in `H`
is allowed to depend on the number of axes and on the mesh/slab exponents. -/
theorem seeded_mass : ∃ c > (0:ℝ), ∀ {s : ℕ}, Odd s → ∀ {Cg : ℝ}, 0 < Cg →
    ∀ {A : ℝ}, 1 ≤ A → ∀ᶠ H : ℕ in atTop, ∀ Q : ℝ,
    (log H)^A ≤ Q → Q ≤ (log H)^(2*A) → ∀ B : Config, Dims B s H Cg Q →
    ∃ (I : Finset ℕ) (y t : ℕ → ℝ), c*log Q/log H ≤ MarkedBox12.harmonic I ∧
      ∀ d∈I, Macro B (Q^(4/5:ℝ)) d (y d) (t d) := by
  refine ⟨1/750000, by norm_num, ?_⟩
  intro s hs Cg hg A hA
  have hproducts := marked_products actualC_nn actualC_error hs hg.le (7*A)
  have hwindows := Flow.f167_scales s (7*A) (successFloor_pos s)
  filter_upwards [eventually_slab hA, logH_tendsto.eventually hproducts,
    logH_tendsto.eventually hwindows] with H hslab hprod hwindow
  intro Q hlo hhi B dim
  let L := log (H:ℝ)
  let k := log Q
  have hL : 0 < L := hslab.1
  obtain ⟨hQ,hk,hu⟩ := hslab.2 Q hlo hhi
  change ReadySeed k at hk
  change k ≤ (2*A)*log L at hu
  have h₀ : B.Y₀ = k-log 2 := initial_height dim hQ
  let g (e : Forced12.Pair) (he : e ∈ seeds k) : Entry B k e := entry hk h₀ he
  have hcap (e) (he : e ∈ seeds k) : (g e he).state.Y ≤ (7*A)*log L := by
    linarith only [(g e he).height_le, hk.pos, hu]
  let P (x : Reg actualC) := actualFlow.prefixes (steps s) (mark s (mesh Cg L))
    (Flow.Ylo L) (Flow.Yhi L) L x
  let R (e : Forced12.Pair) : Finset ℕ := if he : e ∈ seeds k then
    (P (g e he).state).image Pairs.product else ∅
  have row (e) (he : e ∈ seeds k) : R e = (P (g e he).state).image Pairs.product := dif_pos he
  have hmass (e) (he : e ∈ seeds k) : k/(12*L) ≤ MarkedBox12.harmonic (R e) := by
    rw [row e he]
    exact (div_le_div_of_nonneg_right (g e he).credit (by positivity : 0 ≤ 12*L)).trans
      (hprod (g e he).state (hcap e he))
  have hW : Flow.Window (steps s) (successFloor s) (Flow.Ylo L) (Flow.Yhi L) L := hwindow.1
  have cert (e) (he : e ∈ seeds k) (r) (hr : r ∈ R e) :
      (e.1*e.2*r).primeFactorsList = e.1::e.2::r.primeFactorsList ∧
      ∃ y t : ℝ, Macro B (Q^(4/5:ℝ)) (e.1*e.2*r) y t := by
    rw [row e he] at hr
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hr
    obtain ⟨hv,hm,ho⟩ := actualFlow.mem_prefixes hW (mark s (mesh Cg L)) (g e he).state hw
    refine ⟨(g e he).decode hv, _, _, (g e he).certify hQ hv ?_ ?_⟩
    · rw [Config.L, dim.level]; exact hm
    · rw [dim.size, dim.mesh_eq, dim.lower, dim.upper]; exact ho
  let I := family k R
  have member (d : ℕ) (hd : d ∈ I) : ∃ y t : ℝ, Macro B (Q^(4/5:ℝ)) d y t := by
    obtain ⟨e,he,hd⟩ := mem_biUnion.mp hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    exact (cert e he r hr).2
  choose! y t hy using member
  refine ⟨I,y,t,?_,hy⟩
  calc (1/750000:ℝ)*log Q/log H = ((1/250:ℝ)*(1/250))*(k/(12*L)) := by dsimp [k,L]; ring
       _ ≤ MarkedBox12.harmonic I := family_floor hk (div_nonneg hk.pos.le (by positivity)) R hmass
         (fun e he r hr => (cert e he r hr).1)

end
end Slab12
