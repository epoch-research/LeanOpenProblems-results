import Submission.CalibrationSchedule
import Submission.ScheduleAdapter

/-! # Normalized pair weights on all rows of the schedule's finite near-list -/
namespace Erdos66.NearCalibration
open Filter Topology Finset Erdos66.Sliding Erdos66.Stream Erdos66.StreamCal Erdos66.CalibrationSchedule
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- Numerical facts for *every* row in the explicit list, even when the row is empty. -/
theorem bounds_of_mem {n i j : ℕ} (hij : (i,j) ∈ s.nearList n) :
    i ≤ j ∧ j ≤ s.epoch n ∧ s.epoch n - j ≤ 1 ∧ s.hi j ≤ i ∧ s.epoch n - i ≤ 2049 := by
  rcases mem_image.mp hij with ⟨⟨d,e⟩,hm,he⟩
  obtain ⟨hd,hw⟩ := mem_product.mp hm
  have hi : s.epoch n - d - e = i := congrArg Prod.fst he
  have hj : s.epoch n - d = j := congrArg Prod.snd he
  simp only [mem_range] at hd hw
  change _ ∧ _ ∧ _ ∧ j - 2048 ≤ i ∧ _
  omega

theorem normalized_weights {arc : ℕ → ℝ} (hnn : ∀a, 0≤arc a) (hanti : Antitone arc)
    (hreg : Monotone fun a : ℕ ↦ (a:ℝ)*arc a) (harc : ∀a, (arc a)^2*((a:ℝ)+1)≤1)
    (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ) (prime : ℕ → ℕ) (cut : ℕ)
    (hp : ∀j,0<prime j) (hslot : ∀j,prime j^2 ≤ s.augB j) :
    let C := s.config S col
    ∀ᶠ k : ℕ in atTop, ∀n ∈ C.cell (k+1), ∀i j, (i,j) ∈ s.nearList n →
      ∀a ∈ C.cell (i+1), ∀b ∈ C.cell (j+1), a+b=n →
      |weight C arc prime cut (C.key (i+1) a) * weight C arc prime cut (C.key (j+1) b) /
          ((boost C prime (i+1):ℝ)*boost C prime (j+1)*Real.log n)-arc a*arc b|
          ≤ 3*eta s k * (arc a*arc b) := by
  let C := s.config S col
  have hpos : ∀j, 0<C.B j := fun j ↦ lt_trans Nat.zero_lt_one (s.aug_pos _)
  have hw := scheduled_weight s hnn hanti hreg harc C prime cut hpos hslot s.place_succ
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  change ∀ᶠ k : ℕ in atTop, _
  filter_upwards [hw,eventually_recent_numeric s cut] with k hk hη n hn i j hij a ha b hb hab
  obtain ⟨hL,hU⟩ := mem_Ico.mp ((s.config_cell_succ S col k ▸ hn) : n∈Ico (s.Q k) (s.Q (k+1)))
  have he := s.epoch_eq_of_bounds hL hU
  obtain ⟨hij',hjk,hjk',_,hik'⟩ := bounds_of_mem s hij
  rw [he] at hjk hjk' hik'
  have hi := hk i a n (hij'.trans hjk) (by omega) hn ha (by omega)
  have hj := hk j b n hjk (by omega) hn hb (by omega)
  have hboost (h : ℕ) : (0:ℝ) < boost C prime h := Nat.cast_pos.mpr (prod_pos (fun j _ ↦ hp j))
  have hlog : 0<Real.log n := Real.log_pos (by exact_mod_cast (s.posQ k).trans_le hL)
  exact normalize_pair (hboost _) (hboost _) hlog (hnn _) (hnn _) (eta_pos s k).le hη.1 hi hj

/-- The largest probe period in the row is already below its old input cutoff.
Its proportion of the target is at most the uniform schedule slack. -/
theorem period_estimates (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ) :
    let C := s.config S col
    ∀ᶠ k : ℕ in atTop, ∀n ∈ C.cell (k+1), ∀i j, (i,j) ∈ s.nearList n →
      let P := place C.B (max (C.hi (i+1)) (C.hi (j+1)))
      P ≤ s.Q i ∧ (P:ℝ)/n ≤ eta s k := by
  let C := s.config S col
  filter_upwards [eventually_recent_numeric s 0] with k hk n hn i j hij
  rw [s.config_cell_succ] at hn
  obtain ⟨hL,hU⟩ := mem_Ico.mp hn
  have he := s.epoch_eq_of_bounds hL hU
  obtain ⟨hij',hjk,hjk',hhi,_⟩ := bounds_of_mem s hij
  rw [he] at hjk hjk'
  have hlo : s.hi i ≤ s.hi j := Nat.sub_le_sub_right hij' _
  dsimp only [Chain.config]
  rw [max_eq_right (Nat.add_le_add_right hlo _),s.place_succ]
  have hh := (hk.2 j hjk (by omega)).2.2.2.1
  refine ⟨s.Qmono.monotone hhi,(div_le_iff₀ (by exact_mod_cast (by have := s.posQ k; omega : 0<n))).mpr ?_⟩
  exact hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((s.Qmono.monotone hjk).trans hL)) (eta_pos s k).le)

end Erdos66.NearCalibration
