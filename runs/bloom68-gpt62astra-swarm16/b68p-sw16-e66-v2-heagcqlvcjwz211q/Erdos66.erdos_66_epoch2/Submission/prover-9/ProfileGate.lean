import Submission.ScheduleProfile
import Submission.WorldProfile

/-!
# A subexponential near-target net for the actual scheduled field model

The output includes *every* dyadic slab. On the finitely many exceptional slabs,
where window/port geometry or local goodness may fail, take the whole band.
-/

namespace Erdos66.ProfileGate
open Window ProfileEntropy Filter Finset
noncomputable section

variable {C : ℝ} (G : Schedule.Geometry C) (W : World)

/-- Membership in the geometric era envelope follows from just the cutoff of a valid
near vertex and its actual tile start. No monotonicity of the cuts is used. -/
lemma era_visible (align : ScheduleProfile.Agrees G W) {v : Raw} (hv : W.layout.valid v) {N : ℕ}
    (hN : 1 ≤ N) (ht : ⌊(N:ℝ)^(1-G.κ (G.site (2*N)))⌋₊ ≤ v.top * W.U v.era)
    (h₂ : v.top * W.U v.era ≤ 2*N) : v.era ∈ ScheduleProfile.eras G N := by
  apply (ScheduleProfile.mem_eras_iff G hN).mpr
  have hn : v.top * W.U v.era + 1 ≤ (v.top+1)*W.U v.era := by
    have hp : 0 < W.U v.era := W.radix.width_pos ..
    rw [Nat.add_mul,Nat.one_mul]; omega
  have hr := (Nat.add_le_add_right ht 1).trans (hn.trans hv.2.2)
  refine ⟨(align.period_eq _ ▸ hv.2.1.trans h₂),?_⟩
  rw [← align.period_eq]
  exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hr)

/-- Purely deterministic eventually-stable vertex geometry. The probabilities and
actual per-vertex random law play no role in the target net. -/
def Pool (V : ℕ → Finset Raw) : Prop := ∀ᶠ j : ℕ in atTop, ∀ v∈V j,
  W.layout.valid v ∧ ⌊((2^j:ℕ):ℝ)^(1-G.κ (ScheduleProfile.site G j))⌋₊ ≤ v.top * W.U v.era ∧
  v.top * W.U v.era ≤ 2*(2^j)

/-- Every frame weight for every pair of optional endpoint palettes is recovered. `prof`
contains genuine representatives inside the respective bands. Low residues are also
preserved modulo the common lower period (hence modulo every divisor of it). -/
theorem exists_net (hC : 0≤C) (hBudget : ∀ᶠ k : ℕ in atTop, G.growthBudget k ≤ k)
    (align : ScheduleProfile.Agrees G W) (err rare : ℕ → ℝ)
    (hgood : ∀ᶠ k : ℕ in atTop, (W.D k).Good (err k) (rare k))
    (hcharge : ScheduleProfile.SlotCharge G W) (V : ℕ → Finset Raw) (hV : Pool G W V) :
    ∃ prof : ℕ → Finset ℕ, (∀ j, prof j ⊆ slab j) ∧
      (∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop, Real.log ((prof j).card) ≤ ε*j) ∧
      ∀ j : ℕ, ∀ n∈slab j, ∃ m∈prof j,
        n % W.P (ScheduleProfile.lower G W j) = m % W.P (ScheduleProfile.lower G W j) ∧
        ∀ v∈V j, ∀ w∈V j, ∀ k l, W.edge n v w k l = W.edge m v w k l := by
  classical
  let E (j : ℕ) := ScheduleProfile.eras G (2^j)
  let Ok (j : ℕ) := W.Ready (E j) (ScheduleProfile.site G j) err rare ∧
    ∀ v∈V j, W.layout.valid v ∧ v.era∈E j
  have hok : ∀ᶠ j : ℕ in atTop, Ok j := by
    filter_upwards [ScheduleProfile.dyadic_core_good G W hC hBudget align err rare hgood,
      ScheduleProfile.dyadic_ordered G W hC hBudget align,ScheduleProfile.dyadic_sites G W hC hBudget align,hV]
      with j hg ho hs hv
    refine ⟨⟨ho,fun i hi ↦ (hs i hi).1,fun i hi ↦ (hs i hi).2,hg⟩,?_⟩
    intro v hvs
    obtain ⟨hvalid,hcut,htop⟩ := hv v hvs
    exact ⟨hvalid, era_visible G W align hvalid (Nat.one_le_pow _ _ (by decide)) hcut htop⟩
  refine ⟨fun j ↦ if Ok j then W.reps (E j) j else slab j,?_,?_,?_⟩
  · intro j; dsimp only; split
    · exact W.reps_subset _ j
    · rfl
  · intro ε hε
    filter_upwards [hok,ScheduleProfile.dyadic_noEntropy G W hC hBudget align (LayoutProfile.port W.layout W.D) hcharge ε hε]
      with j hj hCard
    rw [if_pos hj]; exact hCard
  · intro j n hn
    dsimp only
    by_cases ho : Ok j
    · rw [if_pos ho]
      obtain ⟨m,hm,_,he,hres⟩ := W.cover ho.1 (V j) (fun v h ↦ (ho.2 v h).1) (fun v h ↦ (ho.2 v h).2) hn
      exact ⟨m,hm,hres _ le_rfl,he⟩
    · rw [if_neg ho]
      exact ⟨n,hn,rfl,by intros; rfl⟩

end
end Erdos66.ProfileGate
