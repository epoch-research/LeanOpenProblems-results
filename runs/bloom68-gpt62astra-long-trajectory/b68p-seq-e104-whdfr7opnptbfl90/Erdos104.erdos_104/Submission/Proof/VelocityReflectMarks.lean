import Submission.Proof.VelocityReflectFibers

/-! # Nominated physical marks surviving the exclusions

As in the incidence argument, a mark is nominated **once per site**, not once
per arbitrary ordered triple on a rich circle. The pin velocity is a function
of the pin, so all uses of a fixed pivot have the same jet at this reading.
-/
namespace Audit104.VelocityReflect
noncomputable section
open Finset
open scoped Classical

structure Table where
  pins : Finset ℂ
  sites : Finset ℂ
  pinVel : ℂ → ℂ
  siteVel : ℂ → ℂ
  pivot : ℂ → ℂ
  left : ℂ → ℂ
  right : ℂ → ℂ
  expansive : Expands siteVel sites
  labels : ∀ s ∈ sites, pivot s ∈ pins ∧ left s ∈ pins ∧ right s ∈ pins
  distinct : ∀ s ∈ sites, pivot s ≠ left s ∧ pivot s ≠ right s ∧ left s ≠ right s
  bars : ∀ s ∈ sites, Bar s (siteVel s) (pivot s) (pinVel (pivot s)) ∧
    Bar s (siteVel s) (left s) (pinVel (left s)) ∧ Bar s (siteVel s) (right s) (pinVel (right s))

theorem Table.witnessed (M : Table) : Witnessed M.pins M.sites := by
  intro s hs
  obtain ⟨hp,hx,_⟩ := M.labels _ hs
  obtain ⟨hb,hc,_⟩ := M.bars _ hs
  exact ⟨_,hp,_,hx,(M.distinct _ hs).1, by rw [dist_comm,dist_eq_norm]; exact hb.1,
    by rw [dist_comm,dist_eq_norm]; exact hc.1⟩

/-- All doubly captured, non-discarded marks pass the *same continuum relation*
for their pivot. The bound on `d` is unconditional (`DiameterBudget`). No
blocking, packet saving, or height/interpolation input is used. -/
theorem physical_marks {D : ℕ} (U W : Wall D) (M : Table) :
    ∃ E ⊆ M.sites, ∃ d : ℕ, d^2 ≤ 3*M.pins.card^3 ∧
      E.card ≤ d + 2*D*(1+(D+1)*(M.pins.card*2)) ∧
      ∀ s ∈ M.sites, s ∉ E → value U.eqn (M.left s) (M.pinVel (M.left s)) = 0 →
        value W.eqn (M.right s) (M.pinVel (M.right s)) = 0 →
        Rel U W (M.pivot s) (M.pinVel (M.pivot s)) (M.left s) (M.right s) := by
  let B (V : Wall D) := M.sites.filter (fun s ↦ ¬ V.Safe s (M.siteVel s))
  let H := PairRoots.diameterSites M.pins
  let E := M.sites ∩ (H ∪ (B U ∪ B W))
  have hB (V : Wall D) : (B V).card ≤ D*(M.pins.card*2)+D*(1+D*(M.pins.card*2)) :=
    V.unsafe_card M.witnessed M.expansive
  refine ⟨E,inter_subset_left,H.card,PairRoots.diameterSites_sq_le _,?_,?_⟩
  · calc
      E.card ≤ (H ∪ (B U ∪ B W)).card := card_le_card inter_subset_right
      _ ≤ H.card + ((B U).card + (B W).card) := (card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)
      _ ≤ H.card + 2*D*(1+(D+1)*(M.pins.card*2)) := by nlinarith only [hB U,hB W]
  · intro s hs hE hl hr
    have hno : s ∉ H ∧ s ∉ B U ∧ s ∉ B W := by simpa only [E,mem_inter,hs,true_and,mem_union,not_or] using hE
    have hU : U.Safe s (M.siteVel s) := by by_contra hn; exact hno.2.1 (mem_filter.mpr ⟨hs,hn⟩)
    have hW : W.Safe s (M.siteVel s) := by by_contra hn; exact hno.2.2 (mem_filter.mpr ⟨hs,hn⟩)
    obtain ⟨hp,hx,hy⟩ := M.labels s hs
    obtain ⟨hpx,hpy,_⟩ := M.distinct s hs
    obtain ⟨hb,hbx,hby⟩ := M.bars s hs
    have tx : Trans s (M.pivot s) (M.left s) := by by_contra hn; exact hno.1 (diameter_of_not_trans hp hx hpx hb.1 hn)
    have ty : Trans s (M.pivot s) (M.right s) := by by_contra hn; exact hno.1 (diameter_of_not_trans hp hy hpy hb.1 hn)
    exact ⟨s,M.siteVel s,hb,hU,hW,⟨tx,_,U.hit_of_safe hU hbx hl,hbx⟩,ty,_,W.hit_of_safe hW hby hr,hby⟩

end
end Audit104.VelocityReflect
