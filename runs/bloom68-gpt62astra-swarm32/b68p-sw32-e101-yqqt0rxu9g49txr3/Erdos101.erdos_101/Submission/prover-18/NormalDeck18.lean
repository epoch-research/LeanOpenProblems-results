import Submission.PhysicalData18
import Submission.PhysicalPatch18
import Submission.PatchScale18

/-! Normalize a real physical patch without changing incidence or the no-five covector cap. -/
namespace Erdos101.NormalDeck18
open Palette18 (Palette Family DualCap)
open PhysicalData18 (Deck)
open PhysicalPatch18 (Param Core regular_cores)
open scoped Classical
open Filter Finset Set Metric Function
noncomputable section

/-- Reparametrizing a graph line by a physical homothety is an invertible *affine* map
of the coefficient plane, including for the pencil at infinity (equal slopes). -/
lemma framed_cap (F : PatchScale18.Frame) {S J : Finset Param} (hS : DualCap S) (hJ : J ⊆ S)
    {I : Type*} [Fintype I] (ℓ : I → Param) (hinj : Injective ℓ) (hmem : ∀ i, ℓ i ∈ J)
    (a b c : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) : #{i | a*(F.graph (ℓ i)).1+b*(F.graph (ℓ i)).2=c} ≤ 4 := by
  let a' := a + b*(F.scale*F.center 0-F.tick.1)
  let b' := b*F.scale
  let c' := c-b*(F.tick.2-F.scale*F.center 1)
  have hh : a' ≠ 0 ∨ b' ≠ 0 := by
    by_cases h : b=0
    · exact Or.inl (by simpa [a',h] using hn.resolve_right (not_not_intro h))
    · exact Or.inr (mul_ne_zero h F.scale_pos.ne')
  apply le_trans _ (hS J hJ a' b' c' hh)
  apply card_le_card_of_injOn ℓ _ hinj.injOn
  intro i hi
  refine mem_filter.mpr ⟨hmem _,?_⟩
  have he := (mem_filter.mp hi).2
  change a*(ℓ i).1+b*(F.scale*((ℓ i).2+(ℓ i).1*F.center 0-F.center 1)+F.tick.2-(ℓ i).1*F.tick.1)=c at he
  dsimp [a',b',c']; linear_combination he

/-- Use the original named supporting line in each role. No synthetic auxiliary 4-web.
`C,κ,σ` need not be the best constants for the given patch. -/
theorem core_to_deck {P : Palette} {ρ : ℝ} (D : Family P ρ) (j : ℕ) {L C κ σ : ℝ}
    (hL : 1 ≤ L) (hσ : 0 < σ) (hp : Core (D.S j) (D.T j) L σ C κ) :
    let s := σ/2
    let W := max 1 (1+s/3)
    Nonempty (Deck P (W*L) (C/W) (κ/W^2) s) := by
  classical
  obtain ⟨o,H,hH,E,J,hJS,hET,visits,lc,ec,ins,sep⟩ := hp
  let q (p : RankPotential.Plane) := (p 0,p 1)
  have hL' : 0<L := zero_lt_one.trans_le hL
  let F := PatchScale18.normalize o hH hL' 0
  let s := σ/2
  let W := max 1 (1+s/3)
  let lineId := (Fintype.equivFin ↥J).symm
  let siteId := (Fintype.equivFin ↥E).symm
  let line₀ := fun i => (lineId i).val
  let pos₀ := fun e => (siteId e).val
  let line := F.graph ∘ line₀
  let pos := F.site ∘ pos₀
  have hpre : ∀ e : Fin (Fintype.card ↥E), ∀ k : Fin 4,
      ∃ l : ↥J, D.role j l.val=k ∧ RankTrackBridge.OnGraph l.val.1 l.val.2 (pos₀ e) := by
    intro e k
    have et := hET _ (siteId e).property
    obtain ⟨l,ls,lr,li⟩ := D.four j _ et k
    exact ⟨⟨l,visits _ (siteId e).property _ ls li⟩,lr,li⟩
  choose pidx idxR idxInc using hpre
  let slot := fun e k => lineId.symm (pidx e k)
  have hslot (e) (k) : line₀ (slot e k) = (pidx e k).val := by simp [line₀,slot]
  have injL : Injective line₀ := Subtype.val_injective.comp lineId.injective
  have inJ (i) : line₀ i ∈ J := (lineId i).property
  have hsep : (E : Set RankPotential.Plane).Pairwise (fun x y => σ*H/L ≤ dist (id x) (id y)) := sep
  have wt := PatchScale18.normalize_sites E id o 0 hH hL' injective_id.injOn
    (fun x hx => (mem_ball.mp (ins x hx)).le.trans_eq (one_mul H).symm) hsep ec
  obtain ⟨_,hslack,hl,he⟩ := PatchScale18.window_constants 1 C κ hL (show 0 ≤ s/3 by dsimp [s]; positivity)
  refine ⟨{ n := Fintype.card ↥J, m := Fintype.card ↥E, line := line, pos := pos, slot := slot
            n_bound := ?_, m_bound := ?_, interior := ?_, sep := ?_, bands := ?_, all_bands := ?_
            on_slot := ?_, slot_inj := ?_, line_inj := F.graph.injective.comp injL, dual := ?_ }⟩
  · change (Fintype.card ↥J:ℝ) ≤ C/W*(W*L); rw [←hl]; simpa using lc
  · change κ/W^2*(W*L)^2 ≤ (Fintype.card ↥E:ℝ); rw [←he]; simpa using ec
  · intro e; apply closedBall_subset_closedBall hslack; exact wt.inside _ (siteId e).property
  · intro e e' hn
    exact wt.separated (siteId e).property (siteId e').property
      (fun heq => hn (siteId.injective (Subtype.ext heq)))
  · intro e k; change (line₀ (slot e k)).1 ∈ P.B k; rw [hslot]
    simpa only [idxR e k] using D.assigned j _ (hJS (pidx e k).property)
  · intro i; change ∃ k, (line₀ i).1 ∈ P.B k
    exact ⟨D.role j (line₀ i),D.assigned j _ (hJS (inJ i))⟩
  · intro e k
    apply (F.onLine_iff ..).mpr
    rw [hslot]; exact idxInc e k
  · intro e k k' h
    have hg := F.graph.injective h
    change line₀ (slot e k) = line₀ (slot e k') at hg
    rw [hslot,hslot] at hg
    exact (idxR e k).symm.trans ((congrArg (D.role j) hg).trans (idxR e k'))
  · exact framed_cap F (D.dual j) hJS line₀ injL inJ

/-- The sequence supplied to ordinary physical stationarization, with the finite
covector cap and faithful line identities saved at each finite scale. -/
theorem decks_of_family {P : Palette} {ρ : ℝ} (D : Family P ρ) (hρ : 0<ρ) :
    ∃ C > (0:ℝ), ∃ κ > (0:ℝ), ∃ s > (0:ℝ), ∃ R : ℕ → ℝ,
      (∀ n, 0 < R n) ∧ Tendsto R atTop atTop ∧ Nonempty ((n : ℕ) → Deck P (R n) C κ s) := by
  obtain ⟨σ,hσ,C,hC,κ,hκ,hpatch⟩ := regular_cores P.M_nonneg P.Δ_pos hρ D.S D.T D.role
    D.grow D.bound D.gap D.cap D.four D.dens
  let s := σ/2
  let W := max 1 (1+s/3)
  have hW : 0<W := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hpatch
  let L (j : ℕ) := N+1+j
  let R (j : ℕ) := W*(L j:ℝ)
  have h1 (j) : 1 ≤ L j := by dsimp [L]; omega
  have hr (j) : 0<R j := mul_pos hW (Nat.cast_pos.mpr (by have := h1 j; omega))
  refine ⟨C/W,by positivity,κ/W^2,by positivity,s,half_pos hσ,R,hr,?_,?_⟩
  · apply (tendsto_atTop_mono (f:=fun j:ℕ => (j:ℝ)) _ tendsto_natCast_atTop_atTop).const_mul_atTop hW
    intro j; exact Nat.cast_le.mpr (by dsimp [L]; omega)
  · refine ⟨fun j => (Classical.choice ?_)⟩
    obtain ⟨n,hp⟩ := (hN (L j) (by dsimp [L]; omega)).exists
    exact core_to_deck D n (Nat.one_le_cast.mpr (h1 j)) hσ hp

end
end Erdos101.NormalDeck18
