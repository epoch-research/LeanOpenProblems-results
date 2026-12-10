import Submission.PathCount

namespace Apex571.PatchLift
open Finset SimpleGraph
open scoped Classical

variable {W : Type} (G : SimpleGraph W)

/-- Count incidences, keeping the two roles separate even if the sets of labels overlap. -/
private noncomputable def mass (s t : Finset W) : ℕ :=
  ∑ x ∈ s, (t.filter (G.Adj x)).card

private theorem mass_swap (s t : Finset W) : mass G s t = mass G t s := by
  classical
  simp only [mass, Finset.card_filter]
  rw [sum_comm]
  simp_rw [G.adj_comm]

private theorem erase_dense {s t : Finset W} {x : W} {M : ℕ} (hx : x ∈ s)
    (hd : M * (s.card + t.card) < mass G s t) (h : (t.filter (G.Adj x)).card ≤ M) :
    M * ((s.erase x).card + t.card) < mass G (s.erase x) t := by
  have hc := card_erase_add_one hx
  have hs : mass G (s.erase x) t + (t.filter (G.Adj x)).card = mass G s t :=
    sum_erase_add _ _ hx
  have he : M * (s.card + t.card) = M * ((s.erase x).card + t.card) + M := by
    rw [← hc]; ring
  omega

/-- Peel off low-degree labels on either side. The strict edge surplus is preserved. -/
private theorem prune (M : ℕ) (s t : Finset W) (hd : M * (s.card + t.card) < mass G s t) :
    ∃ a ⊆ s, ∃ b ⊆ t, M * (a.card + b.card) < mass G a b ∧
      (∀ x ∈ a, M < (b.filter (G.Adj x)).card) ∧
      (∀ x ∈ b, M < (a.filter (G.Adj x)).card) := by
  classical
  by_cases hl : ∃ x ∈ s, (t.filter (G.Adj x)).card ≤ M
  · obtain ⟨x, hx, h⟩ := hl
    obtain ⟨a, ha, b, hb, H⟩ := prune M (s.erase x) t (erase_dense G hx hd h)
    exact ⟨a, ha.trans (erase_subset ..), b, hb, H⟩
  by_cases hr : ∃ y ∈ t, (s.filter (G.Adj y)).card ≤ M
  · obtain ⟨y, hy, h⟩ := hr
    have hd' : M * (t.card + s.card) < mass G t s := by
      rwa [mass_swap, Nat.add_comm]
    have hd'' := erase_dense G hy hd' h
    rw [mass_swap, Nat.add_comm] at hd''
    obtain ⟨a, ha, b, hb, H⟩ := prune M s (t.erase y) hd''
    exact ⟨a, ha, b, hb.trans (erase_subset ..), H⟩
  exact ⟨s, Subset.rfl, t, Subset.rfl, hd, fun x hx => lt_of_not_ge (fun h => hl ⟨x,hx,h⟩),
    fun y hy => lt_of_not_ge (fun h => hr ⟨y,hy,h⟩)⟩
termination_by s.card + t.card
decreasing_by all_goals have := card_erase_add_one (by assumption); omega

/-- The false side consists only of far labels. The degree bound counts distinct host labels
on the other side, not just abstract edges. -/
structure Support (far : Finset W) (M : ℕ) where
  side : Bool → Finset W
  farSide : side false ⊆ far
  large : ∀ b, M < (side b).card
  nbr : ∀ b, ∀ x ∈ side b, M < ((side (!b)).filter (G.Adj x)).card

private theorem support_of_dense (M : ℕ) (far u : Finset W)
    (hd : M * (far.card + u.card) < mass G far u) : Nonempty (Support G far M) := by
  classical
  obtain ⟨a, ha, b, _, hd', hl, hr⟩ := prune G M far u hd
  have hna : a.Nonempty := by
    by_contra! h
    simp [h, mass] at hd'
  have hnb : b.Nonempty := by
    by_contra! h
    simp [h, mass] at hd'
  obtain ⟨x, hx⟩ := hna
  obtain ⟨y, hy⟩ := hnb
  refine ⟨⟨fun z => if z then b else a, ha, ?_, ?_⟩⟩
  · intro z; cases z
    · exact (hr y hy).trans_le (card_filter_le ..)
    · exact (hl x hx).trans_le (card_filter_le ..)
  · intro z; cases z
    · exact hl
    · exact hr

/-- The endpoints of paths one step shorter than the rich connections give a bounded second
side. Forbidding *all* its neighbors of a far label forces this neighbor set to have size > L. -/
theorem support_of_patch {V : Type} [Fintype W] {j D C : ℕ} (M : ℕ)
    (hj : 2 ≤ j) (hD : 0 < D) (hdeg : ∀ v, deg G v ≤ D)
    (P : Patch (Option V) W G j (M * (1+C)) D C) : Nonempty (Support G P.far M) := by
  classical
  cases j with
  | zero => omega
  | succ d =>
    let paths0 := (paths G d).filter (fun p => p 0 = P.near none)
    let u := paths0.image (fun p => p (Fin.last d))
    have hu : u.card ≤ D^d := (card_image_le ..).trans (paths_from_le G d D hdeg _)
    have hlarge : D^d ≤ C * P.far.card := by simpa using P.large
    have hf : 0 < P.far.card := by
      have := pow_pos hD d
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hlarge
      omega
    let L := M * (1+C)
    have row : ∀ w ∈ P.far, L < (u.filter (G.Adj w)).card := by
      intro w hw
      by_contra! h
      obtain ⟨p, hp, hx, hw', havoid⟩ := P.rich w hw none _ h
      let q : Chain W d := fun i => p i.castSucc
      have hq : q ∈ paths0 := by
        apply mem_filter.mpr
        refine ⟨?_, hx⟩
        apply mem_filter.mpr
        exact ⟨mem_univ _, hp.1.comp (Fin.castSucc_injective _), fun i => hp.2 i.castSucc⟩
      have hz : p (Fin.last d).castSucc ∈ u := mem_image_of_mem _ hq
      have he := (hp.2 (Fin.last d)).symm
      change G.Adj (p (Fin.last (d+1))) (p (Fin.last d).castSucc) at he
      rw [hw'] at he
      exact havoid (Fin.last d).castSucc (by change 0 < d; omega) (Nat.lt_succ_self _)
        (mem_filter.mpr ⟨hz, he⟩)
    apply support_of_dense G M P.far u
    calc
      M * (P.far.card + u.card) ≤ M * (P.far.card + C * P.far.card) := by
        gcongr; exact hu.trans hlarge
      _ = L * P.far.card := by dsimp [L]; ring
      _ < (L+1) * P.far.card := by rw [Nat.add_mul, one_mul]; omega
      _ = ∑ _ ∈ P.far, (L+1) := by simp [Nat.mul_comm]
      _ ≤ mass G P.far u := sum_le_sum row

end Apex571.PatchLift
