import Submission.EGBipWind
import Submission.EGBipSlots

/-!
# Linear packing for even bipartite incidence systems

An incoming dart in slot `j` continues along the outgoing dart in slot `j+1`
(cyclically at each vertex). Only the last slot can contribute to `drops`.
-/

namespace EG.Bip

open Function Finset

private theorem wrap_unique {n : ℕ} (i j : Fin n) (hi : ¬i < finRotate n i)
    (hj : ¬j < finRotate n j) : i = j := by
  let := i.neZero
  rw [lt_finRotate_iff_ne_neg_one, not_not] at hi hj
  exact hi.trans hj.symm

/-- The even case: at most the number of vertices many cycles/edges. -/
theorem even_pack {K V : Type*} [Fintype K] [Fintype V] [LinearOrder V]
    (pt : K × Bool → V) (inj : Injective (edge pt)) (side : V → Bool)
    (hc : ∀ e, side (pt (e,true)) = !side (pt (e,false)))
    (hev : ∀ v, Even (Fintype.card {h // pt h = v})) :
    Pack (univ.image (edge pt)) (Fintype.card V) := by
  classical
  have hn (e : K) : pt (e,false) ≠ pt (e,true) := by
    intro he
    have := hc e
    simp [he] at this
  obtain ⟨d,m,center,rising⟩ := make_slots pt inj hn hev
  obtain ⟨c,out,inc,dir,hout,hinc⟩ := orient_slots m
  let a (e : K) := pt (e,dir e)
  let b (e : K) := pt (e,!dir e)
  have huv : uv a b = edge pt := funext fun e ↦ edge_at pt (e,dir e)
  have op (e : K) : side (b e) = !side (a e) := by
    cases h : dir e <;> simp [a,b,h,hc]
  let shift : Equiv.Perm (Slots d) := Equiv.sigmaCongrRight fun v ↦ finRotate (d v)
  let p : Equiv.Perm K := inc.symm.trans (shift.trans out)
  have step (s : Slots d) : p (inc s) = out (shift s) := by simp [p]
  have tail (s : Slots d) : a (out s) = s.1 := by simpa only [hout, a] using center s (c s)
  have head (s : Slots d) : b (inc s) = s.1 := by simpa only [hinc, b] using center s (!c s)
  have tr (e : K) : a (p e) = b e := by
    obtain ⟨s,rfl⟩ := inc.surjective e
    rw [step, tail, head]; rfl
  have ps := winding_pack a b side op (huv ▸ inj) univ p tr (by simp)
  rw [huv] at ps
  apply ps.mono
  have wrap (s : Slots d) (h : b (p (inc s)) ≤ a (inc s)) : ¬s.2 < finRotate _ s.2 := by
    obtain ⟨v,i⟩ := s
    intro hi
    have hlt := rising v i (finRotate _ i) hi (!c ⟨v,i⟩) (c (shift ⟨v,i⟩))
    change pt (flip (m (⟨v,i⟩,!c ⟨v,i⟩))) < pt (flip (m (shift ⟨v,i⟩,c (shift ⟨v,i⟩)))) at hlt
    rw [hinc, hout] at hlt
    rw [step] at h
    exact h.not_gt (by simpa only [flip, Bool.not_not, a, b] using hlt)
  rw [drops, ← card_univ]
  refine card_le_card_of_injOn (fun e ↦ (inc.symm e).1) (by intro e he; exact mem_univ _) ?_
  intro e he f hf hh
  obtain ⟨⟨v,i⟩,rfl⟩ := inc.surjective e
  obtain ⟨⟨w,j⟩,rfl⟩ := inc.surjective f
  change (inc.symm (inc ⟨v,i⟩)).1 = (inc.symm (inc ⟨w,j⟩)).1 at hh
  simp only [inc.symm_apply_apply] at hh
  subst w
  have hij := wrap_unique i j (wrap ⟨v,i⟩ (mem_filter.mp he).2) (wrap ⟨v,j⟩ (mem_filter.mp hf).2)
  rw [hij]

end EG.Bip
