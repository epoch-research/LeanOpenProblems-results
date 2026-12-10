import Submission.EG.TrackCycleScore
import Submission.EG.Split

/-! # Charging permutation orbits and splitting at repeated visits -/

namespace EG184.TrackCycle
open Finset Equiv
open scoped Classical
variable {E V : Type*} [Fintype E] [Fintype V]

/-- Index each turn by its departing edge; an output swap changes only two summands. -/
private noncomputable def turn (x : V → ℕ) (t : E → V) (L : E → Track V) (p : Perm E) (a : E) :=
  price x (L (p.symm a)) (L a) (t a)

noncomputable def total (x : V → ℕ) (t : E → V) (L : E → Track V) (p : Perm E) : ℕ :=
  ∑ e, turn x t L p e

theorem total_le_switches (x : V → ℕ) (t : E → V) (L : E → Track V) (p : Perm E) :
    total x t L p ≤ 62 * (univ.filter fun e => L (p.symm e) ≠ L e).card := by
  classical
  calc
    _ ≤ ∑ e, if L (p.symm e) ≠ L e then 62 else 0 := by
      apply sum_le_sum; intro e _
      by_cases h : L (p.symm e) = L e
      · simp [turn, h]
      · simpa only [turn, if_pos h] using price_le x (L (p.symm e)) (L e) (t e)
    _ = _ := by rw [← sum_filter]; simp [mul_comm]

omit [Fintype V] in
/-- Somewhere in this orbit a segment of the given track exits strictly later on
that track. It suffices to take the occurrence with the latest tail position. -/
private theorem later_exit (t h : E → V) (L : E → Track V) (p : Perm E)
    (hc : ∀ e, h e = t (p e)) (inc : ∀ e, pos (L e) (t e) < pos (L e) (h e)) (a : E) :
    ∃ b, p.SameCycle a b ∧ L (p.symm b) = L a ∧ L a ≠ L b ∧
      pos (L a) (t a) < pos (L a) (t b) := by
  classical
  let S := (orbitSet p a).filter fun z => L z = L a
  have memS (z : E) : z ∈ S ↔ p.SameCycle a z ∧ L z = L a := by simp [S, orbitSet]
  have ha : a ∈ S := (memS a).mpr ⟨.rfl,rfl⟩
  obtain ⟨z,hz,hm⟩ := S.exists_max_image (fun z => pos (L a) (t z)) ⟨a,ha⟩
  obtain ⟨haz,hl⟩ := (memS z).mp hz
  have grow := inc z
  rw [hl,hc z] at grow
  refine ⟨p z,haz.apply_right,by simpa using hl,?_,(hm a ha).trans_lt grow⟩
  intro he
  exact grow.not_ge (hm (p z) ((memS _).mpr ⟨haz.apply_right,he.symm⟩))

private theorem orbit_charge (x : V → ℕ) (t h : E → V) (L : E → Track V) (p : Perm E)
    (hc : ∀ e, h e = t (p e)) (nice : ∀ e, (L e).Nice x)
    (arc : ∀ e, (t e,h e) ∈ (L e).arcs) (i : E) (S : Finset E)
    (cover : ∀ e, p.SameCycle i e → e ∈ S) : 96 ≤ ∑ e ∈ S, turn x t L p e := by
  classical
  have info (e : E) := arc_pos (nice e).1 (arc e)
  have prev (e : E) : t e ∈ (L (p.symm e)).vs := by
    simpa only [hc, apply_symm_apply] using (info (p.symm e)).2.1
  have exit := later_exit t h L p hc (fun e => by rw [(info e).2.2]; omega)
  obtain ⟨a,hia,ha₀,ha₁,-⟩ := exit i
  obtain ⟨b,hab,hb₀,hb₁,h₁⟩ := exit a
  obtain ⟨c,hbc,hc₀,hc₁,h₂⟩ := exit b
  have ha := cover a hia
  have hb := cover b (hia.trans hab)
  have zab : a ≠ b := fun he => h₁.ne (congrArg (fun d => pos (L a) (t d)) he)
  have zbc : b ≠ c := fun he => h₂.ne (congrArg (fun d => pos (L b) (t d)) he)
  by_cases he : c = a
  · subst c
    have localCost := price_return x (nice a) (nice b) hb₁ (info a).1 (hc₀ ▸ prev a)
      (hb₀ ▸ prev b) (info b).1 h₁ h₂
    have sub : ({a,b} : Finset E) ⊆ S := by
      intro z hz
      rcases mem_insert.mp hz with rfl | h
      · exact ha
      · exact (mem_singleton.mp h).symm ▸ hb
    have hs := sum_le_sum_of_subset (f := turn x t L p) sub
    apply le_trans _ hs
    simpa [zab,turn,hc₀,hb₀] using localCost
  · have hcm := cover c (hia.trans (hab.trans hbc))
    have sub : ({a,b,c} : Finset E) ⊆ S := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hsa : 32 ≤ turn x t L p a := price_ge x (ha₀.symm ▸ ha₁) _
    have hsb : 32 ≤ turn x t L p b := price_ge x (hb₀.symm ▸ hb₁) _
    have hsc : 32 ≤ turn x t L p c := price_ge x (hc₀.symm ▸ hc₁) _
    apply le_trans _ (sum_le_sum_of_subset (f := turn x t L p) sub)
    simp [zab,zbc,Ne.symm he]; omega

private theorem count_charge (x : V → ℕ) (t h : E → V) (L : E → Track V) (p : Perm E)
    (hc : ∀ e, h e = t (p e)) (nice : ∀ e, (L e).Nice x) (arc : ∀ e, (t e,h e) ∈ (L e).arcs) :
    96 * (orbitFamily p).card ≤ total x t L p := by
  classical
  have maps (e : E) (_ : e ∈ univ) : orbitSet p e ∈ orbitFamily p := mem_image_of_mem _ (mem_univ e)
  calc
    _ = ∑ _s ∈ orbitFamily p, 96 := by simp [mul_comm]
    _ ≤ ∑ s ∈ orbitFamily p, ∑ e ∈ univ with orbitSet p e = s, turn x t L p e := by
      apply sum_le_sum
      intro s hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      apply orbit_charge x t h L p hc nice arc i
      intro e hie
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      ext k
      simp only [orbitSet, mem_filter, mem_univ, true_and]
      exact ⟨hie.trans,hie.symm.trans⟩
    _ = total x t L p := sum_fiberwise_of_maps_to maps _

private theorem swap_total (x : V → ℕ) (t : E → V) (L : E → Track V) (p : Perm E)
    {a b : E} (hne : a ≠ b) (hv : t a = t b) :
    total x t L (swap a b * p) ≤ total x t L p + 94 := by
  classical
  let S : Finset E := {a,b}
  let q := swap a b * p
  have inv (e : E) : q.symm e = p.symm (swap a b e) := rfl
  have two : ∑ e ∈ S, turn x t L q e ≤ (∑ e ∈ S, turn x t L p e) + 94 := by
    simpa [S,hne,turn,inv,hv] using
      price_swap x (L (p.symm a)) (L (p.symm b)) (L a) (L b) (t b)
  have rest : ∑ e ∈ Sᶜ, turn x t L q e = ∑ e ∈ Sᶜ, turn x t L p e := by
    apply sum_congr rfl
    intro e he
    have H : e ≠ a ∧ e ≠ b := by simpa [S, not_or] using he
    simp only [turn,inv,swap_apply_of_ne_of_ne H.1 H.2]
  have old := sum_add_sum_compl S (turn x t L p)
  have new := sum_add_sum_compl S (turn x t L q)
  change (∑ e, turn x t L q e) ≤ (∑ e, turn x t L p e) + 94
  omega

/-- Maximize the number of orbits within the switch budget. Any repeated visit
would give another feasible output swap, contradicting maximality. -/
theorem simple_of_tracks (x : V → ℕ) (t h : E → V) (L : E → Track V) (p : Perm E)
    (hp : ∀ e, h e = t (p e)) (nice : ∀ e, (L e).Nice x) (arc : ∀ e, (t e,h e) ∈ (L e).arcs) :
    ∃ q : Perm E, (∀ e, h e = t (q e)) ∧ SimpleTours t q ∧
      2 * (orbitFamily q).card ≤ total x t L p := by
  classical
  let feasible (r : Perm E) := (∀ e, h e = t (r e)) ∧
    total x t L r ≤ total x t L p + 94 * (orbitFamily r).card
  let candidates := univ.filter feasible
  have mem (r : Perm E) : r ∈ candidates ↔ feasible r := by simp [candidates]
  obtain ⟨q,hq,hm⟩ := candidates.exists_max_image (fun r => (orbitFamily r).card)
    ⟨p,(mem p).mpr ⟨hp,Nat.le_add_right ..⟩⟩
  obtain ⟨hc,hbudget⟩ := (mem q).mp hq
  have lower := count_charge x t h L q hc nice arc
  refine ⟨q,hc,?_,by omega⟩
  intro a b hab hv
  by_contra hne
  let r := swap a b * q
  have hcount : (orbitFamily r).card = (orbitFamily q).card + 1 := split_orbit_card hab hne
  have hcost : total x t L r ≤ total x t L q + 94 := swap_total x t L q hne hv
  have hr : feasible r := ⟨fun e => (hc e).trans (apply_swap_eq_self hv (q e)).symm,by omega⟩
  have := hm r ((mem r).mpr hr)
  omega

end EG184.TrackCycle
