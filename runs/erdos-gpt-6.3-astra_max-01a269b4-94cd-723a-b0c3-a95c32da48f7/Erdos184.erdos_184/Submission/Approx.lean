import Submission.DensePack

/-!
## Boundedly many power-saving rounds

The approximation needed later is for `n ≤ q^400`, with target `qn`
uncovered edges. This allows an absolute constant number of rounds. Each
round first takes out long cycles, then uses the rotation lemma to do dense
packing in graphs with small order and bounded *total* order.
-/
namespace EG
open Finset
universe u
variable {V : Type u} [DecidableEq V] {G : ES V} {U : Finset V} {a t : ℕ}

lemma touch_on_neighbours (g : On G U) (S : Finset V) :
    On (touch G S) (S ∪ S.biUnion (nb G)) := by
  intro x y h
  obtain ⟨h,e⟩ := mem_touch.mp h
  refine ⟨?_,?_,g.ne h⟩
  · rcases e with hx|hy
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hy,mem_nb.mpr (flip h)⟩)
  · rcases e with hx|hy
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hx,mem_nb.mpr h⟩)
    · exact mem_union_left _ hy

namespace Approx

/-- If there is no long cycle, we can take off a piece of bounded order. -/
lemma piece {m : ℕ} (hm : 1 ≤ m) (g : On G U) (hu : U.Nonempty)
    (short : ∀ A C, Circuit A C → C ⊆ G → C.card ≤ m) :
    ∃ S ⊆ U, S.Nonempty ∧ S.card ≤ m ∧ (S ∪ S.biUnion (nb G)).card ≤ 3*S.card := by
  by_cases d : ∀ x ∈ U, 2 ≤ deg G x
  · obtain ⟨S,A,C,s,h,c,gc,r⟩ := posa g hu d
    exact ⟨S,h.trans (c.sub (g.sub gc)),s,(card_le_card h).trans
      (by rw [← c.card]; exact short A C c gc),r⟩
  push Not at d
  obtain ⟨x,hx,dx⟩ := d
  refine ⟨{x},singleton_subset_iff.mpr hx,singleton_nonempty _,by simpa,?_⟩
  rw [card_singleton, singleton_biUnion, singleton_union]
  unfold deg at dx
  exact (card_insert_le ..).trans (by omega)

lemma chop (ht : 32 ≤ t) (hp : t^(3*(a+150)) ≤ 2^t) (g : On G U)
    (short : ∀ A C, Circuit A C → C ⊆ G → C.card ≤ t^(a+150)) :
    Reduce G (3*U.card) (U.card * t^(a+149)) := by
  have pos : 0 < t := by omega
  induction U using Finset.strongInductionOn generalizing G with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ne
    · exact Reduce.of_card (by simpa using g.card)
    obtain ⟨S,hs,nz,s₁,s₂⟩ := piece (Nat.pow_pos pos) g ne short
    let W := S ∪ S.biUnion (nb G)
    change W.card ≤ _ at s₂
    have m : W.card ≤ t^(a+151) := s₂.trans ((Nat.mul_le_mul_left _ s₁).trans
      (pow_pad pos (by omega) (by omega)))
    have p : Reduce (touch G S) W.card (W.card * t^(a+148)) := dense_reduction ht hp (touch_on_neighbours g S) m
    have sub : U \ S ⊂ U := by
      obtain ⟨x,hx⟩ := nz
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hs hx))).2 hx⟩
    have q := ih _ sub (g.sdiff_touch S) (fun A C c e => short A C c (e.trans sdiff_subset))
    have su := card_sdiff_add_card_eq_card hs
    refine (Reduce.split (touch_sub ..) p q).weaken (by omega) ?_
    have win : W.card * t^(a+148) ≤ S.card * t^(a+149) := by
      refine (Nat.mul_le_mul_right _ s₂).trans ?_
      rw [Nat.mul_comm 3, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (pow_pad pos (by omega) (by omega))
    rw [← su, Nat.add_mul, Nat.add_comm (_ * t^(a+149))]
    exact Nat.add_le_add_right win _

/-- One round reduces `t^(a+150)` edges per vertex to `t^(a+149)`. -/
lemma round (ht : 32 ≤ t) (hp : t^(3*(a+150)) ≤ 2^t) (g : On G U) (k : ℕ)
    (h : G.card ≤ k*t^(a+150)) :
    Reduce G (k + 3*U.card) (U.card * t^(a+149)) := by
  induction k generalizing G with
  | zero => exact Reduce.of_card (by simp only [Nat.zero_mul] at h; omega)
  | succ k ih =>
    by_cases sh : ∀ A C, Circuit A C → C ⊆ G → C.card ≤ t^(a+150)
    · exact (chop ht hp g sh).weaken (Nat.le_add_left ..) le_rfl
    push Not at sh
    obtain ⟨A,C,c,hc,hl⟩ := sh
    have hc' : (G \ C).card ≤ k*t^(a+150) := by
      have := card_sdiff_add_card_eq_card hc
      rw [Nat.succ_mul] at h
      omega
    exact (Reduce.step hc c.cost_le (ih (g.sub sdiff_subset) hc')).weaken (by omega) le_rfl

lemma iterate (ht : 32 ≤ t) (hp : t^(3*(a+149)) ≤ 2^t) (g : On G U)
    (h : G.card ≤ U.card*t^(a+149)) : Reduce G (4*a*U.card) (U.card*t^149) := by
  induction a generalizing G with
  | zero => exact Reduce.of_card h
  | succ a ih =>
    have p : t^(3*(a+150)) ≤ 2^t := by rwa [show a+150 = a+1+149 by omega]
    have p' : t^(3*(a+149)) ≤ 2^t :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans p
    have h' : G.card ≤ U.card*t^(a+150) := by rwa [show a+150 = a+1+149 by omega]
    obtain ⟨L,s,l,r⟩ := round ht p g U.card h'
    exact (Reduce.trans s r (ih p' (g.sub s) l)).weaken
      (by rw [Nat.mul_succ,Nat.add_mul]; omega) le_rfl
end Approx

/-- The approximate decomposition used in the local argument. -/
theorem approx_bound (m : ℕ) : ∃ Q K : ℕ, ∀ {V : Type u} [DecidableEq V] {G : ES V} {U : Finset V}
    {q : ℕ}, Q ≤ q → U.card ≤ q^m → On G U → Reduce G (K*U.card) (U.card*q) := by
  let a := 150*m
  obtain ⟨T,hT⟩ := poly_small (3*(a+149))
  obtain ⟨Q,hQ⟩ := pow_scale 149 (T+32)
  refine ⟨Q,4*a,?_⟩
  intro V inst G U q hq hu g
  obtain ⟨t,ht,l,r⟩ := hQ q hq
  have h : U.card ≤ t^(a+149) := by
    refine hu.trans ((Nat.pow_le_pow_left r m).trans ?_)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right a _)
  have p := Approx.iterate (a := a) (show 32 ≤ t by omega) (hT t (by omega)) g
    (g.card.trans (Nat.mul_le_mul_left _ h))
  exact p.weaken le_rfl (Nat.mul_le_mul_left _ l)
end EG
