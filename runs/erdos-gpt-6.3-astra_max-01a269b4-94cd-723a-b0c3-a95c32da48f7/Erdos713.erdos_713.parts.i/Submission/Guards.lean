import Submission.Stages
import Submission.Cover
import Submission.Detour

/-!
# Guards for simultaneous sections

For each detour length we cover the short tiles whose endpoints are not robust.
An uncovered cycle would give a detour missing the first tile's forbidden set.
The predictions for two consecutive choices of the half-cycle length suffice
for joining sections into the required pattern.
-/

namespace EP713
open Finset
open scoped Classical

namespace Guards
variable {V : Type} {k : ℕ}

/-- Only these slots in the three infinite arrays of a tile are used. -/
private abbrev Slot (k : ℕ) := (Fin (k+1) × Occ) ⊕ (Fin k × Occ) ⊕ Fin k

private def encode (k : ℕ) (a : Tile V) : Slot k → V
  | .inl (i, o) => a.p i o
  | .inr (.inl (i, o)) => a.t i o
  | .inr (.inr i) => a.c i

private lemma same_data {a z : Tile V} (h : encode k a = encode k z) (b : Bool) :
    a.side k b = z.side k b ∧ a.tags k b = z.tags k b := by
  have hp (i : ℕ) (hi : i ≤ k) : a.p i = z.p i := funext fun o =>
    congrFun h (.inl (⟨i, Nat.lt_succ_of_le hi⟩, o))
  have ht (i : ℕ) (hi : i < k) : a.t i = z.t i := funext fun o =>
    congrFun h (.inr (.inl (⟨i, hi⟩, o)))
  have hc (i : ℕ) (hi : i < k) : a.c i = z.c i := congrFun h (.inr (.inr ⟨i, hi⟩))
  have hcore : a.core k = z.core k := by
    unfold Tile.core
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) ?_
    · exact image_congr fun i hi => hc i (mem_range.mp hi)
    · exact biUnion_congr rfl fun i hi => congrArg bank (ht i (mem_range.mp hi))
    · exact biUnion_congr rfl fun i hi => congrArg bank (hp i (mem_Ioo.mp hi).2.le)
  have hs : a.side k b = z.side k b := by
    rw [Tile.side, Tile.side, hp 0 (Nat.zero_le k), hp k le_rfl]
  exact ⟨hs, by rw [Tile.tags, Tile.tags, hs, hcore]⟩

/-- Choose one representative from the given family for every code it uses. -/
private lemma representatives [Fintype V] (k : ℕ) (P : Tile V → Prop) :
    ∃ (E : Type) (_ : Fintype E) (t : E → Tile V),
      Fintype.card E ≤ Fintype.card V ^ entries k ∧ (∀ e, P (t e)) ∧
      ∀ a, P a → ∃ e, ∀ b, (t e).side k b = a.side k b ∧ (t e).tags k b = a.tags k b := by
  let E := {c : Slot k → V // ∃ a, P a ∧ encode k a = c}
  have he (e : E) : ∃ a, P a ∧ encode k a = e.val := e.property
  choose t ht hcode using he
  refine ⟨E, inferInstance, t, ?_, ht, ?_⟩
  · have hslots : Fintype.card (Slot k) = entries k := by
      simp only [Slot, Occ, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, entries]
      omega
    rw [← hslots, ← Fintype.card_fun]
    exact Fintype.card_subtype_le _
  · intro a ha
    let e : E := ⟨encode k a, a, ha, rfl⟩
    exact ⟨e, same_data (hcode e)⟩

/-- Delete both sets of tags from a witness to non-robustness. A detour
avoiding the old core also avoids the two banks, so it must still meet the
remaining forbidden set. -/
private lemma blocker {G : SimpleGraph V} {L M : V} {l B : ℕ} {a : Tile V}
    (h : ¬ Robust G L M l B (a.p 0) (a.p k)) :
    ∃ F : Finset V, F.card ≤ B ∧ (∀ b, Disjoint F (a.tags k b)) ∧
      ∀ z : Tile V, z.Valid G L M l → z.p 0 = a.p 0 → z.p l = a.p k →
        Disjoint (z.core l) (a.core k) → ¬ Disjoint (z.core l) F := by
  unfold Robust at h
  obtain ⟨F, hF⟩ := not_forall.mp h
  obtain ⟨hB, hn⟩ := Classical.not_imp.mp hF
  refine ⟨F \ (a.tags k false ∪ a.tags k true), (card_le_card sdiff_subset).trans hB, ?_, ?_⟩
  · intro b
    cases b
    · exact disjoint_of_subset_right subset_union_left sdiff_disjoint
    · exact disjoint_of_subset_right subset_union_right sdiff_disjoint
  · intro z hz hz0 hz1 hd havoid
    have htags (b : Bool) : Disjoint (z.core l) (a.tags k b) := by
      refine disjoint_union_right.mpr ⟨?_, hd⟩
      simpa only [Tile.side, hz0, hz1] using Tile.core_disjoint hz b
    have hboth := disjoint_union_right.mpr ⟨htags false, htags true⟩
    apply hn
    refine ⟨z, hz, hz0, hz1, disjoint_left.mpr ?_⟩
    intro w hw hwF
    exact disjoint_left.mp havoid hw (mem_sdiff.mpr ⟨hwF, disjoint_left.mp hboth hw⟩)

private lemma core_subset_tags (a : Tile V) (k : ℕ) (b : Bool) : a.core k ⊆ a.tags k b :=
  subset_union_right

private lemma tag_bound (a : Tile V) (k : ℕ) (b : Bool) : (a.tags k b).card ≤ entries k := by
  have hbank : (bank (a.side k b)).card ≤ 4 := card_image_le.trans (by rw [card_univ]; decide)
  rw [entries, Nat.add_comm]
  exact (card_union_le _ _).trans (Nat.add_le_add hbank (a.core_bound k))

/-- For fixed carriers, predict a vertex at the opposite end or in the core
of every short tile whose endpoints are not robust at the longer length.
The bound `B` is independent of `m`. -/
private lemma one_length {q m d h r : ℕ} (hk : 0 < k) (hm : 2 ≤ m) (hr : 1 < r)
    (hd : q^2 ≤ 2^d) (hh : (q^2)^(entries k) < 2^h) (hbudget : Budget q k m r)
    (B : ℕ) (G : SimpleGraph (Fin (q^2))) (L M : Fin (q^2)) :
    ∃ f : (Occ → Fin (q^2)) → Finset (Fin (q^2)), (∀ u, (f u).card ≤ cost k B d h r) ∧
      ∀ a : Tile (Fin (q^2)), a.Valid G L M k →
        (∀ b, Disjoint (f (a.side k b)) (a.tags k (!b))) →
        Robust G L M ((2*m-1)*k) B (a.p 0) (a.p k) := by
  let : NeZero (2*m) := ⟨by omega⟩
  let P (a : Tile (Fin (q^2))) :=
    a.Valid G L M k ∧ ¬ Robust G L M ((2*m-1)*k) B (a.p 0) (a.p k)
  obtain ⟨E, inst, t, hc, ht, hrep⟩ := representatives k P
  choose F hF hsep hblock using fun e => blocker (ht e).2
  rw [Fintype.card_fin] at hc
  have hdW : Fintype.card (Fin (q^2)) ≤ 2^d := by rwa [Fintype.card_fin]
  have hsmall : (100 * (m : ℝ)^4 * (entries k + 1 : ℝ)^2 * (r:ℝ)⁻¹)^m *
      (2 * Fintype.card (Occ → Fin (q^2))) < 1 := by
    have hV : Fintype.card (Occ → Fin (q^2)) = q^8 := by
      rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card Occ = 4 by decide, ← pow_mul]
    rw [hV, Nat.cast_pow]
    exact hbudget
  apply Exists.elim (ep_cover (fun e => (t e).side k) (fun e => (t e).tags k) F
    m (entries k) B d h r hm hr hdW (hc.trans_lt hh) (fun e => tag_bound (t e) k)
    hF hsep hsmall ?_)
  · rintro f ⟨hsize, hhit⟩
    refine ⟨f, hsize, ?_⟩
    intro a ha hfree
    by_contra hbad
    obtain ⟨e, he⟩ := hrep a ⟨ha, hbad⟩
    obtain ⟨i, hi⟩ := hhit e
    apply hi
    rw [(he i).1, (he (!i)).2]
    exact hfree i
  · intro a i halt hadj hdis havoid
    obtain ⟨z, hz, hz0, hz1, hzt⟩ := tile_detour hk hm (fun j => t (a j)) i
      (fun j => (ht (a j)).1) halt hadj hdis
    -- All core vertices come from other arcs. Their tags meet neither
    -- the original core nor the forbidden set for the first arc.
    have hdet : Disjoint (z.core ((2*m-1)*k)) ((t (a 0)).core k ∪ F (a 0)) := by
      refine disjoint_left.mpr ?_
      intro w hw hw'
      obtain ⟨j, hj, hwj⟩ := hzt w hw
      rcases mem_union.mp hw' with hcore | hforbid
      · exact disjoint_left.mp (hdis j 0 hj) hwj (core_subset_tags _ _ _ hcore)
      · exact disjoint_left.mp (havoid j) hforbid hwj
    obtain ⟨hcore, hforbid⟩ := disjoint_union_right.mp hdet
    exact hblock (a 0) z hz hz0 hz1 hcore hforbid

end Guards

/-- Union the predictions for the two lengths. If all tiles avoid them,
the resulting robust sections join to give the forbidden pattern. -/
theorem guardsExist : GuardsExist := by
  intro q k m d h r hk hm hr hd hh hbudget hbudget' G hno
  let n := (2*m-1)*k
  let l := (2*(m+1)-1)*k
  have hn : 0 < n := Nat.mul_pos (by omega) hk
  have hl : 0 < l := Nat.mul_pos (by omega) hk
  have hpar : n%2 = l%2 := by
    unfold n l
    rw [Nat.mul_mod, Nat.mul_mod (2*(m+1)-1),
      show (2*m-1)%2 = (2*(m+1)-1)%2 by omega]
  have hsum : n+l = 4*k*m := by
    unfold n l
    rw [← Nat.add_mul, show 2*m-1+(2*(m+1)-1) = 4*m by omega, Nat.mul_right_comm]
  let B := 1000*(n+l+1)
  choose p hp hrob using Guards.one_length hk hm hr hd hh hbudget B G
  choose p' hp' hrob' using Guards.one_length hk (m := m+1) (by omega) hr hd hh hbudget' B G
  refine ⟨fun L M u => p L M u ∪ p' L M u, ?_, ?_⟩
  · intro L M hlm x y hx hy hxy hcar hon htiles
    apply hno
    rw [← hsum]
    refine contains_robust hn hl hpar hlm x y hx hy hxy hcar hon ?_ ?_
    · intro s
      obtain ⟨a, ha, ha0, ha1, hfree⟩ := htiles s false
      rw [← ha0, ← ha1]
      exact hrob L M a ha fun b => (disjoint_union_left.mp (hfree b)).1
    · intro s
      obtain ⟨a, ha, ha0, ha1, hfree⟩ := htiles s true
      rw [← ha0, ← ha1]
      exact hrob' L M a ha fun b => (disjoint_union_left.mp (hfree b)).2
  · intro L M u
    rw [← hsum, two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (hp L M u) (hp' L M u))

end EP713
