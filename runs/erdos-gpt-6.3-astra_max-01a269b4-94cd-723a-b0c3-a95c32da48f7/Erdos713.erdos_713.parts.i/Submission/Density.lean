import Submission.Grid
import Submission.Pivot
import Submission.Grow
import Submission.TrackCut
import Submission.Latent
import Submission.Rectangle

/-!
# A density inequality

A generic track has an internal vertex predictable from the boundary.
On splitting at such a pivot we only need to pay the conditional widths
of internal positions, never those of boxes. Comparing the resulting
upper bound with the growth rate for arbitrarily long tracks constrains
the dimensions of a single step.
-/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}
    {P : Profile} {r : Route V} {k m n : ℕ} {x y t c : V}

lemma Room.avoid_rectangle (R : Room G d) (hadj : G.Adj t x)
    (hx : 0 < d {x}) (ht : 0 < d {t}) : d {x,t} ≠ d {x} + d {t} :=
  no_rectangle R (fun C => noGrid (R.relRoom C)) hadj hx ht

lemma turned_ne (h : L ≠ M) (i : ℕ) : carrier L M i ≠ carrier M L i := by
  unfold carrier; split
  · exact h
  · exact h.symm

lemma turned_zero (h : d {L,M} = 0) (i : ℕ) : d {carrier L M i,carrier M L i} = 0 := by
  unfold carrier; split <;> dcalc [h]

lemma Profile.width_sum (P : Profile) (i : ℕ) :
    (P.turn i).a + (P.turn i).b = P.a + P.b := by
  rcases P.turn_alt i with e|e <;> rw [e]
  exact add_comm _ _

lemma Profile.turn_z (P : Profile) (i : ℕ) : (P.turn i).z = P.z := by
  rcases P.turn_alt i with e|e <;> rw [e]
  rfl

lemma Route.latent_zero (r : Route V) (d : Finset V → ℝ) : r.latent d 0 = 0 := by
  simp [Route.latent_eq,Route.boundary]

namespace Track

lemma pivot (H : Track G d L M P r k) (R : Room G d) (hz : d {L,M} = 0)
    (hne : L ≠ M) (hw : P.Wide) (hk : 0 < k) : r.Pivot d k := by
  have D := R.toIsDim
  obtain ⟨hx, hx'⟩ := H.front_leaf D hk
  obtain ⟨hy, hy'⟩ := H.back_leaf D hk
  apply find_pivot R hz hne hk H.neat (r.boxes k) (noGrid (R.relRoom _))
    (hx.symm ▸ hw.ha) (hy.symm ▸ (hw.turned k).ha) (H.color_leaf D hw)
  unfold Route.back at hx'
  unfold Route.front at hy'
  unfold Route.boundary
  dcalc [hx,hy,hx',hy',D.dr {r.p k}
    (show r.colors k ∪ r.boxes k ⊆ insert (r.p 0) (r.colors k) ∪ r.boxes k by dsub),
    D.dr {r.p k} (show r.boxes k ⊆ r.colors k ∪ r.boxes k by dsub)]

lemma color_bound (H : Track G d L M P r k) (D : IsDim d) :
    d (r.colors k) ≤ k*P.z := by
  induction k with
  | zero => simp [D.empty]
  | succ k ih =>
    have hs := (H.step k (by omega)).dc
    rw [Profile.turn_z] at hs
    have hi := ih (H.take D (by omega))
    rw [Route.colors_add,Route.colors_one,Route.shift_c,Nat.add_zero,
      Nat.cast_add,Nat.cast_one]
    linarith only [D.sub (r.colors k) {r.c k},hi,hs]

private lemma zero_paid (D : IsDim d) (v u : V) (A : Finset V) (h : u ∈ A) :
    relD d (insert v A) {u} = 0 := D.rel_subset (singleton_subset_iff.mpr (mem_insert_of_mem h))

set_option maxHeartbeats 800000 in
lemma latent_bound (H : Track G d L M P r k) (R : Room G d) (hz : d {L,M} = 0)
    (hne : L ≠ M) (hw : P.Wide) (hk : 0 < k) :
    2 * r.latent d k ≤ k * (P.a + P.b) - P.a - (P.turn k).a := by
  have D := R.toIsDim
  induction k using Nat.strong_induction_on generalizing r L M P with
  | h k ih =>
    rcases H.pivot R hz hne hw hk with ⟨i,hi,hik,h⟩ | ⟨i,hik,h⟩
    · obtain ⟨j,rfl⟩ : ∃ j, k = i+j := ⟨k-i,by omega⟩
      have hL := ih i hik (H.take D hik.le) hz hne hw hi
      have hR := ih j (by omega) (H.drop D) (turned_zero hz i) (turned_ne hne i)
        (hw.turned i) (by omega)
      rw [Profile.width_sum,Profile.turn_turn] at hR
      rw [Nat.cast_add]
      linarith only [Route.point_pivot D h,hL,hR,(hw.turned i).ha]
    obtain ⟨j,rfl⟩ : ∃ j, k = i+1+j := ⟨k-(i+1),by omega⟩
    have S := H.step i hik
    let s := r.shift (i+1)
    have hL : 2 * (r.latent d i + relD d (insert (r.t i) (r.front i)) {r.p i}) ≤
        i * (P.a + P.b) - P.a + (P.turn i).a := by
      by_cases hi : i = 0
      · subst i
        rw [Route.latent_zero,zero_paid D _ _ (r.front 0) (mem_insert_self ..),Profile.turn_zero,Nat.cast_zero]
        linarith
      have hl := ih i hik (H.take D hik.le) hz hne hw (by omega)
      have hd : relD d (insert (r.t i) (r.front i)) {r.p i} ≤ (P.turn i).a := by
        dcalc [D.dr {r.p i} (show {r.t i} ⊆ insert (r.t i) (r.front i) by dsub),S.dtx,S.dt]
      linarith only [hl,hd]
    have hR : 2 * (s.latent d j + relD d (insert (r.t i) (s.back j)) {r.p (i+1)}) ≤
        j * (P.a + P.b) - (P.turn (i+1+j)).a + (P.turn (i+1)).a := by
      by_cases hj : j = 0
      · subst j
        have he : r.p (i+1) ∈ s.back 0 := mem_insert_self ..
        rw [Route.latent_zero,zero_paid D _ _ _ he,Nat.cast_zero,Nat.add_zero]
        linarith
      have hr := ih j (by omega) (H.drop D) (turned_zero hz (i+1)) (turned_ne hne (i+1))
        (hw.turned (i+1)) (by omega)
      rw [Profile.width_sum,Profile.turn_turn] at hr
      have hd : relD d (insert (r.t i) (s.back j)) {r.p (i+1)} ≤ (P.turn (i+1)).a := by
        rw [Profile.turn_succ]
        change _ ≤ (P.turn i).b
        dcalc [D.dr {r.p (i+1)} (show {r.t i} ⊆ insert (r.t i) (s.back j) by dsub),S.dty,S.dt]
      unfold s at *
      linarith only [hr,hd]
    have hs : (P.turn i).a + (P.turn (i+1)).a = P.a + P.b := by
      rw [Profile.turn_succ]; exact P.width_sum i
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
    have hh := Route.box_pivot D h
    dsimp only at hh
    unfold s at hR
    linarith only [hh,hL,hR,hs]

end Track

theorem step_density (R : Room G d) (hz : d {L,M} = 0) (hne : L ≠ M)
    (hw : P.Wide) (H : CellStep G d L M P x y t c) :
    P.gain ≤ P.z + (P.a + P.b)/2 := by
  by_contra! h
  let a := P.gain - (P.z + (P.a+P.b)/2)
  have ha : 0 < a := sub_pos.mpr h
  obtain ⟨k,hk⟩ := exists_nat_gt (max P.p P.q / a)
  have h₀ : 0 ≤ P.p := (R.nn {x}).trans_eq H.dx
  have hh := (div_lt_iff₀ ha).mp hk
  have hp : 0 < k := by
    exact_mod_cast lt_of_le_of_lt (div_nonneg (h₀.trans (le_max_left _ _)) ha.le) hk
  obtain ⟨r,Hr,_⟩ := grow_track R hz hw H k
  have e : d {r.p 0} + d {r.p k} ≤ 2 * max P.p P.q := by
    rw [Hr.start,Hr.finish]
    rcases P.turn_alt k with ee|ee <;> rw [ee] <;>
      (try simp only [Profile.flip]) <;> linarith only [le_max_left P.p P.q,le_max_right P.p P.q]
  have h₁ := Hr.latent_bound R hz hne hw hp
  rw [Route.latent_eq,Hr.rank,Route.boundary] at h₁
  unfold a at hh
  linarith only [h₁,e,hw.ha,(hw.turned k).ha,Hr.color_bound R.toIsDim,hh,
    R.add1 (r.p 0) (insert (r.p k) (r.colors k)), R.add1 (r.p k) (r.colors k)]

end EP713
