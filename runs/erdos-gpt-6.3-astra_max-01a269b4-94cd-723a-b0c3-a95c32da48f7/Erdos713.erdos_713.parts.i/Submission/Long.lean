import Submission.Peel

/-!
# Long balanced tracks

A long track satisfying the excess bounds has a full-rank boundary. A pivot
strictly inside it would already cost more than the entire excess. For the
two outside boxes, freeness over each endpoint and over the colors
separately suffices to make the route live.
-/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}
    {P : Profile} {r : Route V} {k : ℕ} {w : ℝ}

private lemma full_boundary (H : Track G d L M P r k) (D : IsDim d) (B : Balanced P w)
    (he : 1 ≤ r.excess d k) :
    d (r.boundary k) = d {r.p 0} + d {r.p k} + d (r.colors k) := by
  have hc := H.color_bound D
  rw [B.z,mul_one] at hc
  rw [Route.excess,Route.boundary] at he
  rw [Route.boundary]
  linarith only [he,hc,H.point_one B (Nat.zero_le k),H.point_one B le_rfl,
    D.add1 (r.p 0) (insert (r.p k) (r.colors k)),D.add1 (r.p k) (r.colors k)]

private lemma interior_pos (H : Track G d L M P r k) (R : Room G d) (hz : d {L,M} = 0)
    (hne : L ≠ M) (B : Balanced P w) (hk : 4 < k*w)
    (hs : ∀ i n, i+n ≤ k → min (n*w) 1 ≤ (r.shift i).excess d n) :
    (∀ i, 0 < i → i < k → 0 < relD d (r.boundary k) {r.p i}) ∧
    (∀ i, 0 < i → i+1 < k → 0 < relD d (r.boundary k) {r.t i}) := by
  have D := R.toIsDim
  -- Nonempty sides, omitting at most one step, cost more than one in total.
  have large (i m j : ℕ) (hi : 0 < i) (hj : 0 < j) (hil : i ≤ k)
      (hjr : m+j ≤ k) (hlen : k ≤ i+1+j) :
      r.excess d k < r.excess d i + (r.shift m).excess d j := by
    have hl := hs 0 i (by omega)
    rw [Route.shift_zero] at hl
    refine (H.excess_le D B).trans_lt (lt_of_lt_of_le ?_ (add_le_add hl (hs m j hjr)))
    have hlen' : (k : ℝ) ≤ (i : ℝ) + 1 + j := by exact_mod_cast hlen
    have hx : 0 < i*w := mul_pos (by exact_mod_cast hi) B.pos
    have hy : 0 < j*w := mul_pos (by exact_mod_cast hj) B.pos
    rw [min_def,min_def]
    split_ifs <;> linarith only [hk,B.small,mul_le_mul_of_nonneg_right hlen' B.pos.le,hx,hy]
  constructor
  · intro i hi hil
    obtain ⟨j,rfl⟩ : ∃ j, k = i+j := ⟨k-i,by omega⟩
    have h := large i i j hi (by omega) hil.le le_rfl (by omega)
    exact lt_of_le_of_ne ((D.rel _).nn _) fun e => h.not_ge (H.point_excess D B e.symm)
  · intro i hi hil
    obtain ⟨j,rfl⟩ : ∃ j, k = i+1+j := ⟨k-(i+1),by omega⟩
    have h := large i (i+1) j hi (by omega) (by omega) le_rfl le_rfl
    refine lt_of_le_of_ne ((D.rel _).nn _) ?_
    intro e
    rcases H.box_excess R hz hne B e.symm with h' | ⟨h',_⟩ | ⟨h',_⟩
    · linarith only [h,h',B.pos]
    · omega
    · omega

private lemma free_below {v : V} {A E : Finset V} (D : IsDim d)
    (h : 0 < relD d E {v}) (ha : A ⊆ E) : d A < d (insert v A) := by
  simpa only [relD,singleton_union,sub_pos] using h.trans_le (D.more ha _)

private lemma box_ends (H : Track G d L M P r k) (D : IsDim d) (B : Balanced P w)
    {i : ℕ} (hi : i < k) :
    d {r.p 0} < d {r.t i,r.p 0} ∧ d {r.p k} < d {r.t i,r.p k} := by
  obtain ⟨j,rfl⟩ : ∃ j, k = i+1+j := ⟨k-(i+1),by omega⟩
  obtain ⟨hx,hy⟩ := H.box_rel D B
  have h := sub_pos.mpr B.small
  exact ⟨free_below D (h.trans_eq hx.symm) (singleton_subset_iff.mpr (r.source_mem i)),
    free_below D (h.trans_eq hy.symm) (singleton_subset_iff.mpr ((r.shift (i+1)).end_mem j))⟩

-- An endpoint has rank one over the colors but rank less than one over
-- its adjacent box, so that box cannot be forced by the colors.
private lemma box_color {p t : V} {C : Finset V} (D : IsDim d)
    (hp : 1 ≤ relD d C {p}) (h : d {p,t} < d {t} + 1) : d C < d (insert t C) := by
  dcalc [hp,h,D.cond_le (A:=C) (X:={p,t}) (mem_insert_self ..),
    D.dr {p} (show {t} ⊆ insert t C by dsub)]

theorem no_long (H : Track G d L M P r k) (R : Room G d) (hz : d {L,M} = 0)
    (hne : L ≠ M) (B : Balanced P w) (hk : 4 < k*w)
    (hs : ∀ i n, i+n ≤ k → min (n*w) 1 ≤ (r.shift i).excess d n) : False := by
  have D := R.toIsDim
  have kpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  have he := hs 0 k (by omega)
  rw [Route.shift_zero,min_eq_right (show 1 ≤ k*w by linarith only [hk])] at he
  refine noGrid R L M hne hz k kpos r H.neat ?_ (full_boundary H D B he)
  obtain ⟨hp,ht⟩ := interior_pos H R hz hne B hk hs
  have h₀ := he.trans (H.side_excess D B).2
  have h₁ := he.trans (H.side_excess D B).1
  have free (v : V) (hv : v ∈ r.body k) :
      d (r.colors k) < d (insert v (r.colors k)) ∧
      (v ≠ r.p 0 → d {r.p 0} < d {v,r.p 0}) ∧
      (v ≠ r.p k → d {r.p k} < d {v,r.p k}) := by
    rcases Route.mem_body.mp hv with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · by_cases e : i = 0
      · subst i
        have h := zero_lt_one.trans_le h₀
        exact ⟨free_below D h (subset_insert ..),fun e => (e rfl).elim,
          fun _ => free_below D h (by unfold Route.back; dsub)⟩
      by_cases e' : i = k
      · subst i
        have h := zero_lt_one.trans_le h₁
        exact ⟨free_below D h (subset_insert ..),
          fun _ => free_below D h (by unfold Route.front; dsub),fun e => (e rfl).elim⟩
      have h := hp i (by omega) (by omega)
      exact ⟨free_below D h (by unfold Route.boundary; dsub),
        fun _ => free_below D h (by unfold Route.boundary; dsub),
        fun _ => free_below D h (by unfold Route.boundary; dsub)⟩
    · obtain ⟨hx,hy⟩ := box_ends H D B hi
      refine ⟨?_,fun _ => hx,fun _ => hy⟩
      have S := H.step i hi
      by_cases e : i = 0
      · subst i
        apply box_color D (h₀.trans (D.more (subset_insert ..) _))
        rw [S.dtx,S.dt,(B.turn 0).a]
        linarith only [B.small]
      by_cases e' : i+1 = k
      · apply box_color D (h₁.trans (D.more (subset_insert ..) _))
        rw [← e',S.dty,S.dt,(B.turn i).b]
        linarith only [B.small]
      exact free_below D (ht i (by omega) (by omega)) (by unfold Route.boundary; dsub)
  refine ⟨?_,fun v hv => (free v hv).1,fun v hv => (free v hv).2.1,fun v hv => (free v hv).2.2⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Route.mem_colors.mp hv
  rw [H.color_one B hi]
  exact zero_lt_one

end EP713
