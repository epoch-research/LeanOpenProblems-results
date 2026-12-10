import Submission.EG184.Defs
import Submission.EG184.RegionLayer

/-!
# Routing after vertex and edge deletions

Cuts are oriented from the smaller *surviving* shore. Per vertex of this shore
one loses at most `F.card + U.maxDegree` incidences. In the residual graph, a
ball of size at most half the region gains at least the residual expansion rate
in one step: all incidences across its cut end in the new layer.
-/

open SimpleGraph

namespace EG184

variable {V : Type*}

theorem mem_nb {G : SimpleGraph V} {x z : V} {S : Finset V} :
    z ∈ nb G x S ↔ z ∈ S ∧ G.Adj x z := by classical exact Finset.mem_filter

open Classical in
theorem nb_univ_card_le_maxDegree [Fintype V] (U : SimpleGraph V) (x : V) :
    (nb U x Finset.univ).card ≤ U.maxDegree := by
  classical
  simpa only [nb, ← U.neighborFinset_eq_filter, U.card_neighborFinset_eq_degree] using
    U.degree_le_maxDegree x

/-- Expansion of singletons gives minimum degree *within* the region. -/
theorem expOn_min_neighbors {G : SimpleGraph V} {S : Finset V} {h : ℝ}
    (he : ExpOn G S h) (hS : 2 ≤ S.card) {x : V} (hx : x ∈ S) :
    h ≤ ((nb G x S).card : ℝ) := by
  classical
  have hs : {x} ⊆ S := Finset.singleton_subset_iff.mpr hx
  have hc := Finset.card_sdiff_add_card_eq_card hs
  have hh := he {x} hs
  rw [Finset.card_singleton] at hh hc
  rw [min_eq_left (by omega), Nat.cast_one, mul_one, cut_singleton] at hh
  have hle := Finset.card_le_card (Finset.filter_subset_filter (G.Adj x)
    (Finset.sdiff_subset : S \ {x} ⊆ S))
  exact hh.trans (by exact_mod_cast hle)

open Classical in
/-- Uniform expansion remaining inside `S \ F` after also deleting all edges of `U`.
No disjointness or containment assumptions on the deleted objects are needed. -/
theorem expOn_delete [Fintype V] {G : SimpleGraph V} {S : Finset V} {h : ℝ}
    (he : ExpOn G S h) (F : Finset V) (U : SimpleGraph V) :
    ExpOn (G \ U) (S \ F) (h - (F.card + U.maxDegree : ℕ)) := by
  classical
  let T := S \ F
  have hTS : T ⊆ S := Finset.sdiff_subset
  have shore (a : Finset V) (ha : a ⊆ T) (hs : a.card ≤ (T \ a).card) :
      (h - (F.card + U.maxDegree : ℕ)) * a.card ≤ cut (G \ U) a (T \ a) := by
    have hbig : a.card ≤ (S \ a).card := hs.trans (Finset.card_le_card
      (fun _ hx ↦ Finset.mem_sdiff.mpr ⟨hTS (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩))
    have hold := he a (ha.trans hTS)
    rw [min_eq_left hbig] at hold
    have bound (x : V) : (nb G x (S \ a)).card ≤
        (nb (G \ U) x (T \ a)).card + (F.card + U.maxDegree) := by
      let C := nb (G \ U) x (T \ a)
      have hsub : nb G x (S \ a) ⊆ (C ∪ F) ∪ nb U x Finset.univ := by
        intro z hz
        obtain ⟨hzS, hxz⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzS, hza⟩ := Finset.mem_sdiff.mp hzS
        by_cases hf : z ∈ F
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hf)
        by_cases hu : U.Adj x z
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_nb.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzS,hf⟩,hza⟩, hxz, hu⟩))
      have h₁ := Finset.card_le_card hsub
      have h₂ := Finset.card_union_le (C ∪ F) (nb U x Finset.univ)
      have h₃ := Finset.card_union_le C F
      have h₄ := nb_univ_card_le_maxDegree U x
      change _ ≤ C.card + _
      omega
    have hloss : cut G a (S \ a) ≤ cut (G \ U) a (T \ a) + a.card * (F.card + U.maxDegree) := by
      simpa only [cut_eq_sum_nb, Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_add] using
        (Finset.sum_le_sum (s := a) (fun x _ ↦ bound x))
    have hloss' : (cut G a (S \ a) : ℝ) ≤ cut (G \ U) a (T \ a) + a.card * (F.card + U.maxDegree : ℕ) := by
      exact_mod_cast hloss
    linarith only [hold, hloss']
  intro a ha
  change (h - (F.card + U.maxDegree : ℕ)) * (min a.card (T \ a).card : ℕ) ≤ cut (G \ U) a (T \ a)
  by_cases hs : a.card ≤ (T \ a).card
  · rw [min_eq_left hs]; exact shore a ha hs
  · rw [min_eq_right (by omega)]
    have hswap := shore (T \ a) Finset.sdiff_subset (by rw [Finset.sdiff_sdiff_eq_self ha]; omega)
    rwa [Finset.sdiff_sdiff_eq_self ha, cut_comm] at hswap

namespace Expand

open Classical in
private noncomputable def ball (H : SimpleGraph V) (S : Finset V) (x : V) (i : ℕ) : Finset V :=
  S.filter fun z ↦ ∃ p : H.Walk z x, p.length ≤ i ∧ ∀ v ∈ p.support, v ∈ S

private theorem ball_subset (H : SimpleGraph V) (S : Finset V) (x : V) (i : ℕ) :
    ball H S x i ⊆ S := by classical exact Finset.filter_subset ..

private theorem ball_mono (H : SimpleGraph V) (S : Finset V) (x : V) {i j : ℕ} (h : i ≤ j) :
    ball H S x i ⊆ ball H S x j := by
  classical
  intro z hz
  obtain ⟨hzS,p,hp,hs⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hzS,p,hp.trans h,hs⟩

private theorem mem_ball_self (H : SimpleGraph V) {S : Finset V} {x : V} (hx : x ∈ S) (i : ℕ) :
    x ∈ ball H S x i := by
  classical
  exact Finset.mem_filter.mpr ⟨hx,.nil,Nat.zero_le _,by simpa using hx⟩

private theorem mem_ball_step {H : SimpleGraph V} {S : Finset V} {x v z : V} {i : ℕ}
    (hv : v ∈ ball H S x i) (hz : z ∈ S) (h : H.Adj z v) : z ∈ ball H S x (i+1) := by
  classical
  obtain ⟨_,p,hp,hs⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hz,.cons h p,Nat.succ_le_succ hp,by simpa [Walk.support_cons] using And.intro hz hs⟩

private theorem ball_majority {H : SimpleGraph V} {S : Finset V} {h : ℝ} (he : ExpOn H S h)
    {t : ℕ} (ht : (S.card : ℝ) ≤ h*t) {x : V} (hx : x ∈ S) : S.card < 2 * (ball H S x t).card := by
  classical
  let A := ball H S x
  have hsub (i) : A i ⊆ S := ball_subset H S x i
  have hmono {i j : ℕ} (hij : i ≤ j) : A i ⊆ A j := ball_mono H S x hij
  by_contra! hsmall
  change 2 * (A t).card ≤ S.card at hsmall
  have step (i : ℕ) (hi : i ≤ t) : (A i).card + h ≤ ((A (i+1)).card : ℝ) := by
    have hc := Finset.card_sdiff_add_card_eq_card (hsub i)
    have hi' := Finset.card_le_card (hmono hi)
    have hcut := he (A i) (hsub i)
    rw [min_eq_left (by omega)] at hcut
    have hle : cut H (A i) (S \ A i) ≤ (A i).card * (A (i+1) \ A i).card := by
      rw [cut_eq_sum_nb, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro v hv
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hz',hvz⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzS,hzA⟩ := Finset.mem_sdiff.mp hz'
      exact Finset.mem_sdiff.mpr ⟨mem_ball_step hv hzS hvz.symm,hzA⟩
    have hpos : (0:ℝ) < (A i).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨x, mem_ball_self H hx i⟩
    have hg : h ≤ ((A (i+1) \ A i).card : ℝ) := by
      apply (mul_le_mul_iff_right₀ hpos).mp
      rw [mul_comm h] at hcut
      exact hcut.trans (by exact_mod_cast hle)
    have hadd : ((A (i+1) \ A i).card : ℝ) + (A i).card = (A (i+1)).card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (hmono (Nat.le_succ i))
    linarith only [hg,hadd]
  have grow (i : ℕ) (hi : i ≤ t) : 1 + h*i ≤ ((A i).card : ℝ) := by
    induction i with
    | zero => simpa using (show (1:ℝ) ≤ (A 0).card by
        exact_mod_cast Finset.one_le_card.mpr ⟨x,mem_ball_self H hx 0⟩)
    | succ i ih =>
      have hit : i ≤ t := by omega
      rw [Nat.cast_succ, mul_add, mul_one]
      linarith only [step i hit, ih hit]
  have hc : ((A t).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card (hsub t)
  linarith only [hc, grow t le_rfl, ht]

/-- Two balls that each contain more than half the region intersect. The walk
stays in `S`; the ambient type need not be finite for this lemma. -/
theorem expOn_short_walk {H : SimpleGraph V} {S : Finset V} {h : ℝ} (he : ExpOn H S h)
    {t : ℕ} (ht : (S.card : ℝ) ≤ h*t) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ p : H.Walk x y, p.length ≤ 2*t ∧ ∀ z ∈ p.support, z ∈ S := by
  classical
  let A := ball H S x t
  let B := ball H S y t
  have hx' : S.card < 2*A.card := ball_majority he ht hx
  have hy' : S.card < 2*B.card := ball_majority he ht hy
  have hu := Finset.card_le_card (Finset.union_subset (ball_subset H S x t) (ball_subset H S y t))
  change (A ∪ B).card ≤ S.card at hu
  have hi := Finset.card_union_add_card_inter A B
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ B).card)
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hz
  obtain ⟨_,p,hp,hps⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,q,hq,hqs⟩ := Finset.mem_filter.mp hb
  refine ⟨p.reverse.append q,by simp; omega,?_⟩
  intro v hv
  rcases (Walk.mem_support_append_iff _ _).mp hv with hv | hv
  · exact hps _ (by simpa using hv)
  · exact hqs _ hv

open Classical in
/-- Simplify a walk in the unused graph and return it as an ambient walk. -/
theorem path_of_unused_walk {G U : SimpleGraph V} {S : Finset V} {x y : V}
    (w : (G \ U).Walk x y) {m : ℕ} (hm : w.length ≤ m) (hs : ∀ z ∈ w.support, z ∈ S) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ m ∧ (∀ z ∈ p.support, z ∈ S) ∧
      ∀ e ∈ p.edges, e ∉ U.edgeSet := by
  classical
  let q := w.bypass
  have hle : G \ U ≤ G := sdiff_le
  refine ⟨q.mapLe hle,w.bypass_isPath.mapLe hle,?_,?_,?_⟩
  · rw [Walk.length_mapLe]; exact w.length_bypass_le_length.trans hm
  · rw [Walk.support_mapLe_eq_support]; exact fun z hz ↦ hs z (w.support_bypass_subset_support hz)
  · rw [Walk.edges_mapLe_eq_edges]
    intro e he
    have h := q.edges_subset_edgeSet he
    rw [edgeSet_sdiff] at h
    exact h.2

open Classical in
private theorem bulk_at_radius [Fintype V] {G : SimpleGraph V} {S : Finset V} {R : ℝ} (hR : 0 < R)
    (he : ExpOn G S ((Fintype.card V : ℝ)/R^2)) (F : Finset V) (U : SimpleGraph V)
    (hbudget : (F.card + U.maxDegree : ℕ) ≤ (Fintype.card V : ℝ)/(2*R^2))
    {t : ℕ} (ht : 2*R^2 ≤ (t : ℝ)) {x y : V} (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ 2*t ∧ (∀ z ∈ p.support, z ∈ S \ F) ∧
      ∀ e ∈ p.edges, e ∉ U.edgeSet := by
  classical
  let n : ℝ := Fintype.card V
  let h := n/(2*R^2)
  have hsplit : n/R^2 = h+h := by dsimp [h]; field_simp; ring
  have he' : ExpOn (G \ U) (S \ F) h := (expOn_delete he F U).mono_rate (by
    change h ≤ n/R^2 - _
    rw [hsplit]; change _ ≤ h at hbudget; linarith only [hbudget])
  have hsize : ((S \ F).card : ℝ) ≤ h*t := calc
    _ ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_univ (S \ F)
    _ = h * (2*R^2) := (div_mul_cancel₀ n (by positivity)).symm
    _ ≤ h*t := mul_le_mul_of_nonneg_left ht (by dsimp [h,n]; positivity)
  obtain ⟨w,hw,hs⟩ := expOn_short_walk he' hsize hx hy
  exact path_of_unused_walk w hw hs

end Expand

open Classical in
/-- Bulk routing, with natural scale `R` as in `exists_region`. -/
theorem bulk_route [Fintype V] {G : SimpleGraph V} {S : Finset V} {R : ℕ} (hR : 100 ≤ R)
    (he : ExpOn G S ((Fintype.card V : ℝ)/(R:ℝ)^2)) (F : Finset V) (U : SimpleGraph V)
    (hbudget : (F.card + U.maxDegree : ℕ) ≤ (Fintype.card V : ℝ)/(2*(R:ℝ)^2))
    {x y : V} (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ 4*R^2 ∧ (∀ z ∈ p.support, z ∈ S \ F) ∧
      ∀ e ∈ p.edges, e ∉ U.edgeSet := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  obtain ⟨p,hp,hl,hs,hu⟩ := Expand.bulk_at_radius hR0 he F U hbudget
    (t := 2*R^2) (by push_cast; rfl) hx hy
  exact ⟨p,hp,hl.trans_eq (by ring),hs,hu⟩

open Classical in
/-- Real-scale variant; rounding the ball radius costs at most two edges. -/
theorem bulk_route_real [Fintype V] {G : SimpleGraph V} {S : Finset V} {R : ℝ} (hR : 100 ≤ R)
    (he : ExpOn G S ((Fintype.card V : ℝ)/R^2)) (F : Finset V) (U : SimpleGraph V)
    (hbudget : (F.card + U.maxDegree : ℕ) ≤ (Fintype.card V : ℝ)/(2*R^2))
    {x y : V} (hx : x ∈ S \ F) (hy : y ∈ S \ F) :
    ∃ p : G.Walk x y, p.IsPath ∧ (p.length : ℝ) ≤ 6*R^2 ∧ (∀ z ∈ p.support, z ∈ S \ F) ∧
      ∀ e ∈ p.edges, e ∉ U.edgeSet := by
  obtain ⟨p,hp,hl,hs,hu⟩ := Expand.bulk_at_radius (by linarith : 0 < R) he F U hbudget
    (Nat.le_ceil (2*R^2)) hx hy
  refine ⟨p,hp,?_,hs,hu⟩
  have hl' : (p.length : ℝ) ≤ 2*(⌈2*R^2⌉₊ : ℕ) := by exact_mod_cast hl
  nlinarith only [hl', Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*R^2), hR, sq_nonneg (R-1)]

end EG184
