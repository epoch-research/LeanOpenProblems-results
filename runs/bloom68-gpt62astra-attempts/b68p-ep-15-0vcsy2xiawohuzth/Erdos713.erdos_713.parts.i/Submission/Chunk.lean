import Submission.SeqAPI

/-! # Local partner components and the path-weighted layout error

All components and codegrees are taken in the tested trim, **before** any bad
flags are deleted. Radius eight suffices: if the local ball has at most eight
vertices, the entire component is already visible at radius seven.
-/
namespace E713
open Finset SimpleGraph Capture
open scoped Classical
noncomputable section
namespace Chunk
variable {V : Type*} [Fintype V]

private lemma ball_step (Q : SimpleGraph V) (k : ℕ) (v : V) :
    ball Q k v ⊆ ball Q (k+1) v := Finset.subset_union_left

private lemma center_mem (Q : SimpleGraph V) (k : ℕ) (v : V) : v ∈ ball Q k v := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih => exact ball_step Q k v ih

/-- A ball that does not grow in one step is closed under every walk from its center. -/
private lemma mem_of_stable {Q : SimpleGraph V} {k : ℕ} {v w : V}
    (eq : ball Q k v = ball Q (k+1) v) (hr : Q.Reachable v w) : w ∈ ball Q k v := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact center_mem Q k v
  | tail _ edge ih =>
    rw [eq]
    exact mem_union_right _ (mem_biUnion.mpr ⟨_, ih, memN.mpr edge⟩)

/-- Either one of the first `k+1` steps stopped growing, or the final ball
has at least `k+2` vertices. In the former case even radius `k` suffices. -/
lemma mem_ball_of_small {Q : SimpleGraph V} {v w : V} (hr : Q.Reachable v w) (k : ℕ)
    (small : (ball Q (k+1) v).card ≤ k+1) : w ∈ ball Q k v := by
  induction k with
  | zero =>
    apply mem_of_stable (eq_of_subset_of_card_le (ball_step Q 0 v) ?_) hr
    simpa only [show ball Q 0 v = {v} from rfl, card_singleton] using small
  | succ k ih =>
    by_cases eq : ball Q (k+1) v = ball Q (k+1+1) v
    · exact mem_of_stable eq hr
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ball_step Q (k+1) v, eq⟩)
    exact ball_step Q k v (ih (by omega))

/-- The partner graph induced on `N G u`, with the other vertices isolated so
all balls and components use the original label type. -/
def localGraph (G P : SimpleGraph V) (u : V) : SimpleGraph V where
  Adj v w := P.Adj v w ∧ G.Adj u v ∧ G.Adj u w
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The full local component, not a component recomputed after deletion. -/
def component (G P : SimpleGraph V) (u v : V) : Finset V :=
  (N G u).filter ((localGraph G P u).Reachable v)

/-- The one-sided window whose size occurs in `badFlags G P 8`. -/
def window (G P : SimpleGraph V) (u v : V) : Finset V := N G u ∩ ball P 8 v

private lemma local_ball_subset (G P : SimpleGraph V) {u v : V} (huv : G.Adj u v) (k : ℕ) :
    ball (localGraph G P u) k v ⊆ N G u ∩ ball P k v := by
  induction k with
  | zero =>
    intro w hw
    obtain rfl : w = v := mem_singleton.mp hw
    exact mem_inter.mpr ⟨memN.mpr huv, mem_singleton_self _⟩
  | succ k ih =>
    intro w hw
    rcases mem_union.mp hw with old | next
    · obtain ⟨hu, hb⟩ := mem_inter.mp (ih old)
      exact mem_inter.mpr ⟨hu, ball_step P k v hb⟩
    · obtain ⟨z, hz, he⟩ := mem_biUnion.mp next
      have edge : (localGraph G P u).Adj z w := memN.mp he
      exact mem_inter.mpr ⟨memN.mpr edge.2.2, mem_union_right _
        (mem_biUnion.mpr ⟨z, (mem_inter.mp (ih hz)).2, memN.mpr edge.1⟩)⟩

/-- At an incidence whose ambient window is small the whole original component
fits inside radius seven. In particular no pieces of large components have to
be split off or separately paid for. -/
theorem component_subset_seven (G P : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (small : (window G P u v).card ≤ 8) : component G P u v ⊆ N G u ∩ ball P 7 v := by
  have bd := (card_le_card (local_ball_subset G P huv 8)).trans small
  intro w hw
  exact local_ball_subset G P huv 7 (mem_ball_of_small (mem_filter.mp hw).2 7 bd)

private lemma component_card_le (G P : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (small : (window G P u v).card ≤ 8) : (component G P u v).card ≤ (window G P u v).card := by
  apply card_le_card
  intro w hw
  obtain ⟨hu, hb⟩ := mem_inter.mp (component_subset_seven G P huv small hw)
  exact mem_inter.mpr ⟨hu, ball_step P 7 v hb⟩

theorem component_sum_le (G P : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (good : (window G P u v).card + (window G P v u).card ≤ 8) :
    (component G P u v).card + (component G P v u).card ≤ 8 :=
  (Nat.add_le_add (component_card_le G P huv (by omega))
    (component_card_le G P huv.symm (by omega))).trans good

/-- Keep exactly the edges that pass the (symmetric) radius-eight test. -/
def retained (G P : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (window G P u v).card + (window G P v u).card ≤ 8
  symm := ⟨fun _ _ h => ⟨h.1.symm, (Nat.add_comm ..) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma retained_le (G P : SimpleGraph V) : retained G P ≤ G := fun _ _ h => h.1

/-- Every lost unordered edge is the image of a bad oriented flag. -/
theorem retained_loss (G P : SimpleGraph V) :
    G.edgeFinset.card ≤ (retained G P).edgeFinset.card + (badFlags G P 8).card := by
  let edge (p : V × V) := s(p.1, p.2)
  have cover : G.edgeFinset ⊆ (retained G P).edgeFinset ∪ (badFlags G P 8).image edge := by
    intro e
    induction e using Sym2.ind with | h u v
    intro he
    have huv := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    by_cases good : (window G P u v).card + (window G P v u).card ≤ 8
    · exact mem_union_left _ (mem_edgeFinset.mpr ((retained G P).mem_edgeSet.mpr ⟨huv, good⟩))
    · exact mem_union_right _ (mem_image_of_mem edge (a := (u,v))
        (mem_filter.mpr ⟨mem_univ _, huv, lt_of_not_ge good⟩))
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

/-- Intersect each original component with the surviving neighbor set. Intersections
can shrink but never split a chunk into several labels. -/
def layout (G P : SimpleGraph V) : Layout (retained G P) where
  chunk u v := N (retained G P) u ∩ component G P u v
  sub := fun _ _ => inter_subset_left
  self := fun _ _ h => mem_inter.mpr ⟨memN.mpr h, mem_filter.mpr ⟨memN.mpr h.1, .rfl⟩⟩
  same := by
    intro u v w hw
    have hr := (mem_filter.mp (mem_inter.mp hw).2).2
    apply congrArg (fun C => N (retained G P) u ∩ C)
    ext y
    simp only [component, mem_filter]
    exact and_congr_right' ⟨fun h => hr.trans h, fun h => hr.symm.trans h⟩
  bound := fun _ _ h => (Nat.add_le_add (card_le_card inter_subset_right)
    (card_le_card inter_subset_right)).trans (component_sum_le G P h.1 h.2)

/-- A surviving witness outside the chunk of another one is distinct from it
and is not its partner, as the edge would connect them in the original neighborhood. -/
lemma separated (G P : SimpleGraph V) {u v w : V}
    (hv : (retained G P).Adj u v) (hw : (retained G P).Adj u w)
    (diff : w ∉ (layout G P).chunk u v) : v ≠ w ∧ ¬ P.Adj v w := by
  have nr : ¬ (localGraph G P u).Reachable v w := fun h =>
    diff (mem_inter.mpr ⟨memN.mpr hw, mem_filter.mpr ⟨memN.mpr hw.1, h⟩⟩)
  constructor
  · rintro rfl; exact nr .rfl
  · exact fun h => nr (show (localGraph G P u).Adj v w from ⟨h, hv.1, hw.1⟩).reachable

/-- Charge each exceptional *path* once. For each first endpoint there are at
most `K+1` diagonal/partner second endpoints and at most `M` middles for each.
Every other exceptional path is soft in the original trim. -/
theorem layoutErr_le_soft (G : SimpleGraph V) (t : ℝ) (K M : ℕ)
    (hP : ∀ u, (partners G t).degree u ≤ K) (deg : ∀ u, G.degree u ≤ M) :
    layoutErr (layout G (partners G t)) ≤ (softPaths G t).card + Fintype.card V * ((K+1)*M) := by
  let P := partners G t
  let ends (u : V) := insert u (N P u)
  let high (u : V) := (ends u ×ˢ N G u).image (fun xv => ((u,xv.1),xv.2))
  have high_bd (u : V) : (high u).card ≤ (K+1)*M := by
    have bd : (ends u).card ≤ K+1 := (card_insert_le ..).trans (Nat.add_le_add_right (hP u) 1)
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul bd (deg u)
  unfold layoutErr
  apply (card_le_card (t := softPaths G t ∪ univ.biUnion high) ?_).trans
  · exact (card_union_le ..).trans (Nat.add_le_add_left (by
      simpa only [card_univ] using card_biUnion_le_card_mul univ high _ (fun u _ => high_bd u)) _)
  rintro ⟨⟨u,x⟩,v⟩ hp
  obtain ⟨uv, xv, w, uw, xw, diff⟩ := (mem_filter.mp hp).2
  by_cases hx : x ∈ ends u
  · exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_univ _, mem_image_of_mem _ (a := (x,v))
      (mem_product.mpr ⟨hx, memN.mpr uv.1⟩)⟩)
  · have ux : u ≠ x := fun e => hx (mem_insert.mpr (Or.inl e.symm))
    have light : (cg G u x : ℝ) < t := lt_of_not_ge fun h =>
      hx (mem_insert_of_mem (memN.mpr (show P.Adj u x from ⟨ux, h⟩)))
    obtain ⟨vw, np⟩ := separated G P uv uw diff
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, w, ux, vw, uv.1.symm, xv.1.symm,
      uw.1.symm, xw.1.symm, light, lt_of_not_ge fun h => np ⟨vw, h⟩⟩)

end Chunk

/-- Choose the softness scale in the original trim, then bound the partner
degree at that scale. Only the radius-eight bad flags are deleted. -/
theorem layoutBound_of_ball_partner (hB : BallBound) (hP : PartnerBound) : LayoutBound := by
  intro D ε hD hε
  have he := half_pos hε
  obtain ⟨b, hb, Nc, capture⟩ := Capture.soft_capture D (ε/2) hD.le he
  obtain ⟨K, Np, partnerDeg⟩ := hP D b hD hb
  obtain ⟨Nb, flagCost⟩ := hB D ε K 8 hD hε
  let A := ((K+1 : ℕ) : ℝ)*D/(ε/2)
  refine ⟨max (max Nc Np) (max Nb ⌈A^2⌉₊), ?_⟩
  intro V _ G free size trim
  let n := Fintype.card V
  let s := Real.sqrt (n : ℝ)
  let t := b*s
  let P := partners G t
  have pdeg : ∀ u, P.degree u ≤ K := partnerDeg G free (by omega) trim
  refine ⟨Chunk.retained G P, Chunk.retained_le G P, Chunk.layout G P, ?_, ?_⟩
  · have loss : ec G ≤ ec (Chunk.retained G P) + ((badFlags G P 8).card : ℝ) := by
      exact_mod_cast Chunk.retained_loss G P
    exact loss.trans (add_le_add le_rfl (flagCost G P free (by omega) trim pdeg))
  · let M := ⌊D*s⌋₊
    have sn : 0 ≤ s := Real.sqrt_nonneg _
    have ss : s^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    have deg (u : V) : G.degree u ≤ M := Nat.le_floor (trim u)
    have mr : (M : ℝ) ≤ D*s := Nat.floor_le (mul_nonneg hD.le sn)
    have charge : (layoutErr (Chunk.layout G P) : ℝ) ≤ ((softPaths G t).card : ℝ) +
        (n : ℝ)*(((K+1 : ℕ) : ℝ)*(M : ℝ)) := by
      exact_mod_cast Chunk.layoutErr_le_soft G t K M pdeg deg
    have soft : ((softPaths G t).card : ℝ) < (ε/2)*(n : ℝ)^2 :=
      capture G b hb.le le_rfl (by omega) free (fun u => trim u)
    have big : ⌈A^2⌉₊ ≤ n := by change _ ≤ Fintype.card V; omega
    have room : A ≤ s := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr big))
    have scale : ((K+1 : ℕ) : ℝ)*D ≤ (ε/2)*s := by
      simpa only [mul_comm s] using (div_le_iff₀ he).mp room
    have high : (n : ℝ)*(((K+1 : ℕ) : ℝ)*(M : ℝ)) ≤ (ε/2)*(n : ℝ)^2 := calc
      _ ≤ (n : ℝ)*(((K+1 : ℕ) : ℝ)*(D*s)) := by gcongr
      _ = (((K+1 : ℕ) : ℝ)*D)*((n : ℝ)*s) := by ring
      _ ≤ ((ε/2)*s)*((n : ℝ)*s) := mul_le_mul_of_nonneg_right scale (mul_nonneg (by positivity) sn)
      _ = _ := by rw [← ss]; ring
    change _ ≤ ε*(n : ℝ)^2
    linarith only [charge, soft, high]

end
end E713
