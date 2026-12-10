import Submission.EG.Defs

/-! # Layers for a single strong expander

At the root we omit the *other endpoint* from the initial neighborhood. This
lets the descent work even when the edge joining the two endpoints was spent.
Below half order a layer gains `h/2` vertices per step. Above half order a
step removes a fraction `c ≤ h/(2*n)` of the complement. In particular the
depth costs only `O((n/h) log n)`, while every backward set costs `Ω(h²/n)`.
-/
namespace EG.Reservoir
noncomputable section
open Real

/-- The vertices first entering at the next step. -/
def fresh (E : Edges) (S X : VSet) (a : ℝ) : VSet := by
  classical exact (S \ X).filter fun v => a ≤ ((nbr E v X).card : ℝ)

theorem mem_fresh {E S X a v} : v ∈ fresh E S X a ↔ v ∈ S \ X ∧ a ≤ ((nbr E v X).card : ℝ) := by
  classical exact Finset.mem_filter

/-- Layers about `r`, omitting `o` from the direct neighbors at time zero. -/
def layer (E : Edges) (S : VSet) (r o : ℕ) (a : ℝ) : ℕ → VSet
  | 0 => insert r ((nbr E r S).erase o)
  | j+1 => let X := layer E S r o a j; X ∪ fresh E S X a

variable {E : Edges} {S X : VSet} {r o : ℕ} {a h c : ℝ}

theorem layer_step (j : ℕ) : layer E S r o a j ⊆ layer E S r o a (j+1) := Finset.subset_union_left

theorem layer_mono : Monotone (layer E S r o a) := monotone_nat_of_le_succ layer_step

theorem layer_sub (hr : r ∈ S) (j : ℕ) : layer E S r o a j ⊆ S := by
  induction j with
  | zero => exact Finset.insert_subset hr ((Finset.erase_subset ..).trans (Finset.filter_subset ..))
  | succ j ih => exact Finset.union_subset ih (fun _ hv => (Finset.mem_sdiff.mp (mem_fresh.mp hv).1).1)

theorem min_degree (he : Expands E S h) (hn : 2 ≤ S.card) (hr : r ∈ S) :
    h ≤ ((nbr E r S).card : ℝ) := by
  have hsub := Finset.singleton_subset_iff.mpr hr
  have hcut := he {r} hsub
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  simp only [Finset.card_singleton] at hc hcut
  have hx : 1 ≤ (S \ {r}).card := by omega
  rw [min_eq_left hx, Nat.cast_one, mul_one, cross, Finset.sum_singleton] at hcut
  exact hcut.trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset :
    nbr E r (S \ {r}) ⊆ nbr E r S))

private theorem layer_lower (he : Expands E S h) (hh : 2 ≤ h) (hn : 2 ≤ S.card) (hr : r ∈ S) (j : ℕ) :
    h/2 ≤ ((layer E S r o a j).card : ℝ) := by
  have h1 := min_degree he hn hr
  have h2 : (nbr E r S).card ≤ ((nbr E r S).erase o).card + 1 := by
    by_cases ho : o ∈ nbr E r S
    · rw [Finset.card_erase_add_one ho]
    · simp [Finset.erase_eq_of_notMem ho]
  have h3 := Finset.card_le_card ((Finset.subset_insert r ((nbr E r S).erase o)).trans
    (layer_mono (E := E) (a := a) (Nat.zero_le j)))
  have h2' : ((nbr E r S).card : ℝ) ≤ ((nbr E r S).erase o).card + 1 := by exact_mod_cast h2
  have h3' : (((nbr E r S).erase o).card : ℝ) ≤ (layer E S r o a j).card := by exact_mod_cast h3
  linarith

private theorem cross_comm (E : Edges) (A B : VSet) : cross E A B = cross E B A := by
  have f (X Y : VSet) : cross E X Y = ∑ x ∈ X, ∑ y ∈ Y, if s(x,y) ∈ E then 1 else 0 := by
    simp [cross, nbr]
  rw [f, Finset.sum_comm, f]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [Sym2.eq_swap (a := x) (b := y)]

/-- Split the cut according to which vertices enter the next layer. -/
private theorem cut_upper (E : Edges) (S X : VSet) {a : ℝ} (ha : 0 ≤ a) :
    (cross E X (S \ X) : ℝ) ≤ (X.card : ℝ) * (fresh E S X a).card + a * (S \ X).card := by
  classical
  rw [cross_comm, cross, Nat.cast_sum]
  let Y := S \ X
  let G := fresh E S X a
  have hG : G ⊆ Y := Finset.filter_subset ..
  calc
    _ ≤ ∑ v ∈ Y, ((if v ∈ G then (X.card : ℝ) else 0) + a) := by
      apply Finset.sum_le_sum
      intro v hv
      split_ifs with hg
      · have hh : ((nbr E v X).card : ℝ) ≤ X.card := by exact_mod_cast Finset.card_filter_le ..
        linarith
      · have hh : ¬a ≤ ((nbr E v X).card : ℝ) := fun h => hg (mem_fresh.mpr ⟨hv, h⟩)
        linarith
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hG, mul_comm, G, Y]

private theorem card_step (E : Edges) (S X : VSet) (a : ℝ) :
    (X ∪ fresh E S X a).card = X.card + (fresh E S X a).card := by
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun _ hx hg => (Finset.mem_sdiff.mp (mem_fresh.mp hg).1).2 hx

private theorem gain_small (he : Expands E S h) (hx : X ⊆ S) (hh : 0 < h) (ha : 0 ≤ a)
    (haN : 4*a*S.card ≤ h^2) (hX : h/2 ≤ (X.card : ℝ)) (hside : X.card ≤ (S \ X).card) :
    h/2 ≤ ((fresh E S X a).card : ℝ) := by
  have hc := he X hx
  rw [min_eq_left hside] at hc
  have hu := hc.trans (cut_upper E S X ha)
  have hY : ((S \ X).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hpos : 0 < (X.card : ℝ) := by linarith
  apply (le_of_mul_le_mul_left (a := (X.card : ℝ)) _ hpos)
  nlinarith only [hu, haN, mul_le_mul_of_nonneg_left hY ha, mul_le_mul_of_nonneg_left hX hh.le]

private theorem shrink_large (he : Expands E S h) (hx : X ⊆ S) (ha : 0 ≤ a) (hah : 2*a ≤ h)
    (hc : 2*(S.card : ℝ)*c ≤ h) (hn : 0 < S.card) (hside : (S \ X).card ≤ X.card) :
    ((S \ (X ∪ fresh E S X a)).card : ℝ) ≤ (1-c) * (S \ X).card := by
  let G := fresh E S X a
  have hcut := he X hx
  rw [min_eq_right hside] at hcut
  have hu := hcut.trans (cut_upper E S X ha)
  have hX : (X.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hx
  have hgain : c * (S \ X).card ≤ (G.card : ℝ) := by
    apply (le_of_mul_le_mul_left (a := (S.card : ℝ)) _ (by exact_mod_cast hn))
    nlinarith only [hu, mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg (α := ℝ) G.card),
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (S \ X).card),
      mul_le_mul_of_nonneg_right hah (Nat.cast_nonneg (α := ℝ) (S \ X).card)]
  have hG : G ⊆ S := fun _ hg => (Finset.mem_sdiff.mp (mem_fresh.mp hg).1).1
  have h1 := Finset.card_sdiff_add_card_eq_card hx
  have h2 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hx hG)
  rw [card_step] at h2
  change (S \ (X ∪ G)).card + (X.card + G.card) = S.card at h2
  have hid : (S \ (X ∪ G)).card + G.card = (S \ X).card := by omega
  have hid' : ((S \ (X ∪ G)).card : ℝ) + G.card = (S \ X).card := by exact_mod_cast hid
  linarith only [hid', hgain]

/-- Integer exhaustion after exponential decay. Also used for deterministic
set cover. No probability spaces are needed. -/
theorem decay_lt_one {c N : ℝ} {k : ℕ} (hc : c ≤ 1) (hN : 0 < N)
    (hk : log N < c*k) : (1-c)^k * N < 1 := by
  have hbase : 1-c ≤ exp (-c) := by linarith only [add_one_le_exp (-c)]
  calc (1-c)^k * N ≤ (exp (-c))^k * N := by gcongr
       _ = exp (-(c*k) + log N) := by rw [exp_add, exp_log hN, ← exp_nat_mul, show (k : ℝ)*(-c) = -(c*k) by ring]
       _ < 1 := by rw [exp_lt_one_iff]; linarith

/-- All vertices have entered by time `k+k`. The numerical hypotheses are
independent of the two endpoints and the choice of any reservoir. -/
theorem layer_covers (he : Expands E S h) (hn : 2 ≤ S.card) (hh : 2 ≤ h)
    (ha : 0 ≤ a) (haN : 4*a*S.card ≤ h^2) (hah : 2*a ≤ h) (hc : c ≤ 1)
    (hcn : 2*(S.card : ℝ)*c ≤ h) {k : ℕ} (hk : 2*(S.card : ℝ) ≤ k*h)
    (hlog : log (S.card : ℝ) < c*k) (hr : r ∈ S) (o : ℕ) : layer E S r o a (k+k) = S := by
  let X := layer E S r o a
  have hsub (j) : X j ⊆ S := layer_sub hr j
  have hlarge : (S \ X k).card ≤ (X k).card := by
    by_contra! hsmall
    have step (j) (hj : j ≤ k) : h/2 ≤ ((fresh E S (X j) a).card : ℝ) := by
      have hjk : X j ⊆ X k := layer_mono hj
      apply gain_small he (hsub j) (by linarith) ha haN (layer_lower he hh hn hr j)
      exact (Finset.card_le_card hjk).trans (hsmall.le.trans
        (Finset.card_le_card (Finset.sdiff_subset_sdiff_right S hjk)))
    have growth (j) (hj : j ≤ k) : (j : ℝ)*(h/2) ≤ (X j).card := by
      induction j with
      | zero => simp
      | succ j ih =>
        change _ ≤ ((X j ∪ fresh E S (X j) a).card : ℝ)
        rw [card_step]; push_cast
        linarith only [ih (by omega), step j (by omega)]
    have ht := growth k le_rfl
    have hY : ((S \ X k).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    exact (not_lt_of_ge (show ((S \ X k).card : ℝ) ≤ (X k).card by linarith)) (by exact_mod_cast hsmall)
  have contraction (j) : ((S \ X (k+j)).card : ℝ) ≤ (1-c)^j * S.card := by
    induction j with
    | zero => simpa using (show ((S \ X k).card : ℝ) ≤ S.card by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
    | succ j ih =>
      have hjk : X k ⊆ X (k+j) := layer_mono (Nat.le_add_right ..)
      have hs := shrink_large he (hsub (k+j)) ha hah hcn (by omega)
        ((Finset.card_le_card (Finset.sdiff_subset_sdiff_right S hjk)).trans (hlarge.trans (Finset.card_le_card hjk)))
      exact hs.trans ((mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1-c)).trans_eq (by rw [pow_succ]; ring))
  have hz := (contraction k).trans_lt (decay_lt_one hc (by exact_mod_cast (show 0 < S.card by omega)) hlog)
  have hz' : (S \ X (k+k)).card < 1 := by exact_mod_cast hz
  change X (k+k) = S
  exact Finset.Subset.antisymm (hsub _) (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega)))

end
end EG.Reservoir
