import Submission.BandGoals
import Submission.IncBound

/-!
# Band budgets

The fifth-power hub sum pays both for the repeated far targets and for the
one-sided incidence bound on unused reservations.
-/
namespace EG.Bands
open Finset
universe u

private theorem dyadic_le_D (i : ℕ) : 2 ^ (i + 1) ≤ D i := calc
  _ ≤ 2 ^ (2 ^ i) := Nat.pow_le_pow_right (by decide) i.lt_two_pow_self
  _ ≤ t i := Nat.pow_le_pow_left (by decide : 2 ≤ 1024) _
  _ ≤ D i := Nat.le_self_pow (by decide : (16 : ℕ) ≠ 0) _

private theorem D_pos (i : ℕ) : 0 < D i :=
  (Nat.two_pow_pos _).trans_le (dyadic_le_D i)

/-- Sum dyadic allowances without dividing or rounding the budget. Doubling
all terms of the tail makes it a sequence with the original allowance. -/
private theorem sum_dyadic {m N : ℕ} (a : Fin m → ℕ)
    (h : ∀ i, a i * 2 ^ (i.val + 1) ≤ N) : ∑ i, a i ≤ N := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : a 0 * 2 ≤ N := by simpa using h 0
    have ht : ∑ i : Fin m, 2 * a i.succ ≤ N := by
      apply ih
      intro i
      calc
        2 * a i.succ * 2 ^ (i.val + 1) = a i.succ * 2 ^ (i.succ.val + 1) := by
          rw [Fin.val_succ, pow_succ 2 (i.val + 1)]; ac_rfl
        _ ≤ N := h i.succ
    rw [← mul_sum] at ht
    rw [Fin.sum_univ_succ]
    omega

variable {V : Type u} [DecidableEq V] [Fintype V] {E : Ed V} {m : ℕ}

private theorem sum_owners (b : Setup E m) : ∑ i, (b.W i).card ≤ Fintype.card V := by
  rw [← card_biUnion (fun _ _ _ _ hij => b.disjW hij)]
  exact card_le_univ _

private theorem sum_hubs (b : Setup E m) : ∑ i : Fin m, D i ^ 5 * (b.H i).card ≤ 2 * Fintype.card V := by
  apply sum_dyadic
  intro i
  calc
    D i ^ 5 * (b.H i).card * 2 ^ (i.val + 1) ≤ D i ^ 5 * (b.H i).card * D i :=
      Nat.mul_le_mul_left _ (dyadic_le_D i)
    _ = (b.H i).card * D i ^ 6 := by ring
    _ ≤ (b.H i).card * D i ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (D_pos i) (by decide))
    _ ≤ _ := b.smallH i

private theorem far_weight {i j : ℕ} (h : i + 7 ≤ j) : K i ^ 8 ≤ D j ^ 4 := calc
  K i ^ 8 = D (i + 7) ^ 4 := by
    have step : t (i + 7) = t i ^ (2 ^ 7) := by simp only [t, pow_add, pow_mul]
    simp only [K, D, step, ← pow_mul]
    exact congrArg (fun n : ℕ => t i ^ n) (by decide : 1024 * 8 = (2 ^ 7 * 16) * 4)
  _ ≤ D j ^ 4 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 1024)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)) _) _

/-- There are at most `j+1 ≤ D j` earlier bands. This crude count spends one
of the spare powers of `D j` and avoids a second geometric-series estimate. -/
private theorem earlier_weights (j : Fin m) :
    ∑ i ∈ univ.filter (fun i : Fin m => i.val + 7 ≤ j.val), K i ^ 8 ≤ D j ^ 5 := by
  let I := univ.filter (fun i : Fin m => i.val + 7 ≤ j.val)
  have hcard : I.card ≤ j.val + 1 := by
    rw [← card_range (j.val + 1)]
    apply card_le_card_of_injOn Fin.val
    · intro i hi
      have hij : i.val + 7 ≤ j.val := (mem_filter.mp hi).2
      exact mem_range.mpr (by omega)
    · exact fun _ _ _ _ he => Fin.ext he
  have hD : I.card ≤ D j := hcard.trans ((j.val + 1).lt_two_pow_self.le.trans (dyadic_le_D j))
  calc
    (∑ i ∈ I, K i ^ 8) ≤ I.card * D j ^ 4 :=
      I.sum_le_card_nsmul _ _ fun _ hi => far_weight (mem_filter.mp hi).2
    _ ≤ D j * D j ^ 4 := Nat.mul_le_mul_right _ hD
    _ = _ := by ring

private theorem sum_far_hubs (b : Setup E m) :
    ∑ i : Fin m, K i ^ 8 * (farH b.H i).card ≤ 2 * Fintype.card V := by
  let later (i : Fin m) := univ.filter (fun j : Fin m => i.val + 7 ≤ j.val)
  let earlier (j : Fin m) := univ.filter (fun i : Fin m => i.val + 7 ≤ j.val)
  calc
    _ ≤ ∑ i, ∑ j ∈ later i, K i ^ 8 * (b.H j).card := by
      apply sum_le_sum; intro i _
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ j, ∑ i ∈ earlier j, K i ^ 8 * (b.H j).card := sum_comm' (fun i j => by simp [later, earlier])
    _ ≤ ∑ j : Fin m, D j ^ 5 * (b.H j).card := by
      apply sum_le_sum; intro j _
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (earlier_weights j)
    _ ≤ _ := sum_hubs b

/-- All compact and far allowances together are at most thirteen times the order. -/
theorem exists_totals : ∃ C, Totals.{u} C := by
  refine ⟨13, ?_⟩
  intro V _ _ E m b
  have h4 : ∑ i : Fin m, D i ^ 4 * (b.H i).card ≤ 2 * Fintype.card V :=
    (sum_le_sum (fun i _ => Nat.mul_le_mul_right (b.H i).card
      (Nat.pow_le_pow_right (D_pos i) (by decide : 4 ≤ 5)))).trans (sum_hubs b)
  have := b.orderSum
  have := sum_owners b
  have := sum_far_hubs b
  rw [sum_add_distrib, sum_add_distrib]
  omega

section FanPools
omit [Fintype V]

/-- Membership with the original orientation of the reservation retained. -/
private theorem mem_pool {R : Finset V} {g : V → Finset V} {e : Sym2 V} :
    e ∈ Port.fanPool R g ↔ ∃ v ∈ R, ∃ w ∈ g v, s(v,w) = e := by
  simp only [Port.fanPool, mem_biUnion, mem_image]

private theorem pool_ends {R : Finset V} {g : V → Finset V} {v w : V}
    (he : s(v,w) ∈ Port.fanPool R g) : (v ∈ R ∧ w ∈ g v) ∨ (w ∈ R ∧ v ∈ g w) := by
  obtain ⟨x, hx, y, hy, heq⟩ := mem_pool.mp he
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨hx, hy⟩
  · exact .inr ⟨hx, hy⟩

/-- Distinct tails cannot contribute the same unoriented edge, even when both
endpoints have reservations. -/
private theorem pools_disjoint {R S : Finset V} {g : V → Finset V}
    (fans : Fans E g) (h : Disjoint R S) : Disjoint (Port.fanPool R g) (Port.fanPool S g) := by
  apply Finset.disjoint_left.mpr
  intro e hr hs
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_pool.mp hr
  rcases pool_ends hs with ⟨hv', _⟩ | ⟨_, hw'⟩
  · exact disjoint_left.mp h hv hv'
  · exact fans.2 v w hw hw'

end FanPools

private theorem pay_bipartite_pool (R H : Finset V) (g : V → Finset V) (k : ℕ)
    (hk : 2 ≤ k) (dis : Disjoint R H) (heads : ∀ v ∈ R, g v ⊆ H) (deg : ∀ v ∈ R, (g v).card ≤ k) :
    Pay (Port.fanPool R g) (48 * (R.card + k ^ 5 * H.card)) := by
  apply incBound_five R H _ k hk dis
  · intro v w he
    rcases pool_ends he with ⟨hv, hw⟩ | ⟨hw, hv⟩
    · exact .inl ⟨hv, heads v hv hw⟩
    · exact .inr ⟨hw, heads w hw hv⟩
  · intro v hv
    apply (card_le_card ?_).trans (deg v hv)
    intro w hw
    rcases pool_ends (IncTools.mem_nbr.mp hw) with h | h
    · exact h.2
    · exact (disjoint_left.mp dis hv (heads w h.1 h.2)).elim

/-- Only reservations *from* hubs are taken singly. All other tails see their
own lists as a degree cap, regardless of how many spokes enter a hub. -/
private theorem pay_owner_pool (W H : Finset V) (g : V → Finset V) (k : ℕ)
    (fans : Fans E g) (hk : 2 ≤ k) (heads : ∀ v ∈ W, g v ⊆ H) (deg : ∀ v ∈ W, (g v).card ≤ k) :
    Pay (Port.fanPool W g) (49 * (W.card + k ^ 5 * H.card)) := by
  have hub : Pay (Port.fanPool (W ∩ H) g) (k ^ 5 * H.card) := by
    apply (Pay.singles _).mono
    calc
      _ ≤ (W ∩ H).card * k := IncTools.rowGraph_card _ g k (fun v hv => deg v (mem_inter.mp hv).1)
      _ ≤ H.card * k := Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
      _ = k * H.card := Nat.mul_comm ..
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : (5 : ℕ) ≠ 0) k)
  have other := pay_bipartite_pool (W \ H) H g k hk sdiff_disjoint
    (fun v hv => heads v (mem_sdiff.mp hv).1) (fun v hv => deg v (mem_sdiff.mp hv).1)
  have dis : Disjoint (W ∩ H) (W \ H) := disjoint_sdiff.mono_left inter_subset_right
  have paid := hub.add other (pools_disjoint fans dis)
  have split : (W ∩ H) ∪ (W \ H) = W := sup_inf_sdiff W H
  simp only [Port.fanPool, ← union_biUnion, split] at paid
  apply paid.mono
  have := card_le_card (sdiff_subset : W \ H ⊆ W)
  omega

/-- Pay exactly the surviving edges of any subfamily of the reserved fans. -/
theorem exists_cleanup : ∃ C, Cleanup.{u} C := by
  refine ⟨49 * (1 + 2 * 8 ^ 5), ?_⟩
  intro V _ _ E m b F sub
  let g (v : V) := (b.c v ∪ b.f v).filter (fun w => s(v,w) ∈ F)
  have hg (v : V) : g v ⊆ b.c v ∪ b.f v := filter_subset ..
  have fans : Fans E g := b.fans.mono hg
  have cover : univ.biUnion (fun i => Port.fanPool (b.W i) g) = F := by
    ext e
    constructor
    · intro he
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
      obtain ⟨v, _, w, hw, rfl⟩ := mem_pool.mp hi
      exact (mem_filter.mp hw).2
    · intro he
      obtain ⟨v, _, w, hw, rfl⟩ := mem_pool.mp (sub he)
      have owner : ∃ i, v ∈ b.W i := by
        by_contra h
        have off := b.off v (fun i hv => h ⟨i, hv⟩)
        rw [off] at hw
        exact notMem_empty w hw
      obtain ⟨i, hi⟩ := owner
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_pool.mpr ⟨v, hi, w, mem_filter.mpr ⟨hw, he⟩, rfl⟩⟩
  have sep : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i => Port.fanPool (b.W i) g) :=
    fun _ _ _ _ hij => pools_disjoint fans (b.disjW hij)
  have pay (i : Fin m) : Pay (Port.fanPool (b.W i) g) (49 * ((b.W i).card + (8 * D i) ^ 5 * (b.H i).card)) := by
    apply pay_owner_pool _ _ _ _ fans
    · have := D_pos i; omega
    · intro v hv; exact (hg v).trans (b.ports i v hv).1
    · intro v hv
      apply (card_le_card (hg v)).trans
      rw [card_union_of_disjoint (b.split v), (b.ports i v hv).2.1, (b.ports i v hv).2.2]
      omega
  have paid := Pay.biUnion sep (fun i _ => pay i)
  rw [cover] at paid
  apply paid.mono
  have factor (i : Fin m) : (8 * D i) ^ 5 * (b.H i).card = 8 ^ 5 * (D i ^ 5 * (b.H i).card) := by
    rw [mul_pow, mul_assoc]
  simp_rw [factor]
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  calc
    _ ≤ 49 * (Fintype.card V + 8 ^ 5 * (2 * Fintype.card V)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (sum_owners b) (Nat.mul_le_mul_left _ (sum_hubs b)))
    _ = _ := by ring

end EG.Bands
