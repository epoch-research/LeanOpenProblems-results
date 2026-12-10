import Submission.RoutingAPI
import Submission.Grow

/-! # Bounded ranks from edge expansion

Start with the neighbors of `x`. In each round add the outside vertices with at least
`m + 1` neighbors already active. The extra neighbor allows us to exclude `x` from every
predecessor set, including the unrestricted predecessor sets of rank-one vertices.
-/

namespace E184
namespace RankGrowth

private theorem degree_lb {v : Nodes} {e : Edges} {h y : ℕ} (hexp : Expand v e h)
    (hv : 2 ≤ v.card) (hy : y ∈ v) : h ≤ (nbrs v e y).card := by
  have hs : {y} ⊆ v := Finset.singleton_subset_iff.mpr hy
  have hside : ({y} : Nodes).card ≤ (v \ {y}).card := by
    rw [Finset.card_sdiff_of_subset hs, Finset.card_singleton]
    omega
  have he := hexp {y} hs hside
  rw [card_cut_eq_sum_nbrs Finset.disjoint_sdiff] at he
  have hd : h ≤ (nbrs (v \ {y}) e y).card := by simpa using he
  exact hd.trans (Finset.card_le_card (nbrs_mono Finset.sdiff_subset (by rfl)))

/-- New vertices, not the whole next active set. -/
private def fresh (v : Nodes) (e : Edges) (k : ℕ) (a : Nodes) : Nodes :=
  (v \ a).filter (fun y => k ≤ (nbrs a e y).card)

/-- Index zero is the seed layer (rank one). -/
private def active (v : Nodes) (e : Edges) (k x : ℕ) : ℕ → Nodes
  | 0 => nbrs v e x
  | i+1 => let a := active v e k x i; a ∪ fresh v e k a

private theorem active_subset (v : Nodes) (e : Edges) (k x i : ℕ) : active v e k x i ⊆ v := by
  induction i with
  | zero => exact nbrs_subset ..
  | succ i ih => exact Finset.union_subset ih ((Finset.filter_subset ..).trans Finset.sdiff_subset)

private theorem active_mono (v : Nodes) (e : Edges) (k x : ℕ) : Monotone (active v e k x) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

/-- If both sides have size at least `h/2`, count the cut using its smaller side. -/
private theorem half_cut {v a : Nodes} {e : Edges} {h : ℕ} (hexp : Expand v e h)
    (ha : a ⊆ v) (hbig : h ≤ a.card) (hout : h ≤ 2 * (v \ a).card) :
    h * h ≤ 2 * (cut e (v \ a) a).card := by
  by_cases hminor : a.card ≤ (v \ a).card
  · have hc := hexp a ha hminor
    rw [cut_comm e a _] at hc
    have hh := (Nat.mul_le_mul_left h hbig).trans hc
    omega
  · have hc := hexp (v \ a) Finset.sdiff_subset (by rw [Finset.sdiff_sdiff_eq_self ha]; omega)
    rw [Finset.sdiff_sdiff_eq_self ha] at hc
    calc
      h * h ≤ h * (2 * (v \ a).card) := Nat.mul_le_mul_left _ hout
      _ = 2 * (h * (v \ a).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc

/-- A round either finishes or recruits at least `k` new vertices. -/
private theorem progress {v a : Nodes} {e : Edges} {h k n : ℕ}
    (hexp : Expand v e h) (hdeg : ∀ y ∈ v, h ≤ (nbrs v e y).card)
    (hn : v.card ≤ n) (hnpos : 0 < n) (hk : 2 * k ≤ h) (hbudget : 8 * k * n ≤ h * h)
    (ha : a ⊆ v) (hbig : h ≤ a.card) :
    a ∪ fresh v e k a = v ∨ a.card + k ≤ (a ∪ fresh v e k a).card := by
  let b := v \ a
  let q := fresh v e k a
  change a ∪ q = v ∨ a.card + k ≤ (a ∪ q).card
  have hbv : b ⊆ v := Finset.sdiff_subset
  have hqb : q ⊆ b := Finset.filter_subset ..
  have mem_q {y : ℕ} : y ∈ q ↔ y ∈ b ∧ k ≤ (nbrs a e y).card := Finset.mem_filter
  by_cases hsmall : 2 * b.card ≤ h
  · -- Even losing every neighbor in `b` leaves at least `k` in `a`.
    left
    apply Finset.Subset.antisymm (Finset.union_subset ha (hqb.trans hbv))
    intro y hy
    by_cases hya : y ∈ a
    · exact Finset.mem_union_left _ hya
    · apply Finset.mem_union_right _ (mem_q.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hya⟩, ?_⟩)
      have cover : v ⊆ b ∪ a := (Finset.sdiff_union_of_subset ha).ge
      have hcount := card_nbrs_le_inter_add e y cover
      rw [Finset.inter_eq_left.mpr hbv] at hcount
      have := hdeg y hy
      omega
  · -- Count the cut by outside endpoints, partitioned by qualification.
    right
    have hd : Disjoint b a := Finset.sdiff_disjoint
    have hcross : h * h ≤ 2 * (cut e b a).card :=
      half_cut hexp ha hbig (show h ≤ 2 * b.card by omega)
    have hgood : (cut e q a).card ≤ n * q.card := by
      apply card_cut_le_of_degree_le (hd.mono_left hqb)
      intro y _
      exact (Finset.card_le_card ((nbrs_subset a e y).trans ha)).trans hn
    have hbad : (cut e (b \ q) a).card ≤ k * n := by
      refine (card_cut_le_of_degree_le (hd.mono_left Finset.sdiff_subset) ?_).trans
        (Nat.mul_le_mul_left k ((Finset.card_le_card (Finset.sdiff_subset.trans hbv)).trans hn))
      intro y hy
      obtain ⟨hyb, hyq⟩ := Finset.mem_sdiff.mp hy
      exact (lt_of_not_ge fun h => hyq (mem_q.mpr ⟨hyb, h⟩)).le
    have hupper : (cut e b a).card ≤ n * q.card + k * n := by
      rw [card_cut_partition_left e q hd, Finset.inter_eq_right.mpr hqb]
      exact Nat.add_le_add hgood hbad
    have hqsize : k ≤ q.card := by
      by_contra! hlt
      have hlt' : n * q.card < k * n := by
        simpa only [Nat.mul_comm n k] using Nat.mul_lt_mul_of_pos_left hlt hnpos
      have hcap : 8 * (k * n) ≤ 2 * (cut e b a).card := by
        simpa only [Nat.mul_assoc] using hbudget.trans hcross
      omega
    rw [Finset.card_union_of_disjoint (hd.symm.mono_right hqb)]
    exact Nat.add_le_add_left hqsize _

/-- One cannot have more than `n/k` unfinished rounds of size gain `k`. -/
private theorem fills {v : Nodes} {e : Edges} {h k n x : ℕ}
    (hexp : Expand v e h) (hdeg : ∀ y ∈ v, h ≤ (nbrs v e y).card)
    (hn : v.card ≤ n) (hnpos : 0 < n) (hkpos : 0 < k) (hk : 2 * k ≤ h)
    (hbudget : 8 * k * n ≤ h * h) (hx : x ∈ v) : active v e k x (n / k + 1) = v := by
  let A := active v e k x
  have hsub (i : ℕ) : A i ⊆ v := active_subset v e k x i
  have hm : Monotone A := active_mono v e k x
  have hlarge (i : ℕ) : h ≤ (A i).card :=
    (hdeg x hx).trans (Finset.card_le_card (hm (Nat.zero_le i)))
  have hcount (i : ℕ) : A i = v ∨ k * i ≤ (A i).card := by
    induction i with
    | zero => exact Or.inr (by simp)
    | succ i ih =>
      rcases ih with hfull | hsize
      · exact Or.inl ((hsub _).antisymm (hfull ▸ hm (Nat.le_succ i)))
      · rcases progress hexp hdeg hn hnpos hk hbudget (hsub i) (hlarge i) with hfull | hgain
        · exact Or.inl hfull
        · exact Or.inr (by rw [Nat.mul_succ]; exact (Nat.add_le_add_right hsize _).trans hgain)
  rcases hcount (n / k + 1) with hfull | hsize
  · exact hfull
  · exact False.elim ((Nat.lt_mul_div_succ n hkpos).not_ge
      (hsize.trans ((Finset.card_le_card (hsub _)).trans hn)))

/-- Convert a filled stage into a rank certificate. Rank is one plus the least stage index. -/
private theorem certify {v : Nodes} {e : Edges} {m d D x : ℕ}
    (hdeg : ∀ y ∈ v, m + 1 ≤ (nbrs v e y).card)
    (hfill : active v e (m + 1) x d = v) (hD : d + 1 ≤ D) :
    Nonempty (RankCert v e m D x) := by
  classical
  let A := active v e (m + 1) x
  have hfinal : A d = v := hfill
  -- Vertices off `v` get a default first index of zero.
  have hit (y : ℕ) : ∃ i, y ∉ v ∨ y ∈ A i := ⟨d, by rw [hfinal]; exact (Classical.em _).symm⟩
  let first (y : ℕ) := Nat.find (hit y)
  have hmem (y : ℕ) (hy : y ∈ v) : y ∈ A (first y) :=
    (Nat.find_spec (hit y)).resolve_left (fun hn => hn hy)
  have least {y i : ℕ} (hi : y ∈ A i) : first y ≤ i := Nat.find_min' (hit y) (Or.inr hi)
  -- Only seeds may draw predecessors from all of `v`.
  let pool : ℕ → Nodes
    | 0 => v
    | i+1 => A i
  have hsub (i : ℕ) : pool i ⊆ v := by
    cases i with
    | zero => exact Finset.Subset.rfl
    | succ i => exact active_subset ..
  let pred (y : ℕ) := (nbrs (pool (first y)) e y).erase x
  have hmany (y : ℕ) (hy : y ∈ v) : m + 1 ≤ (nbrs (pool (first y)) e y).card := by
    cases hf : first y with
    | zero => exact hdeg y hy
    | succ i =>
      have hnew := hmem y hy
      rw [hf] at hnew
      rcases Finset.mem_union.mp hnew with hold | hfresh
      · have := least (i := i) hold
        omega
      · exact (Finset.mem_filter.mp hfresh).2
  refine ⟨{ rk := fun y => first y + 1, bounded := ?_, seed := ?_, pred := pred,
            inside := ?_, nbr := ?_, neq := ?_, enough := ?_, lower := ?_ }⟩
  · intro y hy
    have hy' : y ∈ A d := hfinal.symm ▸ hy
    exact (Nat.add_le_add_right (least hy') 1).trans hD
  · intro y hy
    constructor
    · intro hseed
      have hzero : first y = 0 := by omega
      have hy' := hmem y hy
      rw [hzero] at hy'
      exact (mem_nbrs.mp hy').2
    · intro hxy
      have hy' : y ∈ A 0 := mem_nbrs.mpr ⟨hy, hxy⟩
      have := least hy'
      omega
  · intro y _
    exact (Finset.erase_subset _ _).trans ((nbrs_subset _ e y).trans (hsub _))
  · intro y _ z hz
    exact (mem_nbrs.mp (Finset.mem_of_mem_erase hz)).2
  · intro y _
    exact Finset.notMem_erase x _
  · intro y hy
    have := hmany y hy
    exact (show m ≤ (nbrs (pool (first y)) e y).card - 1 by omega).trans
      Finset.pred_card_le_card_erase
  · intro y _ hl z hz
    change 1 < first y + 1 at hl
    cases hf : first y with
    | zero => omega
    | succ i =>
      have hz' := (mem_nbrs.mp (Finset.mem_of_mem_erase hz)).1
      change z ∈ pool (first y) at hz'
      rw [hf] at hz'
      have := least (i := i) hz'
      omega

end RankGrowth

/-- Edge expansion produces a uniformly bounded predecessor certificate from each start. -/
theorem rankCert_of_expand {v : Nodes} {e : Edges} {h m n x : ℕ}
    (hh : 4 ≤ h) (_hm : 1 ≤ m) (hn : v.card ≤ n) (hv : 2 ≤ v.card)
    (_hg : IsGraph v e) (hexp : Expand v e h) (hbudget : 8 * (m + 1) * n ≤ h * h) (hx : x ∈ v) :
    Nonempty (RankCert v e m (n / (m + 1) + 4) x) := by
  have hdeg (y : ℕ) (hy : y ∈ v) := RankGrowth.degree_lb hexp hv hy
  have hhn := (hdeg x hx).trans ((Finset.card_le_card (nbrs_subset v e x)).trans hn)
  have hk8 : 8 * (m + 1) ≤ h := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ hhn).trans hbudget) (by omega)
  have hk : 2 * (m + 1) ≤ h := by omega
  have hfill := RankGrowth.fills hexp hdeg hn (by omega) (by omega : 0 < m + 1) hk hbudget hx
  exact RankGrowth.certify (fun y hy => (show m + 1 ≤ h by omega).trans (hdeg y hy)) hfill
    (by omega)

end E184
