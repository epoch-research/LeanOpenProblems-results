import Submission.Base

/-! # Simultaneous choice of a red set and bounded-degree ports -/

namespace EG184

open Finset

set_option exponentiation.threshold 1002

variable {V : Type*} [DecidableEq V]

/-- Number of edges using a vertex (a loop, if present, is counted once). -/
private def load (F : Edges V) (v : V) : ℕ := (F.filter fun e => v ∈ e).card

private theorem nbr_card_le_load (F : Edges V) (K : Finset V) (v : V) :
    (nbr F K v).card ≤ load F v := by
  apply card_le_card_of_injOn (fun w => s(v,w))
  · intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2, Sym2.mem_iff.mpr (Or.inl rfl)⟩
  · intro a _ b _ hab
    exact Sym2.congr_right.mp hab

private theorem sum_load_le (F : Edges V) (U : Finset V) :
    ∑ v ∈ U, load F v ≤ 2 * F.card := by
  have hh := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := U) (t := F) (fun v e => v ∈ e)
  calc
    _ = ∑ e ∈ F, (U.filter fun v => v ∈ e).card := hh
    _ ≤ F.card * 2 := by
      apply le_trans (F.sum_le_card_nsmul _ 2 ?_) (by simp)
      intro e _
      have hsub : (U.filter fun v => v ∈ e) ⊆ e.toFinset :=
        fun _ hv => Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
      exact (card_le_card hsub).trans (by rw [Sym2.card_toFinset]; split <;> decide)
    _ = _ := Nat.mul_comm _ _

private theorem incident_card_le (F : Edges V) (A : Finset V) :
    (incident F A).card ≤ ∑ v ∈ A, load F v := by
  classical
  apply le_trans (card_le_card (t := A.biUnion fun v => F.filter fun e => v ∈ e) ?_)
    card_biUnion_le
  intro e he
  obtain ⟨heF, v, hve, hvA⟩ := mem_filter.mp he
  exact mem_biUnion.mpr ⟨v, hvA, mem_filter.mpr ⟨heF, hve⟩⟩

/-- Maximize the edge count under two caps. Unless the global cap is reached,
any omitted edge would overflow the load at one of its endpoints. -/
private theorem bounded_edges (G : Edges V) (C L : ℕ) :
    ∃ F ⊆ G, F.card ≤ C ∧ (∀ v, load F v ≤ L) ∧
      ∀ e ∈ G, F.card < C → (∀ v ∈ e, load F v < L) → e ∈ F := by
  classical
  let D := G.powerset.filter fun F => F.card ≤ C ∧ ∀ v, load F v ≤ L
  have h0 : ∅ ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_, ?_⟩
    · simp
    · simp [load]
  obtain ⟨F, hF, hm⟩ := D.exists_max_image Finset.card ⟨∅, h0⟩
  obtain ⟨hFG, hc, hd⟩ := mem_filter.mp hF
  have hsub := mem_powerset.mp hFG
  refine ⟨F, hsub, hc, hd, ?_⟩
  intro e he hc' hl
  by_contra heF
  have hcard := card_insert_of_notMem heF
  have hins : insert e F ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hsub), by omega, ?_⟩
    intro v
    by_cases hv : v ∈ e
    · have hlt := hl v hv
      have hn : e ∉ F.filter (fun e => v ∈ e) := fun h => heF (mem_filter.mp h).1
      simpa [load, filter_insert, hv, hn] using Nat.succ_le_of_lt hlt
    · simpa [load, filter_insert, hv] using hd v
  have := hm _ hins
  omega

/-- A class-pair collection has very few vertices which hit its load cap. -/
private theorem saturated_small (F : Edges V) (U : Finset V) {b N : ℕ}
    (hb : 10000 ≤ b) (hu : N ≤ b^1001) (hF : F.card ≤ 1000 * N) :
    (U.filter fun v => b^300 ≤ load F v).card ≤ b^702 := by
  let S := U.filter fun v => b^300 ≤ load F v
  have hsum : S.card * b^300 ≤ ∑ v ∈ S, load F v := by
    simpa using S.card_nsmul_le_sum (load F) (b^300) fun v hv => (mem_filter.mp hv).2
  apply Nat.le_of_mul_le_mul_right (c := b^300) _ (pow_pos (by omega : 0 < b) _)
  calc
    S.card * b^300 ≤ 2 * F.card := hsum.trans (sum_load_le F S)
    _ ≤ 2000 * N := by omega
    _ ≤ b * b^1001 := Nat.mul_le_mul (by omega) hu
    _ = b^702 * b^300 := by rw [← pow_add, ← pow_succ']

section Rounding

variable {α ι : Type*}

/-- If there are more moving coordinates than rows, some nonzero direction
supported on them changes none of the row sums. -/
private theorem null_motion [Fintype ι] {S J : Finset α} (hJS : J ⊆ S)
    (W : α → ι → ℚ) (many : Fintype.card ι < J.card) :
    ∃ d : α → ℚ, (∀ v, v ∉ J → d v = 0) ∧ (∃ v ∈ J, d v ≠ 0) ∧
      ∀ i, ∑ v ∈ S, d v * W v i = 0 := by
  classical
  have dep : ¬ LinearIndepOn ℚ W J := by
    intro hi
    have hh := (show LinearIndependent ℚ (fun v : J => W v.val) from hi).fintype_card_le_finrank
    exact many.not_ge (by simpa using hh)
  obtain ⟨f, hf, v₀, hv₀, hne⟩ := not_linearIndepOn_finset_iff.mp dep
  let d := fun v => if v ∈ J then f v else 0
  refine ⟨d, fun v hv => if_neg hv, ⟨v₀, hv₀, by simpa [d, hv₀] using hne⟩, ?_⟩
  intro i
  calc
    _ = ∑ v ∈ J, d v * W v i :=
      (sum_subset hJS fun v _ hv => by simp [d, hv]).symm
    _ = ∑ v ∈ J, f v * W v i := sum_congr rfl fun v hv => by simp [d, hv]
    _ = 0 := by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hf i

private def freeCoords (S : Finset α) (x : α → ℚ) := S.filter fun v => 0 < x v ∧ x v < 1

/-- Time to hit one of the walls when moving with nonzero velocity `d`. -/
private def wallTime (x d : ℚ) : ℚ := if 0 < d then (1-x)/d else x/(-d)

private theorem wall_spec {x d : ℚ} (hx : 0 < x ∧ x < 1) (hd : d ≠ 0) :
    0 ≤ wallTime x d ∧ (x + wallTime x d * d = 0 ∨ x + wallTime x d * d = 1) ∧
      ∀ t, 0 ≤ t → t ≤ wallTime x d → 0 ≤ x + t*d ∧ x + t*d ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  rcases lt_or_gt_of_ne hd with hm | hp
  · simp only [wallTime, if_neg (not_lt.mpr hm.le)]
    have hh := div_mul_cancel₀ x (neg_ne_zero.mpr hd)
    refine ⟨div_nonneg h0.le (by linarith), Or.inl (by linarith), ?_⟩
    intro t ht ht'
    have := mul_le_mul_of_nonneg_right ht' (neg_nonneg.mpr hm.le)
    exact ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos ht hm.le]⟩
  · simp only [wallTime, if_pos hp]
    have hh := div_mul_cancel₀ (1-x) hd
    refine ⟨div_nonneg (by linarith) hp.le, Or.inr (by linarith), ?_⟩
    intro t ht ht'
    have := mul_le_mul_of_nonneg_right ht' hp.le
    exact ⟨add_nonneg h0.le (mul_nonneg ht hp.le), by linarith⟩

/-- In the slice through the constant quarter vector, take a point with the
fewest fractional coordinates. A null motion stopped at its first wall shows
that there are no more such coordinates than rows. -/
private theorem sparse_quarter [Fintype ι] (S : Finset α) (W : α → ι → ℚ) :
    ∃ x : α → ℚ, (∀ v ∈ S, 0 ≤ x v ∧ x v ≤ 1) ∧
      (∀ i, ∑ v ∈ S, x v * W v i = (1/4 : ℚ) * ∑ v ∈ S, W v i) ∧
      (freeCoords S x).card ≤ Fintype.card ι := by
  classical
  let cube := fun x : α → ℚ => ∀ v ∈ S, 0 ≤ x v ∧ x v ≤ 1
  let bal := fun x : α → ℚ => ∀ i, ∑ v ∈ S, x v * W v i = (1/4 : ℚ) * ∑ v ∈ S, W v i
  let possible := fun n : ℕ => ∃ x, cube x ∧ bal x ∧ (freeCoords S x).card = n
  have hex : ∃ n, possible n := by
    refine ⟨_, fun _ => 1/4, fun _ _ => by norm_num, fun _ => (mul_sum ..).symm, rfl⟩
  obtain ⟨x, hx, hb, hn⟩ := Nat.find_spec hex
  refine ⟨x, hx, hb, ?_⟩
  by_contra! many
  let J := freeCoords S x
  obtain ⟨d, hoff, ⟨v₀, hv₀, hd₀⟩, hnull⟩ := null_motion (filter_subset _ _ : J ⊆ S) W many
  let M := J.filter fun v => d v ≠ 0
  have hM (v) (hv : d v ≠ 0) : v ∈ M :=
    mem_filter.mpr ⟨by_contra fun h => hv (hoff v h), hv⟩
  have hw (v) (hv : v ∈ M) := wall_spec (mem_filter.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2
  obtain ⟨p, hp, hpmin⟩ := M.exists_min_image (fun v => wallTime (x v) (d v)) ⟨v₀, mem_filter.mpr ⟨hv₀, hd₀⟩⟩
  let t := wallTime (x p) (d p)
  let y := fun v => x v + t * d v
  have hy : cube y := by
    intro v hv
    by_cases hdv : d v = 0
    · simpa [y, hdv] using hx v hv
    · exact (hw v (hM v hdv)).2.2 t (hw p hp).1 (hpmin v (hM v hdv))
  have hyb : bal y := by
    intro i
    calc
      _ = (∑ v ∈ S, x v * W v i) + t * ∑ v ∈ S, d v * W v i := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        dsimp [y]; ring
      _ = _ := by rw [hnull i, mul_zero, add_zero, hb i]
  have hsub : freeCoords S y ⊆ J := by
    intro v hv
    by_contra hnJ
    obtain ⟨hvS, hf⟩ := mem_filter.mp hv
    apply hnJ
    exact mem_filter.mpr ⟨hvS, by simpa [y, hoff v hnJ] using hf⟩
  have hpnot : p ∉ freeCoords S y := by
    intro h
    have hf := (mem_filter.mp h).2
    change 0 < x p + t*d p ∧ x p + t*d p < 1 at hf
    rcases (hw p hp).2.1 with hz | ho
    · exact (ne_of_gt hf.1) hz
    · exact (ne_of_lt hf.2) ho
  have hlt : (freeCoords S y).card < J.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun eq => hpnot (eq ▸ (mem_filter.mp hp).1)⟩)
  have hmin := Nat.find_min' hex (show possible (freeCoords S y).card from ⟨y, hy, hyb, rfl⟩)
  exact hlt.not_ge (hn.trans_le hmin)

/-- Use an additional row of ones to control the size, and round the sparse
fractional solution down. All other rows have nonnegative entries. -/
private theorem quarter_subset (S : Finset α) (I : Finset ι) (w : ι → α → ℕ) :
    ∃ A ⊆ S, S.card ≤ 4 * (A.card + I.card + 1) ∧
      ∀ i ∈ I, 4 * ∑ v ∈ A, w i v ≤ ∑ v ∈ S, w i v := by
  classical
  let W (v : α) : Option I → ℚ
    | none => 1
    | some i => w i.val v
  obtain ⟨x, hx, hbal, hcard⟩ := sparse_quarter S W
  have hsize : ∑ v ∈ S, x v = (1/4 : ℚ) * S.card := by simpa [W] using hbal none
  let A := S.filter fun v => x v = 1
  let J := freeCoords S x
  have hJ : J.card ≤ I.card + 1 := by simpa using hcard
  have hval : ∑ v ∈ S, x v ≤ (A.card : ℚ) + J.card := calc
    _ ≤ ∑ v ∈ S, ((if x v = 1 then 1 else 0 : ℚ) +
        if 0 < x v ∧ x v < 1 then 1 else 0) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨h0, h1⟩ := hx v hv
      by_cases hone : x v = 1
      · simp [hone]
      · by_cases hz : x v = 0
        · simp [hz]
        · simp [hone, lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 hone, h1]
    _ = _ := by simp [sum_add_distrib, A, J, freeCoords]
  refine ⟨A, filter_subset _ _, ?_, ?_⟩
  · have hJ' : (J.card : ℚ) ≤ I.card + 1 := by exact_mod_cast hJ
    have : (S.card : ℚ) ≤ 4 * ((A.card : ℚ) + I.card + 1) := by linarith
    exact_mod_cast this
  · intro i hi
    have hrow : ∑ v ∈ A, (w i v : ℚ) ≤ (1/4 : ℚ) * ∑ v ∈ S, (w i v : ℚ) := calc
      _ = ∑ v ∈ A, x v * (w i v : ℚ) := by
        apply sum_congr rfl
        intro v hv
        rw [(show x v = 1 from (mem_filter.mp hv).2), one_mul]
      _ ≤ ∑ v ∈ S, x v * (w i v : ℚ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun v hv _ => mul_nonneg (hx v hv).1 (Nat.cast_nonneg _)
      _ = _ := hbal (some ⟨i, hi⟩)
    have : (4 : ℚ) * ∑ v ∈ A, (w i v : ℚ) ≤ ∑ v ∈ S, (w i v : ℚ) := by linarith
    exact_mod_cast this

end Rounding

omit [DecidableEq V] in
private theorem edge_inside {e : Sym2 V} {E : Edges V} {A : Finset V} (he : e ∈ E)
    (h : ∀ v ∈ e, v ∈ A) : e ∈ inside E A := by
  classical
  exact mem_filter.mpr ⟨he, h⟩

omit [DecidableEq V] in
private theorem edge_incident {e : Sym2 V} {F : Edges V} {A : Finset V} {v : V}
    (he : e ∈ F) (hv : v ∈ e) (hA : v ∈ A) : e ∈ incident F A := by
  classical
  exact mem_filter.mpr ⟨he, v, hv, hA⟩

private theorem between_swap (E : Edges V) (S T : Finset V) :
    between E S T = between E T S := by
  have hs (A B : Finset V) : between E A B ⊆ between E B A := by
    intro e he
    obtain ⟨heE, u, hu, v, hv, rfl⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨heE, v, hv, u, hu, Sym2.eq_swap⟩
  exact Finset.Subset.antisymm (hs S T) (hs T S)

/-- The dichotomy for a single class pair. At the cap the untouched edges
suffice by number alone. Below the cap every red-red edge was selected,
so the untouched edges are at least as numerous as the red-red ones. -/
private theorem pair_supply {E F : Edges V} {S T A : Finset V} {N L : ℕ}
    (hmax : ∀ e ∈ between E S T, F.card < 1000 * N → (∀ v ∈ e, load F v < L) → e ∈ F)
    (hgood : ∀ v ∈ A, load F v < L) (hhalf : 2 * (incident F A).card ≤ F.card) :
    min (100 * N) (between E (S ∩ A) (T ∩ A)).card ≤ (F \ incident F A).card := by
  classical
  have hi : incident F A ⊆ F := filter_subset _ _
  have hsplit := card_sdiff_add_card_eq_card hi
  by_cases hc : F.card < 1000 * N
  · have hsub : between E (S ∩ A) (T ∩ A) ⊆ incident F A := by
      intro e he
      obtain ⟨heE, u, hu, v, hv, rfl⟩ := mem_filter.mp he
      obtain ⟨huS, huA⟩ := mem_inter.mp hu
      obtain ⟨hvT, hvA⟩ := mem_inter.mp hv
      have heG : s(u,v) ∈ between E S T := mem_filter.mpr ⟨heE, u, huS, v, hvT, rfl⟩
      have heF := hmax _ heG hc (fun w hw => by
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hgood _ huA
        · exact hgood _ hvA)
      exact edge_incident heF (Sym2.mem_iff.mpr (Or.inl rfl)) huA
    exact (min_le_right ..).trans ((card_le_card hsub).trans (by omega))
  · exact (min_le_left ..).trans (by omega)

-- The stated interface includes `h` and `hx`; the incidence argument also works
-- without these ambient endpoint assumptions.
set_option linter.unusedVariables false in
/-- Choose bounded-degree port edges and a common red set for all unordered
pairs of distinct classes. -/
theorem exists_ports {V : Type*} [Fintype V] [LinearOrder V] {E : Edges V} {K X : Finset V}
    {b : ℕ} (hb : 10000 ≤ b) (hl : b^1000 ≤ K.card) (hu : K.card ≤ b^1001) (h : On E K)
    (hx : X ⊆ K) (c : Classes E K X b) : Nonempty (Ports c) := by
  classical
  let U := c.ids.biUnion c.group
  let I := (c.ids ×ˢ c.ids).filter fun p => p.1 < p.2
  let G (p : ℕ × ℕ) := between E (c.group p.1) (c.group p.2)
  choose F hFG hcap hload hmax using fun p => bounded_edges (G p) (1000 * K.card) (b^300)
  let sat (p : ℕ × ℕ) := U.filter fun v => b^300 ≤ load (F p) v
  let B := I.biUnion sat
  let Z := U \ B
  have hbpos : 0 < b := by omega
  have hI : I.card ≤ b^100 := calc
    _ ≤ (c.ids ×ˢ c.ids).card := card_filter_le _ _
    _ = c.ids.card * c.ids.card := card_product ..
    _ ≤ b^50 * b^50 := Nat.mul_le_mul c.small c.small
    _ = _ := (pow_add b 50 50).symm
  have hB : B.card ≤ b^802 := calc
    _ ≤ I.card * b^702 := card_biUnion_le_card_mul I sat _ fun p _ =>
      saturated_small (F p) U hb hu (hcap p)
    _ ≤ b^100 * b^702 := Nat.mul_le_mul_right _ hI
    _ = _ := (pow_add b 100 702).symm
  obtain ⟨A, hAZ, hsize, hrow⟩ := quarter_subset Z I (fun p => load (F p))
  let blue (p : ℕ × ℕ) := F p \ incident (F p) A
  let P := I.biUnion blue
  have hav (p) (hp : p ∈ I) : ∀ v ∈ A, load (F p) v < b^300 := by
    intro v hv
    have hz := mem_sdiff.mp (hAZ hv)
    exact lt_of_not_ge fun hs => hz.2 (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hz.1, hs⟩⟩)
  have supply (p) (hp : p ∈ I) :
      min (100 * K.card) (between E (c.group p.1 ∩ A) (c.group p.2 ∩ A)).card ≤
        (between P (c.group p.1) (c.group p.2)).card := by
    have hrow' := (hrow p hp).trans (sum_load_le (F p) Z)
    have hinc := incident_card_le (F p) A
    have hhalf : 2 * (incident (F p) A).card ≤ (F p).card := by omega
    refine (pair_supply (hmax p) (hav p hp) hhalf).trans (card_le_card ?_)
    intro e he
    exact mem_filter.mpr ⟨subset_biUnion_of_mem blue hp he, (mem_filter.mp (hFG p (mem_sdiff.mp he).1)).2⟩
  refine ⟨{ red := A, covered := hAZ.trans sdiff_subset, large := ?_, ports := P,
            sub := ?_, degree := ?_, enough := ?_ }⟩
  · have cost {m : ℕ} (hm : m ≤ b^802) : 10000 * m ≤ K.card := calc
      _ ≤ b * b^802 := Nat.mul_le_mul hb hm
      _ = b^803 := (pow_succ' b 802).symm
      _ ≤ b^1000 := Nat.pow_le_pow_right hbpos (by decide : 803 ≤ 1000)
      _ ≤ _ := hl
    have cb := cost hB
    have ci := cost (hI.trans (Nat.pow_le_pow_right hbpos (by decide : 100 ≤ 802)))
    have c1 := cost (Nat.one_le_pow 802 b hbpos)
    have hbig : K.card ≤ 100 * U.card := c.large
    have hrem : U.card ≤ Z.card + B.card := card_le_card_sdiff_add_card
    omega
  · intro e he
    obtain ⟨p, hp, heb⟩ := mem_biUnion.mp he
    obtain ⟨heF, hnot⟩ := mem_sdiff.mp heb
    obtain ⟨heE, u, hu, v, hv, heq⟩ := mem_filter.mp (hFG p heF)
    have hids := mem_product.mp (mem_filter.mp hp).1
    refine edge_inside heE fun z hz => mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [heq, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact subset_biUnion_of_mem c.group hids.1 hu
      · exact subset_biUnion_of_mem c.group hids.2 hv
    · intro hzA
      exact hnot (edge_incident heF hz hzA)
  · intro v
    calc
      _ ≤ load P v := nbr_card_le_load P K v
      _ ≤ I.card * b^300 := by
        unfold load P
        rw [filter_biUnion]
        apply card_biUnion_le_card_mul
        intro p _
        exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hload p v)
      _ ≤ b^100 * b^300 := Nat.mul_le_mul_right _ hI
      _ = b^400 := (pow_add b 100 300).symm
      _ ≤ b^405 := Nat.pow_le_pow_right hbpos (by decide : 400 ≤ 405)
  · intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact supply (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij⟩)
    · rw [between_swap E (c.group i ∩ A) _, between_swap P (c.group i) _]
      exact supply (j,i) (mem_filter.mpr ⟨mem_product.mpr ⟨hj, hi⟩, hji⟩)

end EG184
