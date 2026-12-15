import Submission.Near.System

/-! The link of a nonzero packet is regular. -/
namespace Near508

noncomputable section
open Finset

variable {t : Face → V} {n : Face → Chain} {a b e d i j : C} {U : Family}

private def row (t : Face → V) (U : Family) (b : C) : Family :=
  U.filter fun x => b ∈ t x

private theorem tri_iff (g : Good t n a U) (hb : b ≠ a) (he : e ≠ a) (heb : e ≠ b)
    {x : Face} (hx : x ∈ row t U b) : t x = {a,b,e} ↔ e ∈ t x := by
  obtain ⟨hu, hxb⟩ := mem_filter.mp hx
  obtain ⟨hc, hxa⟩ := g.mem x hu
  constructor
  · intro h; simp [h]
  · intro hxe
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hxa, hxb, hxe]
    · simp [hc, card_insert_of_notMem, hb.symm, he.symm, heb.symm]

private theorem third (g : Good t n a U) (hb : b ≠ a) {x : Face} (hx : x ∈ row t U b) :
    ∃ e : C, e ≠ a ∧ e ≠ b ∧ t x = {a,b,e} := by
  have h : ({a,b} : V).card < (t x).card := by
    simp [card_insert_of_notMem, hb.symm, (g.mem x (mem_filter.mp hx).1).1]
  obtain ⟨e,he,hne⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_insert, mem_singleton, not_or] at hne
  exact ⟨e,hne.1,hne.2,(tri_iff g hb hne.1 hne.2 hx).mpr he⟩

private theorem completeSix (hb : b ≠ a) (he : e ≠ a) (heb : e ≠ b)
    (hd : d ≠ a) (hdb : d ≠ b) (hed : e ≠ d) : ∃ i j, Six a b e d i j := by
  have hc : (({a,b,e,d} : V)ᶜ).card = 2 := by
    simp [card_compl, C, hb.symm, he.symm, heb.symm,
      hd.symm, hdb.symm, hed]
  obtain ⟨i,j,hij,h⟩ := card_eq_two.mp hc
  have hi : i ∈ ({a,b,e,d} : V)ᶜ := by rw [h]; simp
  have hj : j ∈ ({a,b,e,d} : V)ᶜ := by rw [h]; simp
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hi hj
  exact ⟨i,j,hb.symm,he.symm,hd.symm,Ne.symm hi.1,Ne.symm hj.1,heb.symm,hdb.symm,
    Ne.symm hi.2.1,Ne.symm hj.2.1,hed,Ne.symm hi.2.2.1,Ne.symm hj.2.2.1,Ne.symm hi.2.2.2,Ne.symm hj.2.2.2,hij⟩

private theorem six_compls (h : Six a b e d i j) :
    ({a,b,e} : V)ᶜ = {i,j,d} ∧ ({a,b,d} : V)ᶜ = {i,j,e} := by
  have hall := h.all
  unfold Six at h
  constructor <;> ext z <;> have hz := hall z <;>
    simp only [mem_compl, mem_insert, mem_singleton] <;> grind

private theorem bd_six (h : Six a b e d i j) (m : Chain) :
    bd m i j = m {i,j,a} + (m {i,j,b} + (m {i,j,e} + m {i,j,d})) := by
  unfold bd
  rw [h.enum]
  obtain ⟨hab,hae,had,hai,haj,hbe,hbd,hbi,hbj,hed,hei,hej,hdi,hdj,hij⟩ := h
  simp [sum_insert, *]

/-- Include the triangle indicator in the weight, so comparing two weights
reduces to boundary terms visible from cuts at `a` and `b`. -/
private def weight (t : Face → V) (n : Face → Chain) (a b e : C) (x : Face) : K :=
  n x ({a,b,e} : V)ᶜ + if t x = {a,b,e} then 1 else 0

private theorem weight_add (g : Good t n a U) (h : Six a b e d i j)
    {x : Face} (hx : x ∈ row t U b) :
    weight t n a b e x + weight t n a b d x = n x {i,j,a} + n x {i,j,b} := by
  have hbd := bd_six h (n x)
  have hc := six_compls h
  have hall := h.all
  obtain ⟨hab,hae,had,hai,haj,hbe,hbd',hbi,hbj,hed,hei,hej,hdi,hdj,hij⟩ := h
  rw [g.circ x (mem_filter.mp hx).1 i j hij] at hbd
  have hr : ((if t x = {a,b,e} then 1 else 0 : K) + (if t x = {a,b,d} then 1 else 0)) =
      if i ∉ t x ∧ j ∉ t x then 1 else 0 := by
    rw [if_congr (tri_iff g hab.symm hae.symm hbe.symm hx) rfl rfl,
        if_congr (tri_iff g hab.symm had.symm hbd'.symm hx) rfl rfl]
    obtain ⟨c,hca,hcb,ht⟩ := third g hab.symm hx
    rw [ht]
    rcases hall c with rfl | rfl | rfl | rfl | rfl | rfl
    · contradiction
    · contradiction
    all_goals simp [hae.symm, had.symm, hbe.symm, hbd'.symm, hai.symm, haj.symm,
      hbi.symm, hbj.symm, hei.symm, hej.symm, hdi.symm, hdj.symm, hed.symm, hij.symm, *]
  unfold weight
  rw [hc.1, hc.2, add_add_add_comm, hr, hbd]
  calc
    _ = (n x {i,j,a} + n x {i,j,b}) +
        ((n x {i,j,e} + n x {i,j,d}) + (n x {i,j,e} + n x {i,j,d})) := by ac_rfl
    _ = _ := by rw [twice, add_zero]

private theorem cut_eq_at {m m' : Chain} {T : V} (h : cut a m = cut a m')
    (hT : a ∈ T) : m T = m' T := by
  simpa [cut, hT] using congrFun h T

private theorem weight_congr (g : Good t n a U) (hb : b ≠ a)
    (he : e ≠ a) (heb : e ≠ b) (hd : d ≠ a) (hdb : d ≠ b)
    {x y : Face} (hx : x ∈ row t U b) (hy : y ∈ row t U b)
    (h : cut b (n x) = cut b (n y)) :
    weight t n a b e x + weight t n a b d x = weight t n a b e y + weight t n a b d y := by
  by_cases hed : e = d
  · rw [hed, twice, twice]
  obtain ⟨i,j,hs⟩ := completeSix hb he heb hd hdb hed
  rw [weight_add g hs hx, weight_add g hs hy]
  have ha := g.same x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  exact congrArg₂ (· + ·) (cut_eq_at ha (by simp)) (cut_eq_at h (by simp))

/-- Pairing also annihilates functions on a row that are constant on cut fibers. -/
private theorem row_zero (g : Good t n a U) (hb : b ≠ a) (f : Face → K)
    (hf : ∀ x ∈ row t U b, ∀ y ∈ row t U b, cut b (n x) = cut b (n y) → f x = f y) :
    ∑ x ∈ row t U b, f x = 0 := by
  classical
  let P (m : Chain) := ∃ x ∈ row t U b, cut b (n x) = m
  let F (m : Chain) : K := if h : P m then f (Classical.choose h) else 0
  have hz := g.pairs b hb F
  rw [← sum_filter] at hz
  refine Eq.trans (sum_congr rfl ?_) hz
  intro x hx
  have hp : P (cut b (n x)) := ⟨x,hx,rfl⟩
  simp only [F, dif_pos hp]
  exact hf _ hx _ (Classical.choose_spec hp).1 (Classical.choose_spec hp).2.symm

private def total (t : Face → V) (n : Face → Chain) (a : C) (U : Family) (b e : C) : K :=
  ∑ x ∈ row t U b, weight t n a b e x

private theorem total_eq (g : Good t n a U) (hb : b ≠ a)
    (he : e ≠ a) (heb : e ≠ b) (hd : d ≠ a) (hdb : d ≠ b) :
    total t n a U b e = total t n a U b d := by
  apply add_pair
  unfold total
  rw [← sum_add_distrib]
  exact row_zero g hb _ fun _ hx _ hy h => weight_congr g hb he heb hd hdb hx hy h

private theorem row_indicator (t : Face → V) (U : Family) (a b e : C) :
    (∑ x ∈ row t U b, if t x = {a,b,e} then (1 : K) else 0) = tally t U {a,b,e} := by
  apply sum_filter_of_ne
  intro x _ h
  by_cases ht : t x = {a,b,e}
  · simp [ht]
  · exact (h (if_neg ht)).elim

private theorem weight_hit (g : Good t n a U) {x z : Face} (hx : x ∈ U) (hz : z ∈ U)
    (ht : t z = {a,b,e}) :
    weight t n a b e x = if t x = {a,b,e} then 1 else 0 := by
  unfold weight
  rw [← ht, g.avoid x hx z hz, zero_add]

private theorem total_hit (g : Good t n a U) {z : Face} (hz : z ∈ U) (ht : t z = {a,b,e}) :
    total t n a U b e = tally t U {a,b,e} := by
  rw [← row_indicator]
  exact sum_congr rfl fun _ hx => weight_hit g (mem_filter.mp hx).1 hz ht

/-- A nonzero weight total forces two different triangles in one cut fiber. -/
private theorem diff_in_fiber (g : Good t n a U) (hb : b ≠ a)
    (he : e ≠ a) (heb : e ≠ b) (hs : total t n a U b e ≠ 0) :
    ∃ x ∈ row t U b, ∃ y ∈ row t U b, cut b (n x) = cut b (n y) ∧ t x ≠ t y := by
  by_contra! h
  obtain ⟨z,hz,_⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨u,hua,hub,ht⟩ := third g hb hz
  apply hs
  rw [total_eq g hb he heb hua hub, total_hit g (mem_filter.mp hz).1 ht, ← row_indicator]
  apply row_zero g hb
  intro x hx y hy hc
  rw [h x hx y hy hc]

private theorem tri_ne (he : e ≠ a) (heb : e ≠ b) (hed : e ≠ d) :
    ({a,b,e} : V) ≠ {a,b,d} := by
  intro h
  have hm : e ∈ ({a,b,d} : V) := by rw [← h]; simp
  simp [he, heb, hed] at hm

private theorem row_regular (g : Good t n a U) (hb : b ≠ a)
    (he : e ≠ a) (heb : e ≠ b) (hs : total t n a U b e ≠ 0) :
    (univ.filter fun c : C => c ≠ a ∧ c ≠ b ∧ tally t U {a,b,c} ≠ 0).card = 2 := by
  obtain ⟨x,hx,y,hy,hc,hne⟩ := diff_in_fiber g hb he heb hs
  obtain ⟨u,hua,hub,hux⟩ := third g hb hx
  obtain ⟨v,hva,hvb,hvy⟩ := third g hb hy
  have hxU := (mem_filter.mp hx).1
  have hyU := (mem_filter.mp hy).1
  have huv : u ≠ v := by
    intro h; apply hne; rw [hux, hvy, h]
  suffices (univ.filter fun c : C => c ≠ a ∧ c ≠ b ∧ tally t U {a,b,c} ≠ 0) = {u,v} by
    simp [this, card_insert_of_notMem, huv]
  ext d
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hda,hdb,hd⟩
    obtain ⟨z,hz,ht⟩ := tally_hit hd
    by_contra! hn
    -- On any occurring third label the weight is just its indicator. A third
    -- such label would distinguish x from y via the pair of weights at u,d.
    have h := weight_congr g hb hua hub hda hdb hx hy hc
    rw [weight_hit g hxU hxU hux, weight_hit g hxU hz ht,
        weight_hit g hyU hxU hux, weight_hit g hyU hz ht] at h
    simp [hux, hvy, tri_ne hua hub hn.1.symm, tri_ne hva hvb huv.symm,
      tri_ne hva hvb hn.2.symm] at h
  · rintro (rfl | rfl)
    · refine ⟨hua,hub,?_⟩
      rwa [total_eq g hb he heb hua hub, total_hit g hxU hux] at hs
    · refine ⟨hva,hvb,?_⟩
      rwa [total_eq g hb he heb hva hvb, total_hit g hyU hvy] at hs

/-- Each face belongs to exactly two rows other than a. -/
private theorem sum_rows (g : Good t n a U) (f : Face → K) :
    (∑ i ∈ univ.erase a, ∑ x ∈ row t U i, f x) = 0 := by
  simp only [row, sum_filter]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  have h : ((univ.erase a).filter fun i => i ∈ t x) = (t x).erase a := by ext; simp
  obtain ⟨hc,ha⟩ := g.mem x hx
  rw [← sum_filter, h, sum_const, card_erase_of_mem ha, hc,
    show (3 : ℕ) - 1 = 2 by decide, two_smul, twice]

/-- For the complement term, all rows other than b,e vanish by pairing.
The two remaining sums agree; the indicator terms agree by symmetry as well. -/
private theorem total_symm (g : Good t n a U) (hb : b ≠ a) (he : e ≠ a) (heb : e ≠ b) :
    total t n a U b e = total t n a U e b := by
  let T : V := ({a,b,e} : V)ᶜ
  have hz := sum_rows g (fun x => n x T)
  have hrest : (∑ i ∈ T, ∑ x ∈ row t U i, n x T) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hia : i ≠ a := by
      rintro rfl
      simp [T] at hi
    exact row_zero g hia _ fun _ _ _ _ h => cut_eq_at h hi
  have hall : univ.erase a = insert b (insert e T) := by
    ext z
    simp only [T, mem_erase, mem_univ, mem_insert, mem_compl, mem_singleton]
    grind
  rw [hall, sum_insert (by simp [T, heb.symm]), sum_insert (by simp [T]),
      hrest, add_zero] at hz
  unfold total weight
  rw [sum_add_distrib, sum_add_distrib, row_indicator, row_indicator, trFlip a e b]
  exact congrArg (· + tally t U {a,b,e}) (add_pair hz)

theorem Good.regular {t : Face → V} {n : Face → Chain} {a : C} {U : Family}
    (g : Good t n a U) (ha : Active a (tally t U)) : Regular a (tally t U) := by
  obtain ⟨u,v,hua,hva,hvu,h⟩ := ha
  obtain ⟨x,hx,ht⟩ := tally_hit h
  have hs : total t n a U u v ≠ 0 := by rwa [total_hit g hx ht]
  intro b hb
  by_cases hbu : b = u
  · subst b
    exact row_regular g hua hva hvu hs
  · apply row_regular g hb hua (Ne.symm hbu)
    rwa [total_symm g hb hua (Ne.symm hbu), total_eq g hua hb hbu hva hvu]

end
end Near508
