import Submission.E713.PortMatchAPI

/-! # Square counts for strongly blocked secondary pairs

We count ordinary ordered labels, not bipartite copies. A large-codegree blocked pair pays
at least half its codegree to actual poor darts. For a fixed such dart, all paying centers
are forced into *one* transversal. This gives the first moment on large pairs, and the
second factorial moment on all blocked pairs. -/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

/-- Double-count incidence in two directions when the rerooted incidences are a subset
of the available incidence fibers. No decidability assumptions on the index types. -/
theorem match_card_swap_le {I J : Type*} (S : Finset I) (T : Finset J)
    (F : I → Finset J) (H : J → Finset I)
    (hs : ∀ i ∈ S, ∀ j ∈ F i, j ∈ T ∧ i ∈ H j) :
    (∑ i ∈ S, (F i).card) ≤ ∑ j ∈ T, (H j).card := by
  classical
  calc
    _ = ∑ i ∈ S, (T.filter (fun j => j ∈ F i)).card := by
      apply sum_congr rfl
      intro i hi
      congr 1
      ext j
      exact ⟨fun h => mem_filter.mpr ⟨(hs i hi j h).1,h⟩, fun h => (mem_filter.mp h).2⟩
    _ = ∑ j ∈ T, (S.filter (fun i => j ∈ F i)).card := by simp only [card_filter]; exact sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun j _ => card_le_card fun i hi => ?_
      exact (hs i (mem_filter.mp hi).1 j (mem_filter.mp hi).2).2

variable {V : Type*} [Fintype V]

/-- The actual common neighbors at two labels (well-defined also on the diagonal). -/
def matchCommon (G : SimpleGraph V) (a b : V) : Finset V := G.neighborFinset a ∩ G.neighborFinset b

@[simp] theorem card_matchCommon (G : SimpleGraph V) (a b : V) : (matchCommon G a b).card = C G a b := rfl

@[simp] theorem mem_matchCommon {G : SimpleGraph V} {a b c : V} :
    c ∈ matchCommon G a b ↔ G.Adj a c ∧ G.Adj b c := by simp [matchCommon]

def blockedPairs (G : SimpleGraph V) : Finset (V×V) :=
  univ.filter (fun p : V×V => p.1 ≠ p.2 ∧ ¬Strong G p.1 p.2)

def largeBlocked (G : SimpleGraph V) : Finset (V×V) :=
  (blockedPairs G).filter (fun p => 4*bigK+4 ≤ C G p.1 p.2)

def lowBlocked (G : SimpleGraph V) (L : ℕ) : Finset (V×V) :=
  (blockedPairs G).filter (fun p => C G p.1 p.2 ≤ L)

/-- Poor options available to charge at an ordered pair. Every such choice is an actual
neighbor of the second label, in addition to being a neighbor of the first. -/
def poorChoices (G : SimpleGraph V) (k : ℕ) (a b : V) : Finset V :=
  (matchCommon G a b).filter (fun c => ¬PathPack G k b c)

theorem card_poorChoices_add_eligible (G : SimpleGraph V) (k : ℕ) (a b : V) :
    C G a b ≤ (poorChoices G k a b).card + (Eligible G k a b).card := by
  classical
  have hsub : (matchCommon G a b).filter (fun c => PathPack G k b c) ⊆ Eligible G k a b := by
    intro c hc
    obtain ⟨hc,hp⟩ := mem_filter.mp hc
    obtain ⟨hac,hbc⟩ := mem_matchCommon.mp hc
    exact mem_filter.mpr ⟨mem_univ _,hbc.ne.symm,hac,hp⟩
  have h := card_filter_add_card_filter_not (s := matchCommon G a b) (fun c => PathPack G k b c)
  change _ + (poorChoices G k a b).card = C G a b at h
  have := card_le_card hsub
  omega

/-- For fixed poor endpoints, at most `2*k` centers `a` can be charged with
`C(a,b)>2*k+1`. The endpoints need not even be adjacent. -/
theorem poor_high_centers_le {G : SimpleGraph V} {k : ℕ} {b c : V} (h : ¬ PathPack G k b c) :
    (univ.filter (fun a => a ≠ b ∧ G.Adj a c ∧ 2*k+1 < C G a b)).card ≤ 2*k := by
  classical
  obtain ⟨W,hW,hit⟩ := pathPack_transversal h
  refine (card_le_card (t := W) ?_).trans hW
  intro a ha
  obtain ⟨hab,hac,hC⟩ := (mem_filter.mp ha).2
  by_contra hn
  have inc : matchCommon G a b ⊆ insert c W := by
    intro z hz
    by_cases e : z = c
    · simp [e]
    · obtain ⟨haz,hbz⟩ := mem_matchCommon.mp hz
      apply mem_insert_of_mem
      exact (hit z a hbz.ne.symm e hab hac.ne hbz haz.symm hac).resolve_right hn
  have hh := (card_le_card inc).trans (card_insert_le c W)
  rw [card_matchCommon] at hh
  omega

/-- The ordered actual edge finset, counted in exactly the normalization of `Darts`. -/
def matchDarts (G : SimpleGraph V) : Finset (V×V) := univ.filter fun p => G.Adj p.1 p.2

@[simp] theorem card_matchDarts (G : SimpleGraph V) : (matchDarts G).card = Darts G := by
  classical
  unfold matchDarts Darts
  rw [card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [← card_filter, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- Sum of codegrees over all ordered large strongly blocked pairs. -/
theorem sum_largeBlocked_le (G : SimpleGraph V) :
    (∑ p ∈ largeBlocked G, C G p.1 p.2) ≤ 4*bigK*Darts G := by
  classical
  let P := largeBlocked G
  let T := (matchDarts G).filter (fun q => ¬PathPack G bigK q.1 q.2)
  let F (p : V×V) := (poorChoices G bigK p.1 p.2).image (Prod.mk p.2)
  let centers (q : V×V) := univ.filter (fun a => a ≠ q.1 ∧ G.Adj a q.2 ∧ 2*bigK+1 < C G a q.1)
  let H (q : V×V) := (centers q).image (fun a => (a,q.1))
  have inc : ∀ p ∈ P, ∀ q ∈ F p, q ∈ T ∧ p ∈ H q := by
    rintro ⟨a,b⟩ hp _ hq
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hq
    obtain ⟨hCbc,hpoor⟩ := mem_filter.mp hc
    obtain ⟨hac,hbc⟩ := mem_matchCommon.mp hCbc
    obtain ⟨hp0,hlarge⟩ := mem_filter.mp hp
    obtain ⟨hab,_⟩ := (mem_filter.mp hp0).2
    constructor
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hbc⟩, hpoor⟩
    · apply mem_image.mpr
      refine ⟨a,mem_filter.mpr ⟨mem_univ _,hab,hac,?_⟩, rfl⟩
      exact lt_of_lt_of_le (by decide : 2*bigK+1 < 4*bigK+4) hlarge
  have hc (p : V×V) (hp : p ∈ P) : C G p.1 p.2 ≤ 2*(F p).card := by
    rw [show (F p).card = (poorChoices G bigK p.1 p.2).card from
      card_image_of_injective _ (Prod.mk_right_injective _)]
    obtain ⟨hp0,hl⟩ := mem_filter.mp hp
    obtain ⟨_,hb⟩ := (mem_filter.mp hp0).2
    have he : (Eligible G bigK p.1 p.2).card < bigK := lt_of_not_ge hb
    have hc' := card_poorChoices_add_eligible G bigK p.1 p.2
    omega
  have hcap (q : V×V) (hq : q ∈ T) : (H q).card ≤ 2*bigK :=
    card_image_le.trans (poor_high_centers_le (mem_filter.mp hq).2)
  have hT : T.card ≤ Darts G := (card_filter_le _ _).trans_eq (card_matchDarts G)
  calc
    _ ≤ ∑ p ∈ P, 2*(F p).card := sum_le_sum hc
    _ = 2 * ∑ p ∈ P, (F p).card := (mul_sum ..).symm
    _ ≤ 2 * ∑ q ∈ T, (H q).card := Nat.mul_le_mul_left _ (match_card_swap_le P T F H inc)
    _ ≤ 2 * ∑ _ ∈ T, 2*bigK := Nat.mul_le_mul_left _ (sum_le_sum hcap)
    _ = 4*bigK*T.card := by simp; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hT

/-- Second factorial moment on *all* strongly blocked ordered pairs. -/
theorem sum_blocked_sq_le (G : SimpleGraph V) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    (∑ p ∈ blockedPairs G, C G p.1 p.2 * (C G p.1 p.2 - 1)) ≤
      (4*bigK+4)^2*(Fintype.card V)^2 + (4*bigK*Darts G)*Δ := by
  classical
  let L := 4*bigK+4
  let small := (blockedPairs G).filter (fun p => ¬L ≤ C G p.1 p.2)
  let w (p : V×V) := C G p.1 p.2 * (C G p.1 p.2 - 1)
  have split : (∑ p ∈ largeBlocked G, w p) + (∑ p ∈ small, w p) = ∑ p ∈ blockedPairs G, w p :=
    sum_filter_add_sum_filter_not ..
  have hsm : (∑ p ∈ small, w p) ≤ L^2*(Fintype.card V)^2 := by
    have hc (p : V×V) (hp : p ∈ small) : w p ≤ L^2 := by
      have hl := (lt_of_not_ge (mem_filter.mp hp).2).le
      exact (Nat.mul_le_mul hl ((Nat.sub_le ..).trans hl)).trans_eq (sq _).symm
    have hN : small.card ≤ (Fintype.card V)^2 := by simpa [sq] using card_le_univ small
    exact (sum_le_sum hc).trans (by simpa [Nat.mul_comm] using (Nat.mul_le_mul_left (L^2) hN))
  have hlg : (∑ p ∈ largeBlocked G, w p) ≤ (4*bigK*Darts G)*Δ := by
    calc
      _ ≤ ∑ p ∈ largeBlocked G, C G p.1 p.2 * Δ := by
        apply sum_le_sum
        intro p _
        have hd : C G p.1 p.2 ≤ G.degree p.1 := card_le_card inter_subset_left
        exact Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans (hd.trans (hΔ _)))
      _ = _ := (sum_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (sum_largeBlocked_le G)
  exact split.symm.le.trans ((Nat.add_le_add hlg hsm).trans_eq (Nat.add_comm ..))

/-- Any admissible ordered square forces the primary's matching to be nonempty; it need
not use the given secondary pair, but it must meet the pair. -/
theorem matchF_nonempty_of_strong {G : SimpleGraph V} {y z a b : V}
    (hyz : y ≠ z) (hab : a ≠ b) (ha : a ∈ matchCommon G y z) (hb : b ∈ matchCommon G y z)
    (hs : Strong G a b) : (matchF G y z).Nonempty := by
  by_contra hn
  have he := not_nonempty_iff_eq_empty.mp hn
  have hU : unmatchedF G y z = matchCommon G y z := by simp [unmatchedF, he, matchedEnds, matchCommon]
  exact (unmatched_not_strong hyz (hU ▸ ha) (hU ▸ hb) hab) hs

/-- Reroot each square on an ordered pair of *unmatched* common neighbors. The reversed
primary pair is then a pair of distinct common neighbors of an ordered blocked pair. -/
theorem sum_unmatched_pairs_le (G : SimpleGraph V) :
    (∑ p ∈ (univ : Finset V).offDiag, unmatched G p.1 p.2 * (unmatched G p.1 p.2 - 1)) ≤
      ∑ p ∈ blockedPairs G, C G p.1 p.2 * (C G p.1 p.2 - 1) := by
  classical
  have hs := match_card_swap_le (univ : Finset V).offDiag (blockedPairs G)
    (fun p => (unmatchedF G p.1 p.2).offDiag) (fun q => (matchCommon G q.1 q.2).offDiag) (by
      rintro ⟨y,z⟩ hprim ⟨a,b⟩ hsec
      have hyz := (mem_offDiag.mp hprim).2.2
      obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hsec
      obtain ⟨hya,hza,_⟩ := unmatchedF_spec ha
      obtain ⟨hyb,hzb,_⟩ := unmatchedF_spec hb
      exact ⟨mem_filter.mpr ⟨mem_univ _,hab,unmatched_not_strong hyz ha hb hab⟩,
        mem_offDiag.mpr ⟨mem_matchCommon.mpr ⟨hya.symm,hyb.symm⟩,
          mem_matchCommon.mpr ⟨hza.symm,hzb.symm⟩,hyz⟩⟩)
  simpa only [offDiag_card, ← Nat.mul_sub_one, card_matchCommon, unmatched] using hs

/-- A usable square-moment bound, including primaries with exactly one unmatched label. -/
theorem sum_unmatched_sq_le (G : SimpleGraph V) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    (∑ p ∈ (univ : Finset V).offDiag, unmatched G p.1 p.2 ^ 2) ≤ (Fintype.card V)^2 +
      2*((4*bigK+4)^2*(Fintype.card V)^2 + (4*bigK*Darts G)*Δ) := by
  classical
  let D := (univ : Finset V).offDiag
  let r (p : V×V) := unmatched G p.1 p.2
  have hfac (m : ℕ) : m^2 ≤ 1 + 2*(m*(m-1)) := by
    cases m with
    | zero => decide
    | succ n => simp only [Nat.succ_sub_one]; nlinarith [Nat.zero_le (n*n)]
  have hD : D.card ≤ (Fintype.card V)^2 := by simpa [sq] using card_le_univ D
  have hsum := (sum_unmatched_pairs_le G).trans (sum_blocked_sq_le G Δ hΔ)
  calc
    _ ≤ ∑ p ∈ D, (1 + 2*(r p*(r p-1))) := sum_le_sum fun p _ => hfac (r p)
    _ = D.card + 2*(∑ p ∈ D, r p*(r p-1)) := by rw [sum_add_distrib, mul_sum]; simp
    _ ≤ _ := Nat.add_le_add hD (Nat.mul_le_mul_left _ hsum)

end E713.Port
