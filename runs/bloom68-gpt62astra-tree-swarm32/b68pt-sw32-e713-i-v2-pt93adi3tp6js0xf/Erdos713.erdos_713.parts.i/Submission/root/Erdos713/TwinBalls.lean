import FormalConjecturesUtil

/-! Finite metric-ball estimates from stable graph two-walks. -/

open Finset SimpleGraph
open scoped BigOperators
namespace Lac713
namespace TwinBalls

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Common neighbors. -/
def common (x z : V) := G.neighborFinset x ∩ G.neighborFinset z

/-- Neighborhood discrepancy, i.e. cardinality of the symmetric difference. -/
def dist (y v : V) := ((G.neighborFinset y) \ (G.neighborFinset v)).card +
  ((G.neighborFinset v) \ (G.neighborFinset y)).card

/-- The full closed discrepancy ball about `y`. -/
def ball (y : V) (r : ℕ) := univ.filter fun v => dist G y v ≤ r

variable (Q : V → V → Finset V)

/-- Bad endpoint pairs at a specified center. -/
def fails (t s : ℕ) (y x z : V) : Bool := decide (¬ (
    t ≤ (Q y z).card + s ∧ (Q y z).card ≤ t+s ∧
    (Q y z \ G.neighborFinset x).card ≤ s))

/-- Number of bad centered ordered two-walks. -/
def failures (t s : ℕ) (y : V) : ℕ :=
  ∑ z ∈ G.neighborFinset y, ∑ x ∈ G.neighborFinset y, if fails G Q t s y x z then 1 else 0

private lemma sums_of_two_cuts {S A : Finset V} :
    (∑ v ∈ S, (A \ G.neighborFinset v).card) =
    ∑ x ∈ A, (S \ G.neighborFinset x).card := by
  classical
  have hx (B : Finset V) (y : V) : (B \ G.neighborFinset y).card =
      ∑ z ∈ B, if G.Adj y z then 0 else 1 := by
    rw [sdiff_eq_filter, card_filter]
    exact sum_congr rfl fun z _ => by by_cases h : G.Adj y z <;> simp [h]
  simp_rw [hx]
  rw [sum_comm]; congr! 2 with a ha b hb; simp only [G.adj_comm b a]

private lemma sums_of_two_meets {S A : Finset V} :
    (∑ v ∈ S, (A ∩ G.neighborFinset v).card) =
    ∑ x ∈ A, (S ∩ G.neighborFinset x).card := by
  classical
  have hx (B : Finset V) (y : V) : (B ∩ G.neighborFinset y).card =
      ∑ z ∈ B, if G.Adj y z then 1 else 0 := by
    have he : B ∩ G.neighborFinset y = B.filter (G.Adj y) := by ext; simp
    rw [he, card_filter]
  simp_rw [hx]
  rw [sum_comm]; congr! 2 with a ha b hb; simp only [G.adj_comm b a]

/-- A pivot whose failure count is controlled by Markov's bound. The outputs are the
size window and total discrepancy from neighborhoods of all first endpoints. -/
theorem exists_core {t s w : ℕ} {y : V} (hw : w < G.degree y)
    (hf : failures G Q t s y ≤ G.degree y * w) :
    ∃ z ∈ G.neighborFinset y, t ≤ (Q y z).card + s ∧
      (Q y z).card ≤ t+s ∧
      (∑ v ∈ Q y z, (G.neighborFinset y \ G.neighborFinset v).card) ≤
        G.degree y*s + w*(t+s) := by
  classical
  let N := G.neighborFinset y
  let bad (z : V) := N.filter fun x => fails G Q t s y x z
  have hf' : (∑ z ∈ N, (bad z).card) ≤ ∑ _ ∈ N, w := by
    simp only [bad, card_filter, N, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul,
      Nat.cast_id]
    exact hf
  have hne : N.Nonempty := card_pos.mp (by simpa only [N,card_neighborFinset_eq_degree] using (show 0 < G.degree y by omega))
  obtain ⟨z,hz,hb⟩ := exists_le_of_sum_le hne hf'
  obtain ⟨x,hx,hgood⟩ : ∃ x ∈ N, ¬fails G Q t s y x z := by
    by_contra! hc
    have he : bad z = N := filter_eq_self.mpr hc
    rw [he] at hb; simp [N] at hb; omega
  have hsizes := (show t ≤ (Q y z).card + s ∧ (Q y z).card ≤ t+s ∧
      (Q y z \ G.neighborFinset x).card ≤ s by
    simpa [fails] using hgood)
  refine ⟨z,hz,hsizes.1,hsizes.2.1, ?_⟩
  rw [sums_of_two_cuts]
  calc
    _ ≤ ∑ u ∈ N, (s + if fails G Q t s y u z then t+s else 0) := by
      refine sum_le_sum fun u hu => ?_
      by_cases hbad : fails G Q t s y u z
      · simp [hbad]
        have := card_le_card (sdiff_subset (s := Q y z) (t := G.neighborFinset u))
        omega
      · have hg : (Q y z \ G.neighborFinset u).card ≤ s := by
          have : ¬ ¬ (t ≤ (Q y z).card + s ∧ (Q y z).card ≤ t+s ∧
              (Q y z \ G.neighborFinset u).card ≤ s) := by
            simpa only [fails, decide_eq_true_eq] using hbad
          exact (not_not.mp this).2.2
        simpa [hbad] using hg
    _ = G.degree y*s + (bad z).card*(t+s) := by
      rw [sum_add_distrib, ← sum_filter]
      simp [N,bad]
    _ ≤ _ := by gcongr

/-- The high-tail estimate for a nonnegative integer summand on a finite set. -/
private theorem card_filter_gt {ι : Type*} (A : Finset ι) (f : ι → ℕ) (b : ℕ) :
    (A.filter fun i => b < f i).card ≤ (∑ i ∈ A, f i)/(b+1) := by
  classical
  apply (Nat.le_div_iff_mul_le (by omega : 0 < b+1)).mpr
  calc
    _ = ∑ _i ∈ A.filter (fun i => b < f i), (b+1) := by simp
    _ ≤ ∑ i ∈ A.filter (fun i => b < f i), f i := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

/-- A large discrepancy ball of vertices of near-maximal degree about a typical center. -/
theorem lower_ball {t s w Dlo Dhi r : ℕ} {y : V}
    (hhi : ∀ v, G.degree v ≤ Dhi) (hlo : Dlo ≤ G.degree y) (hw : w < Dlo)
    (hf : failures G Q t s y ≤ Dlo*w) :
    t ≤ ((ball G y (2*r + Dhi - Dlo)).filter (fun v => Dlo-r ≤ G.degree v)).card +
          s + (Dhi*s+w*(t+s))/(r+1) := by
  classical
  obtain ⟨z,_,hs,_,hm⟩ := exists_core G Q (hw.trans_le hlo) (hf.trans (Nat.mul_le_mul_right w hlo))
  let m (v : V) := (G.neighborFinset y \ G.neighborFinset v).card
  have hmark := card_filter_gt (Q y z) m r
  have hsum : (∑ v ∈ Q y z, m v) ≤ Dhi*s+w*(t+s) := hm.trans (by gcongr; exact hhi y)
  have ht := hmark.trans (Nat.div_le_div_right hsum)
  have part := card_filter_add_card_filter_not (s := Q y z) (fun v => r < m v)
  have hgood : ((Q y z).filter (fun v => ¬r < m v)).card ≤
      ((ball G y (2*r + Dhi-Dlo)).filter (fun v => Dlo-r ≤ G.degree v)).card := by
    apply card_le_card
    intro v hv
    have hdir : (G.neighborFinset y \ G.neighborFinset v).card ≤ r := by
      exact not_lt.mp (mem_filter.mp hv).2
    have ha := card_sdiff_add_card_inter (G.neighborFinset y) (G.neighborFinset v)
    have hb := card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset y)
    rw [inter_comm] at hb
    rw [card_neighborFinset_eq_degree] at ha hb
    have := hhi v
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · dsimp only [dist]; omega
    · omega
  omega

/-- An upper bound on a larger full ball, without degree restrictions on its members. -/
theorem upper_ball {t s w Dlo Dhi R K : ℕ} {y : V}
    (hhi : G.degree y ≤ Dhi) (hlo : Dlo ≤ G.degree y) (hw : w < Dlo)
    (hf : failures G Q t s y ≤ Dlo*w) (hK : K+R ≤ Dlo)
    (hHeavy : ∀ x ∈ G.neighborFinset y, ∀ v ∈ G.neighborFinset x,
      K ≤ (common G y v).card → v ∈ Q y x) :
    (ball G y R).card * (Dlo-w-R) ≤ (t+s)*Dhi := by
  classical
  let N := G.neighborFinset y
  let X := N.filter fun x => (Q y x).card ≤ t+s
  let B := ball G y R
  have hsize : G.degree y ≤ X.card + w := by
    let bad := N.filter fun z => ¬(Q y z).card ≤ t+s
    have htb : bad.card * G.degree y ≤ failures G Q t s y := calc
      _ = ∑ z ∈ N, if ¬(Q y z).card ≤ t+s then G.degree y else 0 := by
        rw [← sum_filter]; simp [bad]
      _ ≤ _ := by
        apply sum_le_sum; intro z hz
        by_cases hc : (Q y z).card ≤ t+s
        · simp [hc]
        · simp [hc, fails]
    have htb' := htb.trans <| hf.trans (Nat.mul_le_mul_right w hlo)
    rw [mul_comm (G.degree y)] at htb'
    have hb := Nat.le_of_mul_le_mul_right htb' (show 0<G.degree y by omega)
    have hp := card_filter_add_card_filter_not (s := N) (fun z => (Q y z).card ≤ t+s)
    change X.card + bad.card = N.card at hp
    have hN : N.card = G.degree y := card_neighborFinset_eq_degree _ _
    omega
  have hmiss (v : V) (hv : v ∈ B) : (N \ G.neighborFinset v).card ≤ R := by
    have hv' : dist G y v ≤ R := (mem_filter.mp hv).2
    dsimp [dist] at hv'
    change (G.neighborFinset y \ G.neighborFinset v).card ≤ R
    omega
  have hex (x : V) (hx : x ∈ X) : (B ∩ G.neighborFinset x).card ≤ t+s := by
    refine (card_le_card (t := Q y x) ?_).trans (mem_filter.mp hx).2
    intro v hv
    have hy := card_sdiff_add_card_inter (G.neighborFinset y) (G.neighborFinset v)
    rw [card_neighborFinset_eq_degree] at hy
    apply hHeavy x (mem_filter.mp hx).1 v (mem_inter.mp hv).2
    dsimp only [common]
    have hh := hmiss v (mem_inter.mp hv).1
    dsimp only [N] at hh
    omega
  calc
    _ = ∑ _v ∈ B, (Dlo-w-R) := by simp [B]
    _ ≤ ∑ v ∈ B, (X ∩ G.neighborFinset v).card := by
      refine sum_le_sum fun v hv => ?_
      have hc : (X \ G.neighborFinset v).card ≤ R := (card_le_card
        (sdiff_subset_sdiff_left _ (filter_subset _ _))).trans (hmiss v hv)
      have hh := card_sdiff_add_card_inter X (G.neighborFinset v)
      omega
    _ = ∑ x ∈ X, (B ∩ G.neighborFinset x).card := sums_of_two_meets G
    _ ≤ X.card * (t+s) := by simpa using X.sum_le_card_nsmul _ (t+s) hex
    _ ≤ _ := by
      rw [mul_comm]; gcongr
      exact (card_filter_le _ _).trans ((card_neighborFinset_eq_degree _ _).le.trans hhi)

/-- The centers where the lower degree bound holds and the failure count is small. -/
def centers (t s w Dlo : ℕ) := univ.filter fun y => Dlo ≤ G.degree y ∧ failures G Q t s y ≤ Dlo*w

/-- The count of omitted centers, in terms of total degree deficit and total failed walks. -/
theorem centers_omission {t s w Dlo Dhi : ℕ} (hhi : ∀ v, G.degree v ≤ Dhi) (hlo : Dlo ≤ Dhi) :
    Fintype.card V ≤ (centers G Q t s w Dlo).card +
      (Fintype.card V*Dhi - ∑ y, G.degree y)/(Dhi-Dlo+1) +
      (∑ y, failures G Q t s y)/(Dlo*w+1) := by
  classical
  let A := (univ : Finset V).filter (fun v => Dhi-Dlo < Dhi-G.degree v)
  let B := (univ : Finset V).filter (fun v => Dlo*w < failures G Q t s v)
  let Y := centers G Q t s w Dlo
  have hsum : (∑ v, (Dhi-G.degree v)) = Fintype.card V*Dhi - ∑ y, G.degree y := by
    rw [sum_tsub_distrib]; · simp
    exact fun v _ => hhi v
  have ha := card_filter_gt (univ : Finset V) (fun v => Dhi-G.degree v) (Dhi-Dlo)
  rw [hsum] at ha
  have hb := card_filter_gt (univ : Finset V) (fun v => failures G Q t s v) (Dlo*w)
  change A.card ≤ _ at ha
  change B.card ≤ _ at hb
  have hcover : (univ : Finset V) ⊆ Y ∪ (A ∪ B) := by
    intro y _
    by_cases h1 : Dlo ≤ G.degree y
    · by_cases h2 : failures G Q t s y ≤ Dlo*w
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h1,h2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
  have hA := (card_le_card hcover).trans (card_union_le Y (A∪B))
  have hB := card_union_le A B
  rw [card_univ] at hA
  change Fintype.card V ≤ Y.card + _ + _
  omega

/-- Bundle the good set and both uniform bounds on balls at its members. Here `R` is any
chosen large radius, e.g. eight times the small radius. The argument `Q y x` is the
local near-clone prototype set, without any requirement to use a specific heavy relation. -/
theorem ball_estimates {t s w Dlo Dhi r R K : ℕ}
    (hhi : ∀ v, G.degree v ≤ Dhi) (hlo : Dlo ≤ Dhi) (hw : w<Dlo) (hK : K+R≤Dlo)
    (hHeavy : ∀ y, ∀ x ∈ G.neighborFinset y, ∀ v ∈ G.neighborFinset x,
      K ≤ (common G y v).card → v ∈ Q y x) :
    ∃ Y : Finset V,
      Fintype.card V ≤ Y.card + (Fintype.card V*Dhi - ∑ y, G.degree y)/(Dhi-Dlo+1) +
        (∑ y, failures G Q t s y)/(Dlo*w+1) ∧
      ∀ y ∈ Y, Dlo ≤ G.degree y ∧
        t ≤ ((ball G y (2*r + Dhi-Dlo)).filter fun v => Dlo-r ≤ G.degree v).card + s +
             (Dhi*s + w*(t+s))/(r+1) ∧
        (ball G y R).card * (Dlo-w-R) ≤ (t+s)*Dhi := by
  refine ⟨centers G Q t s w Dlo, centers_omission G Q hhi hlo, ?_⟩
  intro y hy
  obtain ⟨hl,hf⟩ := (mem_filter.mp hy).2
  exact ⟨hl,lower_ball G Q hhi hl hw hf, upper_ball G Q (hhi y) hl hw hf hK (hHeavy y)⟩

/-- Turn a close-to-common-neighborhood statement into a success for the bad-walk counter.
`C` may be any finset contained in the first endpoint's neighborhood. -/
theorem not_fails_of_close {t s : ℕ} {y x z : V} {C : Finset V}
    (hc : C ⊆ G.neighborFinset x) (hlo : t ≤ (Q y z).card+s) (hhi : (Q y z).card ≤ t+s)
    (hd : (Q y z \ C).card ≤ s) : ¬fails G Q t s y x z := by
  have hds : (Q y z \ G.neighborFinset x).card ≤ s :=
    (card_le_card (sdiff_subset_sdiff_right _ hc)).trans hd
  simp [fails,hlo,hhi,hds]

end TwinBalls
end Lac713
