import Submission.LayerCharges

/-!
# Catalogs for actual private mixed alignments

At each light layer and fixed owner slot the two nonowners occupy one opposite-coordinate
ball. We partition the actual marks by that ball, omit singleton classes, and record the
precise cap and energy inequalities. No partiteness or disjoint-role assumption is needed.
-/

noncomputable section
namespace Erdos104.GaugeLayer
namespace Diagram

open Finset
attribute [local instance] Classical.propDecidable Classical.decEq

variable {F I E V : Type*} [Field F] [Fintype I] [Fintype E] [Fintype V]
variable (D : Diagram F I E) (o : V → Ord F) {R : ℕ}

/-- The true private events with owner slot `a`. -/
def pEvents (M : ℕ) (a : Fin 3) (l : D.layer V R) : Finset E :=
  univ.filter (fun e => D.light o M l ∧ D.Private (o l.1) l.2 e a)

/-- Catalog of possible owners. Empty at a macro layer. -/
def pOwners (M : ℕ) (l : D.layer V R) : Finset I :=
  if D.light o M l then D.pool (o l.1) l.2 else ∅

/-- Class with the specified ball tag; empty unless the class is realized by at least two
sites. This last condition prevents charging diagonal pair agreements. -/
def pClass (l : D.layer V R) (g : Set I) : Finset I :=
  let S := univ.filter (fun i => D.ballTag (o l.1) l.2 i = g)
  if 2 ≤ S.card then S else ∅

/-- The actual marks in the cell `l,g`. Partner positions are the other two slots in cyclic
order. -/
def pCell (M : ℕ) (a : Fin 3) (l : D.layer V R) (g : Set I) : Finset E :=
  (D.pEvents o M a l).filter (fun e => D.ballTag (o l.1) l.2 (D.site e (a+1)) = g)

private lemma slots (a : Fin 3) : a ≠ a+1 ∧ a ≠ a+2 ∧ a+1 ≠ a+2 := by
  fin_cases a <;> decide

private lemma event_data {M : ℕ} {a : Fin 3} {l : D.layer V R} {e : E}
    (he : e ∈ D.pEvents o M a l) :
    D.site e a ∈ D.pOwners o M l ∧ D.Private (o l.1) l.2 e a := by
  obtain ⟨hm,hp⟩ := (mem_filter.mp he).2
  constructor
  · have hh := hp.owner
    simp only [pOwners, hm, ↓reduceIte, pool, mem_filter, mem_univ, true_and]
    exact lt_of_le_of_lt (Nat.div_le_self ..) hh
  · exact hp

/-- A private mark belongs to an actual catalog in every slot, and is genuinely mixed. -/
theorem pCell_geometry {M : ℕ} {a : Fin 3} {l : D.layer V R} {g : Set I} {e : E}
    (he : e ∈ D.pCell o M a l g) :
    D.site e a ∈ D.pOwners o M l ∧ D.site e (a+1) ∈ D.pClass o l g ∧
    D.site e (a+2) ∈ D.pClass o l g ∧ D.Mixed (o l.1) e := by
  obtain ⟨he,hb⟩ := mem_filter.mp he
  obtain ⟨ho,hp⟩ := D.event_data o he
  obtain ⟨h1,h2,h3⟩ := slots a
  let S := univ.filter (fun i => D.ballTag (o l.1) l.2 i = g)
  have hc : D.ballTag (o l.1) l.2 (D.site e (a+2)) = g := by
    rw [← hb]
    apply D.ballTag_eq_iff.mpr
    have hh := hp.contact _ _ h2 h1 h3.symm
    exact Or.inr (by omega)
  have hbS : D.site e (a+1) ∈ S := mem_filter.mpr ⟨mem_univ _,hb⟩
  have hcS : D.site e (a+2) ∈ S := mem_filter.mpr ⟨mem_univ _,hc⟩
  have hS : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨_,hbS,_,hcS,(D.site_inj e).ne h3⟩
  have hs' : D.pClass o l g = S := if_pos hS
  rw [hs']
  exact ⟨ho,hbS,hcS,hp.mixed⟩

/-- A generic pair-cap estimate for arbitrary marked and site subsets. -/
theorem bounded_pair {K : ℕ} (h : D.PairCap K) (a b : Fin 3) (hab : a ≠ b)
    (S : Finset E) (A B : Finset I) (hmap : ∀ e ∈ S, D.site e a ∈ A ∧ D.site e b ∈ B) :
    S.card ≤ K*A.card*B.card := by
  rw [mul_assoc, ← card_product]
  apply card_le_mul_card_image_of_maps_to (f := fun e => (D.site e a,D.site e b))
    (fun e he => mem_product.mpr (hmap e he))
  rintro ⟨i,j⟩ _
  calc
    _ ≤ (univ.filter (fun e => D.site e a = i ∧ D.site e b = j)).card := by
      apply card_le_card; intro e he
      exact mem_filter.mpr ⟨mem_univ _, Prod.mk.inj (mem_filter.mp he).2⟩
    _ ≤ K := by
      rw [card_filter]
      apply le_trans _ (h a b hab i j); apply Eq.le
      apply sum_congr rfl; intro e _
      by_cases hh : D.site e a = i ∧ D.site e b = j <;> simp [χ,hh]

/-- All three catalog-pair upper bounds; the two partner catalogs are the *same* class. -/
theorem pCell_pair {K : ℕ} (hc : D.PairCap K) (M : ℕ) (a : Fin 3) (l : D.layer V R) (g : Set I) :
    let m := (D.pCell o M a l g).card
    let O := (D.pOwners o M l).card
    let P := (D.pClass o l g).card
    m ≤ K*O*P ∧ m ≤ K*P*P := by
  constructor
  · apply D.bounded_pair hc a (a+1) (slots a).1
    exact fun e he => ⟨(D.pCell_geometry o he).1,(D.pCell_geometry o he).2.1⟩
  · apply D.bounded_pair hc (a+1) (a+2) (slots a).2.2
    exact fun e he => ⟨(D.pCell_geometry o he).2.1,(D.pCell_geometry o he).2.2.1⟩

/-- Hereditary pointwise sparsity may be invoked on the actual marks using at most `O+P`
sites, independent of the number of sites in other cells. -/
theorem pCell_mixed {Q : ℕ → ℕ} (hq : Monotone Q) (M : ℕ) (a : Fin 3) (l : D.layer V R) (g : Set I)
    (h : ∀ S : Finset I,
      (univ.filter (fun e => D.Mixed (o l.1) e ∧ ∀ b, D.site e b ∈ S)).card ≤ Q S.card) :
    (D.pCell o M a l g).card ≤ Q ((D.pOwners o M l).card + (D.pClass o l g).card) := by
  let S := D.pOwners o M l ∪ D.pClass o l g
  apply le_trans _ ((h S).trans <| hq (card_union_le ..))
  apply card_le_card
  intro e he
  obtain ⟨ho,hb,hc,hmix⟩ := D.pCell_geometry o he
  refine mem_filter.mpr ⟨mem_univ _,hmix,fun k => ?_⟩
  have ck : k=a ∨ k=a+1 ∨ k=a+2 := by fin_cases k <;> fin_cases a <;> decide
  rcases ck with (rfl|rfl|rfl)
  · exact mem_union_left _ ho
  · exact mem_union_right _ hb
  · exact mem_union_right _ hc

/-- Exact equality between the private term in the signed estimate and the sum of filled
partner cells. -/
theorem pCell_total (M : ℕ) (a : Fin 3) :
    (∑ l : D.layer V R, ∑ g : Set I, (D.pCell o M a l g).card) = D.privateMass (R:=R) o M a := by
  apply sum_congr rfl; intro l _
  have hrec : ∑ g : Set I, (D.pCell o M a l g).card = (D.pEvents o M a l).card := by
    symm
    exact card_eq_sum_card_fiberwise (f := fun e => D.ballTag (o l.1) l.2 (D.site e (a+1)))
      (s := D.pEvents o M a l) (t := univ) (fun _ _ => mem_univ _)
  rw [hrec, pEvents, card_filter]
  apply sum_congr rfl; intro e _
  by_cases h : D.light o M l ∧ D.Private (o l.1) l.2 e a <;> simp [χ,h]

/-- Owner catalog budget, without a factor from the number of places or layers. -/
theorem pOwners_sum (M : ℕ) :
    ∑ l : D.layer V R, (D.pOwners o M l).card ≤ 2 * ∑ v, ∑ i, (o v).pole (D.z i) := by
  apply le_trans _ (D.pool_budget (R:=R) o)
  apply sum_le_sum; intro l _; dsimp only [pOwners]; split <;> simp

/-- Partner catalogs at one layer are disjoint. -/
theorem pClass_total (l : D.layer V R) :
    (∑ g : Set I, (D.pClass o l g).card) ≤ Fintype.card I := by
  calc
    _ ≤ ∑ g : Set I, (univ.filter (fun i => D.ballTag (o l.1) l.2 i = g)).card := by
      apply sum_le_sum; intro g _; unfold pClass; dsimp only; split <;> simp
    _ = _ := by rw [sum_card_fiberwise_eq_card_filter]; simp

/-- Cross-catalog budget for both partner roles. Grouping them into the *same* catalog,
possibly with identical role lists, still costs only off-diagonal coincidences. -/
theorem pClass_energy (H : ℕ)
    (hH : ∀ i j, i ≠ j → ∑ v, ((o v).val (D.w i-D.w j)).toNat ≤ H) :
    (∑ l : D.layer V R, ∑ g : Set I, (D.pClass o l g).card^2) ≤
      2*(Fintype.card I*(Fintype.card I-1)*H) := by
  apply le_trans _ (Nat.mul_le_mul_left 2 (D.agreement_budget (R:=R) o H hH))
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  let f : I → Set I := D.ballTag (o l.1) l.2
  let S g := univ.filter (fun i => f i = g)
  have hG (g : Set I) (i : I) (hi : i ∈ S g) :
      Erdos104.OwnerBall.otherCount f i = (S g).card - 1 := by
    have he := (mem_filter.mp hi).2
    simp only [Erdos104.OwnerBall.otherCount, Erdos104.OwnerBall.block, he, S]
  have Hrow (g : Set I) : (D.pClass o l g).card^2 ≤
      2 * ∑ i ∈ S g, Erdos104.OwnerBall.otherCount f i := by
    rw [sum_congr rfl (hG g),sum_const,nsmul_eq_mul]
    change (if 2 ≤ (S g).card then S g else ∅).card^2 ≤ _
    split
    · rename_i hh
      calc _ = (S g).card*(S g).card := sq _
           _ ≤ (S g).card * (2 * ((S g).card-1)) := by gcongr; omega
           _ = _ := by simp only [Nat.cast_id]; ring
    · simp
  calc
    _ ≤ ∑ g : Set I, 2 * ∑ i ∈ S g, Erdos104.OwnerBall.otherCount f i := sum_le_sum fun g _ => Hrow g
    _ = _ := by rw [←mul_sum, sum_fiberwise_of_maps_to (g := f) (fun _ _ => mem_univ _)]

/-- Events at a layer with at most `s` owners: these are the bounded-owner input to the
scalar contact estimate. -/
def boundedEvents (M s : ℕ) (a : Fin 3) (l : D.layer V R) : Finset E :=
  if (D.pOwners o M l).card ≤ s then D.pEvents o M a l else ∅

private lemma bounded_data {M s : ℕ} {a : Fin 3} {l : D.layer V R} {e : E}
    (h : e ∈ D.boundedEvents o M s a l) :
    (D.pOwners o M l).card ≤ s ∧ D.site e a ∈ D.pOwners o M l ∧ D.Private (o l.1) l.2 e a := by
  unfold boundedEvents at h
  split at h
  · rename_i hh; exact ⟨hh,D.event_data o h⟩
  · simp at h

/-- Each bounded-owner event is an actual doubled-depth contact, including `t=0`. -/
theorem bounded_precision {M s : ℕ} {a : Fin 3} {l : D.layer V R} {e : E}
    (h : e ∈ D.boundedEvents o M s a l) :
    2 * ((l.2.val/2+1 : ℕ) : ℤ) ≤ (o l.1).val (D.w (D.site e (a+1))-D.w (D.site e (a+2))) :=
  (D.bounded_data o h).2.2.contact _ _ (slots a).1 (slots a).2.1 (slots a).2.2

private theorem bounded_incidence {K : ℕ} (hK : D.PairCap K) (M s : ℕ) (a b : Fin 3) (hab : a ≠ b)
    (l : D.layer V R) (i : I) :
    ((D.boundedEvents o M s a l).filter (fun e => D.site e b = i)).card ≤ K*s := by
  by_cases hh : (D.pOwners o M l).card ≤ s
  swap
  · simp [boundedEvents,hh]
  let P := D.pEvents o M a l
  calc
    _ ≤ K*(D.pOwners o M l).card*({i} : Finset I).card := by
      apply D.bounded_pair hK a b hab
      intro e he
      obtain ⟨hm,hb⟩ := mem_filter.mp he
      exact ⟨(D.bounded_data o hm).2.1,mem_singleton.mpr hb⟩
    _ ≤ _ := by simpa only [card_singleton,mul_one] using Nat.mul_le_mul_left K hh

private lemma half_fiber (R h : ℕ) : (univ.filter (fun t : Fin R => t.val/2+1=h)).card ≤ 2 := by
  let S := univ.filter (fun t : Fin R => t.val/2+1=h)
  change S.card ≤ 2
  rw [← Finset.card_image_of_injective S Fin.val_injective]
  apply le_trans _ (card_le_two (a:=2*(h-1)) (b:=2*(h-1)+1))
  apply card_le_card; intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := (mem_filter.mp hi).2
  simp only [mem_insert, mem_singleton]; omega

/-- Endpoint degree after relabeling the zero-based layers by `h=⌊t/2⌋+1`. -/
theorem bounded_incidence_half {K : ℕ} (hK : D.PairCap K) (M s : ℕ) (a b : Fin 3) (hab : a ≠ b)
    (v : V) (h : ℕ) (i : I) :
    (∑ t : Fin R with t.val/2+1=h,
      ((D.boundedEvents o M s a (v,t)).filter (fun e => D.site e b=i)).card) ≤ 2*(K*s) := by
  calc
    _ ≤ ∑ t : Fin R with t.val/2+1=h, K*s := sum_le_sum fun t _ => D.bounded_incidence o hK M s a b hab (v,t) i
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (half_fiber R h)

/-- The number of occupied bounded-owner layers is itself charged to the joint pole budget,
without counting inactive places. Coalescing two successive layers to a single depth can only
reduce this count. -/
theorem bounded_layers (M s : ℕ) (a : Fin 3) :
    (univ.filter (fun l : D.layer V R => (D.boundedEvents o M s a l).Nonempty)).card ≤
      2 * ∑ v, ∑ i, (o v).pole (D.z i) := by
  rw [card_filter]
  apply le_trans _ (D.pOwners_sum (R:=R) o M)
  apply sum_le_sum; intro l _; split
  · next h => obtain ⟨e,he⟩ := h; exact card_pos.mpr ⟨_,(D.bounded_data o he).2.1⟩
  · exact Nat.zero_le _

private lemma filtersum_threshold (R h : ℕ) :
    (∑ t : Fin R, χ (t.val<h)) ≤ h := by
  calc
    _ = (univ.filter (fun t : Fin R => t.val<h)).card := by
      rw [card_filter]; apply sum_congr rfl; intro t _; by_cases hh : t.val<h <;> simp [χ,hh]
    _ ≤ (range h).card := card_le_card_of_injOn Fin.val (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.val_injective h)
    _ = _ := card_range _

/-- A fixed ordered pair of different partners accumulates at most `K*H` bounded-personal
marks across every place and all depths; no bound on the individual site/center orders. -/
theorem bounded_pair_total {K H : ℕ} (hK : D.PairCap K) (M s : ℕ) (a : Fin 3) (i j : I)
    (hH : i ≠ j → ∑ v, ((o v).val (D.w i-D.w j)).toNat ≤ H) :
    (∑ l : D.layer V R, ((D.boundedEvents o M s a l).filter
      (fun e => D.site e (a+1)=i ∧ D.site e (a+2)=j)).card) ≤ K*H := by
  classical
  let ev (l : D.layer V R) := (D.boundedEvents o M s a l).filter (fun e => D.site e (a+1)=i ∧ D.site e (a+2)=j)
  have hm (l : D.layer V R) {e} (he : e ∈ ev l) : i ≠ j ∧ l.2.val < ((o l.1).val (D.w i-D.w j)).toNat := by
    obtain ⟨he,hi,hj⟩ := mem_filter.mp he
    have hp := D.bounded_precision o he
    rw [hi,hj] at hp
    exact ⟨hi ▸ hj ▸ (D.site_inj e).ne (slots a).2.2,by omega⟩
  change (∑ l, (ev l).card) ≤ _
  by_cases hij : i=j
  · suffices hz : ∀ l, ev l = ∅ by simp [hz]
    intro l; apply eq_empty_iff_forall_notMem.mpr; intro e he
    exact (hm l he).1 hij
  have row (l : D.layer V R) : (ev l).card ≤ K*χ (l.2.val<((o l.1).val (D.w i-D.w j)).toNat) := by
    by_cases hh : l.2.val < ((o l.1).val (D.w i-D.w j)).toNat
    · rw [show χ (l.2.val < ((o l.1).val (D.w i-D.w j)).toNat)=1 from if_pos hh, mul_one]
      have his : ∀ e ∈ ev l, D.site e (a+1) ∈ ({i}:Finset I) ∧ D.site e (a+2) ∈ ({j}:Finset I) := by
        intro e he; simpa only [mem_singleton] using (mem_filter.mp he).2
      simpa only [card_singleton, mul_one] using D.bounded_pair hK _ _ (slots a).2.2 _ _ _ his
    · have hn : ev l = ∅ := eq_empty_iff_forall_notMem.mpr (fun e he => hh (hm l he).2)
      simp [hn]
  calc
    _ ≤ ∑ l : D.layer V R, K*χ (l.2.val<((o l.1).val (D.w i-D.w j)).toNat) := sum_le_sum fun l _ => row l
    _ ≤ K * ∑ v, ((o v).val (D.w i-D.w j)).toNat := by
      rw [← mul_sum,Fintype.sum_prod_type]
      exact Nat.mul_le_mul_left K (sum_le_sum fun v _ => filtersum_threshold R ((o v).val (D.w i-D.w j)).toNat)
    _ ≤ _ := Nat.mul_le_mul_left _ (hH hij)

/-- A hereditary bound for actual mixed-polarity marks in every finite site restriction. -/
def HereditaryMixed (Q : ℕ → ℕ) : Prop := ∀ v (S : Finset I),
  (univ.filter (fun e => D.Mixed (o v) e ∧ ∀ b, D.site e b ∈ S)).card ≤ Q S.card

/-- All private mass except the events with a bounded owner catalog is small. This exploits
the shared partner class instead of a three-parameter comparability decomposition: in a cell
with `u` owners and `p` partners, either `u ≤ A*p` and the hereditary mixed bound costs `p²/A`,
or the elementary partner-pair cap costs `K*u*p/A`. -/
theorem private_estimate {K B H : ℕ} {Q : ℕ → ℕ} (hq : Monotone Q) (hQ : D.HereditaryMixed o Q)
    (A s M : ℕ) (a : Fin 3) (hc : D.PairCap K)
    (hz : ∑ v, ∑ i, (o v).pole (D.z i) ≤ B)
    (hw : ∀ i j, i ≠ j → ∑ v, ((o v).val (D.w i-D.w j)).toNat ≤ H)
    (hs : ∀ k, s < k → (A+1)^2*(A*Q k) ≤ k^2) :
    A*D.privateMass (R:=R) o M a ≤
      A*(∑ l : D.layer V R, (D.boundedEvents o M s a l).card) +
      2*(Fintype.card I*(Fintype.card I-1)*H) + 2*K*B*Fintype.card I := by
  let u (l : D.layer V R) := (D.pOwners o M l).card
  let p (l : D.layer V R) (g : Set I) := (D.pClass o l g).card
  let m (l : D.layer V R) (g : Set I) := (D.pCell o M a l g).card
  let low l g := if u l ≤ s then m l g else 0
  have hlow l : (∑ g, low l g) = (D.boundedEvents o M s a l).card := by
    dsimp [low, boundedEvents]
    by_cases hh : u l ≤ s
    · simp only [u] at hh ⊢
      simp only [hh, ↓reduceIte, m, pCell]
      symm
      exact card_eq_sum_card_fiberwise (f := fun e => D.ballTag (o l.1) l.2 (D.site e (a+1)))
        (s := D.pEvents o M a l) (t := univ) (fun _ _ => mem_univ _)
    · simp only [u] at hh ⊢; simp [hh]
  have hlocal (l : D.layer V R) (g : Set I) :
      A*m l g ≤ A*low l g + p l g^2 + K*u l*p l g := by
    by_cases hu : u l ≤ s
    · simp only [low, if_pos hu]; omega
    have hsite : m l g ≤ Q (u l + p l g) := D.pCell_mixed o hq M a l g (hQ l.1)
    rw [show low l g = 0 from if_neg hu, mul_zero, zero_add]
    by_cases hrel : u l ≤ A*p l g
    · have htot : u l + p l g ≤ (A+1)*p l g := by nlinarith
      have hh := hs (u l+p l g) (by omega)
      have hprod : (A+1)^2*(A*m l g) ≤ (A+1)^2*p l g^2 := calc
        _ ≤ (A+1)^2*(A*Q (u l+p l g)) := by gcongr
        _ ≤ _ := hh
        _ ≤ ((A+1)*p l g)^2 := Nat.pow_le_pow_left htot _
        _ = _ := mul_pow ..
      have hh' : A*m l g ≤ p l g^2 := Nat.le_of_mul_le_mul_left hprod (by positivity)
      omega
    · have hm := (D.pCell_pair o hc M a l g).2
      calc
        _ ≤ A*(K*p l g*p l g) := Nat.mul_le_mul_left A hm
        _ = K*(A*p l g)*p l g := by ring
        _ ≤ K*u l*p l g := by gcongr; omega
        _ ≤ _ := Nat.le_add_left ..
  have hOp : ∑ l, ∑ g, K*u l*p l g ≤ 2*K*B*Fintype.card I := by
    calc
      _ ≤ ∑ l, K*u l*Fintype.card I := by
        apply sum_le_sum; intro l _; rw [←mul_sum]
        exact Nat.mul_le_mul_left _ (D.pClass_total o l)
      _ = K*(∑ l, u l)*Fintype.card I := by simp [sum_mul, mul_sum]
      _ ≤ K*(2*B)*Fintype.card I := by
        gcongr
        exact (D.pOwners_sum o M).trans (Nat.mul_le_mul_left _ hz)
      _ = _ := by ring
  calc
    _ = ∑ l, ∑ g, A * m l g := by simp only [←mul_sum, m, D.pCell_total]
    _ ≤ ∑ l, ∑ g, (A*low l g + p l g^2 + K*u l*p l g) := by
      exact sum_le_sum fun l _ => sum_le_sum fun g _ => hlocal l g
    _ ≤ _ := by
      simp only [sum_add_distrib,←mul_sum,hlow] at hOp ⊢
      gcongr
      · exact D.pClass_energy o H hw

/-- Replacing both private masses by actual bounded-owner doubled-depth events in the global
signed estimate. No bound on the number of distinct tested places, on the depth of a tested
place, or on the number of centers in a nonowner ball. -/
theorem signed_private_estimate {K B H : ℕ} {Q : ℕ → ℕ} (hq : Monotone Q) (hQ : D.HereditaryMixed o Q)
    (A s M : ℕ) (a b : E → Fin 3) (hc : D.PairCap K)
    (hRz : ∀ v e k, (o v).pole (D.u e k) ≤ R) (hRw : ∀ v e k, (o v).pole (D.flip.u e k) ≤ R)
    (hz : ∑ v, ∑ i, (o v).pole (D.z i) ≤ B) (hw : ∑ v, ∑ i, (o v).pole (D.w i) ≤ B)
    (hzw : ∀ i j, i ≠ j → ∑ v, ((o v).val (D.z i-D.z j)).toNat ≤ H)
    (hww : ∀ i j, i ≠ j → ∑ v, ((o v).val (D.w i-D.w j)).toNat ≤ H)
    (hs : ∀ k, s < k → (A+1)^2*(A*Q k) ≤ k^2) :
    A*(∑ e, ∑ v, ((o v).val (D.u e (a e) / D.u e (b e)) -
      (D.signedPotential o R M v (D.site e (a e)) - D.signedPotential o R M v (D.site e (b e)))).natAbs) ≤
      A*(4*basicBudget (Fintype.card I) K B H (Q (Fintype.card I)) M) +
      2*A*(∑ k, ∑ l : D.layer V R, ((D.boundedEvents o M s k l).card + (D.flip.boundedEvents o M s k l).card)) +
      12*(2*(Fintype.card I*(Fintype.card I-1)*H) + 2*K*B*Fintype.card I) := by
  have hmix v : (∑ e, χ (D.Mixed (o v) e)) ≤ Q (Fintype.card I) := by
    have h' := hQ v univ
    simp only [mem_univ, forall_const, and_true, card_univ, card_filter] at h'
    apply le_trans _ h'; apply Eq.le
    apply sum_congr rfl; intro e _; by_cases hh : D.Mixed (o v) e <;> simp [χ,hh]
  have hQ' : D.flip.HereditaryMixed o Q := by
    intro v S
    have hme (e : E) : D.flip.Mixed (o v) e ↔ D.Mixed (o v) e := by
      simp only [Mixed,D.reciprocity,ne_eq,neg_inj]
    change (univ.filter (fun e => D.flip.Mixed (o v) e ∧ ∀ b, D.site e b ∈ S)).card ≤ Q S.card
    simpa only [hme] using hQ v S
  have hbase := Nat.mul_le_mul_left A (D.signed_estimate o M a b hc hRz hRw hz hw hzw hww hmix)
  apply hbase.trans
  have h₁ (k : Fin 3) := D.private_estimate (R:=R) o hq hQ A s M k hc hz hww hs
  have h₂ (k : Fin 3) := D.flip.private_estimate (R:=R) o hq hQ' A s M k hc hw hzw hs
  simp only [Fin.sum_univ_three, sum_add_distrib, mul_add]
  nlinarith only [h₁ 0,h₁ 1,h₁ 2,h₂ 0,h₂ 1,h₂ 2]

end Diagram
end Erdos104.GaugeLayer
