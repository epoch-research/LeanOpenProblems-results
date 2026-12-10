import FormalConjecturesUtil

/-!
# A polynomial Balog–Szemerédi–Gowers lemma for finite sets

The energy and the sum/difference sets in this file are mathlib's
`Finset.addEnergy` and pointwise operations. The ambient additive group need
not be finite. All the counting estimates use natural numbers, without
rounding density thresholds.
-/

namespace BSG773

open Finset
open scoped Pointwise Combinatorics.Additive

variable {α β G : Type*}

/-- Size of a fiber of a map on a finite domain. -/
private def mass [DecidableEq β] (U : Finset α) (f : α → β) (z : β) : ℕ :=
  (U.filter fun x => f x = z).card

private lemma sum_mass_le [DecidableEq β] (U : Finset α) (f : α → β) (T : Finset β) :
    ∑ z ∈ T, mass U f z ≤ U.card := by
  unfold mass
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le ..

/-- A set of labels with large fibers is small. -/
private lemma popular_card [DecidableEq β] (U : Finset α) (f : α → β) (T : Finset β)
    (n d : ℕ) (h : ∀ z ∈ T, n ≤ d * mass U f z) : T.card * n ≤ d * U.card := by
  calc
    T.card * n = ∑ _ ∈ T, n := by simp
    _ ≤ ∑ z ∈ T, d * mass U f z := sum_le_sum h
    _ = d * ∑ z ∈ T, mass U f z := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_mass_le ..)

private lemma count_eq_sum (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := (sum_boole (R := ℕ) p s).symm

private lemma count_prod (s : Finset α) (t : Finset β) (p : α → β → Prop) [DecidableRel p] :
    ((s ×ˢ t).filter fun e => p e.1 e.2).card = ∑ x ∈ s, (t.filter (p x)).card := by
  simp only [count_eq_sum, sum_product]

private lemma swap_counts (s : Finset α) (t : Finset β) (p : α → β → Prop) [DecidableRel p] :
    (∑ x ∈ s, (t.filter (p x)).card) = ∑ y ∈ t, (s.filter fun x => p x y).card := by
  simp only [count_eq_sum]
  exact sum_comm

/-- Sum a bound with an extra contribution only on a distinguished subset. -/
private lemma split_sum_le (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f g h : α → ℕ) (hp : ∀ x ∈ s, p x → f x ≤ g x + h x)
    (hn : ∀ x ∈ s, ¬p x → f x ≤ g x) :
    ∑ x ∈ s, f x ≤ (∑ x ∈ s, g x) + ∑ x ∈ s.filter p, h x := by
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  split_ifs with hx' <;> simp_all

variable [AddCommGroup G] [DecidableEq G]

private def plus (e : G × G) : G := e.1 + e.2
private def diff (e : G × G) : G := e.1 - e.2
private def nbr (S P : Finset G) (b : G) : Finset G := S.filter fun x => b + x ∈ P

private lemma plus_mass_le (S : Finset G) (z : G) : mass (S ×ˢ S) plus z ≤ S.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    exact (mem_product.mp (mem_filter.mp he).1).1
  · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' rflx
    change x = x' at rflx
    subst x'
    have h₁ : x + y = z := (mem_filter.mp hxy).2
    have h₂ : x + y' = z := (mem_filter.mp hxy').2
    rw [add_left_cancel (h₁.trans h₂.symm)]

/-- Energy produces a dense graph of edges labelled by a small set of popular sums. -/
private lemma popular_sums (S : Finset G) (K : ℕ) (hs : 0 < S.card)
    (he : S.card ^ 3 ≤ K * E[S]) :
    ∃ P : Finset G, P.card ≤ (2*K)*S.card ∧
      S.card ^ 2 ≤ (2*K) * ∑ b ∈ S, (nbr S P b).card := by
  let n := S.card
  let D := 2*K
  let U := S ×ˢ S
  let m := mass U plus
  let L := S + S
  let P := L.filter fun z => n ≤ D * m z
  have hu : U.card = n^2 := by simp [U, n, sq]
  have hp : P.card * n ≤ D * U.card :=
    popular_card U plus P n D fun z hz => (mem_filter.mp hz).2
  refine ⟨P, Nat.le_of_mul_le_mul_right (?_ : P.card*n ≤ (D*n)*n) hs, ?_⟩
  · simpa [hu, sq, mul_assoc] using hp
  have h₁ : (∑ z ∈ L, m z) ≤ n^2 := hu ▸ sum_mass_le U plus L
  have h₂ : E[S] = ∑ z ∈ L, m z ^ 2 := addEnergy_eq_sum_sq' S S
  have h₃ : ∑ z ∈ P, m z = ∑ b ∈ S, (nbr S P b).card := by
    change (∑ z ∈ P, (U.filter fun e => plus e = z).card) = _
    rw [sum_card_fiberwise_eq_card_filter]
    exact count_prod S S fun b x => b + x ∈ P
  have split := split_sum_le L (fun z => n ≤ D*m z) (fun z => D*m z^2)
    (fun z => n*m z) (fun z => (D*n)*m z) (by
      intro z _ _
      have hm : m z ≤ n := plus_mass_le S z
      calc D*m z^2 = D*m z*m z := by ring
           _ ≤ D*n*m z := by gcongr
           _ ≤ _ := Nat.le_add_left ..) (by
      intro z _ hz
      have hm := (lt_of_not_ge hz).le
      calc D*m z^2 = (D*m z)*m z := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ hm)
  change (∑ z ∈ L, D*m z^2) ≤ (∑ z ∈ L, n*m z) + ∑ z ∈ P, (D*n)*m z at split
  simp only [← mul_sum, ← h₂, h₃] at split
  have hn3 : 2*(n^3) ≤ D*E[S] := Nat.mul_le_mul_left 2 he |>.trans_eq (by ring)
  have step := split.trans (Nat.add_le_add_right (Nat.mul_le_mul_left n h₁) _)
  apply Nat.le_of_mul_le_mul_right (c := n) _ hs
  change n^2*n ≤ (D*(∑ b ∈ S, (nbr S P b).card))*n
  nlinarith only [hn3, step]

omit [AddCommGroup G] [DecidableEq G] in
/-- In a dense bipartite graph many centers have large neighborhoods. -/
private lemma centers (S : Finset G) (N : G → Finset G) (D : ℕ) (hs : 0 < S.card)
    (hN : ∀ b ∈ S, (N b).card ≤ S.card) (hd : S.card^2 ≤ D * ∑ b ∈ S, (N b).card) :
    let B := S.filter fun b => S.card ≤ (2*D)*(N b).card
    S.card ≤ (2*D)*B.card := by
  let n := S.card
  let l := 2*D
  let B := S.filter fun b => n ≤ l*(N b).card
  change n ≤ l*B.card
  have split := split_sum_le S (fun b => n ≤ l*(N b).card) (fun b => l*(N b).card)
    (fun _ => n) (fun _ => l*n) (by
      intro b hb _
      exact (Nat.mul_le_mul_left l (hN b hb)).trans (Nat.le_add_left ..)) (by
      intro b _ hb
      exact (lt_of_not_ge hb).le)
  change (∑ b ∈ S, l*(N b).card) ≤ (∑ _ ∈ S, n) + ∑ _ ∈ B, l*n at split
  simp only [← mul_sum, sum_const, smul_eq_mul] at split
  change l*(∑ b ∈ S, (N b).card) ≤ n*n + l*(B.card*n) at split
  have hl : 2*n^2 ≤ l*(∑ b ∈ S, (N b).card) :=
    (Nat.mul_le_mul_left 2 hd).trans_eq (by dsimp [l]; ring)
  apply Nat.le_of_mul_le_mul_right (c := n) _ hs
  nlinarith only [hl, split]

/-- Ordered pairs whose difference is not in the set of popular differences. -/
private def bad (A Q : Finset G) : ℕ := ((A ×ˢ A).filter fun p => diff p ∉ Q).card

/-- Double-count triples `(b,x,y)` in which `x,y` are a bad pair of neighbors
of the same center. For fixed endpoints, `b ↦ (b+x,b+y)` injects into a
single difference fiber of `P × P`. -/
private lemma bad_sum_bound (S P Q B : Finset G) (H : ℕ)
    (hq : ∀ x ∈ S, ∀ y ∈ S, x-y ∉ Q → H * mass (P ×ˢ P) diff (x-y) ≤ S.card) :
    H * ∑ b ∈ B, bad (nbr S P b) Q ≤ S.card^3 := by
  classical
  let U := S ×ˢ S
  let row (b : G) (p : G × G) := b+p.1 ∈ P ∧ b+p.2 ∈ P ∧ diff p ∉ Q
  have count (b : G) : bad (nbr S P b) Q = (U.filter (row b)).card := by
    unfold bad
    apply congrArg Finset.card
    ext p
    simp [U, row, nbr, and_assoc, and_left_comm]
  calc
    H * ∑ b ∈ B, bad (nbr S P b) Q = H * ∑ p ∈ U, (B.filter fun b => row b p).card := by
      simp_rw [count]
      rw [swap_counts B U row]
    _ ≤ ∑ _ ∈ U, S.card := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      by_cases h : diff p ∈ Q
      · simp [row, h]
      have hm : (B.filter fun b => row b p).card ≤ mass (P ×ˢ P) diff (diff p) := by
        apply card_le_card_of_injOn (fun b : G => (b+p.1, b+p.2))
        · intro b hb
          obtain ⟨hx, hy, _⟩ := (mem_filter.mp hb).2
          refine mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩
          dsimp [diff]
          abel
        · intro b _ c _ he
          exact add_right_cancel (congrArg Prod.fst he : b+p.1 = c+p.1)
      exact (Nat.mul_le_mul_left H hm).trans
        (hq p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2 h)
    _ = S.card^3 := by simp [U]; ring

/-- Among the large-degree centers one has few bad pairs. -/
private lemma neighborhood (S P Q : Finset G) (D : ℕ) (hD : 0 < D) (hs : 0 < S.card)
    (hd : S.card^2 ≤ D * ∑ b ∈ S, (nbr S P b).card)
    (hq : ∀ x ∈ S, ∀ y ∈ S, x-y ∉ Q →
      (16*(2*D)^3) * mass (P ×ˢ P) diff (x-y) ≤ S.card) :
    ∃ A ⊆ S, S.card ≤ (2*D)*A.card ∧ 16*bad A Q ≤ A.card^2 := by
  let n := S.card
  let l := 2*D
  let H := 16*l^3
  let N := nbr S P
  let B := S.filter fun b => n ≤ l*(N b).card
  have hB : n ≤ l*B.card := centers S N D hs (fun b _ => card_filter_le ..) hd
  have hBne : B.Nonempty := by
    apply card_pos.mp
    by_contra! hc
    have := Nat.eq_zero_of_le_zero hc
    simp [this, n, hs.ne'] at hB
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image (fun b => bad (N b) Q) hBne
  let A := N b
  have hA : n ≤ l*A.card := (mem_filter.mp hb).2
  refine ⟨A, filter_subset .., hA, ?_⟩
  have hcount : bad A Q * B.card ≤ ∑ c ∈ B, bad (N c) Q := calc
    _ = ∑ _ ∈ B, bad A Q := by simp [mul_comm]
    _ ≤ _ := sum_le_sum hmin
  have htot : H * (bad A Q * B.card) ≤ n^3 :=
    (Nat.mul_le_mul_left H hcount).trans (bad_sum_bound S P Q B H hq)
  have hbd : H * bad A Q ≤ l*n^2 := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hs
    calc
      H * bad A Q * n ≤ H * bad A Q * (l*B.card) := Nat.mul_le_mul_left _ hB
      _ = l * (H * (bad A Q * B.card)) := by ring
      _ ≤ l*n^3 := Nat.mul_le_mul_left l htot
      _ = _ := by ring
  have hl : 0 < l := by dsimp [l]; positivity
  apply Nat.le_of_mul_le_mul_right (c := l^3) _ (pow_pos hl _)
  calc
    16*bad A Q * l^3 = H*bad A Q := by dsimp [H]; ring
    _ ≤ l*n^2 := hbd
    _ ≤ l*(l*A.card)^2 := Nat.mul_le_mul_left l (Nat.pow_le_pow_left hA 2)
    _ = _ := by ring

/-- Prune the endpoints incident to many bad pairs. Each remaining
difference has many representations as a difference of two elements of `Q`. -/
private lemma trim (A Q : Finset G) (ha : 0 < A.card) (hbad : 16*bad A Q ≤ A.card^2) :
    ∃ T ⊆ A, A.card ≤ 2*T.card ∧ (T-T).card*A.card ≤ 2*Q.card^2 := by
  let a := A.card
  let miss (x : G) := A.filter fun z => x-z ∉ Q
  let T := A.filter fun x => 4*(miss x).card ≤ a
  have hsum : bad A Q = ∑ x ∈ A, (miss x).card := count_prod A A fun x z => x-z ∉ Q
  have split := split_sum_le A (fun x => 4*(miss x).card ≤ a) (fun _ => a)
    (fun x => 4*(miss x).card) (fun _ => a) (by intros; exact Nat.le_add_left ..)
    (by intro x _ hx; exact (lt_of_not_ge hx).le)
  change (∑ _ ∈ A, a) ≤ (∑ x ∈ A, 4*(miss x).card) + ∑ _ ∈ T, a at split
  simp only [← mul_sum, sum_const, smul_eq_mul, ← hsum] at split
  change a*a ≤ 4*bad A Q + T.card*a at split
  refine ⟨T, filter_subset .., ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right (c := a) _ ha
    change 16*bad A Q ≤ a^2 at hbad
    change a*a ≤ 2*T.card*a
    nlinarith only [split, hbad]
  have hpop : ∀ d ∈ T-T, a ≤ 2 * mass (Q ×ˢ Q) diff d := by
    intro d hd
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    let M := A.filter fun z => x-z ∈ Q ∧ y-z ∈ Q
    have hcover : A ⊆ M ∪ miss x ∪ miss y := by
      intro z hz
      by_cases hxz : x-z ∈ Q <;> by_cases hyz : y-z ∈ Q <;> simp [M, miss, hz, hxz, hyz]
    have hc : a ≤ M.card + (miss x).card + (miss y).card :=
      (card_le_card hcover).trans ((card_union_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _))
    have hx' : 4*(miss x).card ≤ a := (mem_filter.mp hx).2
    have hy' : 4*(miss y).card ≤ a := (mem_filter.mp hy).2
    have hm : M.card ≤ mass (Q ×ˢ Q) diff (x-y) := by
      apply card_le_card_of_injOn (fun z : G => (x-z,y-z))
      · intro z hz
        obtain ⟨hxz, hyz⟩ := (mem_filter.mp hz).2
        refine mem_filter.mpr ⟨mem_product.mpr ⟨hxz, hyz⟩, ?_⟩
        dsimp [diff]
        abel
      · intro z _ w _ h
        exact sub_right_inj.mp (congrArg Prod.fst h : x-z = x-w)
    omega
  simpa [sq] using popular_card (Q ×ˢ Q) diff (T-T) a 2 hpop

/-- Explicit integer-parameter BSG bound before absorbing the numerical constants. -/
theorem balog_szemeredi_gowers_explicit (S : Finset G) {K : ℕ} (hK : 0 < K)
    (hE : S.card^3 ≤ K * Finset.addEnergy S S) :
    ∃ T ⊆ S, S.card ≤ (8*K)*T.card ∧ (T-T).card ≤ (2^30*K^12)*T.card := by
  by_cases hz : S.card = 0
  · obtain rfl := card_eq_zero.mp hz
    exact ⟨∅, Subset.rfl, by simp, by simp⟩
  have hs := Nat.pos_of_ne_zero hz
  let n := S.card
  let D := 2*K
  let l := 2*D
  let H := 16*l^3
  let J := H*D^2
  obtain ⟨P, hP, hd⟩ := popular_sums S K hs hE
  let Q := (S-S).filter fun z => n ≤ H * mass (P ×ˢ P) diff z
  have hpop := popular_card (P ×ˢ P) diff Q n H fun z hz => (mem_filter.mp hz).2
  have hQ : Q.card ≤ J*n := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hs
    calc
      Q.card*n ≤ H*P.card^2 := by simpa [sq] using hpop
      _ ≤ H*(D*n)^2 := Nat.mul_le_mul_left H (Nat.pow_le_pow_left hP 2)
      _ = _ := by dsimp [J]; ring
  have hrare : ∀ x ∈ S, ∀ y ∈ S, x-y ∉ Q → H * mass (P ×ˢ P) diff (x-y) ≤ n := by
    intro x hx y hy hxy
    have hn : ¬n ≤ H * mass (P ×ˢ P) diff (x-y) :=
      fun h => hxy (mem_filter.mpr ⟨sub_mem_sub hx hy, h⟩)
    exact (lt_of_not_ge hn).le
  obtain ⟨A, hAS, hA, hb⟩ := neighborhood S P Q D (by dsimp [D]; positivity) hs hd hrare
  have ha : 0 < A.card := by
    by_contra! hc
    have := Nat.eq_zero_of_le_zero hc
    simp [this, hz] at hA
  obtain ⟨T, hTA, ht, hTT⟩ := trim A Q ha hb
  have hsize : n ≤ (2*l)*T.card := calc
    _ ≤ l*A.card := hA
    _ ≤ l*(2*T.card) := Nat.mul_le_mul_left l ht
    _ = _ := by ring
  have hdiff : (T-T).card ≤ (2*l*J^2)*n := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hs
    calc
      (T-T).card*n ≤ (T-T).card*(l*A.card) := Nat.mul_le_mul_left _ hA
      _ = l*((T-T).card*A.card) := by ring
      _ ≤ l*(2*Q.card^2) := Nat.mul_le_mul_left l hTT
      _ ≤ l*(2*(J*n)^2) := by gcongr
      _ = _ := by ring
  refine ⟨T, hTA.trans hAS, hsize.trans_eq ?_, hdiff.trans ?_⟩
  · dsimp [l, D]; ring
  calc
    (2*l*J^2)*n ≤ (2*l*J^2)*((2*l)*T.card) := Nat.mul_le_mul_left _ hsize
    _ = _ := by dsimp [J, H, l, D]; ring

/-- Polynomial Balog–Szemerédi–Gowers for the additive energy of any finite set
in any additive commutative group. The same absolute exponent `42` works in both bounds. -/
theorem balog_szemeredi_gowers (S : Finset G) {K : ℕ} (hK : 2 ≤ K)
    (hE : S.card^3 ≤ K * Finset.addEnergy S S) :
    ∃ T ⊆ S, S.card ≤ K^42 * T.card ∧ (T-T).card ≤ K^42 * T.card := by
  obtain ⟨T, hT, hs, hd⟩ := balog_szemeredi_gowers_explicit S (by omega) hE
  have h₁ : 8*K ≤ K^42 := calc
    8*K = 2^3*K := by norm_num
    _ ≤ K^3*K := Nat.mul_le_mul_right K (Nat.pow_le_pow_left hK 3)
    _ = K^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : 2^30*K^12 ≤ K^42 := calc
    _ ≤ K^30*K^12 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK 30)
    _ = _ := (pow_add K 30 12).symm
  exact ⟨T, hT, hs.trans (Nat.mul_le_mul_right _ h₁), hd.trans (Nat.mul_le_mul_right _ h₂)⟩

/-- The very same subset also has small doubling, by Ruzsa's triangle inequality. -/
theorem balog_szemeredi_gowers_add_sub (S : Finset G) {K : ℕ} (hK : 2 ≤ K)
    (hE : S.card^3 ≤ K * Finset.addEnergy S S) :
    ∃ T ⊆ S, S.card ≤ K^42*T.card ∧ (T-T).card ≤ K^42*T.card ∧
      (T+T).card ≤ K^84*T.card := by
  obtain ⟨T, hT, hs, hd⟩ := balog_szemeredi_gowers S hK hE
  refine ⟨T, hT, hs, hd, ?_⟩
  obtain rfl | ht := T.eq_empty_or_nonempty
  · simp
  apply Nat.le_of_mul_le_mul_right (c := T.card) _ ht.card_pos
  calc
    (T+T).card*T.card ≤ (T-T).card*(T-T).card := ruzsa_triangle_inequality_add_sub_sub T T T
    _ ≤ (K^42*T.card)*(K^42*T.card) := Nat.mul_le_mul hd hd
    _ = _ := by ring

end BSG773

#check @BSG773.balog_szemeredi_gowers
#print axioms BSG773.balog_szemeredi_gowers_explicit
#print axioms BSG773.balog_szemeredi_gowers
#print axioms BSG773.balog_szemeredi_gowers_add_sub
