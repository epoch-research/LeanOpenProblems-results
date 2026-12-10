import Mathlib

namespace Erdos773.BSG26

open Finset
open scoped BigOperators

variable {α β : Type*}

/-- Count triples `(a,c,b)` for which `(a,c)` is bad and `b` is a neighbor of both. -/
private theorem bad_sum_bound (A : Finset α) (B : Finset β)
    (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (G : α → α → Prop) [DecidableRel G] (L : ℕ)
    (hG : ∀ a c, ¬ G a c → L * (B.filter fun b => E a b ∧ E c b).card ≤ B.card) :
    L * (∑ b ∈ B, ∑ a ∈ A.filter (fun a => E a b),
      ((A.filter fun c => E c b).filter fun c => ¬ G a c).card) ≤ A.card ^ 2 * B.card := by
  classical
  let Y (b : β) := A.filter fun a => E a b
  let P := (A ×ˢ A).filter fun p => ¬ G p.1 p.2
  let R (b : β) (p : α × α) := E p.1 b ∧ E p.2 b
  have row (b : β) : (∑ a ∈ Y b, ((Y b).filter fun c => ¬ G a c).card) =
      (P.filter (R b)).card := by
    have heq : P.filter (R b) = (Y b ×ˢ Y b).filter (fun p => ¬ G p.1 p.2) := by
      ext p
      simp [P, R, Y, and_assoc, and_left_comm, and_comm]
    rw [heq]
    simp only [card_filter, sum_product]
  have swap : (∑ b ∈ B, (P.filter (R b)).card) =
      ∑ p ∈ P, (B.filter (fun b => R b p)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have sizeP : P.card ≤ A.card ^ 2 := by
    simpa only [card_product, sq] using (card_filter_le (A ×ˢ A) fun p => ¬ G p.1 p.2)
  change L * (∑ b ∈ B, ∑ a ∈ Y b, ((Y b).filter fun c => ¬ G a c).card) ≤ _
  simp_rw [row]
  rw [swap, mul_sum]
  calc
    _ ≤ ∑ _p ∈ P, B.card := sum_le_sum fun p hp => hG p.1 p.2 (mem_filter.mp hp).2
    _ = P.card * B.card := by simp
    _ ≤ A.card ^ 2 * B.card := Nat.mul_le_mul_right _ sizeP

/-- A second-moment bound on degrees allows selecting a single neighborhood with
both large size and low bad-pair density. -/
private theorem pick_neighborhood (B : Finset β) (hB : B.Nonempty) (n K : ℕ)
    (hK : 0 < K) (d q : β → ℕ)
    (hd : n * B.card ≤ K * ∑ b ∈ B, d b)
    (hq : 64 * K ^ 2 * (∑ b ∈ B, q b) ≤ n ^ 2 * B.card) :
    ∃ b ∈ B, n ≤ 2 * K * d b ∧ 32 * q b ≤ d b ^ 2 := by
  have moment : n ^ 2 * B.card ≤ K ^ 2 * ∑ b ∈ B, d b ^ 2 := by
    refine Nat.le_of_mul_le_mul_left (c := B.card) ?_ (card_pos.mpr hB)
    calc
      B.card * (n ^ 2 * B.card) = (n * B.card) ^ 2 := by ring
      _ ≤ (K * ∑ b ∈ B, d b) ^ 2 := Nat.pow_le_pow_left hd 2
      _ = K ^ 2 * (∑ b ∈ B, d b) ^ 2 := mul_pow ..
      _ ≤ K ^ 2 * (B.card * ∑ b ∈ B, d b ^ 2) :=
        Nat.mul_le_mul_left _ sq_sum_le_card_mul_sum_sq
      _ = B.card * (K ^ 2 * ∑ b ∈ B, d b ^ 2) := by ring
  have avg : (∑ b ∈ B, (n ^ 2 + 64 * K ^ 2 * q b)) ≤ ∑ b ∈ B, 2 * K ^ 2 * d b ^ 2 := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
    nlinarith only [moment, hq]
  obtain ⟨b, hb, h⟩ := exists_le_of_sum_le hB avg
  refine ⟨b, hb, ?_, ?_⟩
  · apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    calc
      n ^ 2 ≤ 2 * K ^ 2 * d b ^ 2 := (Nat.le_add_right ..).trans h
      _ ≤ (2 * K * d b) ^ 2 := by ring_nf; omega
  · refine Nat.le_of_mul_le_mul_left (c := 2 * K ^ 2) ?_ (by positivity)
    calc
      2 * K ^ 2 * (32 * q b) = 64 * K ^ 2 * q b := by ring
      _ ≤ 2 * K ^ 2 * d b ^ 2 := (Nat.le_add_left ..).trans h

/-- Delete vertices with more than one quarter of the neighborhood as bad partners. -/
private theorem prune_neighbors (Y : Finset α) (G : α → α → Prop) [DecidableRel G]
    (hY : 0 < Y.card)
    (hbad : 32 * (∑ a ∈ Y, (Y.filter fun c => ¬ G a c).card) ≤ Y.card ^ 2) :
    ∃ X ⊆ Y, Y.card ≤ 2 * X.card ∧ ∀ a ∈ X, ∀ a' ∈ X,
      Y.card ≤ 2 * (Y.filter fun c => G a c ∧ G a' c).card := by
  classical
  let N (a : α) := Y.filter fun c => ¬ G a c
  let low (a : α) := 4 * (N a).card ≤ Y.card
  let X := Y.filter low
  let T := Y.filter fun a => ¬ low a
  have partition : X.card + T.card = Y.card := card_filter_add_card_filter_not low
  have mark : T.card * Y.card ≤ 4 * ∑ a ∈ Y, (N a).card := calc
    _ = ∑ _a ∈ T, Y.card := by simp
    _ ≤ ∑ a ∈ T, 4 * (N a).card :=
      sum_le_sum fun a ha => (Nat.lt_of_not_le (mem_filter.mp ha).2).le
    _ ≤ ∑ a ∈ Y, 4 * (N a).card := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := (mul_sum ..).symm
  change 32 * (∑ a ∈ Y, (N a).card) ≤ Y.card ^ 2 at hbad
  have half : 2 * T.card ≤ Y.card := by
    refine Nat.le_of_mul_le_mul_right (c := Y.card) ?_ hY
    calc
      2 * T.card * Y.card = 2 * (T.card * Y.card) := by ring
      _ ≤ 2 * (4 * ∑ a ∈ Y, (N a).card) := Nat.mul_le_mul_left _ mark
      _ ≤ Y.card * Y.card := by rw [← sq]; omega
  refine ⟨X, filter_subset _ _, by omega, ?_⟩
  intro a ha a' ha'
  have ha₁ : 4 * (N a).card ≤ Y.card := (mem_filter.mp ha).2
  have ha₂ : 4 * (N a').card ≤ Y.card := (mem_filter.mp ha').2
  have splitY := card_filter_add_card_filter_not (s := Y) (fun c => G a c ∧ G a' c)
  have heq : (Y.filter fun c => ¬ (G a c ∧ G a' c)) = N a ∪ N a' := by
    ext c
    simp only [N, mem_filter, mem_union]
    tauto
  rw [heq] at splitY
  have hunion := card_union_le (N a) (N a')
  omega

/-- In a bipartite graph of relative density at least `1/K`, find a large subset
of the left side such that every pair has many good common intermediates.
A pair of left vertices is good if it has at least `B.card / (64 * K^2)` common
neighbors, with the threshold expressed without division. -/
theorem exists_bsg_subset (A : Finset α) (B : Finset β)
    (E : α → β → Prop) [∀ a b, Decidable (E a b)] (K : ℕ) (hK : 0 < K)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hdense : A.card * B.card ≤ K * ∑ b ∈ B, (A.filter fun a => E a b).card) :
    ∃ X ⊆ A, A.card ≤ 4 * K * X.card ∧ ∀ a ∈ X, ∀ a' ∈ X,
      A.card ≤ 4 * K * (A.filter fun c =>
        B.card ≤ 64 * K ^ 2 * (B.filter fun b => E a b ∧ E c b).card ∧
        B.card ≤ 64 * K ^ 2 * (B.filter fun b => E a' b ∧ E c b).card).card := by
  classical
  let Y (b : β) := A.filter fun a => E a b
  let good (a c : α) : Prop := B.card ≤ 64 * K ^ 2 * (B.filter fun b => E a b ∧ E c b).card
  let q (b : β) := ∑ a ∈ Y b, ((Y b).filter fun c => ¬ good a c).card
  have badBound : 64 * K ^ 2 * (∑ b ∈ B, q b) ≤ A.card ^ 2 * B.card :=
    bad_sum_bound A B E good (64 * K ^ 2) fun _ _ hn => (Nat.lt_of_not_le hn).le
  obtain ⟨b, _, hsize, hpairs⟩ := pick_neighborhood B hB A.card K hK
    (fun b => (Y b).card) q hdense badBound
  have hpos : 0 < (Y b).card := by
    by_contra hn
    have hz := Nat.eq_zero_of_not_pos hn
    change A.card ≤ 2 * K * (Y b).card at hsize
    rw [hz, mul_zero] at hsize
    exact (not_le_of_gt (card_pos.mpr hA)) hsize
  obtain ⟨X, hXY, hhalf, hcommon⟩ := prune_neighbors (Y b) good hpos hpairs
  have hYA : Y b ⊆ A := filter_subset _ _
  have transfer (m : ℕ) (hm : (Y b).card ≤ 2 * m) : A.card ≤ 4 * K * m := calc
    A.card ≤ 2 * K * (2 * m) := hsize.trans (Nat.mul_le_mul_left _ hm)
    _ = 4 * K * m := by ring
  refine ⟨X, hXY.trans hYA, transfer _ hhalf, ?_⟩
  intro a ha a' ha'
  change A.card ≤ 4 * K * (A.filter fun c => good a c ∧ good a' c).card
  apply transfer
  exact (hcommon a ha a' ha').trans <| Nat.mul_le_mul_left _ <|
    card_le_card (filter_subset_filter _ hYA)

end Erdos773.BSG26

namespace Erdos773.BSG26

open Finset
open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G]

private def words₄ (D : Finset G) : Finset (G × G × G × G) :=
  D ×ˢ (D ×ˢ (D ×ˢ D))

private def wordValue (w : G × G × G × G) : G :=
  w.1 - w.2.1 + w.2.2.1 - w.2.2.2

private def pathWord (a a' : G) (p : Σ _ : G, G × G) : G × G × G × G :=
  (a - p.2.1, p.1 - p.2.1, p.1 - p.2.2, a' - p.2.2)

private theorem pathWord_injective (a a' : G) : Function.Injective (pathWord a a') := by
  let decode (w : G × G × G × G) : Σ _ : G, G × G :=
    ⟨w.2.1 + (a - w.1), a - w.1, a' - w.2.2.2⟩
  have h : Function.LeftInverse decode (pathWord a a') := by
    rintro ⟨c, b, b'⟩
    simp [decode, pathWord]
  exact h.injective

variable [DecidableEq G]

private def common (B D : Finset G) (a c : G) : Finset G :=
  B.filter fun b => a - b ∈ D ∧ c - b ∈ D

/-- For fixed endpoints, inject all paths through `C` into one alternating-sum fiber. -/
private theorem fiber_lower_bound (B D C : Finset G) (a a' : G) (L : ℕ)
    (hC : ∀ c ∈ C, B.card ≤ L * (common B D a c).card ∧
      B.card ≤ L * (common B D a' c).card) :
    C.card * B.card ^ 2 ≤ L ^ 2 * ((words₄ D).filter fun w => wordValue w = a - a').card := by
  let T : Finset (Σ _ : G, G × G) :=
    C.sigma fun c => common B D a c ×ˢ common B D a' c
  have hT : T.card ≤ ((words₄ D).filter fun w => wordValue w = a - a').card := by
    refine card_le_card_of_injOn (pathWord a a') ?_ (pathWord_injective a a').injOn
    rintro ⟨c, b, b'⟩ ht
    have hb : b ∈ common B D a c ∧ b' ∈ common B D a' c :=
      mem_product.mp (mem_sigma.mp ht).2
    obtain ⟨hab, hcb⟩ := (mem_filter.mp hb.1).2
    obtain ⟨hab', hcb'⟩ := (mem_filter.mp hb.2).2
    refine mem_filter.mpr ⟨mk_mem_product hab (mk_mem_product hcb (mk_mem_product hcb' hab')), ?_⟩
    change (a - b) - (c - b) + (c - b') - (a' - b') = a - a'
    abel
  calc
    C.card * B.card ^ 2 = ∑ _c ∈ C, B.card ^ 2 := by simp
    _ ≤ ∑ c ∈ C, L ^ 2 * ((common B D a c).card * (common B D a' c).card) := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨h₁, h₂⟩ := hC c hc
      calc
        B.card ^ 2 = B.card * B.card := sq _
        _ ≤ (L * (common B D a c).card) * (L * (common B D a' c).card) := Nat.mul_le_mul h₁ h₂
        _ = _ := by ring
    _ = L ^ 2 * T.card := by simp [T, mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ hT

/-- Many good intermediates for every pair of endpoints in `X` force a small pointwise
self-difference set. All bounds are in `ℕ`; no nonemptiness or positivity is needed. -/
theorem bsg_path_count (A B D X : Finset G) (K : ℕ)
    (hpaths : ∀ a ∈ X, ∀ a' ∈ X,
      A.card ≤ 4 * K * (A.filter fun c =>
        B.card ≤ 64 * K ^ 2 * (B.filter fun b => a - b ∈ D ∧ c - b ∈ D).card ∧
        B.card ≤ 64 * K ^ 2 * (B.filter fun b => a' - b ∈ D ∧ c - b ∈ D).card).card) :
    (X - X).card * A.card * B.card ^ 2 ≤ 4 * 64 ^ 2 * K ^ 5 * D.card ^ 4 := by
  let L := 64 * K ^ 2
  let F (x : G) := ((words₄ D).filter fun w => wordValue w = x).card
  have per_diff (x : G) (hx : x ∈ X - X) :
      A.card * B.card ^ 2 ≤ 4 * 64 ^ 2 * K ^ 5 * F x := by
    obtain ⟨a, ha, a', ha', rfl⟩ := mem_sub.mp hx
    let C := A.filter fun c =>
      B.card ≤ L * (common B D a c).card ∧ B.card ≤ L * (common B D a' c).card
    have hsize : A.card ≤ 4 * K * C.card := hpaths a ha a' ha'
    have hcount : C.card * B.card ^ 2 ≤ L ^ 2 * F (a - a') :=
      fiber_lower_bound B D C a a' L fun _ hc => (mem_filter.mp hc).2
    calc
      A.card * B.card ^ 2 ≤ (4 * K * C.card) * B.card ^ 2 := Nat.mul_le_mul_right _ hsize
      _ = (4 * K) * (C.card * B.card ^ 2) := mul_assoc ..
      _ ≤ (4 * K) * (L ^ 2 * F (a - a')) := Nat.mul_le_mul_left _ hcount
      _ = _ := by dsimp only [L]; ring
  have total : (∑ x ∈ X - X, F x) ≤ D.card ^ 4 := calc
    _ = ((words₄ D).filter fun w => wordValue w ∈ X - X).card :=
      sum_card_fiberwise_eq_card_filter (words₄ D) (X - X) wordValue
    _ ≤ (words₄ D).card := card_filter_le ..
    _ = D.card ^ 4 := by simp [words₄, pow_succ, mul_assoc]
  calc
    (X - X).card * A.card * B.card ^ 2 = ∑ _x ∈ X - X, A.card * B.card ^ 2 := by simp [mul_assoc]
    _ ≤ ∑ x ∈ X - X, 4 * 64 ^ 2 * K ^ 5 * F x := sum_le_sum per_diff
    _ = (4 * 64 ^ 2 * K ^ 5) * ∑ x ∈ X - X, F x := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ total

end Erdos773.BSG26

/-! # An energy-to-small-doubling Balog–Szemerédi–Gowers inequality -/

namespace E773
open Finset Erdos773.BSG26
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A polynomially dense popular-sum graph extracted from a large-energy set. -/
theorem exists_popular_sums (S : Finset G) (K : ℕ) (hne : S.Nonempty)
    (he : S.card^3 ≤ K * S.addEnergy S) :
    ∃ D : Finset G, D.card ≤ 2*K*S.card ∧
      S.card^2 ≤ (2*K) * ∑ b ∈ S, (S.filter fun a=>a+b ∈ D).card := by
  classical
  let n := S.card
  let P := S+S
  let r (d : G) := ((S ×ˢ S).filter (fun p => p.1+p.2=d)).card
  let D := P.filter fun d => n ≤ 2*K*r d
  let T := P.filter fun d => ¬n ≤ 2*K*r d
  have hn : 0 < n := hne.card_pos
  have hr (d : G) : r d ≤ n := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) ?_
    intro x hx y hy hxy
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    exact Prod.ext hxy (add_left_cancel (hxy ▸ ex.trans ey.symm))
  have hsum : ∑ d ∈ P, r d = n^2 := by
    calc
      _ = (S ×ˢ S).card := Eq.symm <| card_eq_sum_card_fiberwise (f:=fun p:G×G => p.1+p.2)
        (fun p hp => add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2)
      _ = _ := by simp [n,sq]
  have part : (∑ d ∈ D, r d^2) + (∑ d ∈ T, r d^2) = S.addEnergy S := by
    rw [addEnergy_eq_sum_sq']
    exact sum_filter_add_sum_filter_not ..
  have hDsum : ∑ d ∈ D, r d ≤ n^2 :=
    (sum_le_sum_of_subset (f:=r) (filter_subset _ P)).trans_eq hsum
  have hTsum : ∑ d ∈ T, r d ≤ n^2 :=
    (sum_le_sum_of_subset (f:=r) (filter_subset _ P)).trans_eq hsum
  have hsize : D.card*n ≤ 2*K*n^2 := calc
    _ = ∑ _ ∈ D,n := by simp
    _ ≤ ∑ d ∈ D, 2*K*r d := sum_le_sum fun d hd => (mem_filter.mp hd).2
    _ = 2*K * ∑ d ∈ D, r d := (mul_sum ..).symm
    _ ≤ 2*K*n^2 := Nat.mul_le_mul_left _ hDsum
  refine ⟨D, Nat.le_of_mul_le_mul_right (c:=n) (by simpa [sq, mul_assoc] using hsize) hn, ?_⟩
  have hlight : 2*K * ∑ d ∈ T, r d^2 ≤ n^3 := calc
    _ = ∑ d ∈ T,(2*K*r d)*r d := by simp [mul_sum, sq, mul_assoc]
    _ ≤ ∑ d ∈ T,n*r d := sum_le_sum fun d hd =>
      Nat.mul_le_mul_right _ (Nat.lt_of_not_le (mem_filter.mp hd).2).le
    _ = n * ∑ d ∈ T,r d := (mul_sum ..).symm
    _ ≤ n*n^2 := Nat.mul_le_mul_left _ hTsum
    _ = _ := by ring
  have hheavy : ∑ d ∈ D, r d^2 ≤ n * ∑ d ∈ D, r d := by
    rw [mul_sum]
    exact sum_le_sum fun d _ => by simpa [sq] using Nat.mul_le_mul_right (r d) (hr d)
  have hedges : n^2 ≤ (2*K) * ∑ d ∈ D, r d := by
    have he' : n^3 ≤ K*((∑ d ∈ D,r d^2)+(∑ d ∈ T,r d^2)) := by simpa only [part] using he
    apply Nat.le_of_mul_le_mul_right (c:=n) _ hn
    nlinarith only [he', hlight, Nat.mul_le_mul_left (2*K) hheavy]
  have hcount : (∑ d ∈ D, r d) = ∑ b ∈ S, (S.filter fun a => a+b∈D).card := by
    change (∑ d ∈ D, ((S ×ˢ S).filter (fun p => p.1+p.2=d)).card) = _
    rw [sum_card_fiberwise_eq_card_filter (S ×ˢ S) D (fun p:G×G => p.1+p.2)]
    simp only [card_filter, sum_product]
    exact sum_comm
  exact hedges.trans_eq (congrArg ((2*K)*·) hcount)

/-- Polynomial BSG for a dense popular-difference graph, with explicit constants. -/
theorem bsg_of_dense_differences (A B D : Finset G) (J : ℕ) (hJ : 0<J)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (he : A.card*B.card ≤ J * ∑ b ∈ B, (A.filter fun a => a-b∈D).card) :
    ∃ X ⊆ A, A.card ≤ 4*J*X.card ∧ (X-X).card*A.card*B.card^2 ≤ 4*64^2*J^5*D.card^4 := by
  obtain ⟨X, hx, hsize, hpaths⟩ := exists_bsg_subset A B (fun a b => a-b∈D) J hJ ha hb he
  exact ⟨X,hx,hsize,bsg_path_count A B D X J hpaths⟩

/-- **Balog–Szemerédi–Gowers.** An additive set of relative self-energy at least
`1/K` admits a subset losing a factor at most `8*K`, whose difference-doubling
constant is at most `2^26 * K^10`. The empty set is allowed. -/
theorem bsg_of_energy (S : Finset G) (K : ℕ) (hK : 0<K)
    (he : S.card^3 ≤ K * S.addEnergy S) :
    ∃ X ⊆ S, S.card ≤ 8*K*X.card ∧ (X-X).card ≤ 2^26*K^10*X.card := by
  rcases S.eq_empty_or_nonempty with hz|hs
  · subst S; exact ⟨∅,by simp,by simp,by simp⟩
  obtain ⟨D,hd,hedges⟩ := exists_popular_sums S K hs he
  have hneg : (-S).Nonempty := by rw [← card_pos,card_neg]; exact hs.card_pos
  obtain ⟨X,hx,hsize,hcount⟩ := bsg_of_dense_differences S (-S) D (2*K) (by positivity) hs hneg
    (by simpa [card_neg,sum_neg_index,sq] using hedges)
  have hsize' : S.card ≤ 8*K*X.card := hsize.trans_eq (by ring)
  refine ⟨X,hx,hsize',?_⟩
  rw [card_neg] at hcount
  have hall : (X-X).card*S.card^3 ≤ (2^23*K^9*S.card)*S.card^3 := calc
    _ = (X-X).card*S.card*S.card^2 := by ring
    _ ≤ _ := hcount
    _ ≤ 4*64^2*(2*K)^5*(2*K*S.card)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 4)
    _ = _ := by ring
  calc
    (X-X).card ≤ 2^23*K^9*S.card := Nat.le_of_mul_le_mul_right hall (pow_pos hs.card_pos _)
    _ ≤ 2^23*K^9*(8*K*X.card) := Nat.mul_le_mul_left _ hsize'
    _ = _ := by ring

end E773
