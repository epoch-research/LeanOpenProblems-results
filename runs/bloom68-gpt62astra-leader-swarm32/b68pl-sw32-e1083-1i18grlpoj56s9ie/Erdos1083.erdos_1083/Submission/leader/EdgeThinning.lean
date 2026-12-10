import FormalConjecturesUtil

/-! # Directed incidence bounds from small exceptional closures

If every subset of the target activates few sources, then the original incidence count is low.
We deterministically thin target columns by minimizing the number of overlapping colored pairs.
-/
namespace Erdos1083.EdgeThinning
open Finset
variable {α β : Type*} [DecidableEq β]

/-- A row sum over a target cloud. -/
def mass (R : α → Finset β) (Y : Finset β) (x : α) : ℕ :=
  ∑ y ∈ Y, if y ∈ R x then 1 else 0

/-- Monochromatic part of a row sum. -/
def part {b : ℕ} (R : α → Finset β) (Y : Finset β) (col : β → Fin b) (x : α) (j : Fin b) : ℕ :=
  ∑ y ∈ Y, if y ∈ R x ∧ col y = j then 1 else 0

theorem sum_part {b : ℕ} (R : α → Finset β) (Y : Finset β) (col : β → Fin b) (x : α) :
    ∑ j, part R Y col x j = mass R Y x := by
  simp only [part, mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : y ∈ R x <;> simp [h]

private theorem sq_update {b : ℕ} (v : Fin b → ℕ) (j : Fin b) (h : ℕ) :
    (∑ l, (v l + if j=l then h else 0)^2) = (∑ l, (v l)^2) + 2*(v j*h) + h^2 := by
  simp only [add_sq, Finset.sum_add_distrib]
  congr 1
  · congr 1
    simp [mul_ite, mul_assoc]
  · simp [ite_pow]

/-- A greedy target coloring controlling the global second moments of all colored rows.
The term `b * mass` pays for the diagonal, which a coloring cannot remove. -/
theorem exists_coloring (R : α → Finset β) (G : Finset α) (Y : Finset β) (b : ℕ) (hb : 0 < b) :
    ∃ col : β → Fin b, b * (∑ x ∈ G, ∑ j, (part R Y col x j)^2) ≤
      ∑ x ∈ G, ((mass R Y x)^2 + b*(mass R Y x)) := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hb⟩, by simp [part, mass]⟩
  | insert y S hy ih =>
    obtain ⟨col, hc⟩ := ih
    let h := fun x => if y ∈ R x then 1 else 0
    let u := part R S col
    let d := mass R S
    let cost (j : Fin b) := ∑ x ∈ G, u x j * h x
    have hC : ∑ j, cost j = ∑ x ∈ G, d x * h x := by
      simp only [cost]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl
      intro x hx; rw [← Finset.sum_mul, sum_part]
    obtain ⟨j, hj, hl⟩ := Finset.exists_min_image (univ : Finset (Fin b)) cost ⟨⟨0,hb⟩, mem_univ _⟩
    have hlo := Finset.card_nsmul_le_sum univ cost (cost j) hl
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC] at hlo
    let c := Function.update col y j
    have hpart (x l) : part R (insert y S) c x l = u x l + if j=l then h x else 0 := by
      rw [part, Finset.sum_insert hy, add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro w hw
        have hn : w ≠ y := fun e => hy (e ▸ hw)
        simp [c, Function.update_of_ne hn]
      · by_cases hh : y ∈ R x <;> by_cases h' : j=l <;> simp [h, c, hh, h']
    have hmass (x) : mass R (insert y S) x = d x + h x := by
      rw [mass, Finset.sum_insert hy, add_comm]; rfl
    have hpow (x) : (h x)^2 = h x := by by_cases hh : y ∈ R x <;> simp [h, hh]
    refine ⟨c, ?_⟩
    simp_rw [hpart, sq_update, hmass, add_sq, mul_add, hpow]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hc ⊢
    change b * ((∑ x ∈ G, ∑ l, u x l ^ 2) + 2 * cost j + (∑ x ∈ G, h x)) ≤ _
    change b * (∑ x ∈ G, ∑ l, u x l ^ 2) ≤ (∑ x ∈ G, d x ^ 2) + b * (∑ x ∈ G, d x) at hc
    have hsum2 : (∑ x ∈ G, 2 * d x * h x) = 2 * ∑ x ∈ G, d x * h x := by
      simp only [mul_assoc, Finset.mul_sum]
    rw [hsum2]
    change b * cost j ≤ ∑ x ∈ G, d x * h x at hlo
    rw [mul_add, mul_add, mul_left_comm b 2]
    have hfinal := Nat.add_le_add (Nat.add_le_add hc (Nat.mul_le_mul_left 2 hlo)) (le_refl (b * ∑ x ∈ G, h x))
    omega

/-- Few rows may have more than `D` incidences into an arbitrary target subcloud. -/
def ClosureBound (R : α → Finset β) (G : Finset α) (Y : Finset β) (D c : ℕ) : Prop :=
  ∀ T ⊆ Y, (G.filter (fun x => D < mass R T x)).card ≤ c*T.card

theorem ClosureBound.subset {R : α → Finset β} {G G' : Finset α} {Y : Finset β} {D c : ℕ}
    (h : ClosureBound R G Y D c) (hG : G' ⊆ G) : ClosureBound R G' Y D c :=
  fun T hT => (card_le_card (filter_subset_filter _ hG)).trans (h T hT)

theorem mass_eq_card (R : α → Finset β) (Y : Finset β) (x : α) :
    mass R Y x = (Y.filter (· ∈ R x)).card := (card_filter _ _).symm

/-- Incidence bound for one doubled degree class. -/
theorem bin_bound (R : α → Finset β) (G : Finset α) (Y : Finset β) (D c b : ℕ) (hb : 0 < b)
    (h : ClosureBound R G Y D c)
    (hmin : ∀ x ∈ G, 2*b*(D+1) ≤ mass R Y x)
    (hmax : ∀ x ∈ G, mass R Y x ≤ 4*b*(D+1)) :
    (∑ x ∈ G, mass R Y x) ≤ 20*c*Y.card*(D+1) := by
  classical
  obtain ⟨col, hc⟩ := exists_coloring R G Y b hb
  let s (p : α × Fin b) := part R Y col p.1 p.2
  let A := G ×ˢ (univ : Finset (Fin b))
  let H := A.filter (fun p => D < s p)
  let E := ∑ x ∈ G, mass R Y x
  have hpart (x j) : part R Y col x j = mass R (Y.filter (col · = j)) x := by
    simp only [part, mass, Finset.sum_filter]; apply sum_congr rfl; intro y hy
    by_cases hy' : col y = j <;> simp [hy']
  have hH : H.card ≤ c*Y.card := by
    calc H.card = ∑ j, (G.filter (fun x => D < part R Y col x j)).card := by
                      rw [card_filter, sum_product, Finset.sum_comm]; simp only [s, card_filter]
         _ ≤ ∑ j : Fin b, c*(Y.filter (col · = j)).card := by
                      apply sum_le_sum; intro j _; simp_rw [hpart]; exact h _ (filter_subset _ _)
         _ = c * Y.card := by
                      rw [← Finset.mul_sum, ← card_eq_sum_card_fiberwise (f := col)
                        (s := Y) (t := univ) (fun _ _ => mem_univ _)]
  have hE : (∑ p ∈ A, s p) = E := by rw [sum_product]; simp [s, E, sum_part]
  have hlow : (∑ p ∈ A with ¬D < s p, s p) ≤ G.card*b*D := by
    calc _ ≤ (A.filter (fun p => ¬D < s p)).card • D :=
             sum_le_card_nsmul _ s D (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
         _ ≤ A.card • D := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
         _ = _ := by simp [A]
  have hrows : G.card*(2*b*(D+1)) ≤ E := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using (sum_le_sum hmin)
  have hmass : E ≤ 2*(∑ p ∈ H, s p) := by
    have htot := sum_filter_add_sum_filter_not A (fun p => D < s p) s
    rw [hE] at htot; change (∑ p ∈ H, s p) + _ = E at htot
    calc E = E + E - E := by omega
         _ ≤ 2*(∑ p ∈ H, s p) := by
           have h0 : 2*(G.card*b*D) ≤ G.card*(2*b*(D+1)) := by nlinarith
           omega
  have hsec : (∑ p ∈ H, (s p)^2) ≤ 5*(D+1)*E := by
    apply (sum_le_sum_of_subset (filter_subset _ _)).trans
    apply Nat.le_of_mul_le_mul_left (c := b) _ hb
    calc b*(∑ p ∈ A, (s p)^2) = b*(∑ x ∈ G, ∑ j, (part R Y col x j)^2) := by rw [sum_product]
         _ ≤ _ := hc
         _ ≤ ∑ x ∈ G, (b*(5*(D+1)))*(mass R Y x) := by
            apply sum_le_sum; intro x hx
            have hm := Nat.mul_le_mul_right (mass R Y x) (hmax x hx); nlinarith
         _ = b*(5*(D+1)*E) := by rw [← Finset.mul_sum]; ring
  have hcs : (∑ p ∈ H, s p)^2 ≤ H.card*(∑ p ∈ H, (s p)^2) := sq_sum_le_card_mul_sum_sq
  by_cases he : E=0
  · change E ≤ _; omega
  apply Nat.le_of_mul_le_mul_right (c := E) _ (Nat.pos_of_ne_zero he)
  calc E*E = E^2 := (sq E).symm
       _ ≤ (2*(∑ p ∈ H, s p))^2 := Nat.pow_le_pow_left hmass 2
       _ ≤ 4*((c*Y.card)*(5*(D+1)*E)) := by
         rw [mul_pow]; exact Nat.mul_le_mul_left 4 (hcs.trans (Nat.mul_le_mul hH hsec))
       _ = _ := by ring

private theorem range_bound (R : α → Finset β) (G : Finset α) (Y : Finset β) (D c k : ℕ)
    (h : ClosureBound R G Y D c) (hmax : ∀ x ∈ G, mass R Y x ≤ 2*(2^k)*(D+1)) :
    (∑ x ∈ G, mass R Y x) ≤ 2*G.card*(D+1) + 20*k*c*Y.card*(D+1) := by
  classical
  induction k generalizing G with
  | zero =>
    calc _ ≤ G.card • (2 * 2^0 * (D+1)) := sum_le_card_nsmul _ _ _ hmax
         _ = _ := by simp; ring
  | succ k ih =>
    let P := fun x => mass R Y x ≤ 2*(2^k)*(D+1)
    let L := G.filter P
    let H := G.filter (fun x => ¬P x)
    have hs := sum_filter_add_sum_filter_not G P (mass R Y)
    change (∑ x ∈ L, mass R Y x) + (∑ x ∈ H, mass R Y x) = _ at hs
    have hL : L ⊆ G := filter_subset _ _
    have hH : H ⊆ G := filter_subset _ _
    have h1 := ih L (h.subset hL) (fun x hx => (mem_filter.mp hx).2)
    have h2 := bin_bound R H Y D c (2^k) (by positivity) (h.subset hH)
      (fun x hx => le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hx).2))
      (fun x hx => by have hm := hmax x (hH hx); rw [pow_succ] at hm; nlinarith)
    rw [← hs]; apply (Nat.add_le_add h1 h2).trans
    have hsmall := Nat.mul_le_mul_right (2*(D+1)) (card_le_card hL); nlinarith

/-- Total directed edge count. No symmetry or minimum-degree hypothesis is needed. The first
term allows many almost-isolated sources when the two vertex classes have different sizes. -/
theorem edge_bound (R : α → Finset β) (G : Finset α) (Y : Finset β) (D c : ℕ)
    (h : ClosureBound R G Y D c) :
    (∑ x ∈ G, mass R Y x) ≤ 2*G.card*(D+1) + 20*(Nat.log 2 Y.card+1)*c*Y.card*(D+1) := by
  apply range_bound _ _ _ _ _ _ h; intro x _
  have hY := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y.card
  calc mass R Y x = _ := mass_eq_card _ _ _
       _ ≤ Y.card := card_le_card (filter_subset _ _)
       _ ≤ (2^(Nat.log 2 Y.card+1)) := hY.le
       _ ≤ _ := by generalize (2^(Nat.log 2 Y.card+1)) = b; nlinarith

/-- Count directed edges in a finite rectangle, with the source and target not interchangeable. -/
theorem edge_card (R : α → Finset β) (G : Finset α) (Y : Finset β) :
    ((G ×ˢ Y).filter (fun p => p.2 ∈ R p.1)).card = ∑ x ∈ G, mass R Y x := by
  rw [card_filter, sum_product]; rfl

variable {X γ : Type*} [MetricSpace X] [DecidableEq X]

/-- Switch from the two segment labels `((a,p),(b,q))` to the corresponding oriented
matching-pair labels `((a,b),(p,q))`. -/
def switchPairs (t : (X × X) × (X × X)) : (X × X) × (X × X) :=
  ((t.1.1,t.2.1), (t.1.2,t.2.2))

omit [MetricSpace X] [DecidableEq X] in
private theorem switch_injective : Function.Injective (switchPairs (X := X)) :=
  fun _ _ h => congrArg switchPairs h

/-- Physical equal-distance count with any directed segment pruning. Every collision must be
either counted in the directed edge set or have both endpoint labels in the same exceptional
object (typically a high partial isometry). Exceptional objects need not be disjoint. -/
theorem good_segment_bound (P : Finset X) (S : Finset (X×X)) (hS : S ⊆ P.offDiag)
    (R : (X×X) → Finset (X×X)) (E : Finset γ) (C : γ → Finset (X×X)) (D c : ℕ)
    (h : ClosureBound R (P ×ˢ P) (P ×ˢ P) D c)
    (hcover : ∀ a ∈ S, ∀ b ∈ S, dist a.1 a.2 = dist b.1 b.2 →
      (a.2,b.2) ∈ R (a.1,b.1) ∨ ∃ e ∈ E, (a.1,b.1) ∈ C e ∧ (a.2,b.2) ∈ C e) :
    S.card^2 ≤ distinctDistances P * (2*P.card^2*(D+1) +
      20*(Nat.log 2 (P.card^2)+1)*c*P.card^2*(D+1) + ∑ e ∈ E, (C e).card^2) := by
  classical
  let U := P ×ˢ P
  let W := (U ×ˢ U).filter (fun p => p.2 ∈ R p.1)
  let K := E.biUnion (fun e => C e ×ˢ C e)
  let d (p : X × X) := dist p.1 p.2
  let H := (S ×ˢ S).filter (fun p => d p.1 = d p.2)
  have hs (p) (hp : p ∈ S) : d p ∈ distanceSet P := mem_image_of_mem _ (hS hp)
  have hcoll : S.card^2 ≤ distinctDistances P * H.card := by
    have hrows := card_eq_sum_card_fiberwise (s := S) (f := d) hs
    have hmass := card_eq_sum_card_fiberwise (s := H) (f := fun p => d p.1)
      (t := distanceSet P) (fun p hp => hs _ (mem_product.mp (mem_filter.mp hp).1).1)
    have hfib (t) : (H.filter (fun p => d p.1 = t)) = S.filter (d · = t) ×ˢ S.filter (d · = t) := by
      ext ⟨p,q⟩; simp only [H, mem_filter, mem_product]; aesop
    simp_rw [hfib, card_product, ← sq] at hmass
    rw [distinctDistances, hrows, hmass]; exact sq_sum_le_card_mul_sum_sq
  have hh : H.card ≤ W.card + K.card := by
    apply (card_le_card_of_injOn switchPairs ?_ switch_injective.injOn).trans (card_union_le W K)
    rintro ⟨p,q⟩ hpq
    obtain ⟨hmem,hD⟩ := mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hmem
    obtain ⟨hp1,hp2,_⟩ := mem_offDiag.mp (hS hp)
    obtain ⟨hq1,hq2,_⟩ := mem_offDiag.mp (hS hq)
    rcases hcover p hp q hq hD with h0 | ⟨e, he, h1, h2⟩
    · apply mem_union_left; exact mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_product.mpr ⟨hp1,hq1⟩,mem_product.mpr ⟨hp2,hq2⟩⟩, h0⟩
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e, he, mem_product.mpr ⟨h1,h2⟩⟩)
  have hW := edge_bound R U U D c h
  rw [← edge_card] at hW
  change W.card ≤ 2*U.card*(D+1) + 20*(Nat.log 2 U.card+1)*c*U.card*(D+1) at hW
  have hU : U.card = P.card^2 := by rw [card_product, sq]
  rw [hU] at hW
  have hK : K.card ≤ ∑ e ∈ E, (C e).card^2 := by simpa only [card_product, ← sq] using
      (card_biUnion_le (s := E) (t := fun e => C e ×ˢ C e))
  exact hcoll.trans (Nat.mul_le_mul_left _ (hh.trans (Nat.add_le_add hW hK)))

end Erdos1083.EdgeThinning
