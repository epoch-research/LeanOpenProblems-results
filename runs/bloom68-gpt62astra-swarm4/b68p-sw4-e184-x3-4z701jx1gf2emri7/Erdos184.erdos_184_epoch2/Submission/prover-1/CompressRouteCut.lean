import Submission.CompressDefs

/-! Cut estimates for routing in a core. All counts are on finite supports; the ambient
vertex type need not be finite and the estimates do not require looplessness. -/

namespace Erdos184.Local
set_option exponentiation.threshold 10110
open Finset
open scoped Classical
variable {V : Type*}

theorem route_neighbors_mono {E F : Edges V} {X Y : Finset V} (he : E ⊆ F) (hv : X ⊆ Y)
    (v : V) : neighbors E X v ⊆ neighbors F Y v := by
  intro z hz
  obtain ⟨hz, hadj⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hv hz, he hadj⟩

theorem route_cut_mono {E F : Edges V} {A B X Y : Finset V} (he : E ⊆ F) (hx : A ⊆ X)
    (hy : B ⊆ Y) : cut E A B ≤ cut F X Y :=
  (sum_le_sum fun v (_ : v ∈ A) => card_le_card (route_neighbors_mono he hy v)).trans
    (sum_le_sum_of_subset_of_nonneg hx (by intros; exact Nat.zero_le _))

theorem route_cut_symm (E : Edges V) (X Y : Finset V) : cut E X Y = cut E Y X := by
  classical
  simp only [cut, neighbors, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [Sym2.eq_swap (a := x) (b := y)]

/-- Because the edge relation is symmetric it suffices to test smaller sides. -/
theorem route_expands_of_small {E : Edges V} {S : Finset V} {a : ℕ}
    (h : ∀ X ⊆ S, X.card ≤ (S \ X).card → a * X.card ≤ cut E X (S \ X)) : Expands E S a := by
  classical
  intro X hX
  rcases le_total X.card (S \ X).card with hl | hl
  · simpa only [min_eq_left hl] using h X hX hl
  · have hc := Finset.sdiff_sdiff_eq_self hX
    rw [min_eq_right hl, route_cut_symm]
    simpa only [hc] using h (S \ X) sdiff_subset (by simpa only [hc] using hl)

/-- Removing vertices and an edge set loses at most the number of removed vertices
plus the maximum removed degree in the expansion constant. -/
theorem route_delete_expands {E J : Edges V} {K S : Finset V} {a b d : ℕ}
    (hexp : Expands E S a) (hK : K ⊆ S) (hd : ∀ x ∈ K, (neighbors J S x).card ≤ d)
    (loss : b + d + (S \ K).card ≤ a) : Expands (E \ J) K b := by
  classical
  apply route_expands_of_small
  intro X hX hsmall
  have hX' := hX.trans hK
  have hsmall' : X.card ≤ (S \ X).card :=
    hsmall.trans (card_le_card (fun z hz => mem_sdiff.mpr ⟨hK (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩))
  have old := hexp X hX'
  rw [min_eq_left hsmall'] at old
  have row (x : V) (hx : x ∈ X) : (neighbors E (S \ X) x).card ≤
      (neighbors (E \ J) (K \ X) x).card + d + (S \ K).card := by
    have hs : neighbors E (S \ X) x ⊆ (neighbors (E \ J) (K \ X) x ∪ neighbors J S x) ∪ (S \ K) := by
      intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      obtain ⟨hs, hn⟩ := mem_sdiff.mp hz
      by_cases hk : z ∈ K
      · apply mem_union_left
        by_cases hj : s(x,z) ∈ J
        · exact mem_union_right _ (mem_filter.mpr ⟨hs, hj⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk, hn⟩, mem_sdiff.mpr ⟨he, hj⟩⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hs, hk⟩)
    exact (card_le_card hs).trans ((card_union_le ..).trans (by
      have h := card_union_le (neighbors (E \ J) (K \ X) x) (neighbors J S x)
      have h' := hd x (hX hx)
      omega))
  have hl : (b + d + (S \ K).card) * X.card ≤ _ := (Nat.mul_le_mul_right _ loss).trans old
  have hu : cut E X (S \ X) ≤ cut (E \ J) X (K \ X) + d * X.card + (S \ K).card * X.card := by
    simpa [cut, sum_add_distrib, mul_comm X.card] using sum_le_sum row
  rw [Nat.add_mul, Nat.add_mul] at hl
  omega

/-- At most two ordered pairs in any cut give the same unordered edge. -/
theorem route_cut_le_twice_card (J : Edges V) (A B : Finset V) : cut J A B ≤ 2 * J.card := by
  classical
  let f : V × V → Sym2 V := fun p => s(p.1,p.2)
  let Z := (A ×ˢ B).filter (fun p => f p ∈ J)
  have eqn : cut J A B = Z.card := by
    simp only [Z, f, cut, neighbors, card_filter, sum_product]
  have img : Z.image f ⊆ J := by
    rintro _ h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hz).2
  have fib (e : Sym2 V) : (Z.filter (fun p => f p = e)).card ≤ 2 := by
    induction e using Sym2.inductionOn with | _ x y =>
    apply (card_le_card (t := {(x,y), (y,x)}) ?_).trans card_le_two
    rintro ⟨u,v⟩ hz
    have he : s(u,v) = s(x,y) := (mem_filter.mp hz).2
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  rw [eqn, card_eq_sum_card_image f Z]
  calc
    _ ≤ ∑ _e ∈ Z.image f, 2 := sum_le_sum (fun e _ => fib e)
    _ = 2 * (Z.image f).card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 (card_le_card img)

noncomputable def routeSat (J : Edges V) (S : Finset V) (L : ℕ) : Finset V :=
  S.filter (fun v => L ≤ (neighbors J S v).card)

theorem routeSat_mass (J : Edges V) (S : Finset V) (L : ℕ) :
    (routeSat J S L).card * L ≤ 2 * J.card := calc
  _ = ∑ _v ∈ routeSat J S L, L := by simp
  _ ≤ cut J (routeSat J S L) S := sum_le_sum fun _ hv => (mem_filter.mp hv).2
  _ ≤ _ := route_cut_le_twice_card ..

theorem route_pow_gap {T c m n : ℕ} (ht : 0 < T) (hc : c ≤ T) (hm : m < n) : c*T^m ≤ T^n := calc
  _ ≤ T*T^m := Nat.mul_le_mul_right _ hc
  _ = T^(m+1) := (pow_succ' ..).symm
  _ ≤ _ := Nat.pow_le_pow_right ht hm

theorem routeSat_card {J : Edges V} {S : Finset V} {T D : ℕ} (ht : 1024 ≤ T) (hD : D ≤ T^8)
    (hs : S.card ≤ T^10020) (hj : J.card ≤ S.card*D*T^35) :
    (routeSat J S (T^9800)).card ≤ T^264 := by
  have hp : 0 < T := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hp (n := 9800))
  calc
    _ ≤ 2*J.card := routeSat_mass ..
    _ ≤ 2*((T^10020*T^8)*T^35) := Nat.mul_le_mul_left 2
      (hj.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hD)))
    _ = 2*T^10063 := by rw [← pow_add, ← pow_add]
    _ ≤ T^10064 := route_pow_gap hp (by omega) (by decide)
    _ = T^264*T^9800 := pow_add T 264 9800

/-- Even with the larger endpoint budget `T^8`, both deletion costs and the desired
residual expansion fit into the original expansion. -/
theorem route_scale_loss {T : ℕ} (ht : 1024 ≤ T) :
    T^9989 + (T^9800+2+T^8) + (2*T^9800+2+T^264) ≤ T^9990 := by
  have hp : 0 < T := by omega
  have pow' (n : ℕ) (h : n ≤ 9989) : T^n ≤ T^9989 := Nat.pow_le_pow_right hp h
  have h1 := pow' 9800 (by decide)
  have h2 := pow' 8 (by decide)
  have h3 := pow' 264 (by decide)
  have h4 : 1 ≤ T^9989 := Nat.pow_pos hp
  have h5 : 10*T^9989 ≤ T^9990 := route_pow_gap hp (by omega) (by decide)
  omega

end Erdos184.Local
