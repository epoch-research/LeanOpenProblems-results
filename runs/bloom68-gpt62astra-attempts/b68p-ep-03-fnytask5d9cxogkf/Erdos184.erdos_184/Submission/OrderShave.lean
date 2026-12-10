import Submission.OrderShaveRoute
import Submission.OrderShaveCuts

/-!
# Polynomial saving by graph order

Assuming a uniform linear path/cycle partition, split at sparse cuts. In a piece with
no such cut, sample a small vertex reservoir that hits the large predecessor sets of all
threshold-growth layers. Decompose the edges off the reservoir into paths and paid pieces.
Trim the two ends of each long path past vertices with too many used edges, then close its
clean subpath by a short route through the reservoir. The unused reservoir edges, trims,
and sparse cuts all fit into the polynomial error term.
-/
namespace EG
universe u
open Finset
namespace OrderTools
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- Combine the path certificate on the primary graph with the routing reservoir. -/
private theorem expanding_piece {A x : ℕ} (hA : PathBound.{u} A) (hx : 1000 ≤ x) (hAx : A ≤ x)
    (S : Finset V) (E : Ed V) (hs : Simple E) (hon : On E S) (hn : S.card ≤ x^100)
    (he : Expands E S (x^97)) :
    ∃ G ⊆ E, Pay G (A*S.card) ∧ (E \ G).card ≤ ((A+1)*x^99)*S.card := by
  classical
  have hx0 : 0 < x := by omega
  have hx2 : 2 ≤ x := by omega
  by_cases hn' : 2 ≤ S.card
  swap
  · refine ⟨∅,empty_subset _,Pay.empty.mono (Nat.zero_le _),?_⟩
    simp only [sdiff_empty]
    have h : S.card ≤ (A+1)*x^99 := by
      have hpos : 0 < (A+1)*x^99 := Nat.mul_pos (Nat.succ_pos A) (pow_pos hx0 99)
      omega
    exact (order_bound hon).trans (Nat.mul_le_mul_right _ h)
  obtain ⟨U,hU,hUc,hHit⟩ := sample_layers hx hn hn' he
  let R := touching E U
  let Q := E \ R
  have hQ : Q ⊆ E := sdiff_subset
  have hR : R ⊆ E := filter_subset ..
  have hQR : Disjoint Q R := sdiff_disjoint
  have hQon : On Q (S \ U) := by
    intro a b h
    obtain ⟨hed,hr⟩ := mem_sdiff.mp h
    obtain ⟨ha,hb⟩ := hon a b hed
    exact ⟨mem_sdiff.mpr ⟨ha,fun h => hr (mem_touching.mpr ⟨hed,Or.inl h⟩)⟩,
      mem_sdiff.mpr ⟨hb,fun h => hr (mem_touching.mpr ⟨hed,Or.inr h⟩)⟩⟩
  obtain ⟨k,P,hp,hkp⟩ := hA (S \ U) Q (fun a h => hs a (hQ h)) hQon
  have hcnt : k + P.length ≤ A*S.card := hkp.trans (Nat.mul_le_mul_left _ (card_le_card sdiff_subset))
  have hlen : P.length ≤ A*S.card := by omega
  have hK : P.length*x^9 ≤ x^111 := by
    have hP : P.length ≤ x^101 := hlen.trans (prod_pow_bound (i := 1) (j := 100) (by simpa using hAx) hn)
    exact (prod_pow_bound hP (le_refl (x^9))).trans (pow_mono_exp hx0 (by decide))
  have closer (D : Ed V) (hD : D.card ≤ x^111) (l : List V) (hl : l ∈ P) :
      ∃ B ⊆ ed l, ∃ H ⊆ R \ D, H.card ≤ x^9 ∧ Pay (B ∪ H) 1 ∧ (ed l \ B).card ≤ 2*x^60+1 := by
    obtain ⟨hnd,hln,hlQ⟩ := paths_info hp _ hl
    exact close_one hnd hln (fun a b hed => hQon a b (hlQ hed)) (few_heavy hx2 hD)
      (fun a ha b hb ha' hb' => route_piece hx hn hn' he hU hHit hD
        (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ha' hb')
  obtain ⟨G,hG,hpay,hrem⟩ := pay_paths hp hQR closer ∅ (by simpa using hK)
  refine ⟨G,hG.trans (union_subset hQ (sdiff_subset.trans hR)),hpay.mono hcnt,?_⟩
  have hres : E \ G ⊆ (Q \ G) ∪ R := by intro e; simp [Q]; tauto
  have htrim : 2*x^60+1 ≤ x^99 := by
    have hd : 2*x^60 ≤ x^61 := by simpa [two_mul] using add_pow_bound hx2 (le_refl (x^60)) (le_refl _)
    exact (add_pow_bound hx2 hd (Nat.one_le_pow 61 x hx0)).trans (pow_mono_exp hx0 (by decide))
  have ht := hrem.trans (Nat.mul_le_mul hlen htrim)
  have hr := (touching_bound (U := U) hon).trans (Nat.mul_le_mul_right S.card hUc)
  calc
    _ ≤ (Q \ G).card + R.card := (card_le_card hres).trans (card_union_le _ _)
    _ ≤ (A*S.card)*x^99 + x^99*S.card := Nat.add_le_add ht hr
    _ = _ := by ring

private theorem log_order {n x : ℕ} (h : n ≤ x^100) : n.log2 ≤ 100*x := by
  have hp : x^100 ≤ (2^x)^100 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hh := log_mono_aux (h.trans hp)
  simpa only [← pow_mul,Nat.log2_two_pow,Nat.mul_comm x 100] using hh
where
  log_mono_aux {a b : ℕ} (hab : a ≤ b) : a.log2 ≤ b.log2 := by
    simp only [Nat.log2_eq_log_two]; exact Nat.log_monotone hab

end OrderTools
open OrderTools

/-- A concrete exponent and coefficient for the one-step order saving. -/
theorem orderShave_of_pathBound {A : ℕ} (hA : PathBound.{u} A) : OrderShave.{u} 100 (1002+A) := by
  classical
  intro V _ _ S E x hx hs hon hn
  by_cases hlarge : 1000 ≤ x ∧ A ≤ x
  · obtain ⟨G,hG,hpay,hrem⟩ := split_cuts (expanding_piece hA hlarge.1 hlarge.2) S E hs hon hn
    refine ⟨E \ G,sdiff_subset,?_,?_⟩
    · have heq : E \ (E \ G) = G := by ext e; simp; exact fun h => hG h
      rw [heq]; exact hpay.mono (Nat.mul_le_mul_right _ (by omega))
    · have hc : x^97*S.card.log2 ≤ x^99 := by
        have hh : 100*x ≤ x^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
        exact prod_pow_bound (le_refl (x^97)) ((log_order hn).trans hh)
      have h' := Nat.add_le_add_left hc ((A+1)*x^99)
      have h'' : (A+1)*x^99 + x^97*S.card.log2 ≤ (1002+A)*x^99 := h'.trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega))
      exact hrem.trans ((Nat.mul_le_mul_right S.card h'').trans_eq (by ring))
  · have hsmall : x ≤ 1002+A := by omega
    refine ⟨E,by rfl,by simpa using (Pay.empty (V := V)).mono (b := (1002+A)*S.card) (by omega),?_⟩
    calc E.card ≤ S.card*S.card := order_bound hon
      _ ≤ S.card*x^100 := Nat.mul_le_mul_left _ hn
      _ = x*S.card*x^99 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsmall)

/-- Existential form, independent of any proof that `PathBound` holds. -/
theorem exists_orderShave_of_exists_pathBound : (∃ A, PathBound.{u} A) →
    ∃ (p C : ℕ), 2 ≤ p ∧ OrderShave.{u} p C := by
  rintro ⟨A,hA⟩
  exact ⟨100,1002+A,by decide,orderShave_of_pathBound hA⟩

end EG
