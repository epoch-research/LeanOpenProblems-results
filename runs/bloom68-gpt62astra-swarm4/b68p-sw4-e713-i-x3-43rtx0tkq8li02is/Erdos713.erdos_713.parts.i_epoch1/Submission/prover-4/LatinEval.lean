import Submission.LatinTransport

/-!
# Evaluation estimates for low-cost permutations

A small total transport cost makes at least nine tenths of the evaluations light
(error at most `n / 100`, expressed without division). We use overlaps of large
sets of evaluations for `nearPair` and `dichotomy`, and count light evaluations
in both orders for `upperPacking`.
-/

namespace Erdos713.Latin

open Finset

variable {X : Type*} [Fintype X]
local notation "n" => Fintype.card X

private noncomputable def lightRows (p : X → Equiv.Perm X) (q g : Equiv.Perm X) : Finset X :=
  univ.filter fun t => 100 * item p q g t ≤ n

private theorem overlap (U V : Finset X) (h : n < U.card + V.card) : ∃ t ∈ U, t ∈ V := by
  classical
  obtain ⟨t, ht⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ U) (subset_univ V) h
  exact ⟨t, mem_inter.mp ht⟩

/-- A common target at a light evaluation bounds the distance of the permutations. -/
private theorem close_of_same_target (p : X → Equiv.Perm X) (q g h : Equiv.Perm X) (t : X)
    (hg : 100 * item p q g t ≤ n) (hh : 100 * item p q h t ≤ n)
    (he : tr q g t = tr q h t) : 50 * dh g h ≤ n := by
  have ht := dh_tri (g * p t) (p (tr q g t)) (h * p t)
  rw [dh_right, dh_comm (p (tr q g t)) (h * p t)] at ht
  have hd : dh g h ≤ item p q g t + item p q h t := by simpa only [item, he] using ht
  omega

variable [Nonempty X] (p : X → Equiv.Perm X) (q : Equiv.Perm X)

/-- Charge `n` to every non-light evaluation, then cancel the positive factor `n`. -/
private theorem card_lightRows (g : Equiv.Perm X) (hg : 1000000 * cost p q g ≤ 4 * n ^ 2) :
    9 * n ≤ 10 * (lightRows p q g).card := by
  classical
  let T := lightRows p q g
  have hbad : Tᶜ.card * n ≤ 100 * cost p q g := calc
    _ ≤ ∑ t ∈ Tᶜ, 100 * item p q g t := card_nsmul_le_sum _ _ _ fun t ht =>
      le_of_lt (by simpa [T, lightRows] using ht)
    _ ≤ ∑ t, 100 * item p q g t := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := by rw [← mul_sum, cost]
  have hsmall : 10 * Tᶜ.card ≤ n := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ Fintype.card_pos
    calc
      _ = 10 * (Tᶜ.card * n) := Nat.mul_assoc ..
      _ ≤ 10 * (100 * cost p q g) := Nat.mul_le_mul_left 10 hbad
      _ ≤ n * n := by rw [← pow_two]; omega
  have htotal := card_add_card_compl T
  change 9 * n ≤ 10 * T.card
  omega

/-- More than half the evaluations are light and route into `S`: intersect the
light rows with the preimage of `S` under the permutation `tr q g`. -/
private theorem routed_majority (S : Finset X) (g : Equiv.Perm X)
    (hS : 99 * n ≤ 100 * S.card) (hg : 1000000 * cost p q g ≤ 4 * n ^ 2) :
    ∃ T : Finset X, n < 2 * T.card ∧ ∀ t ∈ T, tr q g t ∈ S ∧ 100 * item p q g t ≤ n := by
  classical
  let L := lightRows p q g
  let U := S.map (tr q g).symm.toEmbedding
  refine ⟨L ∩ U, ?_, ?_⟩
  · have hL : 9 * n ≤ 10 * L.card := card_lightRows p q g hg
    have hU : U.card = S.card := card_map _
    have hsum := card_union_add_card_inter L U
    have hmax := (L ∪ U).card_le_univ
    have hn : 0 < n := Fintype.card_pos
    omega
  · intro t ht
    obtain ⟨hl, hu⟩ := mem_inter.mp ht
    exact ⟨(mem_map_equiv (f := (tr q g).symm)).mp hu, (mem_filter.mp hl).2⟩

/-- **A.** A low-cost permutation is close to a quotient of two labels in `S`. -/
theorem nearPair (S : Finset X) (g : Equiv.Perm X) (hS : 99 * n ≤ 100 * S.card)
    (hg : 1000000 * cost p q g ≤ 4 * n ^ 2) :
    ∃ u ∈ S, ∃ v ∈ S, 100 * dh g (p u * (p v)⁻¹) ≤ n := by
  obtain ⟨T, hT, good⟩ := routed_majority p q S g hS hg
  obtain ⟨v, hvS, hvT⟩ := overlap S T (by omega)
  obtain ⟨hu, hv⟩ := good v hvT
  refine ⟨tr q g v, hu, v, hvS, ?_⟩
  rw [← dh_right (p v) g (p (tr q g v) * (p v)⁻¹), inv_mul_cancel_right]
  exact hv

/-- **B.** Two low-cost permutations at distance less than `n / 2` are already
at distance at most `n / 50` if distinct labels of `S` are separated. -/
theorem dichotomy (S : Finset X) (g h : Equiv.Perm X) (hS : 99 * n ≤ 100 * S.card)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 3 * n ≤ 4 * dh (p s) (p t))
    (hg : 1000000 * cost p q g ≤ 4 * n ^ 2) (hh : 1000000 * cost p q h ≤ 4 * n ^ 2)
    (hnear : 2 * dh g h < n) : 50 * dh g h ≤ n := by
  obtain ⟨T, hT, goodG⟩ := routed_majority p q S g hS hg
  obtain ⟨U, hU, goodH⟩ := routed_majority p q S h hS hh
  obtain ⟨v, hvT, hvU⟩ := overlap T U (by omega)
  obtain ⟨hs, hgv⟩ := goodG v hvT
  obtain ⟨ht, hhv⟩ := goodH v hvU
  apply close_of_same_target p q g h v hgv hhv
  by_contra hne
  have hfar := hsep _ hs _ ht hne
  have h₁ := dh_tri (p (tr q g v)) (g * p v) (p (tr q h v))
  have h₂ := dh_tri (g * p v) (h * p v) (p (tr q h v))
  rw [dh_comm (p (tr q g v)) (g * p v)] at h₁
  rw [dh_right] at h₂
  unfold item at hgv hhv
  omega

/-- **C.** A packing of low-cost permutations separated by at least `n / 2`
has cardinality at most `10 * n / 9`. This estimate does not require a label set `S`. -/
theorem upperPacking (R : Finset (Equiv.Perm X))
    (hcost : ∀ g ∈ R, 1000000 * cost p q g ≤ 4 * n ^ 2)
    (hsep : ∀ g ∈ R, ∀ h ∈ R, g ≠ h → n ≤ 2 * dh g h) : 9 * R.card ≤ 10 * n := by
  classical
  let T (t : X) := R.filter fun g => 100 * item p q g t ≤ n
  have hcol (t : X) : (T t).card ≤ n := by
    -- At a fixed input, light evaluations in the packing have distinct targets.
    change (T t).card ≤ (univ : Finset X).card
    apply card_le_card_of_injOn (fun g => tr q g t) (fun _ _ => mem_univ _)
    intro g hg h hh he
    obtain ⟨hgR, hgt⟩ := mem_filter.mp hg
    obtain ⟨hhR, hht⟩ := mem_filter.mp hh
    by_contra hne
    have hfar := hsep g hgR h hhR hne
    have hclose := close_of_same_target p q g h t hgt hht he
    have hn : 0 < n := Fintype.card_pos
    omega
  have hcount : (∑ g ∈ R, (lightRows p q g).card) = ∑ t, (T t).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun g t => 100 * item p q g t ≤ n)
  apply Nat.le_of_mul_le_mul_right (c := n) _ Fintype.card_pos
  calc
    9 * R.card * n = R.card * (9 * n) := by ac_rfl
    _ ≤ ∑ g ∈ R, 10 * (lightRows p q g).card :=
      card_nsmul_le_sum _ _ _ fun g hg => card_lightRows p q g (hcost g hg)
    _ = 10 * ∑ t, (T t).card := by rw [← mul_sum, hcount]
    _ ≤ 10 * (n * n) := Nat.mul_le_mul_left 10 (sum_le_card_nsmul _ _ _ fun t _ => hcol t)
    _ = 10 * n * n := (Nat.mul_assoc ..).symm

alias A := nearPair
alias B := dichotomy
alias C := upperPacking

end Erdos713.Latin
