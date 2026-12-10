import Submission.SemiSchema

/-! Construction of the block atlas in the auxiliary codegree graph. -/

namespace Erdos184.Semi

open Finset SimpleGraph

-- The symbolic power comparisons below use exponents as large as `1000 * 9999`.
set_option exponentiation.threshold 10000000

/-- One extra power of `r` absorbs any coefficient at most `r`. -/
private lemma absorb_coeff {r c a b : ℕ} (hr : 0 < r) (hc : c ≤ r) (hab : a < b) :
    c * r^a ≤ r^b := calc
  c * r^a ≤ r * r^a := Nat.mul_le_mul_right _ hc
  _ = r^(a+1) := (pow_succ' r a).symm
  _ ≤ r^b := Nat.pow_le_pow_right hr hab

private lemma degree_lower {r n d : ℕ} (hr : 0 < r) (hn : r^1000 ≤ n)
    (hd : n^9999 ≤ d^10000) : r^999 ≤ d := by
  apply (Nat.pow_le_pow_iff_left (n := 10000) (by decide)).mp
  calc (r^999)^10000 = r^(999*10000) := (pow_mul r 999 10000).symm
       _ ≤ r^(1000*9999) := Nat.pow_le_pow_right hr (by decide)
       _ = (r^1000)^9999 := pow_mul r 1000 9999
       _ ≤ n^9999 := Nat.pow_le_pow_left hn _
       _ ≤ d^10000 := hd

private lemma packing_bound {r n : ℕ} (hr : 3 ≤ r) (hn : n ≤ 2*r^1000) :
    n + (r^3)^2*r^940 < r^3*r^999 := by
  have hr0 : 0 < r := by omega
  have hpair : (r^3)^2*r^940 ≤ r^1000 := by
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right hr0 (by decide)
  calc n + (r^3)^2*r^940 ≤ 2*r^1000 + r^1000 := Nat.add_le_add hn hpair
       _ = 3*r^1000 := by omega
       _ ≤ r^1001 := absorb_coeff hr0 hr (by decide)
       _ < r^1002 := Nat.pow_lt_pow_right (by omega) (by decide)
       _ = r^3*r^999 := pow_add r 3 999

/-- The bound for all ordered pairs of vertices also suffices for the rows of each block. -/
private lemma sampling_bound {r n : ℕ} (hr : 2 ≤ r) (hn : n ≤ 2*r^1000) :
    n^2 * n^200 < (n + r^225*r^790)^200 := by
  have hn' : n ≤ r^1001 := hn.trans (absorb_coeff (by omega) hr (by decide))
  calc n^2 * n^200 = n^202 := (pow_add n 2 200).symm
       _ ≤ (r^1001)^202 := Nat.pow_le_pow_left hn' _
       _ = r^202202 := (pow_mul r 1001 202).symm
       _ < r^203000 := Nat.pow_lt_pow_right hr (by decide)
       _ = (r^225*r^790)^200 := by rw [← pow_add, ← pow_mul]
       _ ≤ _ := Nat.pow_le_pow_left (Nat.le_add_left _ _) _

private lemma missing_bound {r : ℕ} (hr : 3 ≤ r) :
    r^3 * (r^800 + 1 + r^800) ≤ r^820 := by
  have hr0 : 0 < r := by omega
  have hM : 1 ≤ r^800 := Nat.one_le_pow _ _ hr0
  have h : r^800 + 1 + r^800 ≤ 3*r^800 := by omega
  calc r^3 * (r^800 + 1 + r^800) ≤ r^3 * r^817 :=
         Nat.mul_le_mul_left _ (h.trans (absorb_coeff hr0 hr (by decide)))
       _ = r^820 := (pow_add r 3 817).symm

private lemma local_capacity {r : ℕ} (hr : 4 ≤ r) :
    r^690 * (2*r^3) + (r^790 + r^690) ≤ r^800 := by
  have hr0 : 0 < r := by omega
  have h₁ : r^693 ≤ r^790 := Nat.pow_le_pow_right hr0 (by decide)
  have h₂ : r^690 ≤ r^790 := Nat.pow_le_pow_right hr0 (by decide)
  calc r^690 * (2*r^3) + (r^790 + r^690) = 2*r^693 + (r^790 + r^690) := by
         rw [mul_left_comm (r^690) 2, ← pow_add]
       _ ≤ 4*r^790 := by omega
       _ ≤ r^800 := absorb_coeff hr0 hr (by decide)

private lemma single_reserve_bound {r : ℕ} (hr : 202 ≤ r) :
    r^690 * (r^225*200 + 2*r^3) ≤ r^916 := by
  have hr0 : 0 < r := by omega
  have hK : r^3 ≤ r^225 := Nat.pow_le_pow_right hr0 (by decide)
  have h : r^225*200 + 2*r^3 ≤ 202*r^225 := by omega
  calc r^690 * (r^225*200 + 2*r^3) ≤ r^690 * r^226 :=
         Nat.mul_le_mul_left _ (h.trans (absorb_coeff hr0 hr (by decide)))
       _ = r^916 := (pow_add r 690 226).symm

open scoped Classical in
/-- After a small deletion, `A` partitions into robust codegree blocks. One reserve
supports both the local atlases and all edges of the codegree graph. -/
theorem regionAtlas_exists {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V)
    (r : ℕ) (hr : 2^1000 ≤ r) (hnlo : r^1000 ≤ Fintype.card V)
    (hnhi : Fintype.card V ≤ 2*r^1000) (hsize : Fintype.card V ≤ 12*A.card)
    (hdeg : ∀ x ∈ A, (Fintype.card V)^9999 ≤ (G.degree x)^10000) :
    Nonempty (RegionAtlas G A r) := by
  classical
  have hr202 : 202 ≤ r := (show 202 ≤ 2^1000 by decide).trans hr
  have hr0 : 0 < r := by omega
  have hnpos : 0 < Fintype.card V := (Nat.pow_pos hr0).trans_le hnlo
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let F := codegGraph G (r^940)
  have hI : IndepBound F A (r^3) := indep_codegGraph G A (r^3) (r^999) (r^940)
    (fun x hx => degree_lower hr0 hnlo (hdeg x hx)) (packing_bound (by omega) hnhi)
  obtain ⟨B, hBcard, hB, hsep, hmiss⟩ :=
    big_blocks F A (r^3) (r^800 + 1) (r^800) hI hA

  have hsample := sampling_bound (by omega : 2 ≤ r) hnhi
  have hcap := local_capacity (by omega : 4 ≤ r)
  have hbudget := single_reserve_bound hr202
  have locals (p : ↥B) : ∃ S : Finset V, S.card ≤ r^916 ∧
      Nonempty (LocalAtlas F p.1 S (r^3) (r^690)) := by
    obtain ⟨hpA, hpLarge, hpRob⟩ := hB p.1 p.2
    have hrows : p.1.card ≤ (Fintype.card V)^2 :=
      (Finset.card_le_univ _).trans (Nat.le_self_pow (by decide) _)
    obtain ⟨S, hc, hS⟩ := exists_localAtlas F p.1 (r^3) (r^800) (r^690) (r^790)
      (r^225) 200 hpRob (hI.antitone hpA) hpLarge hcap
      ((Nat.mul_le_mul_right _ hrows).trans_lt hsample)
    exact ⟨S, hc.trans hbudget, hS⟩
  choose S hScard hSatlas using locals
  have hq : r^790 ≤ Fintype.card V :=
    (Nat.pow_le_pow_right hr0 (by decide : 790 ≤ 1000)).trans hnlo
  have hQ : r^790 + r^690 ≤ r^940 := calc
    _ ≤ r^800 := (Nat.le_add_left _ _).trans hcap
    _ ≤ _ := Nat.pow_le_pow_right hr0 (by decide)
  obtain ⟨W, hWcard, hWfork⟩ := exists_forkReservoir G (r^940) (r^790) (r^225) 200
    (r^690) hnpos hq hQ hsample

  -- Combine all block reserves, then adjoin the one global fork reservoir.
  let L := B.attach.biUnion S
  have hL : L.card ≤ r^919 := calc
    _ ≤ B.attach.card * r^916 := card_biUnion_le_card_mul _ S _ (fun p _ => hScard p)
    _ ≤ r^3 * r^916 := Nat.mul_le_mul_right _ (by simpa using hBcard)
    _ = r^919 := (pow_add r 3 916).symm
  have hW : W.card ≤ r^916 := hWcard.trans
    ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hbudget)
  have hreserve : (W ∪ L).card ≤ r^950 := calc
    _ ≤ W.card + L.card := card_union_le _ _
    _ ≤ r^916 + r^919 := Nat.add_le_add hW hL
    _ ≤ 2*r^919 := by
      have := Nat.pow_le_pow_right hr0 (by decide : 916 ≤ 919)
      omega
    _ ≤ r^950 := absorb_coeff hr0 (by omega) (by decide)
  refine ⟨{ F := F, blocks := B, reserve := W ∪ L, nblocks := hBcard
            ins := fun p hp => (hB p hp).1
            disj := fun p hp q hq hpq => (hsep p hp q hq hpq).disj
            missing := hmiss.trans (missing_bound (by omega))
            rsize := hreserve
            forks := hWfork.mono subset_union_left
            atlas := ?_ }⟩
  intro p hp
  let i : ↥B := ⟨p, hp⟩
  have hi : S i ⊆ L := subset_biUnion_of_mem S (B.mem_attach i)
  exact (hSatlas i).map (fun atlas => atlas.mono (hi.trans subset_union_right))

end Erdos184.Semi
