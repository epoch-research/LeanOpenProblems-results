import Submission.EGRunCost

/-! # One stage of the cost recursion

A terminal prefix charges its remaining edges singly. For a full peak window we
raise the final exponent by one: this still lets us pay the losses at the next
scale, and preserves capacity even if compression halves the number of vertices.
-/

namespace Erdos184.EG

open Finset

variable {V : Type*}

/-- The singleton partition suffices once the exponent falls below the cutoff. -/
private theorem cutoff_cost {F : Edges V} {n a L : ℕ}
    (hm : F.card ≤ n * (2^a)^10000) (ha : a ≤ L) : cost F ≤ (2^L)^10000 * n := by
  calc
    cost F ≤ n * (2^a)^10000 := (cost_le_card F).trans hm
    _ ≤ n * (2^L)^10000 := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right 10000 ha))
    _ = _ := Nat.mul_comm ..

/-- The last large round leaves room for an extra bit, with a strict drop even
relative to the input of this one round. -/
private theorem next_exp_lt {t i : ℕ} (h : 10000 ≤ down^[i] t) :
    down^[i+1] t + 1 < down^[i] t := by
  rw [Function.iterate_succ_apply', down]
  omega

/-- One extra bit of exponent absorbs a factor of two in the vertex budget. -/
private theorem capacity_extra_bit {m n n' a : ℕ}
    (hn : n ≤ 2 * n') (hm : m ≤ n * (2^a)^10000) : m ≤ n' * (2^(a+1))^10000 := by
  calc
    m ≤ (2 * n') * (2^a)^10000 := hm.trans (Nat.mul_le_mul_right _ hn)
    _ = n' * (2 * (2^a)^10000) := by ac_rfl
    _ ≤ n' * (2^(a+1))^10000 := by
      apply Nat.mul_le_mul_left
      rw [← Nat.pow_mul, ← pow_succ', ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Sum the per-round dense charges, retaining the coefficient and size from the
chosen peak-prefix estimate. -/
private theorem bank_charge {E : Edges V} {S : Finset V} {t R D T₀ r k n : ℕ}
    (q : Run E S t R) (hd : DenseBound V D T₀) (hl : Loopless E)
    (hscale : ∀ i < R, T₀ ≤ param t i) (hr : r ≤ R)
    (hsum : (∑ i ∈ range r, (bankUnion (q.banks i)).card) ≤ k * n) :
    (∑ i ∈ range r, cost (bankEdges (q.banks i))) ≤ ((8 * D) * k) * n := by
  calc
    _ ≤ (8 * D) * ∑ i ∈ range r, (bankUnion (q.banks i)).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hiR := (mem_range.mp hi).trans_le hr
      exact q.bank_cost hd hl hiR (hscale i hiR)
    _ ≤ (8 * D) * (k * n) := Nat.mul_le_mul_left _ hsum
    _ = _ := (Nat.mul_assoc ..).symm

/-- Add the lifting inequality to the prefix inequality. The bank and lifting
charges are paid by `a`; the two errors stay in the recursive budget. -/
private theorem pay_compression {x y f b c e₁ e₂ a : ℕ}
    (hpre : x ≤ y + (b + e₁)) (hlift : y ≤ f + c + e₂) (hpaid : c + b ≤ a) :
    x ≤ f + a + (e₁ + e₂) := by omega

/-- Uniform local oracles give a one-stage bound uniform in the finite vertex type. -/
theorem stages_of_oracles.{u} {C D T₀ : ℕ}
    (hd : ∀ {V : Type u} [Fintype V], DenseBound V D T₀)
    (hc : ∀ {V : Type u} [Fintype V], Compresses V C T₀)
    (he : ∀ {V : Type u} [Fintype V], Extracts V T₀) :
    ∃ A : ℕ, ∀ {V : Type u} [Fintype V], StageBound V A := by
  classical
  let L := max 10000 T₀
  let H := (8 * D) * (4 * peakK)
  let terminal := (2^L)^10000 + (8 * D) * (3 * peakK) + 2
  let A := terminal + (H + 2) + (C + H) * C + 3
  have htermA : terminal ≤ A := by dsimp only [A]; omega
  have hcutA : (2^L)^10000 ≤ terminal := by dsimp only [terminal]; omega
  have htinyA : H + 2 ≤ A := by dsimp only [A]; omega
  have hpayA : (C + H) * C ≤ A := by dsimp only [A]; omega
  have herrA : 3 ≤ A := by dsimp only [A]; omega
  refine ⟨A, ?_⟩
  intro V _ t S E hl hs hcard
  obtain ⟨R, hin, hend⟩ := exists_down_cutoff t L (le_max_left ..)
  by_cases hz : R = 0
  · subst R
    exact Or.inl ((cutoff_cost hcard (show t ≤ L from hend.le)).trans
      (Nat.mul_le_mul_right _ (hcutA.trans htermA)))
  have hR : 0 < R := Nat.pos_of_ne_zero hz
  have hbig (i : ℕ) (hi : i < R) : 10000 ≤ down^[i] t := (le_max_left ..).trans (hin i hi)
  have hscale (i : ℕ) (hi : i < R) : T₀ ≤ param t i :=
    ((le_max_right ..).trans (hin i hi)).trans Nat.lt_two_pow_self.le
  obtain ⟨q⟩ := run_exists S E (he (V := V)) hl hs hcard hscale
  let u (i : ℕ) := (bankUnion (q.banks i)).card
  let banks (r : ℕ) := ∑ i ∈ range r, cost (bankEdges (q.banks i))
  let losses (r : ℕ) := ∑ i ∈ range r, q.loss i
  have hno (r : ℕ) (hr : r ≤ R) : cost E ≤ cost (q.residual r) + (banks r + losses r) := by
    simpa only [lt_self_iff_false, if_false, empty_union, sum_add_distrib] using
      q.prefix_cost r r hr
  obtain ⟨j, hj, hterm | hsucc⟩ := exists_peak_prefix u hR one_le_peakK
    (fun i hi ↦ q.bankUnion_card hi)
  · -- Terminal: no peak is kept; the entire prefix and the small remainder are charged.
    left
    have hlast : cost (q.residual R) ≤ (2^L)^10000 * S.card :=
      cutoff_cost (by simpa only [param] using q.capacity hcard (j := R) le_rfl) hend.le
    have hloss : losses R ≤ 2 * S.card := by
      simpa only [pow_zero, Nat.mul_one] using
        q.loss_prefix (p := 0) le_rfl hR hbig (Nat.zero_le _)
    have hbank := bank_charge q (hd (V := V)) hl hscale le_rfl hterm.2
    calc
      cost E ≤ cost (q.residual R) + (banks R + losses R) := hno R le_rfl
      _ ≤ (2^L)^10000 * S.card + (((8 * D) * (3 * peakK)) * S.card + 2 * S.card) :=
        Nat.add_le_add hlast (Nat.add_le_add hbank hloss)
      _ = terminal * S.card := by simp only [terminal, Nat.add_mul, Nat.add_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ htermA
  · -- Successful: stop just after the last round of the peak window.
    right
    obtain ⟨hwin, hsum⟩ := hsucc
    let r := j + peakK + 1
    let p := down^[r] t + 1
    have hr : r ≤ R := hwin
    have hjr : j < r := Nat.lt_succ_of_le (Nat.le_add_right j peakK)
    have hpLast : p < down^[j + peakK] t := next_exp_lt (hbig _ hwin)
    have hpt : p < t := hpLast.trans_le (down_iterate_antitone t (Nat.zero_le (j + peakK)))
    have hpT : 2^p ≤ param t j := Nat.pow_le_pow_right (by decide)
      (hpLast.le.trans (down_iterate_antitone t (Nat.le_add_right j peakK)))
    have hloss : losses r * 2^p ≤ 2 * S.card :=
      q.loss_prefix hr (Nat.zero_lt_succ _) (fun i hi ↦ hbig i (hi.trans_le hr))
        (by simpa only [r, Nat.add_sub_cancel] using hpLast.le)
    have hbank : banks r ≤ H * u j := bank_charge q (hd (V := V)) hl hscale hr hsum
    have hsub := q.residual_init hr
    have hcap {n' : ℕ} (hn : S.card ≤ 2 * n') : (q.residual r).card ≤ n' * (2^p)^10000 := by
      dsimp only [p]
      exact capacity_extra_bit hn (by simpa only [param] using q.capacity hcard hr)
    by_cases htiny : u j * param t j ≤ S.card
    · -- The bank charges are small enough to include in the scaled error itself.
      refine ⟨p, S, q.residual r, banks r + losses r, hpt, hl.mono hsub, hs.mono_edges hsub,
        le_rfl, hcap (Nat.le_mul_of_pos_left _ (by decide)), ?_, ?_⟩
      · have hscaled : banks r * 2^p ≤ H * S.card := calc
          _ ≤ (H * u j) * param t j := Nat.mul_le_mul hbank hpT
          _ = H * (u j * param t j) := Nat.mul_assoc ..
          _ ≤ _ := Nat.mul_le_mul_left _ htiny
        calc
          (banks r + losses r) * 2^p = banks r * 2^p + losses r * 2^p := Nat.add_mul ..
          _ ≤ H * S.card + 2 * S.card := Nat.add_le_add hscaled hloss
          _ = (H + 2) * S.card := (Nat.add_mul ..).symm
          _ ≤ _ := Nat.mul_le_mul_right _ htinyA
      · simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hno r hr
    · -- Keep the peak banks together with the residual and compress this union.
      have hm : (q.residual r).card ≤ S.card * (param t j)^4 :=
        peak_residual_le (by decide : 0 < 2) (hbig _ hwin)
          (by simpa only [param] using q.weak_small hwin)
      obtain ⟨d, hb, _⟩ := q.nextRound j hj
      have hsubB : bankEdges d.banks ⊆ E :=
        (union_subset_iff.mp d.kept).1.trans (q.residual_init hj.le)
      have hcmp := hc (V := V) _ (hscale j hj) S d.banks (q.residual r)
        d.domains d.supports d.strong d.sizes d.disjoint ((hl.mono hsubB).union (hl.mono hsub))
        (hs.mono_edges hsub) (by rw [hb]; exact q.peak_disjoint hjr hr) d.overlap hm
        (by rw [hb]; exact lt_of_not_ge htiny)
      rw [hb] at hcmp
      obtain ⟨S', F, hle, hhalf, hpaid, hs', hl', hm', hlift⟩ := hcmp
      have hcharge : C * u j + banks r ≤ A * (S.card - S'.card) := calc
        _ ≤ C * u j + H * u j := Nat.add_le_add_left hbank _
        _ = (C + H) * u j := (Nat.add_mul ..).symm
        _ ≤ (C + H) * (C * (S.card - S'.card)) := Nat.mul_le_mul_left _ hpaid
        _ = ((C + H) * C) * (S.card - S'.card) := (Nat.mul_assoc ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hpayA
      refine ⟨p, S', F, losses r + S.card / param t j, hpt, hl', hs', hle,
        hm'.trans (hcap hhalf), ?_, ?_⟩
      · have hdiv : (S.card / param t j) * 2^p ≤ S.card :=
          (Nat.mul_le_mul_left _ hpT).trans (Nat.div_mul_le_self ..)
        calc
          _ = losses r * 2^p + (S.card / param t j) * 2^p := Nat.add_mul ..
          _ ≤ 2 * S.card + S.card := Nat.add_le_add hloss hdiv
          _ = 3 * S.card := (Nat.succ_mul 2 _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ herrA
      · have hkeep : cost E ≤
            cost (bankEdges (q.banks j) ∪ q.residual r) + (banks r + losses r) := by
          simpa only [if_pos hjr, sum_add_distrib] using q.prefix_cost j r hr
        exact pay_compression hkeep hlift hcharge

end Erdos184.EG
