import Submission.EGCost
import Submission.EGOracles

/-!
# Extraction of one round

Charge the greedily peeled long cycles by their edges. On the short remainder,
retry the bag decomposition and strong splitting only on the edges of the cores.
A failed overlap test more than halves the active support, so the weak edges of
*all* attempts can be retained in one round.
-/

namespace Erdos184.EG

-- The scale arithmetic below uses fixed exponents up to 10020.
set_option exponentiation.threshold 10020

universe u
variable {V : Type u}

private theorem walkEdges_cons₂ [DecidableEq (Sym2 V)] (x y : V) (p : List V) :
    walkEdges (x :: y :: p) = insert s(x, y) (walkEdges (y :: p)) := by
  ext e
  simp [walkEdges]

private theorem mem_vertices_of_mem_walkEdges {p : List V} {e : Sym2 V}
    (he : e ∈ walkEdges p) {v : V} (hv : v ∈ e) : v ∈ p := by
  classical
  simp only [walkEdges, List.mem_toFinset, List.mem_map] at he
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
  obtain ⟨hx, hy⟩ := List.of_mem_zip hxy
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hx
  · exact List.mem_of_mem_tail hy

private theorem card_walkEdges_of_nodup {p : List V} (hp : p.Nodup) :
    (walkEdges p).card = p.length - 1 := by
  classical
  induction p using List.twoStepInduction with
  | nil => simp [walkEdges]
  | singleton x => simp [walkEdges]
  | cons_cons x y p _ ih =>
    have hnew : s(x, y) ∉ walkEdges (y :: p) := fun he ↦
      (List.nodup_cons.mp hp).1 (mem_vertices_of_mem_walkEdges he (Sym2.mem_mk_left ..))
    rw [walkEdges_cons₂, Finset.card_insert_of_notMem hnew, ih y hp.tail]
    simp

/-- Three vertices are needed here: the two steps of a 2-cycle give the same
unordered edge. On a longer simple cycle all the cyclic edges are distinct. -/
theorem card_cycleEdges {p : List V} (hp : p.Nodup) (hlen : 3 ≤ p.length) :
    (cycleEdges p).card = p.length := by
  classical
  match p with
  | [] | [_] | [_, _] => simp at hlen
  | x :: y :: z :: t =>
    have hpath : ((y :: z :: t) ++ [x]).Nodup :=
      List.nodup_middle.mpr (by simpa using hp)
    have hnew : s(x, y) ∉ walkEdges ((y :: z :: t) ++ [x]) := by
      change s(x, y) ∉ walkEdges (y :: z :: (t ++ [x]))
      rw [walkEdges_cons₂]
      intro h
      rcases Finset.mem_insert.mp h with he | he
      · have hx : x ∈ s(y, z) := he ▸ Sym2.mem_mk_left x y
        exact (List.nodup_cons.mp hp).1 (by simpa using (Sym2.mem_iff.mp hx).imp_right Or.inl)
      · exact (List.nodup_cons.mp hpath).1 (mem_vertices_of_mem_walkEdges he (Sym2.mem_mk_right ..))
    simp only [List.cons_append] at hnew hpath
    change (walkEdges (x :: y :: z :: (t ++ [x]))).card = _
    rw [walkEdges_cons₂, Finset.card_insert_of_notMem hnew, card_walkEdges_of_nodup hpath]
    simp

/-- A peeled part, retaining the long simple cycle witness, not merely `IsPiece`. -/
def IsLongCycle (A : Edges V) (k : ℕ) : Prop :=
  ∃ p : List V, p.Nodup ∧ 3 ≤ p.length ∧ k < p.length ∧ cycleEdges p = A

theorem IsLongCycle.isPiece {A : Edges V} {k : ℕ} (h : IsLongCycle A k) : IsPiece A := by
  obtain ⟨p, hp, hl, _, rfl⟩ := h
  exact isPiece_cycleEdges hp hl

theorem IsLongCycle.lt_card {A : Edges V} {k : ℕ} (h : IsLongCycle A k) : k < A.card := by
  obtain ⟨p, hp, hl, hk, rfl⟩ := h
  simpa only [card_cycleEdges hp hl] using hk

/-- Greedily peel long cycles. The discarded edges are *exactly* partitioned by
`D`, so summing the lower bound on the number of edges per part bounds the count. -/
theorem greedy_long_cycles [DecidableEq (Sym2 V)] (E : Edges V) (k : ℕ) :
    ∃ (F : Edges V) (D : Finset (Edges V)), F ⊆ E ∧ Short F k ∧
      Partitions D (E \ F) ∧ (∀ A ∈ D, IsLongCycle A k) ∧ D.card * k ≤ (E \ F).card := by
  classical
  suffices main : ∃ (F : Edges V) (D : Finset (Edges V)), F ⊆ E ∧ Short F k ∧
      Partitions D (E \ F) ∧ ∀ A ∈ D, IsLongCycle A k by
    obtain ⟨F, D, hF, hs, hD, hl⟩ := main
    refine ⟨F, D, hF, hs, hD, hl, ?_⟩
    rw [hD.card_eq_sum]
    simpa using Finset.sum_le_sum (s := D) (fun A hA ↦ (hl A hA).lt_card.le)
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hs : Short E k
    · exact ⟨E, ∅, Finset.Subset.rfl, hs, by simp, by simp⟩
    simp only [Short, not_forall, not_le] at hs
    obtain ⟨p, hp, hl, hA, hk⟩ := hs
    let A := cycleEdges p
    change A ⊆ E at hA
    have hlong : IsLongCycle A k := ⟨p, hp, hl, hk, rfl⟩
    have hne : A.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hlong.lt_card)
    obtain ⟨F, D, hF, hshort, hpart, hD⟩ := ih (E \ A) (Finset.sdiff_ssubset hA hne)
    have hcover : A ∪ ((E \ A) \ F) = E \ F := by
      simpa only [Finset.sdiff_sdiff_eq_self hA] using
        Finset.sdiff_union_sdiff_cancel Finset.sdiff_subset hF
    have hdis : Disjoint A ((E \ A) \ F) := Finset.sdiff_disjoint.symm.mono_right Finset.sdiff_subset
    refine ⟨F, {A} ∪ D, hF.trans Finset.sdiff_subset, hshort,
      hcover ▸ (partitions_singleton A).union hpart hdis, ?_⟩
    intro B hB
    rcases Finset.mem_union.mp hB with heq | hin
    · exact (Finset.mem_singleton.mp heq) ▸ hlong
    · exact hD _ hin

/-- At the extraction scale the actual number of cycles, not just the optimal
partition cost, is at most `n / T^10`. -/
theorem greedy_long_cycles_at_scale [DecidableEq (Sym2 V)] (E : Edges V) {n T : ℕ} (hT : 0 < T)
    (hm : E.card ≤ n * T^10000) :
    ∃ (F : Edges V) (D : Finset (Edges V)), F ⊆ E ∧ Short F (T^10010) ∧
      Partitions D (E \ F) ∧ (∀ A ∈ D, IsLongCycle A (T^10010)) ∧ D.card ≤ n / T^10 := by
  obtain ⟨F, D, hF, hs, hpart, hD, hcount⟩ := greedy_long_cycles E (T^10010)
  refine ⟨F, D, hF, hs, hpart, hD, (Nat.le_div_iff_mul_le (Nat.pow_pos hT)).mpr ?_⟩
  have htotal := hcount.trans ((Finset.card_le_card Finset.sdiff_subset).trans hm)
  rw [show 10010 = 10 + 10000 by decide, pow_add, ← mul_assoc] at htotal
  exact Nat.le_of_mul_le_mul_right htotal (Nat.pow_pos (n := 10000) hT)

theorem Short.mono_edges {E F : Edges V} {k : ℕ} (h : Short E k) (hF : F ⊆ E) : Short F k :=
  fun p hp hl he ↦ h p hp hl (he.trans hF)

/-- Changing only the ambient edge set and support keeps exactly the same banks. -/
private def coresEnlarge {E F : Edges V} {S U : Finset V} {a M : ℕ} (c : Cores F U a M)
    (hF : F ⊆ E) (hU : U ⊆ S) : Cores E S a M :=
  { c with domains := fun b hb ↦ (c.domains b hb).trans hU, sub := c.sub.trans hF }

/-- Iterate a single packing/splitting step. A failed overlap test forces
`8*|U| < 3*|S|`, where `U` is the new support. Thus an inductive bound of
`2*|U|*L` on all future losses plus `|S|*L` now fits `2*|S|*L`. -/
theorem repack_cores [DecidableEq (Sym2 V)] {k a M L : ℕ}
    (step : ∀ (E : Edges V) (S : Finset V), Loopless E → Supported E S → Short E k →
      ∃ c : Cores E S a M, bankMass c.banks ≤ 3 * S.card ∧
        (E \ bankEdges c.banks).card ≤ S.card * L)
    (S : Finset V) (E : Edges V) (hloop : Loopless E) (hs : Supported E S) (hshort : Short E k) :
    ∃ c : Cores E S a M, bankMass c.banks ≤ 8 * (bankUnion c.banks).card ∧
      (E \ bankEdges c.banks).card ≤ (2 * S.card) * L := by
  induction S using Finset.strongInductionOn generalizing E with
  | _ S ih =>
    obtain ⟨c, hmass, hweak⟩ := step E S hloop hs hshort
    by_cases hok : bankMass c.banks ≤ 8 * (bankUnion c.banks).card
    · exact ⟨c, hok, hweak.trans (Nat.mul_le_mul_right _ (by omega))⟩
    let U := bankUnion c.banks
    let F := bankEdges c.banks
    have hU : U ⊆ S := bankUnion_subset_iff.mpr c.domains
    have h8 : 8 * U.card < 3 * S.card := lt_of_lt_of_le (Nat.lt_of_not_ge hok) hmass
    have hhalf : 2 * U.card < S.card := by omega
    have hstrict : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hU, fun heq ↦
      (show U.card < S.card by omega).ne (congrArg Finset.card heq)⟩
    obtain ⟨d, hdone, hrest⟩ := ih U hstrict F (hloop.mono c.sub)
      (supported_bankEdges c.supports) (hshort.mono_edges c.sub)
    refine ⟨coresEnlarge d c.sub hU, hdone, ?_⟩
    change (E \ bankEdges d.banks).card ≤ _
    rw [← Finset.sdiff_union_sdiff_cancel c.sub d.sub]
    calc
      _ ≤ (E \ F).card + (F \ bankEdges d.banks).card := Finset.card_union_le ..
      _ ≤ S.card * L + (2 * U.card) * L := Nat.add_le_add hweak hrest
      _ ≤ (2 * S.card) * L := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right L (by omega)

/-- Numeric slack between the splitting scale and the weak budget. `T ≥ 65536`
allows the coarse bound `log₂(4*T^10010) ≤ 2 + 10010*T`; no asymptotics or
comparison of real logarithms is required. An absolute loss factor `C` costs
only the additional cutoff `C ≤ T`. -/
theorem extraction_scale_bounds_with_factor {T C : ℕ} (hT : 65536 ≤ T) (hC : C ≤ T) :
    4 * T^10010 ≤ T^10020 ∧
    2 * (C * (3 * (Nat.log2 (4 * T^10010) + 1) * T^9990)) ≤ T^9995 := by
  have hpos : 0 < T := by omega
  constructor
  · calc
      4 * T^10010 ≤ T^10 * T^10010 := Nat.mul_le_mul_right _
        ((show 4 ≤ T by omega).trans (Nat.le_self_pow (by decide) T))
      _ = T^10020 := (pow_add T 10 10010).symm
  · have hpow : 4 * T^10010 ≤ 2 ^ (2 + T * 10010) := calc
      4 * T^10010 ≤ 2^2 * (2^T)^10010 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (2 + T * 10010) := by rw [pow_add, pow_mul]
    have hlog : Nat.log2 (4 * T^10010) ≤ 2 + T * 10010 := by
      simpa only [Nat.log2_eq_log_two, Nat.log_pow (b := 2) (by decide)] using
        (Nat.log_mono_right (b := 2) hpow)
    have hlog6 : 6 * (Nat.log2 (4 * T^10010) + 1) ≤ T * T := calc
      _ ≤ 65536 * T := by omega
      _ ≤ T * T := Nat.mul_le_mul_right T hT
    have hpay : C * (6 * (Nat.log2 (4 * T^10010) + 1)) ≤ T^5 := calc
      _ ≤ T * (T * T) := Nat.mul_le_mul hC hlog6
      _ = T^3 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ ≤ T^5 := Nat.pow_le_pow_right hpos (by decide)
    calc
      2 * (C * (3 * (Nat.log2 (4 * T^10010) + 1) * T^9990)) =
          (C * (2 * 3 * (Nat.log2 (4 * T^10010) + 1))) * T^9990 := by ac_rfl
      _ ≤ T^5 * T^9990 := Nat.mul_le_mul_right _ hpay
      _ = T^9995 := (pow_add T 5 9990).symm

/-- In particular, the input bag mass times `a*(log₂ M+1)` needs no extra cutoff. -/
theorem extraction_scale_bounds {T : ℕ} (hT : 65536 ≤ T) :
    4 * T^10010 ≤ T^10020 ∧
    2 * (3 * (Nat.log2 (4 * T^10010) + 1) * T^9990) ≤ T^9995 := by
  simpa only [one_mul] using extraction_scale_bounds_with_factor hT (show 1 ≤ T by omega)

open scoped Classical in
/-- Combine the long-cycle debit with a short-graph step. Taking the weak edges
as the *whole complement* of the final banks in `F` makes the kept union exactly
`F`: retries never create additional cycle debit. -/
theorem round_of_short_core_step {T M L : ℕ} (hT : 0 < T) (hM : M ≤ T^10020)
    (hL : 2 * L ≤ T^9995)
    (step : ∀ (F : Edges V) (U : Finset V), Loopless F → Supported F U → Short F (T^10010) →
      ∃ c : Cores F U (T^9990) M, bankMass c.banks ≤ 3 * U.card ∧
        (F \ bankEdges c.banks).card ≤ U.card * L)
    (S : Finset V) (E : Edges V) (hloop : Loopless E) (hs : Supported E S)
    (hm : E.card ≤ S.card * T^10000) : Nonempty (Round E S T) := by
  obtain ⟨F, D, hF, hshort, hpart, hD, hcount⟩ := greedy_long_cycles_at_scale E hT hm
  have hadmit : Admits (E \ F) D.card := ⟨D, fun A hA ↦ (hD A hA).isPiece, hpart, le_rfl⟩
  obtain ⟨c, hok, hweak⟩ := repack_cores step S F (hloop.mono hF) (hs.mono_edges hF) hshort
  have hcover : bankEdges c.banks ∪ (F \ bankEdges c.banks) = F := Finset.union_sdiff_of_subset c.sub
  refine ⟨{
    banks := c.banks
    weak := F \ bankEdges c.banks
    domains := c.domains
    supports := c.supports
    strong := c.strong
    sizes := fun b hb ↦ ⟨(c.sizes b hb).1, (c.sizes b hb).2.trans hM⟩
    disjoint := c.disjoint
    weakDisj := Finset.disjoint_sdiff
    kept := by rwa [hcover]
    weakSmall := ?_
    overlap := hok
    debit := ?_ }⟩
  · calc
      _ ≤ (2 * S.card) * L := hweak
      _ = S.card * (2 * L) := by ac_rfl
      _ ≤ S.card * T^9995 := Nat.mul_le_mul_left _ hL
  · rw [hcover]
    exact (Nat.mul_le_mul_right _ (cost_le_of_admits hadmit)).trans
      ((Nat.le_div_iff_mul_le (Nat.pow_pos hT)).mp hcount)

open scoped Classical in
/-- Fixed-type, explicit-cutoff formulation. Only the helpers use finiteness in
applications. The splitting theorem may lose an absolute factor `C`. -/
theorem extracts_at_cutoff_of_helpers {C : ℕ}
    (Hbag : ∀ (E : Edges V) (S : Finset V) (k : ℕ),
      Loopless E → Supported E S → 2 ≤ k → Short E k → Nonempty (BagData E S (4 * k)))
    (Hsplit : ∀ {E : Edges V} {S : Finset V} {M : ℕ} (input : BagData E S M),
      Loopless E → ∀ a : ℕ, 1 ≤ a →
      ∃ c : Cores E S a M, bankMass c.banks ≤ bankMass input.bags ∧
        (E \ bankEdges c.banks).card ≤ C * (bankMass input.bags * a * (Nat.log2 M + 1))) :
    Extracts V (max 65536 C) := by
  intro T ht S E hloop hs hm
  obtain ⟨hT, hC⟩ := max_le_iff.mp ht
  have hpos : 0 < T := by omega
  obtain ⟨hM, hL⟩ := extraction_scale_bounds_with_factor hT hC
  refine round_of_short_core_step hpos hM hL ?_ S E hloop hs hm
  intro F U hl hu hshort
  have hk : 2 ≤ T^10010 := (show 2 ≤ T by omega).trans (Nat.le_self_pow (by decide) T)
  obtain ⟨input⟩ := Hbag F U _ hl hu hk hshort
  obtain ⟨c, hc, hw⟩ := Hsplit input hl (T^9990) (Nat.one_le_pow _ _ hpos)
  refine ⟨c, hc.trans input.mass_le, hw.trans ?_⟩
  calc
    _ ≤ C * ((3 * U.card) * T^9990 * (Nat.log2 (4 * T^10010) + 1)) :=
      Nat.mul_le_mul_left C (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ input.mass_le))
    _ = U.card * (C * (3 * (Nat.log2 (4 * T^10010) + 1) * T^9990)) := by ac_rfl

open scoped Classical in
/-- Uniform extraction from the small-bag and strong-splitting theorems. The
cutoff is independent of `V`, the support size, and the number of retries. -/
theorem extracts_of_helpers
    (Hbag : ∀ {V : Type u} [Fintype V] (E : Edges V) (S : Finset V) (k : ℕ),
      Loopless E → Supported E S → 2 ≤ k → Short E k → Nonempty (BagData E S (4 * k)))
    (Hsplit : ∀ {V : Type u} [Fintype V] {E : Edges V} {S : Finset V} {M : ℕ}
      (input : BagData E S M), Loopless E → ∀ a : ℕ, 1 ≤ a →
      ∃ c : Cores E S a M, bankMass c.banks ≤ bankMass input.bags ∧
        (E \ bankEdges c.banks).card ≤ bankMass input.bags * a * (Nat.log2 M + 1)) :
    ∃ T₀ : ℕ, ∀ {V : Type u} [Fintype V], Extracts V T₀ := by
  refine ⟨65536, ?_⟩
  intro V _
  apply extracts_at_cutoff_of_helpers (C := 1) Hbag
  intro E S M input hloop a ha
  simpa only [one_mul] using Hsplit input hloop a ha

end Erdos184.EG
