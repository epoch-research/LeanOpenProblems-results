import Submission.OddAcquire
import Submission.OddSpinePattern

/-! # From persistent odd moves to canonical power containment

The bottom star is supplied by density on the prescribed leaf shore. A stage
chooses its dense refinement and input width before the taboo budget is set.
The remaining stages are acquired inside that refinement; their graphs stay
there, while their rich promises can be read in the original graph.
-/

namespace Erdos571.OddAcquire
open Filter Finset SimpleGraph OddSpine

open scoped Classical in
/-- Counting at the opposite shore counts each edge exactly once. Thus some
hub there has enough neighbours on the requested shore. -/
theorem seed_of_many_edges {S : HostSeq} {i : ℕ} (b : Bool) (M : ℕ)
    (he : S.n i * M < (S.G i).edgeFinset.card) : Seed (S.G i) (shore S i b) M := by
  classical
  let H := univ.filter fun v => S.color i v ≠ b
  have bip : (S.G i).IsBipartiteWith (H : Set _) (shore S i b : Set _) := by
    constructor
    · exact Set.disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2 (mem_shore.mp hy)
    · intro v w hvw
      have hne := S.proper i v w hvw
      simp only [H, mem_coe, mem_filter, mem_univ, true_and, mem_shore]
      cases b <;> cases hv : S.color i v <;> cases hw : S.color i w <;> simp_all
  have big : ∑ _ ∈ H, M < ∑ v ∈ H, (S.G i).degree v := by
    rw [sum_const, Nat.nsmul_eq_mul, isBipartiteWith_sum_degrees_eq_card_edges bip]
    exact (Nat.mul_le_mul_right M (card_le_univ H)).trans_lt (by simpa using he)
  obtain ⟨v, hv, hdeg⟩ := exists_lt_of_sum_lt big
  refine ⟨v, ?_⟩
  rw [← isBipartiteWith_neighborFinset bip hv, card_neighborFinset_eq_degree]
  exact hdeg.le

/-- Any fixed seed width is eventually available, without a maximum-degree
or minimum-degree assumption. Applied to `F.out`, this uses the refined edges. -/
theorem eventually_seed {S : HostSeq} (hd : S.Dense) (hn : Tendsto S.n atTop atTop)
    (hD : Tendsto S.D atTop atTop) (b : Bool) (M : ℕ) :
    ∀ᶠ i in atTop, Seed (S.G i) (shore S i b) M := by
  classical
  obtain ⟨C, hC⟩ := hd
  filter_upwards [hC, hn.eventually_gt_atTop 0, hD.eventually_gt_atTop (C * M)] with i hi hni hDi
  apply seed_of_many_edges b M
  by_contra! h
  have hle := hi.trans (Nat.mul_le_mul_left C h)
  rw [show C * (S.n i * M) = S.n i * (C * M) by ac_rfl] at hle
  exact (Nat.mul_lt_mul_of_pos_left hDi hni).not_ge hle

end Erdos571.OddAcquire

namespace Erdos571.OddSpine
open SimpleGraph

/-- Change just the promised relation, not the seed or any of the stage graphs. -/
theorem Needs.mono_rel {V : Type*} {L : Finset V} {R R' : V → V → Prop}
    {q r B d t : ℕ} {K : SimpleGraph V} (need : Needs L R q r B d t K)
    (promote : ∀ x y, R x y → R' x y) : Needs L R' q r B d t K := by
  induction B, d, t, K using Needs.induct q with
  | case1 M H => simpa only [Needs.eq_1] using need
  | case2 B t K ih =>
    rw [Needs.eq_2] at need ⊢
    obtain ⟨M, H, sub, op, prev⟩ := need
    exact ⟨M, H, sub, op.weaken le_rfl promote, ih M H prev⟩
  | case3 B d t K ih =>
    rw [Needs.eq_3] at need ⊢
    obtain ⟨M, H, sub, op, prev⟩ := need
    exact ⟨M, H, sub, op.weaken le_rfl promote, ih M H prev⟩

end Erdos571.OddSpine

namespace Erdos571.OddAcquire
open Filter SimpleGraph OddSpine

/-- A refinement inherits the original colouring at the selected index. -/
theorem Eq.shore_out {S : HostSeq} (F : S.Ref) (i : ℕ) (b : Bool) :
    shore F.out i b = shore S (F.val.index i) b := rfl

/-- The inner schedule still constructs its stars and prefixes in `F.val.G i`;
only its shore and promises are now read in the outer sequence. -/
private theorem promote_needs {S : HostSeq} (F : S.Ref) {i : ℕ} {b : Bool} {j A q r B d t : ℕ}
    (need : Needs (shore F.out i b) (SP.Rich (F.out.G i) j A) q r B d t (F.out.G i)) :
    Needs (shore S (F.val.index i) b) (SP.Rich (S.G (F.val.index i)) j A) q r B d t (F.val.G i) := by
  rw [← Eq.shore_out]
  exact need.mono_rel (rich_mono (F.val.le i) le_rfl)

/-- Realize any finite backward request on a subsequence. The final graph and
all rich promises in the returned `Needs` are in the *original* host at the
composed index. All widths and the common refinement are chosen before `A`.
Each new input width comes from the just-chosen move. -/
theorem eventually_needs_of_acquires {j r q : ℕ} (B d : ℕ) {t : ℕ} (ht : 0 < t)
    (S : HostSeq) (hd : S.Dense) (hn : Tendsto S.n atTop atTop) (hD : Tendsto S.D atTop atTop)
    (b : Bool) (naked : ∀ F : S.Ref, Acquires .naked F.out b j r q)
    (pair : ∀ F : S.Ref, Acquires .pair F.out b j r q) :
    ∃ T : S.Ref, ∀ A : ℕ, ∀ᶠ i in atTop,
      Needs (shore S (T.val.index i) b) (SP.Rich (S.G (T.val.index i)) j A)
        q r B d t (S.G (T.val.index i)) := by
  cases d with
  | zero =>
    cases B with
    | zero =>
      refine ⟨HostSeq.Ref.id S hd, fun A => ?_⟩
      simpa only [Needs.eq_1, HostSeq.Ref.id, HostSeq.Step.id_index] using eventually_seed hd hn hD b t
    | succ B =>
      have get : Acquires .pair S b j r q := pair (HostSeq.Ref.id S hd)
      obtain ⟨F, M, hM, offer⟩ := get t ht
      obtain ⟨T, inner⟩ := eventually_needs_of_acquires B q hM F.out F.dense
        (F.val.tendsto_n hn) (F.val.tendsto_D hD) b (fun U => naked (F.comp U))
        (fun U => pair (F.comp U))
      refine ⟨F.comp T, fun A => ?_⟩
      filter_upwards [inner A, T.val.eventually_index (offer A (budget B q q M r))] with i hi hop
      rw [Needs.eq_2]
      exact ⟨M, _, F.val.le (T.val.index i), hop, promote_needs F hi⟩
  | succ d =>
    have get : Acquires .naked S b j r q := naked (HostSeq.Ref.id S hd)
    obtain ⟨F, M, hM, offer⟩ := get t ht
    obtain ⟨T, inner⟩ := eventually_needs_of_acquires B d hM F.out F.dense
      (F.val.tendsto_n hn) (F.val.tendsto_D hD) b (fun U => naked (F.comp U))
      (fun U => pair (F.comp U))
    refine ⟨F.comp T, fun A => ?_⟩
    filter_upwards [inner A, T.val.eventually_index (offer A (budget B d q M r))] with i hi hop
    rw [Needs.eq_3]
    exact ⟨M, _, F.val.le (T.val.index i), hop, promote_needs F hi⟩
termination_by (B, d)

/-- Persistent naked and pair acquisitions on one shore force the canonical
anchored power in an original host, not just a supply of local moves. -/
theorem contains_of_acquires {n e m t j : ℕ} (he : n + 1 ≤ e) (ht : 0 < t) (hj : j ≤ m + 1)
    (S : HostSeq) (hd : S.Dense) (hn : Tendsto S.n atTop atTop) (hD : Tendsto S.D atTop atTop)
    (b : Bool) (naked : ∀ F : S.Ref, Acquires .naked F.out b j (m+1-j) (e-n))
    (pair : ∀ F : S.Ref, Acquires .pair F.out b j (m+1-j) (e-n)) :
    ∃ i, ((Pattern.ratCaterpillar he).anchored m).power t ⊑ S.G i := by
  obtain ⟨T, hT⟩ := eventually_needs_of_acquires (n+1) (e-n) ht S hd hn hD b naked pair
  obtain ⟨i, need⟩ := (hT (amplitude n (e-n) t (m+1))).exists
  exact ⟨T.val.index i, Needs.contains_rat he need hj (by omega) le_rfl le_rfl⟩

end Erdos571.OddAcquire
