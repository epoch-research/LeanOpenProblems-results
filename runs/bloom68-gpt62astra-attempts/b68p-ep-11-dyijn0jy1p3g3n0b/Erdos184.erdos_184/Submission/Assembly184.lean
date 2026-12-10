import Submission.EngineDefs
import Submission.Realize184
import Submission.Short184
import Submission.Global184
import Submission.Cover184
import Submission.Pack184

/-! # Closing the dense-case edge ledger

The main-stage certificate is for the graph being partitioned. Its allocated
channels are not available to the short cleanup, and only the pool edges
actually used in realization are unavailable to the sparse finishing rule.
-/

namespace EG184.Routing

universe u v

private theorem restore_val {α : Type*} [DecidableEq α] {S T : Finset α} (h : T ⊆ S) :
    (S \ T).val + T.val = S.val :=
  Multiset.sub_add_cancel (Finset.val_le_iff.mpr h)

/-- Remove both reserves first. Whatever is neither reserved nor in the main
net belongs to the failed tests `T`, *without* charging all of `T`. -/
private theorem split_reserves {α : Type*} [DecidableEq α] {W P Q T : Finset α}
    (hP : P ⊆ W) (hQ : Q ⊆ W) (hd : Disjoint P Q) :
    ∃ F ⊆ W, F ⊆ T ∧ (W \ ((P ∪ Q) ∪ T)).val + Q.val + P.val + F.val = W.val := by
  let R := W \ (P ∪ Q)
  let M := W \ ((P ∪ Q) ∪ T)
  have hM : M ⊆ R := Finset.sdiff_subset_sdiff_right W Finset.subset_union_left
  refine ⟨R \ M, Finset.sdiff_subset.trans Finset.sdiff_subset, ?_, ?_⟩
  · intro e he
    obtain ⟨heR, heM⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heW, hePQ⟩ := Finset.mem_sdiff.mp heR
    by_contra heT
    exact heM (Finset.mem_sdiff.mpr ⟨heW, fun h ↦ (Finset.mem_union.mp h).elim hePQ heT⟩)
  · change M.val + Q.val + P.val + (R \ M).val = W.val
    calc
      _ = ((R \ M).val + M.val) + (P.val + Q.val) := by ac_rfl
      _ = R.val + (P.disjUnion Q hd).val := by rw [restore_val hM, Finset.disjUnion_val]
      _ = W.val := by rw [Finset.disjUnion_eq_union]; exact restore_val (Finset.union_subset hP hQ)

variable {V : Type u} {I : Type v} [Fintype I] {s : ℕ}
    {U bad : Finset V} {E : Finset (Sym2 V)} {C : I → Finset V}
    {H : I → Col → Finset (Sym2 V)} {B : Batch I V} {lab : V → Label}

private theorem pool_location (hp : Pools E C H s) (pack : Packed C E U B bad s)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) :
    poolEdges H ⊆ incident E (scope C) ∧ Disjoint (poolEdges H) (batchEdges B) := by
  classical
  have core {e : Sym2 V} (he : e ∈ poolEdges H) : ∃ i, e ∈ inside E (C i) := by
    obtain ⟨i, c, hic⟩ : ∃ i c, e ∈ H i c := by simpa [poolEdges] using he
    exact ⟨i, hp.sub i c hic⟩
  constructor
  · intro e he
    obtain ⟨i, hi⟩ := core he
    obtain ⟨heE, hall⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨heE, e.out.1, e.out_fst_mem,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hall _ e.out_fst_mem⟩⟩
  · apply Finset.disjoint_left.mpr
    intro e heP heB
    obtain ⟨i, hi⟩ := core heP
    exact Finset.disjoint_left.mp (pack.batchEdges_disjoint_inside hd i) heB hi

set_option exponentiation.threshold 1020 in
private theorem bad_fourth_le {a N t : ℕ} (hs : 2 ≤ s) (hlo : s^1000 ≤ N) (hhi : N ≤ s^1001)
    (ht : t ≤ s^2) (hbad : a * s^778 ≤ 3 * (4096 * N) * t^2) : a^4 ≤ N := by
  have hpos : 0 < s := by omega
  have hc : 12288 ≤ s^14 := (by decide : 12288 ≤ 2^14).trans (Nat.pow_le_pow_left hs 14)
  have hcap : a * s^778 ≤ s^241 * s^778 := calc
    _ ≤ 12288 * N * t^2 := by simpa only [← Nat.mul_assoc] using hbad
    _ ≤ (s^14 * s^1001) * (s^2)^2 := Nat.mul_le_mul (Nat.mul_le_mul hc hhi) (Nat.pow_le_pow_left ht 2)
    _ = _ := by simp only [← pow_mul, ← pow_add]
  have ha := Nat.le_of_mul_le_mul_right hcap (pow_pos hpos _)
  calc
    a^4 ≤ (s^241)^4 := Nat.pow_le_pow_left ha 4
    _ = s^964 := (pow_mul s 241 4).symm
    _ ≤ s^1000 := Nat.pow_le_pow_right hpos (by decide)
    _ ≤ N := hlo

open scoped Classical in
/-- A subgraph of the packed channels inherits the short cleanup's location,
size and degree hypotheses, whether or not it is a union of entire channels. -/
private theorem cleanup_channels (hs : 2 ≤ s) (hlo : s^1000 ≤ U.card) (ht : Fintype.card I ≤ s^2)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hE : proper E) (hU : supported E U)
    (pack : Packed C E U B bad s) {R : Finset (Sym2 V)} (hR : R ⊆ batchEdges B) :
    ∃ (J : Multiset (Job I V)) (Z : Multiset (List V)), labor J + wordSum Z = R.val ∧
      (∀ j ∈ J, Ready C lab j) ∧ J.card ≤ 8195 * U.card ∧ (∀ v, (bills J).count v ≤ s^790) ∧
      (∀ p ∈ Z, good p) ∧ Z.card ≤ 16391 * U.card := by
  have hBW := pack.batchEdges_subset_incident
  have hBE : batchEdges B ⊆ E := hBW.trans (Finset.filter_subset ..)
  have hRE := hR.trans hBE
  apply short_cleanup_of_large hs U R C lab hlo ht hd (Global.proper_sub hE hRE) (Global.supported_sub hU hRE)
  · exact fun _ he ↦ (Finset.mem_filter.mp (hBW (hR he))).2
  · exact (Finset.card_le_card hR).trans pack.card_batchEdges_le
  · exact fun v ↦ (Finset.card_le_card (Global.adj_sub (Global.proper_sub hE hBE) hR v)).trans
      (pack.card_adj_batchEdges_le v)

private theorem all_add {α : Type*} {p : α → Prop} {S T : Multiset α}
    (hs : ∀ x ∈ S, p x) (ht : ∀ x ∈ T, p x) : ∀ x ∈ S + T, p x :=
  fun x hx ↦ (Multiset.mem_add.mp hx).elim (hs x) (ht x)

private theorem wordSum_add (S T : Multiset (List V)) : wordSum (S + T) = wordSum S + wordSum T :=
  Multiset.add_bind ..

set_option exponentiation.threshold 1001 in
/-- Realize both sorts of jobs together, so that the pool withdrawal `A` is
shared and no edge can be used by both sorts. -/
private theorem routed_account (hs : 2 ≤ s) (hlo : s^1000 ≤ U.card) (hhi : U.card ≤ s^1001)
    (ht : Fintype.card I ≤ s^2) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hE : proper E) (hU : supported E U) (hp : Pools E C H s) (pack : Packed C E U B bad s)
    (hr : Router C H lab s) (stage : MainStage U E C H B bad lab s) :
    ∃ (Y : Multiset (List V)) (A : Finset (Sym2 V)), A ⊆ poolEdges H ∧
      wordSum Y = (mainNet E C H B bad).val + (batchEdges B).val + A.val ∧
      (∀ p ∈ Y, good p) ∧ Y.card ≤ 32807 * U.card := by
  classical
  obtain ⟨J, D, X, hX, hJ, rJ, nJ, bJ, gD, nD⟩ := stage
  let R := batchEdges B \ X
  have sub : R ⊆ batchEdges B := Finset.sdiff_subset
  obtain ⟨K, Z, hK, rK, nK, bK, gZ, nZ⟩ := cleanup_channels (lab := lab) hs hlo ht hd hE hU pack sub
  have size : (J + K).card ≤ 20000 * U.card := by rw [Multiset.card_add]; omega
  have budget : s^790 + s^790 ≤ s^800 := calc
    _ = 2 * s^790 := (two_mul _).symm
    _ ≤ s^1 * s^790 := Nat.mul_le_mul_right _ (by simpa using hs)
    _ = s^791 := (pow_add s 1 790).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have load (v : V) : (bills (J + K)).count v ≤ s^800 := by
    simpa only [bills, Multiset.add_bind, Multiset.count_add] using
      (Nat.add_le_add (bJ v) (bK v)).trans budget
  obtain ⟨Y, A, hA, hY, gY, nY⟩ := realize_jobs_of_large hs U E C H lab hhi hp hr (J + K)
    (all_add rJ rK) size load
  refine ⟨Y + D + Z, A, hA, ?_, all_add (all_add gY gD) gZ, ?_⟩
  · have hraw : labor (J + K) = labor J + labor K := Multiset.add_bind ..
    have hR : R.val + X.val = (batchEdges B).val := restore_val hX
    rw [wordSum_add, wordSum_add, hY, hraw]
    calc
      _ = (labor J + wordSum D) + (labor K + wordSum Z) + A.val := by ac_rfl
      _ = _ := by rw [hJ, hK, ← hR]; ac_rfl
  · simp only [Multiset.card_add] at nY ⊢
    omega

/-- Explicit dense-case ledger, conditional on `stage` for **this graph**.
The sparse finishing rule is needed only on proper, supported subgraphs of
these pools. Support is inherited from `E`; no ambient `Fintype V` is needed. -/
theorem assemble_main {b : ℝ} (hs : 2 ≤ s) (hlo : s^1000 ≤ U.card) (hhi : U.card ≤ s^1001)
    (ht : Fintype.card I ≤ s^2) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hE : proper E) (hU : supported E U) (hp : Pools E C H s) (pack : Packed C E U B bad s)
    (hr : Router C H lab s)
    (finish : ∀ Z ⊆ poolEdges H, proper Z → supported Z U → sparse Z → bound Z (b * U.card))
    (stage : MainStage U E C H B bad lab s) :
    bound (incident E (scope C)) ((b + 100000) * U.card) := by
  classical
  obtain ⟨D, A, hA, hD, gD, nD⟩ := routed_account hs hlo hhi ht hd hE hU hp pack hr stage
  obtain ⟨poolW, sep⟩ := pool_location hp pack hd
  have hWE : incident E (scope C) ⊆ E := Finset.filter_subset ..
  -- Sparse finishing sees only the pool edges *not* withdrawn by realization.
  have sub : poolEdges H \ A ⊆ poolEdges H := Finset.sdiff_subset
  have subE := (sub.trans poolW).trans hWE
  obtain ⟨S, hS, gS, nS⟩ := finish (poolEdges H \ A) sub (Global.proper_sub hE subE)
    (Global.supported_sub hU subE) (Global.sparse_sub sub hp.residual)
  change wordSum S = (poolEdges H \ A).val at hS
  -- Failed-test edges get charged only after removing *both* reserves.
  obtain ⟨F, hFW, hFT, split⟩ := split_reserves (T := incident E bad) poolW pack.batchEdges_subset_incident sep
  change (mainNet E C H B bad).val + (batchEdges B).val + (poolEdges H).val + F.val = _ at split
  have hFE := hFW.trans hWE
  have hcover (e : Sym2 V) (he : e ∈ F) : ∃ x ∈ e, x ∈ bad := (Finset.mem_filter.mp (hFT he)).2
  have small : (bad.card : ℝ)^4 ≤ U.card := by exact_mod_cast bad_fourth_le hs hlo hhi ht pack.bad_bound
  have paid : bound F (14 * U.card) := Global.bound_mono
    (small_vertex_cover_bound U bad F pack.bad_sub (Global.proper_sub hE hFE) (Global.supported_sub hU hFE) hcover)
    (by linarith only [small])
  obtain ⟨T, hT, gT, nT⟩ := paid
  change wordSum T = F.val at hT
  refine ⟨D + S + T, ?_, all_add (all_add gD gS) gT, ?_⟩
  · change wordSum (D + S + T) = _
    rw [wordSum_add, wordSum_add, hD, hS, hT]
    calc
      _ = (mainNet E C H B bad).val + (batchEdges B).val + ((poolEdges H \ A).val + A.val) + F.val := by ac_rfl
      _ = _ := by rw [restore_val hA]; exact split
  · simp only [Multiset.card_add, Nat.cast_add]
    have hD' : (D.card : ℝ) ≤ 32807 * U.card := by exact_mod_cast nD
    linarith only [hD', nS, nT, (Nat.cast_nonneg U.card : (0 : ℝ) ≤ U.card)]

/-- In the finite-vertex case the sparse constant can be chosen before the
scale, types, graph, and its main-stage certificate. The cutoff is `2`. -/
theorem assemble_main_uniform : ∃ K : ℝ, 0 < K ∧ ∀ {s : ℕ}, 2 ≤ s →
    ∀ {V : Type u} [Fintype V] {I : Type v} [Fintype I]
      (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (H : I → Col → Finset (Sym2 V))
      (B : Batch I V) (bad : Finset V) (lab : V → Label),
      s^1000 ≤ U.card → U.card ≤ s^1001 → Fintype.card I ≤ s^2 →
      (Pairwise fun i j ↦ Disjoint (C i) (C j)) → proper E → supported E U →
      Pools E C H s → Packed C E U B bad s → Router C H lab s → MainStage U E C H B bad lab s →
      bound (incident E (scope C)) (K * U.card) := by
  obtain ⟨b, hb, finish⟩ := sparse_linear_bound.{u}
  refine ⟨b + 100000, by linarith only [hb], ?_⟩
  intro s hs V _ I _ U E C H B bad lab hlo hhi ht hd hE hU hp pack hr stage
  exact assemble_main hs hlo hhi ht hd hE hU hp pack hr (fun Z _ ↦ finish Z U) stage

end EG184.Routing
