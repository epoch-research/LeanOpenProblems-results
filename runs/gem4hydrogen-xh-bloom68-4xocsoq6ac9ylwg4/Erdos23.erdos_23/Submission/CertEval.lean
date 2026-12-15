import Submission.FastCert
import Submission.PackedQuad

/-!
# Pure-ℕ Certificate Checking, Fast Kernel Evaluators, and Soundness Bridges

This module implements:
1. Bit/BST utilities (`natToBits`, `mkCodeBT`, `SigBST`, `qTree` checks),
2. Pure-`ℕ` upper-triangular rank-1 verification (`checkUpperMat`, `unfoldSymm`,
   `checkAutFoldMat`),
3. Symmetric `{A ≤ B}` disjoint-pair combinators (`foldSymOffAux`, `fvCutWeight`,
   `sum_root_emb_eq_chooseL_auts`),
4. Unified certificate schema (`QuadBlock`, `CertItem`, `RawCert`, `PrepCert`),
   static verifier (`certStaticOk`), fast kernel evaluator (`evalPrepCert`), error
   coefficient (`certErrCoeff`), and exact theorem `evalCert_sound` bridging
   to `FlagSound.lean`.
-/

namespace Erdos23

open SimpleGraph Finset

section BitAndSigUtils

def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, n => (n % 2 == 1) :: natToBits d (n / 2)

lemma natToBits_length (d n : ℕ) : (natToBits d n).length = d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp [natToBits, ih]

lemma bitsToNat_natToBits (d n : ℕ) (hn : n < 2 ^ d) :
    bitsToNat (natToBits d n) = n := by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have : n = 0 := by omega
    subst this; rfl
  | succ d ih =>
    simp only [natToBits, bitsToNat_cons]
    have hlt : n / 2 < 2 ^ d := by
      rw [pow_succ'] at hn
      omega
    rw [ih (n / 2) hlt]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

lemma btVal_foldStep_natToBits {α : Type*} (t : BTree α) (d n : ℕ) (hn : n < 2 ^ d) :
    btVal (foldStep id (natToBits d n) t) = t.get n := by
  rw [btVal_eq_get0, foldStep_get, List.map_id, bitsToNat_natToBits d n hn]
  simp

lemma natToBits_testBit (d n t : ℕ) (ht : t < d) :
    (natToBits d n)[t]'(by rw [natToBits_length]; exact ht) = n.testBit t := by
  induction d generalizing n t with
  | zero => omega
  | succ d ih =>
    cases t with
    | zero =>
      simp only [natToBits, List.getElem_cons_zero]
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ t =>
      simp only [natToBits, List.getElem_cons_succ, Nat.testBit_succ]
      exact ih (n / 2) t (by omega)

def mkCodeBT (m c : ℕ) : BTree (BTree Bool) :=
  btOfList (btOfList false 4 []) 4
    ((List.range m).map (fun i =>
      btOfList false 4 ((List.range m).map (fun j => codeAdj c i j))))

lemma matValid_mkCodeBT {m c : ℕ} (hm : m ≤ 16) :
    matValid m c (mkCodeBT m c) = true := by
  unfold matValid mkCodeBT
  simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies]
  intro i j
  have hi : i.1 < 2 ^ 4 := lt_of_lt_of_le i.isLt (by omega)
  have hj : j.1 < 2 ^ 4 := lt_of_lt_of_le j.isLt (by omega)
  rw [btOfList_get _ 4 _ i.1 hi]
  have hlen1 : i.1 < ((List.range m).map (fun i =>
      btOfList false 4 ((List.range m).map (fun j => codeAdj c i j)))).length := by
    simp [i.isLt]
  rw [List.getD_eq_getElem _ _ hlen1, List.getElem_map, List.getElem_range]
  rw [btOfList_get _ 4 _ j.1 hj]
  have hlen2 : j.1 < ((List.range m).map (fun j => codeAdj c i.1 j)).length := by
    simp [j.isLt]
  rw [List.getD_eq_getElem _ _ hlen2, List.getElem_map, List.getElem_range]

-- Signature BST for `LinEdgePairGroup` (`e6`, `e7`, `e8`, ...)

inductive SigBST (α : Type*)
  | leaf
  | node (key : List (ℕ × ℕ × ℕ)) (val : α) (left right : SigBST α)
  deriving Repr, BEq

def cmpTriple (a b : ℕ × ℕ × ℕ) : Ordering :=
  match compare a.1 b.1 with
  | .eq => match compare a.2.1 b.2.1 with
    | .eq => compare a.2.2 b.2.2
    | o => o
  | o => o

def cmpSigList : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => match cmpTriple x y with
    | .eq => cmpSigList xs ys
    | o => o

def SigBST.lookup {α : Type*} (dflt : α) (k : List (ℕ × ℕ × ℕ)) : SigBST α → α
  | .leaf => dflt
  | .node key val l r => match cmpSigList k key with
    | .lt => l.lookup dflt k
    | .eq => val
    | .gt => r.lookup dflt k

def maxBSTFirst : SigBST (ℕ × ℕ) → ℕ
  | .leaf => 0
  | .node _ v l r => max v.1 (max (maxBSTFirst l) (maxBSTFirst r))

def maxBSTSecond : SigBST (ℕ × ℕ) → ℕ
  | .leaf => 0
  | .node _ v l r => max v.2 (max (maxBSTSecond l) (maxBSTSecond r))

lemma lookup_le_maxBSTFirst (t : SigBST (ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ)) :
    (t.lookup (0, 0) k).1 ≤ maxBSTFirst t := by
  induction t with
  | leaf => simp [SigBST.lookup, maxBSTFirst]
  | node key val l r ihl ihr =>
    simp only [SigBST.lookup, maxBSTFirst]
    cases cmpSigList k key
    · exact le_trans ihl (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_max_left _ _
    · exact le_trans ihr (le_trans (le_max_right _ _) (le_max_right _ _))

lemma lookup_le_maxBSTSecond (t : SigBST (ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ)) :
    (t.lookup (0, 0) k).2 ≤ maxBSTSecond t := by
  induction t with
  | leaf => simp [SigBST.lookup, maxBSTSecond]
  | node key val l r ihl ihr =>
    simp only [SigBST.lookup, maxBSTSecond]
    cases cmpSigList k key
    · exact le_trans ihl (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_max_left _ _
    · exact le_trans ihr (le_trans (le_max_right _ _) (le_max_right _ _))

-- Pattern-mask `qTree` bounds and generator invariance

def checkQBounds (k Dq : ℕ) (qTree : BTree ℕ) : Bool :=
  checkTreeLeaves (fun _ val => val ≤ 2 * Dq) k [] qTree

lemma checkQBounds_sound {k Dq : ℕ} {qTree : BTree ℕ}
    (h : checkQBounds k Dq qTree = true) {p : ℕ} (hp : p < 2 ^ k) :
    qTree.get p ≤ 2 * Dq := by
  have hspec := checkTreeLeaves_sound _ qTree k h (natToBits k p) (natToBits_length k p)
  rw [bitsToNat_natToBits k p hp] at hspec
  exact of_decide_eq_true hspec

def permMaskBits (pv : List ℕ) (bs : List Bool) : List Bool :=
  pv.map (fun j => bs.getD j false)

def checkQGenInv (k : ℕ) (qTree : BTree ℕ) (gens_pv : List (List ℕ)) : Bool :=
  gens_pv.all (fun pv =>
    (pv.length == k) &&
    checkTreeLeaves (fun bs val => btVal (foldStep id (permMaskBits pv bs) qTree) == val) k [] qTree)

def patMaskFv {N : ℕ} (Φ : List (FVert N)) (u : FVert N) : ℕ :=
  bitsToNat (Φ.map (fun r => fvAdj u r))

lemma foldStep_patMaskFv {N : ℕ} (Φ : List (FVert N)) (u : FVert N) (t : BTree ℕ) :
    btVal (foldStep (fun r => fvAdj u r) Φ t) = t.get (patMaskFv Φ u) := by
  rw [btVal_eq_get0, foldStep_get]
  simp [patMaskFv]

lemma patMaskFv_eq_patMask {N k : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Φ₀ : List (FVert N)) (hΦ_len : Φ₀.length = k)
    (Φ : Fin k ↪ Fin N) (hΦ_idx : ∀ i : Fin k, (Φ₀[i.1]'(by omega)).idx = Φ i)
    (u : FVert N) (hadj : ∀ r ∈ Φ₀, fvAdj u r = decide (G.Adj u.idx r.idx)) :
    patMaskFv Φ₀ u = patMask G Φ u.idx := by
  unfold patMaskFv patMask
  rw [bitsToNat_map_eq_sum]
  refine Fintype.sum_equiv (finCongr hΦ_len) _ _ fun i => ?_
  have hr_mem : Φ₀[i.1]'i.isLt ∈ Φ₀ := List.getElem_mem _
  have hfin : (finCongr hΦ_len i).1 = i.1 := rfl
  rw [hadj _ hr_mem]
  have hi' : Φ₀[i.1].idx = Φ (finCongr hΦ_len i) := by
    have := hΦ_idx (finCongr hΦ_len i)
    simpa [finCongr] using this
  rw [hi']
  simp

lemma checkQGenInv_gen_sound {k : ℕ} {qTree : BTree ℕ} {pv : List ℕ}
    (hlen : pv.length = k)
    (hchk : checkTreeLeaves (fun bs val => btVal (foldStep id (permMaskBits pv bs) qTree) == val) k [] qTree = true)
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Φ : Fin k ↪ Fin N) (e : Equiv.Perm (Fin k))
    (he_eq : ∀ i : Fin k, pv.getD i.1 0 = (e i).1)
    (N_fin : Fin N) :
    qTree.get (patMask G (e.toEmbedding.trans Φ) N_fin) = qTree.get (patMask G Φ N_fin) := by
  let p := patMask G Φ N_fin
  have hp_lt : p < 2 ^ k := by
    dsimp [p, patMask]
    have hle : ∑ i : Fin k, (if G.Adj N_fin (Φ i) then 2 ^ i.1 else 0) ≤
        ∑ i : Fin k, 2 ^ i.1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    have hsum2 : ∑ i : Fin k, 2 ^ i.1 = 2 ^ k - 1 := by
      have aux : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 ^ i = 2 ^ m - 1 := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [pow_succ']; omega
      have auxk := aux k
      rw [← Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)] at auxk
      exact auxk
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  let bs := natToBits k p
  have hbs_len : bs.length = k := natToBits_length k p
  have hspec := checkTreeLeaves_sound _ qTree k hchk bs hbs_len
  simp only [beq_iff_eq] at hspec
  rw [btVal_eq_get0, foldStep_get, List.map_id, bitsToNat_natToBits k p hp_lt] at hspec
  have hperm_eq : bitsToNat (permMaskBits pv bs) = patMask G (e.toEmbedding.trans Φ) N_fin := by
    unfold permMaskBits patMask
    rw [bitsToNat_map_eq_sum]
    refine (Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_)
    let i' : Fin k := finCongr hlen i
    have hget : bs.getD (pv[i.1]'i.isLt) false =
        (natToBits k p)[(e i').1]'(by rw [natToBits_length]; exact (e i').isLt) := by
      have hpvi : pv[i.1]'i.isLt = (e i').1 := by
        have hg := he_eq i'
        simpa [List.getD, i.isLt, i'] using hg
      rw [hpvi, List.getD, List.getElem?_eq_getElem (by rw [hbs_len]; exact (e i').isLt)]
      rfl
    rw [hget, natToBits_testBit k p (e i').1 (e i').isLt]
    have hbit : p.testBit (e i').1 = decide (G.Adj N_fin (Φ (e i'))) := by
      dsimp only [p, patMask]
      have hinj : Set.InjOn (fun j : Fin k => j.1) (Finset.univ : Finset (Fin k)) := fun a _ b _ h => Fin.ext h
      have hbit' := bit_sum_div_mod (Finset.univ : Finset (Fin k)) (fun j : Fin k => j.1) hinj
        (fun j => decide (G.Adj N_fin (Φ j))) (e i') (Finset.mem_univ _)
      have hsum_eq : (∑ j : Fin k, if G.Adj N_fin (Φ j) then 2 ^ j.1 else 0) =
          ∑ j : Fin k, if decide (G.Adj N_fin (Φ j)) = true then 2 ^ j.1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [hsum_eq, Nat.testBit_eq_decide_div_mod_eq, hbit']
      simp
    rw [hbit]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    by_cases hadj : G.Adj N_fin (Φ (e i'))
    · simp [hadj, i']
    · simp [hadj, i']
  rw [hperm_eq] at hspec
  exact hspec

lemma checkQGenInv_autSteps_sound {k r cσ eb d_log dim : ℕ}
    {σ_adj : ℕ → ℕ → Bool} {σ_degs : List ℕ} {idxTree : BTree ℕ}
    {gens : List (List ℕ × List ℕ)}
    {autSteps : List (List ℕ × List ℕ × Option (ℕ × ℕ))}
    {qTree : BTree ℕ}
    (hσ_adj : ∀ i < k, ∀ j < k, σ_adj i j = codeAdj cσ i j)
    (hσ_degs : ∀ i : Fin k, σ_degs.getD i.1 0 = degOf (codeGraph k cσ) i)
    (haut : autStepsValid k r eb d_log dim σ_adj σ_degs idxTree gens autSteps = true)
    (hqinv : checkQGenInv k qTree (gens.map Prod.fst) = true)
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Φ : Fin k ↪ Fin N) (u : Fin N) (e : codeGraph k cσ ≃g codeGraph k cσ) :
    qTree.get (patMask G (e.toEquiv.toEmbedding.trans Φ) u) = qTree.get (patMask G Φ u) := by
  have hsteps_raw := haut
  unfold autStepsValid at hsteps_raw
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hsteps_raw
  rcases hsteps_raw with ⟨⟨⟨_, hgens⟩, hmap⟩, hsteps⟩
  have hgen_inv : ∀ g ∈ gens, ∀ (Φ' : Fin k ↪ Fin N),
      ∃ e_g : codeGraph k cσ ≃g codeGraph k cσ,
        g.1.length = k ∧ (∀ i : Fin k, g.1.getD i.1 0 = (e_g i).1) ∧
        qTree.get (patMask G (e_g.toEquiv.toEmbedding.trans Φ') u) = qTree.get (patMask G Φ' u) := by
    intro ⟨pv, pf⟩ hmem Φ'
    have hg := hgens (pv, pf) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hg
    rcases hg with ⟨⟨⟨hpv_aut, _⟩, _⟩, _⟩
    obtain ⟨hpv_len, _, _, e_g, he_eq⟩ := findAuts_sound σ_adj σ_degs hσ_adj hpv_aut
    have he_gd : ∀ i : Fin k, pv.getD i.1 0 = (e_g i).1 := fun i => by
      simp [List.getD, hpv_len, i.isLt, he_eq i]
    have hq_g : checkTreeLeaves (fun bs val => btVal (foldStep id (permMaskBits pv bs) qTree) == val) k [] qTree = true := by
      unfold checkQGenInv at hqinv
      simp only [List.all_eq_true, List.mem_map, Bool.and_eq_true, beq_iff_eq] at hqinv
      exact (hqinv pv ⟨(pv, pf), hmem, rfl⟩).2
    refine ⟨e_g, hpv_len, he_gd, ?_⟩
    exact checkQGenInv_gen_sound hpv_len hq_g G Φ' e_g.toEquiv he_gd u
  have hstep_inv : ∀ idx : ℕ, ∀ (hidx : idx < autSteps.length),
      let (pv, _, _) := autSteps[idx]
      ∃ e' : codeGraph k cσ ≃g codeGraph k cσ,
        pv.length = k ∧ (∀ i : Fin k, pv.getD i.1 0 = (e' i).1) ∧
        ∀ Φ' : Fin k ↪ Fin N,
          qTree.get (patMask G (e'.toEquiv.toEmbedding.trans Φ') u) = qTree.get (patMask G Φ' u) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
      intro hidx
      have hrow := checkAutStepsAux_nth hsteps idx hidx
      simp only [zero_add] at hrow
      rcases hrow with ⟨_, _, hcase⟩
      rcases helem : autSteps[idx] with ⟨pv, pf, step⟩
      rw [helem] at hcase
      dsimp only at hcase
      cases step with
      | none =>
        rcases hcase with ⟨_, rfl, _⟩
        refine ⟨RelIso.refl _, by simp, fun i => by simp [List.getD, i.isLt], fun Φ' => ?_⟩
        congr 1
      | some pg =>
        rcases pg with ⟨p_idx, g_idx⟩
        rcases hcase with ⟨hp_lt, hg_lt, pv_p, pf_p, st_p, pv_g, pfTree_g, hp_get, hg_pv, _, hpv_comp, _⟩
        have hp_len_lt : p_idx < autSteps.length := lt_trans hp_lt hidx
        have hg_len_lt : g_idx < gens.length := by simpa using hg_lt
        have hp_elem : autSteps[p_idx]'hp_len_lt = (pv_p, pf_p, st_p) := by
          rw [List.getElem?_eq_getElem hp_len_lt] at hp_get
          exact Option.some.inj hp_get
        have hg_mem : gens[g_idx]'hg_len_lt ∈ gens := List.getElem_mem _
        have hg_p1 : (gens[g_idx]'hg_len_lt).1 = pv_g := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hg_len_lt] at hg_pv
          exact Option.some.inj hg_pv
        obtain ⟨e_p, hpv_p_len, he_p_eq, hq_p⟩ := ih p_idx hp_lt hp_len_lt
        simp only [List.get_eq_getElem, hp_elem] at hpv_p_len he_p_eq hq_p
        obtain ⟨e_g, hpv_g_len, he_g_eq, hq_g⟩ := hgen_inv _ hg_mem Φ
        rw [hg_p1] at hpv_g_len he_g_eq
        let e' : codeGraph k cσ ≃g codeGraph k cσ := e_g.trans e_p
        refine ⟨e', by simp [← hpv_comp, composePermList], ?_, fun Φ' => ?_⟩
        · intro i
          rw [← hpv_comp, List.getD, List.getElem?_eq_getElem (by simp [composePermList])]
          simp only [composePermList, List.getElem_map, List.getElem_range, Option.getD_some]
          change pv_p.getD (pv_g.getD i.1 0) 0 = (e' i).1
          rw [he_g_eq i, he_p_eq (e_g i)]
          rfl
        · have htrans : e'.toEquiv.toEmbedding.trans Φ' =
              e_g.toEquiv.toEmbedding.trans (e_p.toEquiv.toEmbedding.trans Φ') := by
            ext i; rfl
          rw [htrans]
          obtain ⟨e_g2, _, he_g2_eq, hq_g2⟩ := hgen_inv _ hg_mem (e_p.toEquiv.toEmbedding.trans Φ')
          rw [hg_p1] at he_g2_eq
          have hg_eq_fin : ∀ i : Fin k, (e_g i).1 = (e_g2 i).1 := fun i => by
            rw [← he_g_eq i, he_g2_eq i]
          have hchoose_eq : e_g2.toEquiv.toEmbedding = e_g.toEquiv.toEmbedding := by
            apply Function.Embedding.ext; intro i; exact Fin.ext (hg_eq_fin i).symm
          rw [hchoose_eq] at hq_g2
          exact hq_g2.trans (hq_p Φ')
  have hmem := findAuts_complete σ_adj σ_degs hσ_adj hσ_degs e
  rw [← hmap, List.mem_map] at hmem
  rcases hmem with ⟨row, hrow_mem, hrow_eq⟩
  obtain ⟨idx, hidx, hidx_get⟩ := List.getElem_of_mem hrow_mem
  obtain ⟨e', _, he'_eq, hq'⟩ := hstep_inv idx hidx
  have he_eq_fin : ∀ i : Fin k, (e i).1 = (e' i).1 := fun i => by
    have h1 : row.1.getD i.1 0 = (e i).1 := by
      have := congrArg (fun l : List ℕ => l.getD i.1 0) hrow_eq
      simpa [List.getD, i.isLt] using this
    have h2 : row.1.getD i.1 0 = (e' i).1 := by
      rw [← hidx_get]; exact he'_eq i
    exact h1.symm.trans h2
  have he_emb : e.toEquiv.toEmbedding = e'.toEquiv.toEmbedding := by
    apply Function.Embedding.ext; intro i; exact Fin.ext (he_eq_fin i)
  rw [he_emb]
  exact hq' Φ

end BitAndSigUtils

section PureNatMatrixCheck

def addScaled : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | a :: as, c, b :: bs => (a + c * b) :: addScaled as c bs
  | a :: as, _, [] => a :: as

lemma addScaled_length (acc bs : List ℕ) (c : ℕ) :
    (addScaled acc c bs).length = acc.length := by
  induction acc generalizing bs with
  | nil => simp [addScaled]
  | cons a as ih =>
    cases bs with
    | nil => simp [addScaled]
    | cons b bs => simp [addScaled, ih]

lemma addScaled_getElem (acc bs : List ℕ) (c j : ℕ)
    (hj1 : j < acc.length) (hj2 : j < bs.length) :
    (addScaled acc c bs)[j]'(by rw [addScaled_length]; exact hj1) = acc[j] + c * bs[j] := by
  induction acc generalizing bs j with
  | nil => simp at hj1
  | cons a as ih =>
    cases bs with
    | nil => simp at hj2
    | cons b bs =>
      cases j with
      | zero => simp [addScaled]
      | succ j =>
        simp only [addScaled, List.getElem_cons_succ]
        exact ih bs j (by simpa using hj1) (by simpa using hj2)

def rowWeightedSum (dim : ℕ) (vecs : List (ℕ × List ℕ)) : List ℕ :=
  vecs.foldl (fun acc (w, u) => addScaled acc w u) (List.replicate dim 0)

lemma rowWeightedSum_length (dim : ℕ) (vecs : List (ℕ × List ℕ)) :
    (rowWeightedSum dim vecs).length = dim := by
  unfold rowWeightedSum
  have aux : ∀ (l : List (ℕ × List ℕ)) (init : List ℕ),
      (l.foldl (fun acc (w, u) => addScaled acc w u) init).length = init.length := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, addScaled_length]
  rw [aux, List.length_replicate]

lemma rowWeightedSum_getElem (dim : ℕ) (vecs : List (ℕ × List ℕ))
    (hlen : ∀ x ∈ vecs, x.2.length = dim) (j : ℕ) (hj : j < dim) :
    (rowWeightedSum dim vecs)[j]'(by rw [rowWeightedSum_length]; exact hj) =
      (vecs.map (fun x => x.1 * x.2.getD j 0)).sum := by
  unfold rowWeightedSum
  have aux : ∀ (l : List (ℕ × List ℕ)) (init : List ℕ) (hi_len : init.length = dim)
      (hl_len : ∀ x ∈ l, x.2.length = dim),
      (l.foldl (fun acc (w, u) => addScaled acc w u) init)[j]'(by
        have : (l.foldl (fun acc (w, u) => addScaled acc w u) init).length = init.length := by
          clear hi_len hl_len
          induction l generalizing init with
          | nil => rfl
          | cons x xs ih => simp [List.foldl_cons, ih, addScaled_length]
        omega) = init[j]'(by omega) + (l.map (fun x => x.1 * x.2.getD j 0)).sum := by
    intro l
    induction l with
    | nil => intro init hi_len _; simp
    | cons x xs ih =>
      intro init hi_len hl_len
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hx_len : x.2.length = dim := hl_len x List.mem_cons_self
      have hxs_len : ∀ y ∈ xs, y.2.length = dim := fun y hy => hl_len y (List.mem_cons_of_mem _ hy)
      rw [ih _ (by rw [addScaled_length, hi_len]) hxs_len,
        addScaled_getElem init x.2 x.1 j (by omega) (by omega),
        List.getD_eq_getElem _ _ (by omega)]
      ring
  have h := aux vecs (List.replicate dim 0) (by simp) hlen
  simpa using h

def checkRowUpper (dr_i : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | [], [], [] => true
  | dr_j :: drs, r :: rs, m :: ms => (m + dr_i + dr_j == r) && checkRowUpper dr_i drs rs ms
  | _, _, _ => false

lemma checkRowUpper_sound (dr_i : ℕ) (remDR rhs mRow : List ℕ)
    (h : checkRowUpper dr_i remDR rhs mRow = true) :
    ∃ (h1 : remDR.length = mRow.length) (h2 : rhs.length = mRow.length),
    ∀ k (hk : k < mRow.length),
      mRow[k] + dr_i + remDR[k]'(by rw [h1]; exact hk) = rhs[k]'(by rw [h2]; exact hk) := by
  induction remDR generalizing rhs mRow with
  | nil =>
    cases rhs <;> cases mRow <;> simp [checkRowUpper] at h ⊢
  | cons dr_j drs ih =>
    cases rhs with
    | nil => simp [checkRowUpper] at h
    | cons r rs =>
      cases mRow with
      | nil => simp [checkRowUpper] at h
      | cons m ms =>
        simp only [checkRowUpper, Bool.and_eq_true, beq_iff_eq] at h
        rcases ih rs ms h.2 with ⟨h1, h2, hget⟩
        refine ⟨by simp [h1], by simp [h2], fun k hk => ?_⟩
        cases k with
        | zero => exact h.1
        | succ k => exact hget k (by simpa using hk)

def checkUpperRows (Dv C2 : ℕ) : List (ℕ × List ℕ) → List ℕ → List (List ℕ) → Bool
  | _, [], [] => true
  | remU, dr_i :: drs, mRow :: ms =>
    let rhs0 := List.replicate (drs.length + 1) C2
    let rhs := remU.foldl (fun acc (w, ut) =>
      match ut with
      | [] => acc
      | ui :: _ => addScaled acc (w * ui) ut) rhs0
    checkRowUpper dr_i (dr_i :: drs) rhs mRow &&
    checkUpperRows Dv C2 (remU.map (fun (w, ut) => (w, ut.tail))) drs ms
  | _, _, _ => false

def checkUpperMat (dim Dv : ℕ) (vecs : List (ℕ × List ℕ)) (mRawUpper : List (List ℕ)) : Bool :=
  vecs.all (fun (_, u) => u.length == dim && u.all (· ≤ 2 * Dv)) &&
  (mRawUpper.length == dim) &&
  checkUpperRows Dv (2 * Dv * Dv * (vecs.map Prod.fst).sum)
    vecs ((rowWeightedSum dim vecs).map (Dv * ·)) mRawUpper

def prependCol : List ℕ → List (List ℕ) → List (List ℕ)
  | [], rs => rs
  | _ :: _, [] => []
  | x :: xs, r :: rs => (x :: r) :: prependCol xs rs

def unfoldSymm : List (List ℕ) → List (List ℕ)
  | [] => []
  | r :: rest => r :: prependCol r.tail (unfoldSymm rest)

lemma prependCol_length (xs : List ℕ) (rs : List (List ℕ))
    (hlen : xs.length = rs.length) :
    (prependCol xs rs).length = rs.length := by
  induction xs generalizing rs with
  | nil => cases rs <;> simp_all [prependCol]
  | cons x xs ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs => simp [prependCol, ih rs (by simpa using hlen)]

lemma prependCol_getElem (xs : List ℕ) (rs : List (List ℕ))
    (hlen : xs.length = rs.length) (i : ℕ) (hi : i < rs.length) :
    (prependCol xs rs)[i]'(by rw [prependCol_length xs rs hlen]; exact hi) =
      (xs[i]'(by omega)) :: (rs[i]'hi) := by
  induction xs generalizing rs i with
  | nil => simp at hlen; omega
  | cons x xs ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      cases i with
      | zero => simp [prependCol]
      | succ i =>
        simp only [prependCol, List.getElem_cons_succ]
        exact ih rs (by simpa using hlen) i (by simpa using hi)

def IsUpperTri : ℕ → List (List ℕ) → Prop
  | 0, [] => True
  | n + 1, r :: rs => r.length = n + 1 ∧ IsUpperTri n rs
  | _, _ => False

lemma checkUpperRows_isUpperTri {Dv C2 : ℕ} {remU : List (ℕ × List ℕ)}
    {remDR : List ℕ} {ms : List (List ℕ)}
    (h : checkUpperRows Dv C2 remU remDR ms = true) :
    IsUpperTri remDR.length ms := by
  induction remDR generalizing remU ms with
  | nil =>
    cases ms with
    | nil => trivial
    | cons _ _ => simp [checkUpperRows] at h
  | cons dr_i drs ih =>
    cases ms with
    | nil => simp [checkUpperRows] at h
    | cons mRow ms =>
      simp only [checkUpperRows, Bool.and_eq_true] at h
      have hrow := checkRowUpper_sound dr_i (dr_i :: drs) _ mRow h.1
      have hlen : mRow.length = drs.length + 1 := by simpa using hrow.1.symm
      exact ⟨hlen, ih h.2⟩

lemma unfoldSymm_length (n : ℕ) (ms : List (List ℕ)) (h : IsUpperTri n ms) :
    (unfoldSymm ms).length = n := by
  induction n generalizing ms with
  | zero =>
    cases ms <;> simp_all [IsUpperTri, unfoldSymm]
  | succ n ih =>
    cases ms with
    | nil => simp [IsUpperTri] at h
    | cons r rs =>
      rcases h with ⟨hr_len, hrs⟩
      simp only [unfoldSymm, List.length_cons]
      have htail : r.tail.length = n := by simp [hr_len]
      rw [prependCol_length r.tail (unfoldSymm rs) (by rw [htail, ih rs hrs]), ih rs hrs]

lemma unfoldSymm_row_length (n : ℕ) (ms : List (List ℕ)) (h : IsUpperTri n ms)
    (i : ℕ) (hi : i < n) :
    ((unfoldSymm ms)[i]'(by rw [unfoldSymm_length n ms h]; exact hi)).length = n := by
  induction n generalizing ms i with
  | zero => omega
  | succ n ih =>
    cases ms with
    | nil => simp [IsUpperTri] at h
    | cons r rs =>
      rcases h with ⟨hr_len, hrs⟩
      cases i with
      | zero => simp [unfoldSymm, hr_len]
      | succ i =>
        have hi' : i < n := by omega
        have htail : r.tail.length = n := by simp [hr_len]
        have hul : (unfoldSymm rs).length = n := unfoldSymm_length n rs hrs
        simp only [unfoldSymm, List.getElem_cons_succ]
        rw [prependCol_getElem r.tail (unfoldSymm rs) (by rw [htail, hul]) i (by rw [hul]; exact hi')]
        simp only [List.length_cons]
        rw [ih rs hrs i hi']

lemma isUpperTri_length {n : ℕ} {ms : List (List ℕ)} (h : IsUpperTri n ms) :
    ms.length = n := by
  induction n generalizing ms with
  | zero => cases ms <;> simp_all [IsUpperTri]
  | succ n ih => cases ms with
    | nil => simp [IsUpperTri] at h
    | cons r rs => simp [ih h.2]

lemma isUpperTri_getElem_length (n : ℕ) (ms : List (List ℕ)) (h : IsUpperTri n ms)
    (i : ℕ) (hi : i < n) :
    (ms[i]'(by rw [isUpperTri_length h]; exact hi)).length = n - i := by
  induction n generalizing ms i with
  | zero => omega
  | succ n ih =>
    cases ms with
    | nil => simp [IsUpperTri] at h
    | cons r rs =>
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using ih rs h.2 i (by omega)

private lemma getElem_congr_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {j : ℕ}
    (h1 : j < l₁.length) (h2 : j < l₂.length) : l₁[j]'h1 = l₂[j]'h2 := by
  subst h; rfl

lemma unfoldSymm_getElem (n : ℕ) (ms : List (List ℕ)) (h : IsUpperTri n ms)
    (i j : ℕ) (hi : i < n) (hj : j < n) :
    ((unfoldSymm ms)[i]'(by rw [unfoldSymm_length n ms h]; exact hi))[j]'(by
      rw [unfoldSymm_row_length n ms h i hi]; exact hj) =
      if hij : i ≤ j then
        (ms[i]'(by rw [isUpperTri_length h]; exact hi))[j - i]'(by
          rw [isUpperTri_getElem_length n ms h i hi]; omega)
      else
        (ms[j]'(by rw [isUpperTri_length h]; exact hj))[i - j]'(by
          rw [isUpperTri_getElem_length n ms h j hj]; omega) := by
  induction n generalizing ms i j with
  | zero => omega
  | succ n ih =>
    cases ms with
    | nil => simp [IsUpperTri] at h
    | cons r rs =>
      rcases h with ⟨hr_len, hrs⟩
      have hul : (unfoldSymm rs).length = n := unfoldSymm_length n rs hrs
      have htail : r.tail.length = n := by simp [hr_len]
      cases i with
      | zero =>
        simp only [unfoldSymm, List.getElem_cons_zero, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
      | succ i =>
        have hi' : i < n := by omega
        simp only [unfoldSymm, List.getElem_cons_succ]
        have hcol := prependCol_getElem r.tail (unfoldSymm rs) (by rw [htail, hul]) i (by rw [hul]; exact hi')
        have hlen_col : ((prependCol r.tail (unfoldSymm rs))[i]'(by
            rw [prependCol_length _ _ (by rw [htail, hul]), hul]; exact hi')).length =
            1 + ((unfoldSymm rs)[i]'(by rw [hul]; exact hi')).length := by
          rw [hcol, List.length_cons, Nat.add_comm]
        rw [getElem_congr_eq hcol (by rw [hlen_col, unfoldSymm_row_length n rs hrs i hi']; omega)
          (by rw [List.length_cons, unfoldSymm_row_length n rs hrs i hi']; omega)]
        cases j with
        | zero =>
          have hnot : ¬ i + 1 ≤ 0 := by omega
          simp only [List.getElem_cons_zero, hnot, ↓reduceDIte, Nat.sub_zero, List.getElem_tail]
        | succ j =>
          have hj' : j < n := by omega
          simp only [List.getElem_cons_succ]
          rw [ih rs hrs i j hi' hj']
          by_cases hij : i ≤ j
          · have hij1 : i + 1 ≤ j + 1 := by omega
            simp [hij, hij1]
          · have hij1 : ¬ i + 1 ≤ j + 1 := by omega
            simp [hij, hij1]

lemma checkUpperRows_getElem {Dv C2 off dim : ℕ}
    {remU : List (ℕ × List ℕ)} {remDR : List ℕ} {ms : List (List ℕ)}
    (hoff : remDR.length + off = dim)
    (hremU : ∀ x ∈ remU, x.2.length = remDR.length)
    (hcheck : checkUpperRows Dv C2 remU remDR ms = true)
    (hup : IsUpperTri remDR.length ms)
    (i k : ℕ) (hi : i < remDR.length) (hk : i + k < remDR.length) :
    (ms[i]'(by rw [isUpperTri_length hup]; exact hi))[k]'(by
      rw [isUpperTri_getElem_length _ _ hup i hi]; omega) +
      (remDR[i]'hi) + (remDR[i + k]'hk) =
      C2 + (remU.map (fun x => x.1 * (x.2.getD i 0) * (x.2.getD (i + k) 0))).sum := by
  induction remDR generalizing off remU ms i k with
  | nil => simp at hi
  | cons dr_i drs ih =>
    cases ms with
    | nil => simp [checkUpperRows] at hcheck
    | cons mRow ms =>
      simp only [checkUpperRows, Bool.and_eq_true] at hcheck
      cases i with
      | zero =>
        simp only [Nat.zero_add, List.getElem_cons_zero] at hk ⊢
        have hrow := checkRowUpper_sound dr_i (dr_i :: drs) _ mRow hcheck.1
        have hspec := hrow.2.2 k (by rw [← hrow.1]; exact hk)
        have hrhs : ∀ (l : List (ℕ × List ℕ)) (init : List ℕ)
            (hinit : init.length = drs.length + 1)
            (hl : ∀ x ∈ l, x.2.length = drs.length + 1),
            (l.foldl (fun acc (w, ut) => match ut with
              | [] => acc
              | ui :: _ => addScaled acc (w * ui) ut) init)[k]'(by
              have hlen_fold : (l.foldl (fun acc (w, ut) => match ut with
                | [] => acc
                | ui :: _ => addScaled acc (w * ui) ut) init).length = init.length := by
                clear hinit hl
                induction l generalizing init with
                | nil => rfl
                | cons x xs ih2 =>
                  rcases x with ⟨w, ut⟩
                  cases ut with
                  | nil => simp [List.foldl_cons, ih2]
                  | cons u us => simp [List.foldl_cons, ih2, addScaled_length]
              rw [hlen_fold, hinit]; simpa using hk) =
              init[k]'(by rw [hinit]; simpa using hk) + (l.map (fun x =>
                x.1 * (x.2.getD 0 0) * (x.2.getD k 0))).sum := by
          intro l
          induction l with
          | nil => intro init hinit _; simp
          | cons x xs ih2 =>
            intro init hinit hl
            have hx_len : x.2.length = drs.length + 1 := hl x List.mem_cons_self
            have hxs_len : ∀ y ∈ xs, y.2.length = drs.length + 1 :=
              fun y hy => hl y (List.mem_cons_of_mem _ hy)
            cases hx2 : x.2 with
            | nil => simp [hx2] at hx_len
            | cons ui us =>
              have hk_len : k < (ui :: us).length := by rw [← hx2, hx_len]; simpa using hk
              have hk_init : k < init.length := by rw [hinit]; simpa using hk
              simp only [List.foldl_cons, List.map_cons, List.sum_cons, hx2]
              rw [ih2 _ (by rw [addScaled_length, hinit]) hxs_len,
                addScaled_getElem init (ui :: us) (x.1 * ui) k hk_init hk_len]
              simp only [List.getD, List.getElem?_cons_zero, Option.getD_some,
                List.getElem?_eq_getElem hk_len]
              ring
        have hrhs' := hrhs remU (List.replicate (drs.length + 1) C2) (by simp) hremU
        simp only [List.getElem_replicate] at hrhs'
        rw [hspec, hrhs']
      | succ i =>
        simp only [List.getElem_cons_succ, Nat.succ_add] at hk ⊢
        have hup' : IsUpperTri drs.length ms := by
          cases hup with | intro _ h2 => exact h2
        have hremU' : ∀ x ∈ remU.map (fun (w, ut) => (w, ut.tail)), x.2.length = drs.length := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          have hy_len := hremU y hy
          simp [hy_len]
        have hih := ih (off := off + 1) (by simp at hoff; omega) hremU' hcheck.2 hup' i k
          (by simpa using hi) (by simpa using hk)
        rw [hih]
        congr 1
        rw [List.map_map]
        refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
        have hx_len := hremU x hx
        cases hx2 : x.2 with
        | nil => simp [hx2] at hx_len
        | cons u us => simp [hx2, List.getD_eq_getElem, hx_len]

private lemma list_nat_sum_cast (l : List ℕ) : (l.sum : ℤ) = (l.map (Nat.cast (R := ℤ))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma checkUpperMat_sound {dim Dv : ℕ} {vecs : List (ℕ × List ℕ)}
    {mRawUpper : List (List ℕ)}
    (h : checkUpperMat dim Dv vecs mRawUpper = true) :
    let M := unfoldSymm mRawUpper
    M.length = dim ∧ (∀ i < dim, (M[i]!).length = dim) ∧
    (∀ x ∈ vecs, x.2.length = dim ∧ ∀ v ∈ x.2, v ≤ 2 * Dv) ∧
    ∀ i j, i < dim → j < dim →
      ((M[i]!)[j]! : ℤ) - ((Dv * Dv * (vecs.map Prod.fst).sum : ℕ) : ℤ) =
        ((vecs.map (fun x =>
          (x.1 : ℤ) * (((x.2.getD i 0 : ℕ) : ℤ) - (Dv : ℤ)) *
            (((x.2.getD j 0 : ℕ) : ℤ) - (Dv : ℤ)))).sum) := by
  unfold checkUpperMat at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨hvecs, hm_len⟩, hrows⟩
  have hvecs' : ∀ x ∈ vecs, x.2.length = dim ∧ ∀ v ∈ x.2, v ≤ 2 * Dv := hvecs
  have hup := checkUpperRows_isUpperTri hrows
  have hrow_len : ((rowWeightedSum dim vecs).map (Dv * ·)).length = dim := by
    simp [rowWeightedSum_length]
  rw [hrow_len] at hup
  have hlen_M := unfoldSymm_length dim mRawUpper hup
  refine ⟨hlen_M, ?_, hvecs', ?_⟩
  · intro i hi
    have h1 := unfoldSymm_row_length dim mRawUpper hup i hi
    simpa [List.getElem!_eq_getElem?_getD, hlen_M, hi] using h1
  · intro i j hi hj
    have hM_eq : ((unfoldSymm mRawUpper)[i]!)[j]! =
        ((unfoldSymm mRawUpper)[i]'(by rw [hlen_M]; exact hi))[j]'(by
          rw [unfoldSymm_row_length dim mRawUpper hup i hi]; exact hj) := by
      have hi_M : i < (unfoldSymm mRawUpper).length := by rw [hlen_M]; exact hi
      have hj_M : j < ((unfoldSymm mRawUpper)[i]'hi_M).length := by
        rw [unfoldSymm_row_length dim mRawUpper hup i hi]; exact hj
      simp [List.getElem!_eq_getElem?_getD, hi_M, hj_M]
    rw [hM_eq, unfoldSymm_getElem dim mRawUpper hup i j hi hj]
    have hpair : ∀ a b (hab : a ≤ b) (ha : a < dim) (hb : b < dim),
        (((mRawUpper[a]'(by rw [isUpperTri_length hup]; exact ha))[b - a]'(by
          rw [isUpperTri_getElem_length dim mRawUpper hup a ha]; omega) : ℤ) -
          ((Dv * Dv * (vecs.map Prod.fst).sum : ℕ) : ℤ)) =
          ((vecs.map (fun x =>
            (x.1 : ℤ) * (((x.2.getD a 0 : ℕ) : ℤ) - (Dv : ℤ)) *
              (((x.2.getD b 0 : ℕ) : ℤ) - (Dv : ℤ)))).sum) := by
      intro a b hab ha hb
      have hchk := checkUpperRows_getElem (off := 0) (dim := dim)
        (by simp [rowWeightedSum_length])
        (fun x hx => by simp [rowWeightedSum_length, (hvecs' x hx).1])
        hrows (by rw [hrow_len]; exact hup) a (b - a)
        (by rw [hrow_len]; exact ha) (by rw [hrow_len]; omega)
      have hba : a + (b - a) = b := Nat.add_sub_cancel' hab
      simp only [hba] at hchk
      have hdr_a : ((rowWeightedSum dim vecs).map (Dv * ·))[a]'(by rw [hrow_len]; exact ha) =
          Dv * (vecs.map (fun x => x.1 * x.2.getD a 0)).sum := by
        rw [List.getElem_map, rowWeightedSum_getElem dim vecs (fun x hx => (hvecs' x hx).1) a ha]
      have hdr_b : ((rowWeightedSum dim vecs).map (Dv * ·))[b]'(by rw [hrow_len]; exact hb) =
          Dv * (vecs.map (fun x => x.1 * x.2.getD b 0)).sum := by
        rw [List.getElem_map, rowWeightedSum_getElem dim vecs (fun x hx => (hvecs' x hx).1) b hb]
      rw [hdr_a, hdr_b] at hchk
      have hz := congrArg (Nat.cast (R := ℤ)) hchk
      have hsum_add : ∀ (l : List (ℕ × List ℕ)) (f g : ℕ × List ℕ → ℤ),
          (l.map f).sum + (l.map g).sum = (l.map (fun x => f x + g x)).sum := by
        intro l f g; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
      have hsum_mul : ∀ (l : List (ℕ × List ℕ)) (c : ℤ) (f : ℕ × List ℕ → ℤ),
          c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
        intro l c f; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [mul_add, ih]
      have hm1 : (((vecs.map (fun x => x.1 * x.2.getD a 0)).sum : ℕ) : ℤ) =
          (vecs.map (fun x => (x.1 : ℤ) * (x.2.getD a 0 : ℤ))).sum := by
        rw [list_nat_sum_cast, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun x _ => by simp)
      have hm2 : (((vecs.map (fun x => x.1 * x.2.getD b 0)).sum : ℕ) : ℤ) =
          (vecs.map (fun x => (x.1 : ℤ) * (x.2.getD b 0 : ℤ))).sum := by
        rw [list_nat_sum_cast, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun x _ => by simp)
      have hm12 : (((vecs.map (fun x => x.1 * x.2.getD a 0 * x.2.getD b 0)).sum : ℕ) : ℤ) =
          (vecs.map (fun x => (x.1 : ℤ) * (x.2.getD a 0 : ℤ) * (x.2.getD b 0 : ℤ))).sum := by
        rw [list_nat_sum_cast, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun x _ => by simp [Nat.cast_mul, mul_assoc])
      have hC_z : ((2 * Dv * Dv * (vecs.map Prod.fst).sum : ℕ) : ℤ) =
          (vecs.map (fun x => (x.1 : ℤ) * (2 * (Dv : ℤ) * (Dv : ℤ)))).sum := by
        rw [Nat.cast_mul, list_nat_sum_cast, List.map_map]
        rw [show ((2 * Dv * Dv : ℕ) : ℤ) = 2 * (Dv : ℤ) * (Dv : ℤ) by push_cast; ring]
        rw [hsum_mul]
        refine congrArg List.sum (List.map_congr_left fun x _ => by simp; ring)
      have hC1_z : ((Dv * Dv * (vecs.map Prod.fst).sum : ℕ) : ℤ) =
          (vecs.map (fun x => (x.1 : ℤ) * ((Dv : ℤ) * (Dv : ℤ)))).sum := by
        rw [Nat.cast_mul, list_nat_sum_cast, List.map_map]
        rw [show ((Dv * Dv : ℕ) : ℤ) = (Dv : ℤ) * (Dv : ℤ) by push_cast; ring]
        rw [hsum_mul]
        refine congrArg List.sum (List.map_congr_left fun x _ => by simp; ring)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hm1, hm2, Nat.cast_add, hm12, hC_z] at hz
      have hdiff : ((mRawUpper[a]'(by rw [isUpperTri_length hup]; exact ha))[b - a]'(by
          rw [isUpperTri_getElem_length dim mRawUpper hup a ha]; omega) : ℤ) -
          ((Dv * Dv * (vecs.map Prod.fst).sum : ℕ) : ℤ) =
          (vecs.map (fun x => (x.1 : ℤ) * (2 * (Dv : ℤ) * (Dv : ℤ)))).sum +
          (vecs.map (fun x => (x.1 : ℤ) * (x.2.getD a 0 : ℤ) * (x.2.getD b 0 : ℤ))).sum -
          (Dv : ℤ) * (vecs.map (fun x => (x.1 : ℤ) * (x.2.getD a 0 : ℤ))).sum -
          (Dv : ℤ) * (vecs.map (fun x => (x.1 : ℤ) * (x.2.getD b 0 : ℤ))).sum -
          (vecs.map (fun x => (x.1 : ℤ) * ((Dv : ℤ) * (Dv : ℤ)))).sum := by
        linarith
      have hsum_neg : ∀ (l : List (ℕ × List ℕ)) (f : ℕ × List ℕ → ℤ),
          -(l.map f).sum = (l.map (fun x => -f x)).sum := by
        intro l f; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
      rw [hdiff, hsum_mul, hsum_mul]
      simp only [sub_eq_add_neg, hsum_neg, hsum_add]
      refine congrArg List.sum (List.map_congr_left fun x _ => by ring)
    split_ifs with hij
    · exact hpair i j hij hi hj
    · have hji : j ≤ i := by omega
      have hp := hpair j i hji hj hi
      rw [hp]
      refine congrArg List.sum (List.map_congr_left fun x _ => by ring)

-- Pure-`ℕ` `Aut`-folded matrix verification (`mSymUpper[i][j-i] = ∑ pf, mRawFull[pf[i]][pf[j]]`)

@[inline] def btGetGen {α : Type*} : ℕ → ℕ → BTree α → α
  | 0, _, t => btVal t
  | d + 1, idx, t => btGetGen d (idx / 2) (btStep (idx % 2 == 1) t)

lemma btGetGen_eq_get {α : Type*} (d idx : ℕ) (t : BTree α) (hidx : idx < 2 ^ d) :
    btGetGen d idx t = t.get idx := by
  induction d generalizing idx t with
  | zero =>
    have : idx = 0 := by simpa using hidx
    subst this; exact btVal_eq_get0 t
  | succ d ih =>
    have h1 : idx / 2 < 2 ^ d := by rw [pow_succ'] at hidx; omega
    simp only [btGetGen]
    rw [ih (idx / 2) _ h1, btStep_get]
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h1m
    · have hc : (idx % 2 == 1) = false := by simp [h0]
      rw [hc]
      simp [show 0 + 2 * (idx / 2) = idx by omega]
    · have hc : (idx % 2 == 1) = true := by simp [h1m]
      rw [hc]
      simp [show 1 + 2 * (idx / 2) = idx by omega]

def checkSymRow (d_log dim i : ℕ) (mRawBT : BTree (BTree ℕ)) (pfs : List (List ℕ)) :
    ℕ → List ℕ → Bool
  | _, [] => true
  | j, m :: ms =>
    (j < dim) &&
    (m == (pfs.map (fun pf =>
      btGet d_log (pf.getD j 0) (btGetGen d_log (pf.getD i 0) mRawBT))).sum) &&
    checkSymRow d_log dim i mRawBT pfs (j + 1) ms

def checkSymRows (d_log dim : ℕ) (mRawBT : BTree (BTree ℕ)) (pfs : List (List ℕ)) :
    ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, r :: rs =>
    (i < dim) && (r.length == dim - i) &&
    checkSymRow d_log dim i mRawBT pfs i r &&
    checkSymRows d_log dim mRawBT pfs (i + 1) rs

def checkAutFoldMat (dim d_log : ℕ) (mRawFull : List (List ℕ))
    (pfs : List (List ℕ)) (mSymUpper : List (List ℕ)) : Bool :=
  let mRawBT := btOfList (btOfList 0 d_log []) d_log (mRawFull.map (btOfList 0 d_log))
  (dim ≤ 2 ^ d_log) && (mSymUpper.length == dim) &&
  checkSymRows d_log dim mRawBT pfs 0 mSymUpper

lemma checkSymRow_sound {d_log dim i : ℕ} {mRawBT : BTree (BTree ℕ)} {pfs : List (List ℕ)}
    {j0 : ℕ} {ms : List ℕ}
    (h : checkSymRow d_log dim i mRawBT pfs j0 ms = true) :
    ∀ k (hk : k < ms.length), j0 + k < dim ∧
      ms[k] = (pfs.map (fun pf =>
        btGet d_log (pf.getD (j0 + k) 0) (btGetGen d_log (pf.getD i 0) mRawBT))).sum := by
  induction ms generalizing j0 with
  | nil => intro k hk; simp at hk
  | cons m ms ih =>
    intro k hk
    simp only [checkSymRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases k with
    | zero => exact ⟨h.1.1, h.1.2⟩
    | succ k =>
      have hk' := ih h.2 k (by simpa using hk)
      refine ⟨by omega, ?_⟩
      rw [show j0 + (k + 1) = j0 + 1 + k by omega]
      exact hk'.2

lemma checkSymRows_isUpperTri {d_log dim i0 : ℕ} {mRawBT : BTree (BTree ℕ)} {pfs : List (List ℕ)}
    {rs : List (List ℕ)} (hi0 : i0 + rs.length = dim)
    (h : checkSymRows d_log dim mRawBT pfs i0 rs = true) :
    IsUpperTri rs.length rs := by
  induction rs generalizing i0 with
  | nil => trivial
  | cons r rs ih =>
    simp only [checkSymRows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hr_len : r.length = rs.length + 1 := by simp at hi0; omega
    exact ⟨hr_len, ih (by simp at hi0; omega) h.2⟩

lemma checkSymRows_sound {d_log dim i0 : ℕ} {mRawBT : BTree (BTree ℕ)} {pfs : List (List ℕ)}
    {rs : List (List ℕ)} (h : checkSymRows d_log dim mRawBT pfs i0 rs = true)
    (hup : IsUpperTri rs.length rs)
    {a k : ℕ} (ha : a < rs.length) (hk : k < (rs[a]'(by rw [isUpperTri_length hup]; exact ha)).length) :
    i0 + a + k < dim ∧
    (rs[a]'(by rw [isUpperTri_length hup]; exact ha))[k]'hk =
      (pfs.map (fun pf =>
        btGet d_log (pf.getD (i0 + a + k) 0) (btGetGen d_log (pf.getD (i0 + a) 0) mRawBT))).sum := by
  induction rs generalizing i0 a with
  | nil => simp at ha
  | cons r rs ih =>
    simp only [checkSymRows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases a with
    | zero =>
      simpa using checkSymRow_sound h.1.2 k hk
    | succ a =>
      have hup' : IsUpperTri rs.length rs := hup.2
      have hk' := ih h.2 hup' (by simpa using ha) hk
      rw [show i0 + (a + 1) + k = i0 + 1 + a + k by omega, show i0 + (a + 1) = i0 + 1 + a by omega]
      exact hk'

lemma btGet2_btOfList_eq {d_log dim a b : ℕ}
    (hpow : dim ≤ 2 ^ d_log) (mRawFull : List (List ℕ))
    (hm_len : mRawFull.length = dim) (hm_row : ∀ i < dim, (mRawFull[i]!).length = dim)
    (ha : a < dim) (hb : b < dim) :
    btGet d_log b (btGetGen d_log a (btOfList (btOfList 0 d_log []) d_log (mRawFull.map (btOfList 0 d_log)))) =
      (mRawFull[a]!)[b]! := by
  have ha2 : a < 2 ^ d_log := lt_of_lt_of_le ha hpow
  have hb2 : b < 2 ^ d_log := lt_of_lt_of_le hb hpow
  rw [btGetGen_eq_get d_log a _ ha2, btOfList_get _ d_log _ a ha2]
  have hlen1 : a < (mRawFull.map (btOfList 0 d_log)).length := by simp [hm_len, ha]
  rw [List.getD_eq_getElem _ _ hlen1, List.getElem_map]
  rw [btGet_eq_get d_log b _ hb2, btOfList_get 0 d_log _ b hb2]
  have hr : (mRawFull[a]'(by omega)).length = dim := by
    have := hm_row a ha
    simpa [List.getElem!_eq_getElem?_getD, hm_len, ha] using this
  have hlen2 : b < (mRawFull[a]'(by omega)).length := by omega
  rw [List.getD_eq_getElem _ _ hlen2]
  simp [List.getElem!_eq_getElem?_getD, hm_len, ha, hlen2]

lemma checkAutFoldMat_sound {dim d_log : ℕ} {mRawFull : List (List ℕ)}
    {pfs : List (List ℕ)} {mSymUpper : List (List ℕ)}
    (hm_len : mRawFull.length = dim) (hm_row : ∀ i < dim, (mRawFull[i]!).length = dim)
    (hm_symm : ∀ a b, a < dim → b < dim → (mRawFull[a]!)[b]! = (mRawFull[b]!)[a]!)
    (hpfs : ∀ pf ∈ pfs, ∀ i < dim, pf.getD i 0 < dim)
    (h : checkAutFoldMat dim d_log mRawFull pfs mSymUpper = true) :
    let MSym := unfoldSymm mSymUpper
    MSym.length = dim ∧ (∀ i < dim, (MSym[i]!).length = dim) ∧
    ∀ i j, i < dim → j < dim →
      ((MSym[i]!)[j]! : ℕ) = (pfs.map (fun pf => (mRawFull[pf.getD i 0]!)[pf.getD j 0]!)).sum := by
  unfold checkAutFoldMat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hpow, hsym_len⟩, hrows⟩
  have hup := checkSymRows_isUpperTri (by omega) hrows
  rw [hsym_len] at hup
  refine ⟨unfoldSymm_length dim mSymUpper hup, ?_, ?_⟩
  · intro i hi
    simpa [List.getElem!_eq_getElem?_getD, unfoldSymm_length dim mSymUpper hup, hi] using
      unfoldSymm_row_length dim mSymUpper hup i hi
  · intro i j hi hj
    have hi_M : i < (unfoldSymm mSymUpper).length := by rw [unfoldSymm_length dim mSymUpper hup]; exact hi
    have hj_M : j < ((unfoldSymm mSymUpper)[i]'hi_M).length := by
      rw [unfoldSymm_row_length dim mSymUpper hup i hi]; exact hj
    have hm_acc : ((unfoldSymm mSymUpper)[i]!)[j]! =
        ((unfoldSymm mSymUpper)[i]'hi_M)[j]'hj_M := by
      simp [List.getElem!_eq_getElem?_getD, hi_M, hj_M]
    rw [hm_acc, unfoldSymm_getElem dim mSymUpper hup i j hi hj]
    have hle_eq : ∀ a b (hab : a ≤ b) (ha : a < dim) (hb : b < dim),
        (mSymUpper[a]'(by rw [isUpperTri_length hup]; exact ha))[b - a]'(by
          rw [isUpperTri_getElem_length dim mSymUpper hup a ha]; omega) =
        (pfs.map (fun pf => (mRawFull[pf.getD a 0]!)[pf.getD b 0]!)).sum := by
      intro a b hab ha hb
      have hlen_a : a < mSymUpper.length := by rw [hsym_len]; exact ha
      have hup' : IsUpperTri mSymUpper.length mSymUpper := by rw [hsym_len]; exact hup
      have hk_len : b - a < (mSymUpper[a]'(by rw [isUpperTri_length hup']; exact hlen_a)).length := by
        rw [isUpperTri_getElem_length mSymUpper.length mSymUpper hup' a hlen_a]; omega
      have hsr := (checkSymRows_sound hrows hup' hlen_a hk_len).2
      simp only [zero_add, Nat.add_sub_cancel' hab] at hsr
      change (mSymUpper[a]'(by rw [isUpperTri_length hup]; exact ha))[b - a]'_ = _
      rw [hsr]
      refine congrArg List.sum (List.map_congr_left fun pf hpf => ?_)
      exact btGet2_btOfList_eq hpow mRawFull hm_len hm_row (hpfs pf hpf a ha) (hpfs pf hpf b hb)
    split_ifs with hij
    · exact hle_eq i j hij hi hj
    · have hji : j ≤ i := by omega
      rw [hle_eq j i hji hj hi]
      refine congrArg List.sum (List.map_congr_left fun pf hpf => ?_)
      exact hm_symm (pf.getD j 0) (pf.getD i 0) (hpfs pf hpf j hj) (hpfs pf hpf i hi)

-- Rank-1 entry, cut weight, fast TF index tree check, and `pv`-only automorphism check

def rank1TermNat (Dv ua ub : ℕ) : ℕ :=
  ua * ub + 2 * Dv * Dv - Dv * (ua + ub)

lemma rank1TermNat_cast (Dv ua ub : ℕ) (ha : ua ≤ 2 * Dv) (hb : ub ≤ 2 * Dv) :
    ((rank1TermNat Dv ua ub : ℕ) : ℤ) - (Dv * Dv : ℤ) =
      ((ua : ℤ) - Dv) * ((ub : ℤ) - Dv) := by
  have hge : Dv * (ua + ub) ≤ ua * ub + 2 * Dv * Dv := by
    zify
    have ha' : (ua : ℤ) ≤ 2 * (Dv : ℤ) := by exact_mod_cast ha
    have hb' : (ub : ℤ) ≤ 2 * (Dv : ℤ) := by exact_mod_cast hb
    nlinarith [(Nat.cast_nonneg Dv : (0 : ℤ) ≤ Dv),
      (Nat.cast_nonneg ua : (0 : ℤ) ≤ ua), (Nat.cast_nonneg ub : (0 : ℤ) ≤ ub)]
  unfold rank1TermNat
  rw [Nat.cast_sub hge]
  push_cast
  ring

def fvCutWeight {N : ℕ} (qTree : BTree ℕ) (Dq : ℕ) (Φ₀ : List (FVert N)) (u v : FVert N) : ℕ :=
  if fvAdj u v then
    let qu := btVal (foldStep (fun r => fvAdj u r) Φ₀ qTree)
    let qv := btVal (foldStep (fun r => fvAdj v r) Φ₀ qTree)
    2 * Dq * Dq + qu * qv - Dq * (qu + qv)
  else 0

lemma fvCutWeight_cast {N : ℕ} (qTree : BTree ℕ) (Dq : ℕ) (hDq : 0 < Dq)
    (Φ₀ : List (FVert N)) (u v : FVert N)
    (hu : btVal (foldStep (fun r => fvAdj u r) Φ₀ qTree) ≤ 2 * Dq)
    (hv : btVal (foldStep (fun r => fvAdj v r) Φ₀ qTree) ≤ 2 * Dq) :
    ((fvCutWeight qTree Dq Φ₀ u v : ℚ) / (2 * (Dq : ℚ) ^ 2)) =
      if fvAdj u v then
        (1 + (((btVal (foldStep (fun r => fvAdj u r) Φ₀ qTree) : ℕ) : ℚ) - (Dq : ℚ)) / (Dq : ℚ) *
             ((((btVal (foldStep (fun r => fvAdj v r) Φ₀ qTree) : ℕ) : ℚ) - (Dq : ℚ)) / (Dq : ℚ))) / 2
      else 0 := by
  unfold fvCutWeight
  split_ifs with hadj
  · set qu := btVal (foldStep (fun r => fvAdj u r) Φ₀ qTree)
    set qv := btVal (foldStep (fun r => fvAdj v r) Φ₀ qTree)
    have hge : Dq * (qu + qv) ≤ 2 * Dq * Dq + qu * qv := by
      zify
      have hu' : (qu : ℤ) ≤ 2 * (Dq : ℤ) := by exact_mod_cast hu
      have hv' : (qv : ℤ) ≤ 2 * (Dq : ℤ) := by exact_mod_cast hv
      nlinarith [(Nat.cast_nonneg Dq : (0 : ℤ) ≤ Dq),
        (Nat.cast_nonneg qu : (0 : ℤ) ≤ qu), (Nat.cast_nonneg qv : (0 : ℤ) ≤ qv)]
    rw [Nat.cast_sub hge]
    push_cast
    have hDq0 : (Dq : ℚ) ≠ 0 := by exact_mod_cast hDq.ne'
    field_simp
    ring
  · simp

def hasTriExt (k r cσ ext : ℕ) : Bool :=
  let c := cσ + 2 ^ (k * (k - 1) / 2) * ext
  let m := k + r
  (List.range m).any fun d =>
    (k ≤ d) &&
    (List.range d).any fun b =>
      codeAdj c b d &&
      (List.range b).any fun a =>
        codeAdj c a b && codeAdj c a d

def checkIdxTreeTFFast (k r cσ eb dim : ℕ) (idxTree : BTree ℕ) : Bool :=
  checkTreeLeaves (fun bs val =>
    (val < dim) || hasTriExt k r cσ (bitsToNat bs)) eb [] idxTree

lemma checkIdxTreeTFFast_sound {k r cσ eb dim : ℕ} (hcσ : cσ < 2 ^ (k * (k - 1) / 2))
    (heb : eb = k * r + r * (r - 1) / 2)
    (idxTree : BTree ℕ)
    (hcheck : checkIdxTreeTFFast k r cσ eb dim idxTree = true)
    (G : SimpleGraph (Fin (k + r))) [DecidableRel G.Adj]
    (hpref : G.comap (embTake k (k + r) (by omega) (Function.Embedding.refl _)) = codeGraph k cσ)
    (htf : G.CliqueFree 3) :
    idxTree.get (extCodeOfGraph k r G) < dim := by
  subst heb
  let eb := k * r + r * (r - 1) / 2
  let bs := (List.range eb).map (fun t => (extCodeOfGraph k r G).testBit t)
  have hbs_len : bs.length = eb := by simp [bs]
  have hbs_eq : bitsToNat bs = extCodeOfGraph k r G := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < eb
    · rw [bitsToNat_testBit bs t (by rw [hbs_len]; exact ht)]
      simp [bs, ht]
    · rw [bitsToNat_lt_testBit bs t (by rw [hbs_len]; omega)]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (extCodeOfGraph_lt k r G)
        (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  unfold checkIdxTreeTFFast at hcheck
  have hspec := checkTreeLeaves_sound _ idxTree eb hcheck bs hbs_len
  rw [hbs_eq] at hspec
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hspec
  rcases hspec with hlt | htri
  · exact hlt
  · exfalso
    unfold hasTriExt at htri
    rw [← graphToCode_split_prefix hcσ G hpref] at htri
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at htri
    rcases htri with ⟨d, hd, hkd, b, hb, hbd, a, ha, hab, had⟩
    have ha' : a < k + r := by omega
    have hb' : b < k + r := hb.trans hd
    have hcg := codeGraph_graphToCode (k + r) G
    have hadj1 : G.Adj ⟨a, ha'⟩ ⟨b, hb'⟩ := by rw [← hcg]; exact hab
    have hadj2 : G.Adj ⟨b, hb'⟩ ⟨d, hd⟩ := by rw [← hcg]; exact hbd
    have hadj3 : G.Adj ⟨a, ha'⟩ ⟨d, hd⟩ := by rw [← hcg]; exact had
    exact htf {⟨a, ha'⟩, ⟨b, hb'⟩, ⟨d, hd⟩} (by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hadj1
        · exact hadj3
        · exact hadj1.symm
        · exact absurd rfl hne
        · exact hadj2
        · exact hadj3.symm
        · exact hadj2.symm
        · exact absurd rfl hne
      · have hne12 : (⟨a, ha'⟩ : Fin (k + r)) ≠ ⟨b, hb'⟩ := fun h => by
          have := Fin.mk.inj h; omega
        have hne13 : (⟨a, ha'⟩ : Fin (k + r)) ≠ ⟨d, hd⟩ := fun h => by
          have := Fin.mk.inj h; omega
        have hne23 : (⟨b, hb'⟩ : Fin (k + r)) ≠ ⟨d, hd⟩ := fun h => by
          have := Fin.mk.inj h; omega
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton])

-- Lightweight `pv`-only automorphism steps validation (for `q_inv = true`, `foldAut = false` `SqCutGroup`)

def checkAutPvAux (k : ℕ) (gens_pv : List (List ℕ)) (allSteps : List (List ℕ × Option (ℕ × ℕ))) :
    ℕ → List (List ℕ × Option (ℕ × ℕ)) → Bool
  | _, [] => true
  | idx, (pv, step) :: rest =>
    let ok := match step with
      | none => (idx == 0) && (pv == List.range k)
      | some (p_idx, g_idx) =>
        (p_idx < idx) && (g_idx < gens_pv.length) &&
        match allSteps[p_idx]?, gens_pv[g_idx]? with
        | some (pv_p, _), some pv_g => composePermList k pv_p pv_g == pv
        | _, _ => false
    ok && checkAutPvAux k gens_pv allSteps (idx + 1) rest

def autPvStepsValid (k : ℕ) (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (gens_pv : List (List ℕ)) (autPvSteps : List (List ℕ × Option (ℕ × ℕ))) : Bool :=
  gens_pv.all (fun pv => pv ∈ findAuts k σ_adj σ_degs) &&
  (autPvSteps.map Prod.fst == findAuts k σ_adj σ_degs) &&
  checkAutPvAux k gens_pv autPvSteps 0 autPvSteps

private lemma checkAutPvAux_nth {k : ℕ} {gens_pv : List (List ℕ)}
    {allSteps rest : List (List ℕ × Option (ℕ × ℕ))} {off : ℕ}
    (h : checkAutPvAux k gens_pv allSteps off rest = true)
    (j : ℕ) (hj : j < rest.length) :
    let (pv, step) := rest[j]
    match step with
    | none => off + j = 0 ∧ pv = List.range k
    | some (p_idx, g_idx) =>
      p_idx < off + j ∧ g_idx < gens_pv.length ∧
      ∃ pv_p st_p pv_g,
        allSteps[p_idx]? = some (pv_p, st_p) ∧
        gens_pv[g_idx]? = some pv_g ∧
        composePermList k pv_p pv_g = pv := by
  induction rest generalizing off j with
  | nil => simp at hj
  | cons hd tl ih =>
    rcases hd with ⟨pv, step⟩
    simp only [checkAutPvAux, Bool.and_eq_true] at h
    cases j with
    | zero =>
      dsimp only [List.getElem_cons_zero]
      rcases h with ⟨h1, _⟩
      cases step with
      | none => simpa [beq_iff_eq] using h1
      | some pg =>
        rcases pg with ⟨p_idx, g_idx⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        rcases h1 with ⟨⟨hp, hg⟩, hm⟩
        cases hp_eq : allSteps[p_idx]? with
        | none => rw [hp_eq] at hm; simp at hm
        | some vp =>
          cases hg_eq : gens_pv[g_idx]? with
          | none => rw [hp_eq, hg_eq] at hm; simp at hm
          | some pv_g =>
            rcases vp with ⟨pv_p, st_p⟩
            rw [hp_eq, hg_eq] at hm
            exact ⟨hp, hg, pv_p, st_p, pv_g, hp_eq, hg_eq, by simpa [beq_iff_eq] using hm⟩
    | succ j =>
      simp only [List.getElem_cons_succ]
      simpa only [show off + (j + 1) = off + 1 + j by omega] using ih h.2 j (by simpa using hj)

lemma checkQGenInv_autPvSteps_sound {k cσ : ℕ}
    {σ_adj : ℕ → ℕ → Bool} {σ_degs : List ℕ}
    {gens_pv : List (List ℕ)} {autPvSteps : List (List ℕ × Option (ℕ × ℕ))}
    {qTree : BTree ℕ}
    (hσ_adj : ∀ i < k, ∀ j < k, σ_adj i j = codeAdj cσ i j)
    (hσ_degs : ∀ i : Fin k, σ_degs.getD i.1 0 = degOf (codeGraph k cσ) i)
    (haut : autPvStepsValid k σ_adj σ_degs gens_pv autPvSteps = true)
    (hqinv : checkQGenInv k qTree gens_pv = true)
    {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Φ : Fin k ↪ Fin N) (u : Fin N) (e : codeGraph k cσ ≃g codeGraph k cσ) :
    qTree.get (patMask G (e.toEquiv.toEmbedding.trans Φ) u) = qTree.get (patMask G Φ u) := by
  unfold autPvStepsValid at haut
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at haut
  rcases haut with ⟨⟨hgens, hmap⟩, hsteps⟩
  have hgen_inv : ∀ pv ∈ gens_pv, ∀ (Φ' : Fin k ↪ Fin N),
      ∃ e_g : codeGraph k cσ ≃g codeGraph k cσ,
        pv.length = k ∧ (∀ i : Fin k, pv.getD i.1 0 = (e_g i).1) ∧
        qTree.get (patMask G (e_g.toEquiv.toEmbedding.trans Φ') u) = qTree.get (patMask G Φ' u) := by
    intro pv hmem Φ'
    obtain ⟨hpv_len, _, _, e_g, he_eq⟩ := findAuts_sound σ_adj σ_degs hσ_adj (hgens pv hmem)
    have he_gd : ∀ i : Fin k, pv.getD i.1 0 = (e_g i).1 := fun i => by
      simp [List.getD, hpv_len, i.isLt, he_eq i]
    have hq_g : checkTreeLeaves (fun bs val => btVal (foldStep id (permMaskBits pv bs) qTree) == val) k [] qTree = true := by
      unfold checkQGenInv at hqinv
      simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hqinv
      exact (hqinv pv hmem).2
    exact ⟨e_g, hpv_len, he_gd, checkQGenInv_gen_sound hpv_len hq_g G Φ' e_g.toEquiv he_gd u⟩
  have hstep_inv : ∀ idx (hidx : idx < autPvSteps.length),
      let (pv, _) := autPvSteps[idx]
      ∃ e' : codeGraph k cσ ≃g codeGraph k cσ,
        pv.length = k ∧ (∀ i : Fin k, pv.getD i.1 0 = (e' i).1) ∧
        ∀ Φ' : Fin k ↪ Fin N,
          qTree.get (patMask G (e'.toEquiv.toEmbedding.trans Φ') u) = qTree.get (patMask G Φ' u) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
      intro hidx
      have hrow := checkAutPvAux_nth hsteps idx hidx
      simp only [zero_add] at hrow
      rcases helem : autPvSteps[idx] with ⟨pv, step⟩
      rw [helem] at hrow
      dsimp only at hrow
      cases step with
      | none =>
        rcases hrow with ⟨_, rfl⟩
        refine ⟨RelIso.refl _, by simp, fun i => by simp [List.getD, i.isLt], fun Φ' => ?_⟩
        congr 1
      | some pg =>
        rcases pg with ⟨p_idx, g_idx⟩
        rcases hrow with ⟨hp_lt, hg_lt, pv_p, st_p, pv_g, hp_get, hg_get, hpv_comp⟩
        have hp_len_lt : p_idx < autPvSteps.length := lt_trans hp_lt hidx
        have hp_elem : autPvSteps[p_idx]'hp_len_lt = (pv_p, st_p) := by
          rw [List.getElem?_eq_getElem hp_len_lt] at hp_get
          exact Option.some.inj hp_get
        have hg_mem : pv_g ∈ gens_pv := by
          rw [List.getElem?_eq_getElem hg_lt] at hg_get
          rw [← Option.some.inj hg_get]
          exact List.getElem_mem _
        obtain ⟨e_p, _, he_p_eq, hq_p⟩ := ih p_idx hp_lt hp_len_lt
        simp only [List.get_eq_getElem, hp_elem] at he_p_eq hq_p
        obtain ⟨e_g, _, he_g_eq, hq_g⟩ := hgen_inv pv_g hg_mem Φ
        let e' : codeGraph k cσ ≃g codeGraph k cσ := e_g.trans e_p
        refine ⟨e', by simp [← hpv_comp, composePermList], ?_, fun Φ' => ?_⟩
        · intro i
          rw [← hpv_comp, List.getD, List.getElem?_eq_getElem (by simp [composePermList])]
          simp only [composePermList, List.getElem_map, List.getElem_range, Option.getD_some]
          change pv_p.getD (pv_g.getD i.1 0) 0 = (e' i).1
          rw [he_g_eq i, he_p_eq (e_g i)]
          rfl
        · have htrans : e'.toEquiv.toEmbedding.trans Φ' =
              e_g.toEquiv.toEmbedding.trans (e_p.toEquiv.toEmbedding.trans Φ') := by
            ext i; rfl
          rw [htrans]
          obtain ⟨e_g2, _, he_g2_eq, hq_g2⟩ := hgen_inv pv_g hg_mem (e_p.toEquiv.toEmbedding.trans Φ')
          have hchoose_eq : e_g2.toEquiv.toEmbedding = e_g.toEquiv.toEmbedding := by
            apply Function.Embedding.ext; intro i; apply Fin.ext
            change (e_g2 i).1 = (e_g i).1
            rw [← he_g2_eq i, ← he_g_eq i]
          rw [hchoose_eq] at hq_g2
          exact hq_g2.trans (hq_p Φ')
  have hmem := findAuts_complete σ_adj σ_degs hσ_adj hσ_degs e
  rw [← hmap, List.mem_map] at hmem
  rcases hmem with ⟨row, hrow_mem, hrow_eq⟩
  obtain ⟨idx, hidx, hidx_get⟩ := List.getElem_of_mem hrow_mem
  obtain ⟨e', _, he'_eq, hq'⟩ := hstep_inv idx hidx
  have he_emb : e.toEquiv.toEmbedding = e'.toEquiv.toEmbedding := by
    apply Function.Embedding.ext; intro i
    have h1 : row.1.getD i.1 0 = (e i).1 := by
      have := congrArg (fun l : List ℕ => l.getD i.1 0) hrow_eq
      simpa [List.getD, i.isLt] using this
    have h2 : row.1.getD i.1 0 = (e' i).1 := by
      rw [← hidx_get]; exact he'_eq i
    exact Fin.ext (h1.symm.trans h2)
  rw [he_emb]
  exact hq' Φ

end PureNatMatrixCheck

section SymPairCombinatorics

private lemma foldl_add_init' {α : Type*} (f : α → ℕ) (xs : List α) (init : ℕ) :
    xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma foldl_if_init' {α : Type*} (p : α → Bool) (f : α → ℕ) (xs : List α) (init : ℕ) :
    xs.foldl (fun acc x => if p x then acc + f x else acc) init =
      init + (xs.map (fun x => if p x then f x else 0)).sum := by
  have h : (fun acc x => if p x then acc + f x else acc) = (fun acc x => acc + if p x then f x else 0) := by
    ext acc x; split_ifs <;> omega
  rw [h, foldl_add_init']

def remVerts {N : ℕ} (Φ₀ verts : List (FVert N)) : List (FVert N) :=
  verts.filter (fun u => (vertMask Φ₀ &&& (1 <<< u.idx.1)) == 0)

def remWoPair {N : ℕ} (u v : FVert N) (rem : List (FVert N)) : List (FVert N) :=
  rem.filter (fun z => (z.idx != u.idx) && (z.idx != v.idx))

lemma vertMask_singleton {N : ℕ} (u : FVert N) :
    vertMask [u] = 1 <<< u.idx.1 := by
  simp [vertMask]

lemma remVerts_mem_iff {N : ℕ} (Φ₀ verts : List (FVert N)) (u : FVert N) :
    u ∈ remVerts Φ₀ verts ↔ u ∈ verts ∧ u.idx ∉ Φ₀.map FVert.idx := by
  unfold remVerts
  rw [List.mem_filter]
  have hland := vertMask_land_eq_zero_iff Φ₀ [u]
  rw [vertMask_singleton] at hland
  rw [hland]
  simp [Finset.disjoint_left]

lemma remVerts_sublist {N : ℕ} (Φ₀ verts : List (FVert N)) :
    (remVerts Φ₀ verts).Sublist verts :=
  List.filter_sublist

lemma remVerts_nodup {N : ℕ} (Φ₀ verts : List (FVert N)) (hnd : verts.Nodup) :
    (remVerts Φ₀ verts).Nodup :=
  hnd.sublist (remVerts_sublist Φ₀ verts)

lemma remVerts_idx_nodup {N : ℕ} (Φ₀ verts : List (FVert N)) (hnd : (verts.map FVert.idx).Nodup) :
    ((remVerts Φ₀ verts).map FVert.idx).Nodup :=
  hnd.sublist ((remVerts_sublist Φ₀ verts).map FVert.idx)

lemma remVerts_idx_toFinset {N : ℕ} (Φ₀ verts : List (FVert N)) :
    ((remVerts Φ₀ verts).map FVert.idx).toFinset =
      (verts.map FVert.idx).toFinset \ (Φ₀.map FVert.idx).toFinset := by
  ext i
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_sdiff, remVerts_mem_iff]
  constructor
  · rintro ⟨u, ⟨hu, hni⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, hni⟩
  · rintro ⟨⟨u, hu, rfl⟩, hni⟩
    exact ⟨u, ⟨hu, hni⟩, rfl⟩

lemma remVerts_length {N : ℕ} (Φ₀ verts : List (FVert N))
    (hverts_nd : (verts.map FVert.idx).Nodup)
    (hΦ_nd : (Φ₀.map FVert.idx).Nodup)
    (hsub : ∀ x ∈ Φ₀, x.idx ∈ verts.map FVert.idx) :
    (remVerts Φ₀ verts).length = verts.length - Φ₀.length := by
  have h1 : ((remVerts Φ₀ verts).map FVert.idx).length = ((remVerts Φ₀ verts).map FVert.idx).toFinset.card :=
    (List.toFinset_card_of_nodup (remVerts_idx_nodup Φ₀ verts hverts_nd)).symm
  have h2 : (verts.map FVert.idx).length = (verts.map FVert.idx).toFinset.card :=
    (List.toFinset_card_of_nodup hverts_nd).symm
  have h3 : (Φ₀.map FVert.idx).length = (Φ₀.map FVert.idx).toFinset.card :=
    (List.toFinset_card_of_nodup hΦ_nd).symm
  have hsub_fs : (Φ₀.map FVert.idx).toFinset ⊆ (verts.map FVert.idx).toFinset := by
    intro i hi
    simp only [List.mem_toFinset, List.mem_map] at hi ⊢
    rcases hi with ⟨x, hx, rfl⟩
    simpa [List.mem_map] using hsub x hx
  have hcard := Finset.card_sdiff_of_subset hsub_fs
  rw [← remVerts_idx_toFinset] at hcard
  simp only [List.length_map] at h1 h2 h3
  omega

lemma remWoPair_nodup {N : ℕ} (u v : FVert N) (rem : List (FVert N)) (hnd : rem.Nodup) :
    (remWoPair u v rem).Nodup :=
  hnd.sublist List.filter_sublist

open Classical in
lemma remWoPair_toFinset {N : ℕ} (u v : FVert N) (rem : List (FVert N))
    (hnd : (rem.map FVert.idx).Nodup) (hu : u ∈ rem) (hv : v ∈ rem) :
    (remWoPair u v rem).toFinset = rem.toFinset \ ([u, v] : List (FVert N)).toFinset := by
  ext z
  simp only [remWoPair, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    Finset.mem_sdiff, List.mem_cons, List.not_mem_nil, or_false, not_or]
  constructor
  · rintro ⟨hz, hzu, hzv⟩
    exact ⟨hz, fun heq => hzu (congrArg FVert.idx heq), fun heq => hzv (congrArg FVert.idx heq)⟩
  · rintro ⟨hz, hzu, hzv⟩
    refine ⟨hz, ?_, ?_⟩
    · intro heq
      obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp hz
      obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
      have hi : (rem.map FVert.idx)[iz]'(by simp [hiz]) = (rem.map FVert.idx)[iu]'(by simp [hiu]) := by
        simpa using heq
      have hidx_eq := hnd.getElem_inj_iff.mp hi
      exact hzu (by simp [hidx_eq])
    · intro heq
      obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp hz
      obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
      have hi : (rem.map FVert.idx)[iz]'(by simp [hiz]) = (rem.map FVert.idx)[iv]'(by simp [hiv]) := by
        simpa using heq
      have hidx_eq := hnd.getElem_inj_iff.mp hi
      exact hzv (by simp [hidx_eq])

lemma chooseL_one_eq {α : Type*} (xs : List α) :
    chooseL 1 xs = xs.map (fun x => [x]) := by
  induction xs with
  | nil => simp [chooseL]
  | cons x xs ih => simp [chooseL, ih]

lemma chooseL_two_cons {α : Type*} (x : α) (xs : List α) :
    chooseL 2 (x :: xs) = xs.map (fun y => [x, y]) ++ chooseL 2 xs := by
  simp [chooseL, chooseL_one_eq, List.map_map, Function.comp_def]

def remEdgesMask {N : ℕ} : List (FVert N) → List ℕ
  | [] => []
  | x :: xs =>
    (xs.filterMap (fun y => if fvAdj x y then some ((1 <<< x.idx.1) ||| (1 <<< y.idx.1)) else none)) ++
    remEdgesMask xs

private lemma testBit_shiftLeft_one (a t : ℕ) : (1 <<< a).testBit t = decide (a = t) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = t
  · subst h; simp
  · by_cases hge : t ≥ a
    · simp only [hge, decide_true, Bool.true_and, h, decide_false, Bool.eq_false_iff]
      intro h1
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
      omega
    · simp [hge, h]

private lemma land_or_eq_zero_iff (m a b : ℕ) :
    (m &&& (a ||| b) == 0) = ((m &&& a == 0) && (m &&& b == 0)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    constructor <;> {
      apply Nat.eq_of_testBit_eq; intro t
      have ht := congrArg (fun n => n.testBit t) h
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, Bool.and_eq_false_iff,
        Bool.or_eq_false_iff] at ht ⊢
      rcases ht with ht | ⟨ht1, ht2⟩
      · left; exact ht
      · right; assumption
    }
  · rintro ⟨ha, hb⟩
    apply Nat.eq_of_testBit_eq; intro t
    have hta := congrArg (fun n => n.testBit t) ha
    have htb := congrArg (fun n => n.testBit t) hb
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff] at hta htb ⊢
    rcases hta with h1 | h2
    · left; exact h1
    · rcases htb with h3 | h4
      · left; exact h3
      · right; exact ⟨h2, h4⟩

lemma remEdgesMask_count_eq_fvEdgeCount {N : ℕ} (abMask : ℕ) (rem : List (FVert N)) :
    (remEdgesMask rem).foldl (fun acc em => if (abMask &&& em) == 0 then acc + 1 else acc) 0 =
      fvEdgeCount (rem.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)) := by
  induction rem with
  | nil => simp [remEdgesMask, fvEdgeCount]
  | cons x xs ih =>
    simp only [remEdgesMask, List.foldl_append, foldl_if_init', zero_add, List.filter_cons]
    have hx_part : ((xs.filterMap (fun y =>
        if fvAdj x y then some ((1 <<< x.idx.1) ||| (1 <<< y.idx.1)) else none)).map
        (fun em => if (abMask &&& em) == 0 then 1 else 0)).sum =
        if (abMask &&& (1 <<< x.idx.1)) == 0 then
          ((xs.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)).map
            (fun y => if fvAdj x y then 1 else 0)).sum
        else 0 := by
      clear ih
      induction xs with
      | nil => split_ifs <;> simp
      | cons y ys ihy =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases hadj : fvAdj x y <;> cases hx0 : (abMask &&& (1 <<< x.idx.1)) == 0 <;>
          cases hy0 : (abMask &&& (1 <<< y.idx.1)) == 0
        all_goals {
          simp only [hadj, hx0, hy0, land_or_eq_zero_iff, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, List.filter_cons] at ihy ⊢
          try omega
        }
    rw [foldl_if_init', zero_add] at ih
    cases hx0 : (abMask &&& (1 <<< x.idx.1)) == 0
    · simp only [hx0, Bool.false_eq_true, ↓reduceIte] at hx_part ⊢
      rw [hx_part, zero_add, ih]
    · simp only [hx0, ↓reduceIte, fvEdgeCount, foldl_if_init', zero_add] at hx_part ⊢
      rw [hx_part, ih]

def remCutEdgeVerts {N : ℕ} : List (FVert N) → List (ℕ × FVert N × FVert N)
  | [] => []
  | x :: xs =>
    (xs.filterMap (fun y => if fvAdj x y then some ((1 <<< x.idx.1) ||| (1 <<< y.idx.1), x, y) else none)) ++
    remCutEdgeVerts xs

lemma remCutEdgeVerts_sum_eq {N : ℕ} (qTree : BTree ℕ) (Dq : ℕ) (Φ₀ : List (FVert N))
    (abMask : ℕ) (rem : List (FVert N)) :
    ((remCutEdgeVerts rem).map (fun (em, u, v) =>
        (em, fvCutWeight qTree Dq Φ₀ u v))).foldl
        (fun acc (em, w) => if (abMask &&& em) == 0 then acc + w else acc) 0 =
      ((chooseL 2 (rem.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0))).map
        (fun P => match P with | [u, v] => fvCutWeight qTree Dq Φ₀ u v | _ => 0)).sum := by
  induction rem with
  | nil => simp [remCutEdgeVerts, chooseL]
  | cons x xs ih =>
    simp only [remCutEdgeVerts, List.map_append, List.foldl_append, foldl_if_init', zero_add, List.filter_cons]
    have hx_part : (((xs.filterMap (fun y =>
        if fvAdj x y then some ((1 <<< x.idx.1) ||| (1 <<< y.idx.1), x, y) else none)).map
        (fun (em, u, v) => (em, fvCutWeight qTree Dq Φ₀ u v))).map
        (fun (em, w) => if (abMask &&& em) == 0 then w else 0)).sum =
        if (abMask &&& (1 <<< x.idx.1)) == 0 then
          (((xs.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)).map
            (fun y => fvCutWeight qTree Dq Φ₀ x y))).sum
        else 0 := by
      clear ih
      induction xs with
      | nil => split_ifs <;> simp
      | cons y ys ihy =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases hadj : fvAdj x y
        · have h0 : fvCutWeight qTree Dq Φ₀ x y = 0 := by simp [fvCutWeight, hadj]
          cases hx0 : (abMask &&& (1 <<< x.idx.1)) == 0 <;>
            cases hy0 : (abMask &&& (1 <<< y.idx.1)) == 0 <;>
            { simp only [hadj, hx0, hy0, land_or_eq_zero_iff, Bool.and_true, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at ihy ⊢
              try rw [h0]
              try simp only [zero_add]
              omega }
        · cases hx0 : (abMask &&& (1 <<< x.idx.1)) == 0 <;>
            cases hy0 : (abMask &&& (1 <<< y.idx.1)) == 0 <;>
            { simp only [hadj, hx0, hy0, land_or_eq_zero_iff, Bool.and_true, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at ihy ⊢
              omega }
    simp only [foldl_if_init', zero_add, List.map_map, Function.comp_def] at ih ⊢
    cases hx0 : (abMask &&& (1 <<< x.idx.1)) == 0
    · simp only [hx0, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def] at hx_part ⊢
      rw [hx_part, zero_add, ih]
    · simp only [hx0, ↓reduceIte, chooseL_two_cons, List.map_append, List.sum_append, List.map_map,
        Function.comp_def] at hx_part ⊢
      rw [hx_part, ih]

def foldSymNat {α : Type*} (isZero : Bool) (disj : α → α → Bool) (f : α → α → ℕ) : List α → ℕ
  | [] => 0
  | a :: rest =>
    let d := if isZero then f a a else 0
    let off := rest.foldl (fun acc b => if disj a b then acc + 2 * f a b else acc) 0
    d + off + foldSymNat isZero disj f rest

private lemma list_sum_double_if {α : Type*} (p : α → Bool) (f : α → ℕ) (xs : List α) :
    (xs.map (fun x => if p x then 2 * f x else 0)).sum =
      2 * (xs.map (fun x => if p x then f x else 0)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    split_ifs <;> omega

private lemma list_sum_add_fn {α : Type*} (f g : α → ℕ) (xs : List α) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

lemma foldSymNat_eq_double_sum {α : Type*} (isZero : Bool) (disj : α → α → Bool) (f : α → α → ℕ)
    (xs : List α)
    (hdiag : ∀ a ∈ xs, disj a a = isZero)
    (hsymm_d : ∀ a ∈ xs, ∀ b ∈ xs, disj a b = disj b a)
    (hsymm_f : ∀ a ∈ xs, ∀ b ∈ xs, f a b = f b a) :
    foldSymNat isZero disj f xs =
      (xs.map (fun a => (xs.map (fun b => if disj a b then f a b else 0)).sum)).sum := by
  induction xs with
  | nil => simp [foldSymNat]
  | cons a rest ih =>
    simp only [foldSymNat, List.map_cons, List.sum_cons]
    have hdiag_a : disj a a = isZero := hdiag a List.mem_cons_self
    have ih' := ih (fun x hx => hdiag x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => hsymm_d x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      (fun x hx y hy => hsymm_f x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have hoff : rest.foldl (fun acc b => if disj a b then acc + 2 * f a b else acc) 0 =
        2 * (rest.map (fun b => if disj a b then f a b else 0)).sum := by
      rw [foldl_if_init', zero_add]
      exact list_sum_double_if (disj a) (f a) rest
    have hswap : (rest.map (fun x => if disj x a then f x a else 0)).sum =
        (rest.map (fun b => if disj a b then f a b else 0)).sum := by
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      rw [hsymm_d x (List.mem_cons_of_mem _ hx) a List.mem_cons_self,
        hsymm_f x (List.mem_cons_of_mem _ hx) a List.mem_cons_self]
    have hrest_split : (rest.map (fun x =>
        (if disj x a then f x a else 0) + (rest.map (fun y => if disj x y then f x y else 0)).sum)).sum =
        (rest.map (fun x => if disj x a then f x a else 0)).sum +
        (rest.map (fun x => (rest.map (fun y => if disj x y then f x y else 0)).sum)).sum :=
      list_sum_add_fn (fun x => if disj x a then f x a else 0)
        (fun x => (rest.map (fun y => if disj x y then f x y else 0)).sum) rest
    rw [ih', hoff, hdiag_a, hrest_split, hswap]
    omega

def foldSymNat2 {α : Type*} (disj : α → α → Bool) (f1 f2 : α → α → ℕ) : List α → ℕ × ℕ
  | [] => (0, 0)
  | a :: rest =>
    let (o1, o2) := rest.foldl (fun (a1, a2) b =>
      if disj a b then (a1 + 2 * f1 a b, a2 + 2 * f2 a b) else (a1, a2)) (0, 0)
    let (r1, r2) := foldSymNat2 disj f1 f2 rest
    (o1 + r1, o2 + r2)

lemma foldSymNat2_eq {α : Type*} (disj : α → α → Bool) (f1 f2 : α → α → ℕ) (xs : List α) :
    foldSymNat2 disj f1 f2 xs = (foldSymNat false disj f1 xs, foldSymNat false disj f2 xs) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hfold : ∀ (init1 init2 : ℕ) (ys : List α),
        ys.foldl (fun (a1, a2) b => if disj a b then (a1 + 2 * f1 a b, a2 + 2 * f2 a b) else (a1, a2)) (init1, init2) =
          (ys.foldl (fun acc b => if disj a b then acc + 2 * f1 a b else acc) init1,
           ys.foldl (fun acc b => if disj a b then acc + 2 * f2 a b else acc) init2) := by
      intro init1 init2 ys
      induction ys generalizing init1 init2 with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.foldl_cons]
        cases disj a y <;> simp [ihy]
    simp only [foldSymNat2, foldSymNat, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [hfold, ih]

def foldSymNatPairProd {α : Type*} (disj : α → α → Bool) (fM fW : α → α → ℕ) :
    List α → ℕ × ℕ × ℕ × ℕ
  | [] => (0, 0, 0, 0)
  | a :: rest =>
    let (oM, oP, oMW, oW) := rest.foldl (fun (aM, aP, aMW, aW) b =>
      if disj a b then
        let mv := fM a b
        let wv := fW a b
        (aM + 2 * mv, aP + 2, aMW + 2 * (mv * wv), aW + 2 * wv)
      else (aM, aP, aMW, aW)) (0, 0, 0, 0)
    let (rM, rP, rMW, rW) := foldSymNatPairProd disj fM fW rest
    (oM + rM, oP + rP, oMW + rMW, oW + rW)

lemma foldSymNatPairProd_eq {α : Type*} (disj : α → α → Bool) (fM fW : α → α → ℕ) (xs : List α) :
    foldSymNatPairProd disj fM fW xs =
      (foldSymNat false disj fM xs,
       foldSymNat false disj (fun _ _ => 1) xs,
       foldSymNat false disj (fun a b => fM a b * fW a b) xs,
       foldSymNat false disj fW xs) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hfold : ∀ (i1 i2 i3 i4 : ℕ) (ys : List α),
        ys.foldl (fun (aM, aP, aMW, aW) b =>
          if disj a b then
            let mv := fM a b
            let wv := fW a b
            (aM + 2 * mv, aP + 2, aMW + 2 * (mv * wv), aW + 2 * wv)
          else (aM, aP, aMW, aW)) (i1, i2, i3, i4) =
          (ys.foldl (fun acc b => if disj a b then acc + 2 * fM a b else acc) i1,
           ys.foldl (fun acc b => if disj a b then acc + 2 * 1 else acc) i2,
           ys.foldl (fun acc b => if disj a b then acc + 2 * (fM a b * fW a b) else acc) i3,
           ys.foldl (fun acc b => if disj a b then acc + 2 * fW a b else acc) i4) := by
      intro i1 i2 i3 i4 ys
      induction ys generalizing i1 i2 i3 i4 with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.foldl_cons]
        cases disj a y <;> simp [ihy]
    simp only [foldSymNatPairProd, foldSymNat, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [hfold, ih]

lemma foldSymNat_mul_left {α : Type*} (disj : α → α → Bool) (c : ℕ) (f : α → α → ℕ) (xs : List α) :
    foldSymNat false disj (fun a b => c * f a b) xs = c * foldSymNat false disj f xs := by
  induction xs with
  | nil => simp [foldSymNat]
  | cons a rest ih =>
    have hoff : ∀ (init : ℕ) (ys : List α),
        ys.foldl (fun acc b => if disj a b then acc + 2 * (c * f a b) else acc) (c * init) =
          c * ys.foldl (fun acc b => if disj a b then acc + 2 * f a b else acc) init := by
      intro init ys
      induction ys generalizing init with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.foldl_cons]
        cases disj a y
        · exact ihy init
        · simp only [↓reduceIte]
          have h := ihy (init + 2 * f a y)
          rwa [show c * (init + 2 * f a y) = c * init + 2 * (c * f a y) by ring] at h
    simp only [foldSymNat, Bool.false_eq_true, ↓reduceIte, zero_add]
    have h0 := hoff 0 rest
    rw [Nat.mul_zero] at h0
    rw [h0, ih, mul_add]

lemma autStepsValid_to_equiv {k r cσ eb d_log dim : ℕ}
    (heb : eb = k * r + r * (r - 1) / 2)
    (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (hσ_adj : ∀ i < k, ∀ j < k, σ_adj i j = codeAdj cσ i j)
    (hσ_degs : ∀ i : Fin k, σ_degs.getD i.1 0 = degOf (codeGraph k cσ) i)
    (idxTree : BTree ℕ) (gens : List (List ℕ × List ℕ))
    (autSteps : List (List ℕ × List ℕ × Option (ℕ × ℕ)))
    (hvalid : autStepsValid k r eb d_log dim σ_adj σ_degs idxTree gens autSteps = true) :
    ∃ e_aut : Fin autSteps.length ≃ (codeGraph k cσ ≃g codeGraph k cσ),
      ∀ j : Fin autSteps.length,
        let (pv, pf, _) := autSteps[j.1]
        let e := e_aut j
        pf.length = dim ∧ (∀ x ∈ pf, x < dim) ∧
        pv.length = k ∧ (∀ i : Fin k, pv.getD i.1 0 = (e i).1) ∧
        ∀ (G' : SimpleGraph (Fin (k + r))) [DecidableRel G'.Adj],
          idxTree.get (extCodeOfGraph k r G') < dim →
            idxTree.get (extCodeOfGraph k r (G'.comap (liftRootPerm k r e).toEmbedding)) =
              pf.getD (idxTree.get (extCodeOfGraph k r G')) dim ∧
            idxTree.get (extCodeOfGraph k r (G'.comap (liftRootPerm k r e).toEmbedding)) < dim := by
  obtain ⟨_, hstep, hcomp⟩ := autStepsValid_sound heb σ_adj σ_degs hσ_adj hσ_degs idxTree gens autSteps hvalid
  have hmap : autSteps.map Prod.fst = findAuts k σ_adj σ_degs := by
    unfold autStepsValid at hvalid
    simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
    exact hvalid.1.2
  have hnd : (autSteps.map Prod.fst).Nodup := by
    rw [hmap]; exact findAuts_nodup k σ_adj σ_degs
  let f : Fin autSteps.length → (codeGraph k cσ ≃g codeGraph k cσ) :=
    fun j => (hstep j.1 j.isLt).2.2.choose
  have hf_spec : ∀ j : Fin autSteps.length,
      (autSteps[j.1]).1.length = k ∧
      (∀ i : Fin k, (autSteps[j.1]).1.getD i.1 0 = ((f j) i).1) := fun j =>
    ⟨(hstep j.1 j.isLt).2.2.choose_spec.1, (hstep j.1 j.isLt).2.2.choose_spec.2.1⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ heq => by
    have hpv_eq : (autSteps[j₁.1]).1 = (autSteps[j₂.1]).1 := by
      refine List.ext_getElem (by rw [(hf_spec j₁).1, (hf_spec j₂).1]) fun i hi1 hi2 => ?_
      have hik : i < k := by rw [(hf_spec j₁).1] at hi1; exact hi1
      have h1 := (hf_spec j₁).2 ⟨i, hik⟩
      have h2 := (hf_spec j₂).2 ⟨i, hik⟩
      rw [heq] at h1
      have h1' : ((autSteps[j₁.1]).1[i]'hi1) = ((f j₂ ⟨i, hik⟩).1) := by
        simpa [List.getD, hi1] using h1
      have h2' : ((autSteps[j₂.1]).1[i]'hi2) = ((f j₂ ⟨i, hik⟩).1) := by
        simpa [List.getD, hi2] using h2
      exact h1'.trans h2'.symm
    have hidx_eq := hnd.getElem_inj_iff.mp (by
      have hm1 : (autSteps.map Prod.fst)[j₁.1]'(by simp) = (autSteps[j₁.1]).1 := by simp
      have hm2 : (autSteps.map Prod.fst)[j₂.1]'(by simp) = (autSteps[j₂.1]).1 := by simp
      exact hm1.trans (hpv_eq.trans hm2.symm))
    exact Fin.ext hidx_eq
  have hf_surj : Function.Surjective f := fun e => by
    obtain ⟨idx, hidx, hlen, heq⟩ := hcomp e
    refine ⟨⟨idx, hidx⟩, ?_⟩
    ext i
    have h1 := (hf_spec ⟨idx, hidx⟩).2 i
    have h2 := heq i
    exact h1.symm.trans h2
  refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun j => ?_⟩
  have hs := hstep j.1 j.isLt
  refine ⟨hs.1, hs.2.1, hs.2.2.choose_spec.1, hs.2.2.choose_spec.2.1, hs.2.2.choose_spec.2.2⟩

open Classical in
lemma sum_root_emb_eq_chooseL_auts {k cσ N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (verts : List (FVert N))
    (hverts_nd : (verts.map FVert.idx).Nodup)
    (hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx)
    (hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx))
    (σ_adj : ℕ → ℕ → Bool) (σ_edges : ℕ) (σ_degs σ_degs_sorted : List ℕ) (σ_sig6 : List (ℕ × ℕ × ℕ))
    (hσ_adj : ∀ i < k, ∀ j < k, σ_adj i j = codeAdj cσ i j)
    (hσ_edges : σ_edges = edgeCountGraph (codeGraph k cσ))
    (hσ_degs_sorted : σ_degs_sorted = sortedDegs k (codeGraph k cσ))
    (hσ_degs : ∀ i : Fin k, σ_degs.getD i.1 0 = degOf (codeGraph k cσ) i)
    (hσ_sig6 : k = 6 → σ_sig6 = simpleSumSig k (codeGraph k cσ))
    (g : (Fin k ↪ Fin N) → ℚ)
    (hR : List (FVert N) → ℚ)
    (h_aut_sum : ∀ (R : List (FVert N)) (_ : R ∈ chooseL k verts) (Φ₀ : List (FVert N))
        (hΦ_len : Φ₀.length = k) (_hΦ_perm : Φ₀.Perm R)
        (Φ : Fin k ↪ Fin N) (_hΦ_idx : ∀ i : Fin k, Φ i = (Φ₀[i.1]'(by omega)).idx)
        (_hΦ_iso : G.comap Φ = codeGraph k cσ),
        (∑ e : Equiv.Perm (Fin k),
          if (∀ a b : Fin k, (codeGraph k cσ).Adj (e a) (e b) ↔ (codeGraph k cσ).Adj a b)
          then g (e.toEmbedding.trans Φ) else 0) = hR Φ₀) :
    (∑ Φ : Fin k ↪ Fin N, if G.comap Φ = codeGraph k cσ then g Φ else 0) =
      ((chooseL k verts).map (fun R =>
        match findRootWitness k σ_adj σ_edges σ_degs σ_degs_sorted σ_sig6 R with
        | none => 0
        | some Φ₀ => hR Φ₀)).sum := by
  have hnd_v : verts.Nodup := List.Nodup.of_map FVert.idx hverts_nd
  let fidx : {x : FVert N // x ∈ verts} → Fin N := fun x => x.1.idx
  have hfidx_inj : Function.Injective fidx := fun x₁ x₂ heq => by
    obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp x₁.2
    obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp x₂.2
    have hm1 : (verts.map FVert.idx)[i₁]'(by simp [hi₁]) = x₁.1.idx := by simp [h1]
    have hm2 : (verts.map FVert.idx)[i₂]'(by simp [hi₂]) = x₂.1.idx := by simp [h2]
    have hieq := hverts_nd.getElem_inj_iff.mp (hm1.trans (heq.trans hm2.symm))
    apply Subtype.ext
    rw [← h1, ← h2]
    congr 1
  have hfidx_surj : Function.Surjective fidx := fun i => by
    obtain ⟨x, hx, hxi⟩ := List.mem_map.mp (hverts_idx i)
    exact ⟨⟨x, hx⟩, hxi⟩
  let eqvV : {x : FVert N // x ∈ verts} ≃ Fin N := Equiv.ofBijective fidx ⟨hfidx_inj, hfidx_surj⟩
  let eqvEmb : (Fin k ↪ {x : FVert N // x ∈ verts}) ≃ (Fin k ↪ Fin N) :=
    { toFun := fun η => η.trans eqvV.toEmbedding
      invFun := fun Φ => Φ.trans eqvV.symm.toEmbedding
      left_inv := fun η => by ext i; exact congrArg Subtype.val (eqvV.left_inv (η i))
      right_inv := fun Φ => by ext i; exact congrArg Fin.val (eqvV.right_inv (Φ i)) }
  rw [← Fintype.sum_equiv eqvEmb
    (fun η => if G.comap (η.trans eqvV.toEmbedding) = codeGraph k cσ then g (η.trans eqvV.toEmbedding) else 0)
    (fun Φ => if G.comap Φ = codeGraph k cσ then g Φ else 0)
    (fun _ => rfl)]
  rw [sum_fin_emb_eq_chooseL k verts hnd_v]
  have h_rhs : ((chooseL k verts).map (fun R =>
      match findRootWitness k σ_adj σ_edges σ_degs σ_degs_sorted σ_sig6 R with
      | none => (0 : ℚ)
      | some Φ₀ => hR Φ₀)).sum =
      ((chooseL k verts).attach.map (fun R =>
      match findRootWitness k σ_adj σ_edges σ_degs σ_degs_sorted σ_sig6 R.1 with
      | none => (0 : ℚ)
      | some Φ₀ => hR Φ₀)).sum :=
    congrArg List.sum (list_map_attach_val (chooseL k verts) (fun R =>
      match findRootWitness k σ_adj σ_edges σ_degs σ_degs_sorted σ_sig6 R with
      | none => (0 : ℚ)
      | some Φ₀ => hR Φ₀)).symm
  rw [h_rhs]
  refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
  have hR_len : R.1.length = k := mem_chooseL_length R.2
  have hR_nd : (R.1.map FVert.idx).Nodup := hverts_nd.sublist ((mem_chooseL_sublist R.2).map FVert.idx)
  have hR_adj : ∀ u ∈ R.1, ∀ v ∈ R.1, fvAdj u v = decide (G.Adj u.idx v.idx) :=
    fun u hu v hv => hverts_adj u (mem_chooseL_subset R.2 hu) v (mem_chooseL_subset R.2 hv)
  let Φ_R : Fin k ↪ Fin N := (embOfChooseL verts hnd_v R).trans eqvV.toEmbedding
  have hΦR_mem : ∀ u ∈ R.1, ∃ i : Fin k, Φ_R i = u.idx := fun u hu => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    exact ⟨⟨i, by omega⟩, rfl⟩
  cases hres : findRootWitness k σ_adj σ_edges σ_degs σ_degs_sorted σ_sig6 R.1 with
  | none =>
    refine Finset.sum_eq_zero fun τ _ => ?_
    split_ifs with hiso
    · exfalso
      have hmem : ∀ i : Fin k, ((τ.toEmbedding).trans Φ_R) i ∈ R.1.map FVert.idx := fun i => by
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Φ_R, eqvV,
          fidx, embOfChooseL, List.mem_map]
        exact ⟨_, List.getElem_mem _, rfl⟩
      have hsome := findRootWitness_complete G σ_adj σ_edges σ_degs σ_degs_sorted σ_sig6 R.1
        hR_len hR_nd hR_adj hσ_adj hσ_edges hσ_degs_sorted hσ_degs hσ_sig6
        ((τ.toEmbedding).trans Φ_R) hmem hiso
      rw [hres] at hsome
      simp at hsome
    · rfl
  | some Φ₀ =>
    obtain ⟨hΦ_len, hΦ_perm, Φ, hΦ_idx, hΦ_iso⟩ :=
      findRootWitness_sound G σ_adj σ_edges σ_degs σ_degs_sorted σ_sig6 R.1 Φ₀
        hR_len hR_nd hR_adj hσ_adj hres
    have hΦ_nd : (Φ₀.map FVert.idx).Nodup := hR_nd.perm (hΦ_perm.symm.map FVert.idx)
    let π_fun : Fin k → Fin k := fun i =>
      ⟨R.1.idxOf (Φ₀[i.1]'(by omega)), by
        have hm : Φ₀[i.1]'(by omega) ∈ R.1 := hΦ_perm.mem_iff.mp (List.getElem_mem _)
        have hlt := List.idxOf_lt_length_iff.mpr hm
        omega⟩
    have hπ_get : ∀ i : Fin k, R.1[(π_fun i).1]'(by have := (π_fun i).isLt; omega) = Φ₀[i.1]'(by omega) :=
      fun i => List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hΦ_perm.mem_iff.mp (List.getElem_mem _)))
    have hπ_inj : Function.Injective π_fun := fun i₁ i₂ heq => by
      have hval := congrArg Fin.val heq
      have h1 := hπ_get i₁
      have h2 := hπ_get i₂
      have hget : Φ₀[i₁.1]'(by omega) = Φ₀[i₂.1]'(by omega) := by
        calc Φ₀[i₁.1]'(by omega) = R.1[(π_fun i₁).1]'(by have := (π_fun i₁).isLt; omega) := h1.symm
          _ = R.1[(π_fun i₂).1]'(by have := (π_fun i₂).isLt; omega) := by congr 1
          _ = Φ₀[i₂.1]'(by omega) := h2
      have hidx_eq : (Φ₀.map FVert.idx)[i₁.1]'(by simp [hΦ_len]) =
          (Φ₀.map FVert.idx)[i₂.1]'(by simp [hΦ_len]) := by simp [hget]
      exact Fin.ext (hΦ_nd.getElem_inj_iff.mp hidx_eq)
    let π₀ : Equiv.Perm (Fin k) := Equiv.ofBijective π_fun (Finite.injective_iff_bijective.mp hπ_inj)
    have hΦ_eq : π₀.toEmbedding.trans Φ_R = Φ := by
      apply Function.Embedding.ext; intro i; apply Fin.ext
      have h1 : (π₀.toEmbedding.trans Φ_R) i = (R.1[(π_fun i).1]'(by have := (π_fun i).isLt; omega)).idx := rfl
      rw [h1, hπ_get i, hΦ_idx i]
    have h_assoc : ∀ τ : Equiv.Perm (Fin k),
        ((τ.toEmbedding).trans (embOfChooseL verts hnd_v R)).trans eqvV.toEmbedding =
          τ.toEmbedding.trans Φ_R := fun τ => by ext i; rfl
    simp_rw [h_assoc]
    rw [← Fintype.sum_equiv (Equiv.mulLeft π₀)
      (fun e : Equiv.Perm (Fin k) => if G.comap (e.toEmbedding.trans Φ) = codeGraph k cσ then
        g (e.toEmbedding.trans Φ) else 0)
      (fun τ : Equiv.Perm (Fin k) => if G.comap (τ.toEmbedding.trans Φ_R) = codeGraph k cσ then
        g (τ.toEmbedding.trans Φ_R) else 0)
      (fun e => by
        have hcomp : ((Equiv.mulLeft π₀ e).toEmbedding).trans Φ_R = e.toEmbedding.trans Φ := by
          rw [← hΦ_eq]; apply Function.Embedding.ext; intro i
          change Φ_R ((π₀ * e) i) = Φ_R (π₀ (e i))
          simp [Equiv.Perm.mul_apply]
        rw [hcomp])]
    have hcomap_iff : ∀ e : Equiv.Perm (Fin k),
        G.comap (e.toEmbedding.trans Φ) = codeGraph k cσ ↔
          ∀ a b : Fin k, (codeGraph k cσ).Adj (e a) (e b) ↔ (codeGraph k cσ).Adj a b := by
      intro e
      have h1 : G.comap (e.toEmbedding.trans Φ) = (G.comap Φ).comap e.toEmbedding := by
        ext a b; rfl
      rw [h1, hΦ_iso]
      constructor
      · intro heq a b
        have := congrArg (fun H : SimpleGraph (Fin k) => H.Adj a b) heq
        simpa [SimpleGraph.comap_adj] using this
      · intro hadj
        ext a b
        exact hadj a b
    rw [← h_aut_sum R.1 R.2 Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hcomap_iff e).mp h1) h2
    · exact absurd ((hcomap_iff e).mpr h2) h1
    · rfl

end SymPairCombinatorics

section CodeMetaUtils

def codeEdges (k c : ℕ) : ℕ :=
  fvEdgeCount (fverts k (mkCodeBT k c))

def codeDegs (k c : ℕ) : List ℕ :=
  let vs := fverts k (mkCodeBT k c)
  vs.map (fvDeg vs)

def codeSortedDegs (k c : ℕ) : List ℕ :=
  fvSortedDegs (fverts k (mkCodeBT k c))

def codeSumSig (k c : ℕ) : List (ℕ × ℕ × ℕ) :=
  fvSumSig (fverts k (mkCodeBT k c))

private lemma foldl_add_eq_sum_fin' {α : Type*} (f : α → ℕ) (xs : List α) :
    xs.foldl (fun acc x => acc + f x) 0 = ∑ i : Fin xs.length, f xs[i.1] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, zero_add, foldl_add_init']
    have hsum : (xs.map f).sum = ∑ i : Fin xs.length, f xs[i.1] := by
      rw [← Nat.zero_add (xs.map f).sum, ← foldl_add_init', ih]
    rw [hsum]
    symm
    calc ∑ i : Fin (x :: xs).length, f (x :: xs)[i.1]
        = ∑ i : Fin (xs.length + 1), f (x :: xs)[i.1] := rfl
      _ = f x + ∑ i : Fin xs.length, f xs[i.1] := by rw [Fin.sum_univ_succ]; rfl

private lemma fverts_codeGraph_adj {k c : ℕ} (hk : k ≤ 16) :
    ∀ u ∈ fverts k (mkCodeBT k c), ∀ v ∈ fverts k (mkCodeBT k c),
      fvAdj u v = decide ((codeGraph k c).Adj u.idx v.idx) := by
  intro u hu v hv
  rw [fvAdj_eq_codeAdj hk (matValid_mkCodeBT hk) u v hu hv]
  cases h : codeAdj c u.idx.1 v.idx.1 <;> simp [codeGraph, h]

private lemma codeGraph_comap_refl (k c : ℕ) :
    (codeGraph k c).comap (Function.Embedding.refl (Fin k)) = codeGraph k c := by
  ext a b; rfl

lemma codeEdges_eq {k c : ℕ} (hk : k ≤ 16) :
    codeEdges k c = edgeCountGraph (codeGraph k c) := by
  unfold codeEdges
  have h := fvEdgeCount_eq_edgeCountGraph (codeGraph k c) (Function.Embedding.refl (Fin k))
    (fverts k (mkCodeBT k c)) (fverts_length k _)
    (fun i => by simp [fverts, mkFVert]) (fverts_codeGraph_adj hk)
  simpa [codeGraph_comap_refl] using h

lemma codeDegs_length (k c : ℕ) : (codeDegs k c).length = k := by
  simp [codeDegs, fverts]

lemma codeDegs_getD {k c : ℕ} (hk : k ≤ 16) (i : Fin k) :
    (codeDegs k c).getD i.1 0 = degOf (codeGraph k c) i := by
  have hlen : i.1 < (codeDegs k c).length := by rw [codeDegs_length]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [codeDegs, List.getElem_map]
  set vs := fverts k (mkCodeBT k c)
  have hvs_len : vs.length = k := fverts_length k _
  have hi_lt : i.1 < vs.length := by omega
  have hfn : (fun acc v => if fvAdj (vs[i.1]'hi_lt) v then acc + 1 else acc) =
      (fun acc v => acc + if fvAdj (vs[i.1]'hi_lt) v then 1 else 0) := by
    ext acc v; split_ifs <;> omega
  unfold fvDeg degOf
  rw [hfn, foldl_add_eq_sum_fin']
  refine Fintype.sum_equiv (finCongr hvs_len) _ _ fun j => ?_
  have hi_mem : vs[i.1]'hi_lt ∈ vs := List.getElem_mem _
  have hj_mem : vs[j.1]'j.isLt ∈ vs := List.getElem_mem _
  rw [fverts_codeGraph_adj hk _ hi_mem _ hj_mem]
  have hi_idx : (vs[i.1]'hi_lt).idx = i := by simp [vs, fverts, mkFVert]
  have hj_idx : (vs[j.1]'j.isLt).idx = finCongr hvs_len j :=
    Fin.ext (by simp only [vs, fverts, List.getElem_map, List.getElem_finRange, mkFVert]; rfl)
  rw [hi_idx, hj_idx]
  simp

lemma codeSortedDegs_eq {k c : ℕ} (hk : k ≤ 16) :
    codeSortedDegs k c = sortedDegs k (codeGraph k c) := by
  unfold codeSortedDegs
  have h := fvSortedDegs_eq_sortedDegs (codeGraph k c) (Function.Embedding.refl (Fin k))
    (fverts k (mkCodeBT k c)) (fverts_length k _)
    (fun i => by simp [fverts, mkFVert]) (fverts_codeGraph_adj hk)
  simpa [codeGraph_comap_refl] using h

lemma codeSumSig_eq {k c : ℕ} (hk : k ≤ 16) :
    codeSumSig k c = simpleSumSig k (codeGraph k c) := by
  unfold codeSumSig
  have h := fvSumSig_eq_simpleSumSig (codeGraph k c) (Function.Embedding.refl (Fin k))
    (fverts k (mkCodeBT k c)) (fverts_length k _)
    (fun i => by simp [fverts, mkFVert]) (fverts_codeGraph_adj hk)
  simpa [codeGraph_comap_refl] using h

def checkCodeMetaNoSig (k c edges : ℕ) (degs degs_sorted : List ℕ) : Bool :=
  (codeEdges k c == edges) && (codeDegs k c == degs) && (codeSortedDegs k c == degs_sorted)

def checkCodeMeta (k c edges : ℕ) (degs degs_sorted : List ℕ) (sig6 : List (ℕ × ℕ × ℕ)) : Bool :=
  checkCodeMetaNoSig k c edges degs degs_sorted &&
  (if k == 6 then codeSumSig k c == sig6 else true)

def checkPrefixEq (k cσ cH : ℕ) : Bool :=
  (List.range k).all fun q => (List.range q).all fun p => codeAdj cH q p == codeAdj cσ q p

lemma checkCodeMetaNoSig_sound {k c edges : ℕ} {degs degs_sorted : List ℕ}
    (hk : k ≤ 16) (h : checkCodeMetaNoSig k c edges degs degs_sorted = true) :
    edges = edgeCountGraph (codeGraph k c) ∧
    (∀ i : Fin k, degs.getD i.1 0 = degOf (codeGraph k c) i) ∧
    degs_sorted = sortedDegs k (codeGraph k c) := by
  unfold checkCodeMetaNoSig at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨he, hd⟩, hds⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← he, codeEdges_eq hk]
  · intro i; rw [← hd, codeDegs_getD hk i]
  · rw [← hds, codeSortedDegs_eq hk]

lemma checkCodeMeta_sound {k c edges : ℕ} {degs degs_sorted : List ℕ} {sig6 : List (ℕ × ℕ × ℕ)}
    (hk : k ≤ 16) (h : checkCodeMeta k c edges degs degs_sorted sig6 = true) :
    edges = edgeCountGraph (codeGraph k c) ∧
    (∀ i : Fin k, degs.getD i.1 0 = degOf (codeGraph k c) i) ∧
    degs_sorted = sortedDegs k (codeGraph k c) ∧
    (k = 6 → sig6 = simpleSumSig k (codeGraph k c)) := by
  unfold checkCodeMeta at h
  simp only [Bool.and_eq_true] at h
  have h1 := checkCodeMetaNoSig_sound hk h.1
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
  intro hk6
  have h2 := h.2
  simp only [hk6, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h2
  rw [← h2, ← hk6, codeSumSig_eq hk]

lemma checkPrefixEq_sound {k cσ cH : ℕ} (h : checkPrefixEq k cσ cH = true) :
    ∀ p q, p < q → q < k → codeAdj cH q p = codeAdj cσ q p := by
  unfold checkPrefixEq at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro p q hpq hqk
  exact h q hqk p hpq

end CodeMetaUtils

section UnifiedCertData

structure QuadBlock where
  useMat : Bool
  foldAut : Bool
  dim : ℕ
  d_log : ℕ
  Dv : ℕ
  wDen : ℕ
  packW : ℕ
  chunkW : ℕ
  vecs : List (ℕ × List ℕ)
  pVecs : List (ℕ × ℕ)
  mPacked : List ℕ
  pCols : List ℕ
  sliceSpec : List ℕ
  genSlices : List (List (ℕ × Bool))
  deriving Repr

def qbVecs (qb : QuadBlock) : List (ℕ × List ℕ) :=
  if qb.useMat then unpackPVecs qb.dim qb.packW qb.pVecs else qb.vecs

def qbWeightsSum (qb : QuadBlock) : ℕ :=
  if qb.useMat then (qb.pVecs.map Prod.fst).sum else (qb.vecs.map Prod.fst).sum

lemma qbVecs_weights_sum (qb : QuadBlock) :
    ((qbVecs qb).map Prod.fst).sum = qbWeightsSum qb := by
  unfold qbVecs qbWeightsSum
  cases qb.useMat
  · simp
  · simp [unpackPVecs, List.map_map, Function.comp_def]

structure PrepQuadBlock where
  useMat : Bool
  foldAut : Bool
  dim : ℕ
  d_log : ℕ
  Dv : ℕ
  wDen : ℕ
  cRaw : ℕ
  packW : ℕ
  Bpack : ℕ
  mRowBT : BTree ℕ
  vecBTs : List (ℕ × BTree ℕ)

def prepQuadBlock (qb : QuadBlock) : PrepQuadBlock :=
  let cRaw := qb.Dv * qb.Dv * qbWeightsSum qb
  if qb.useMat then
    let mRowBT := btOfList 0 qb.d_log qb.mPacked
    ⟨true, qb.foldAut, qb.dim, qb.d_log, qb.Dv, qb.wDen, cRaw, qb.packW, 1 <<< qb.packW, mRowBT, []⟩
  else
    let vecBTs := qb.vecs.map (fun x => (x.1, btOfList 0 qb.d_log x.2))
    ⟨false, false, qb.dim, qb.d_log, qb.Dv, qb.wDen, cRaw, 0, 0, .leaf 0, vecBTs⟩

structure RootSpec where
  k : ℕ
  r : ℕ
  cσ : ℕ
  eb : ℕ
  dim : ℕ
  d_log : ℕ
  σ_edges : ℕ
  σ_degs : List ℕ
  σ_degs_sorted : List ℕ
  σ_sig6 : List (ℕ × ℕ × ℕ)
  idxTree : BTree ℕ
  gens : List (List ℕ × List ℕ)
  autSteps : List (List ℕ × List ℕ × Option (ℕ × ℕ))

def quadBlockStaticOk (rs : RootSpec) (qb : QuadBlock) : Bool :=
  (0 < qb.Dv) && (0 < qb.wDen) && (qb.dim ≤ 2 ^ qb.d_log) &&
  if qb.useMat then
    checkUpperPacked qb.dim qb.Dv qb.packW qb.chunkW qb.foldAut qb.pVecs qb.mPacked qb.pCols &&
    (if qb.foldAut then
      checkAutSlicesStatic qb.dim qb.d_log qb.Dv qb.chunkW qb.pVecs qb.pCols qb.sliceSpec rs.gens qb.genSlices
     else true)
  else
    (!qb.foldAut) && qb.vecs.all (fun x => (x.2.length == qb.dim) && x.2.all (· ≤ 2 * qb.Dv))

structure PrepRootSpec where
  k : ℕ
  r : ℕ
  cσ : ℕ
  eb : ℕ
  dim : ℕ
  d_log : ℕ
  σ_edges : ℕ
  σ_degs : List ℕ
  σ_degs_sorted : List ℕ
  σ_sig6 : List (ℕ × ℕ × ℕ)
  idxTree : BTree ℕ
  nAuts : ℕ
  autPfBTs : List (BTree ℕ)
  autPairs : List (List ℕ × BTree ℕ)

def prepRootSpec (rs : RootSpec) : PrepRootSpec :=
  let autPairs := rs.autSteps.map (fun (pv, pf, _) => (pv, btOfList rs.dim rs.d_log pf))
  ⟨rs.k, rs.r, rs.cσ, rs.eb, rs.dim, rs.d_log, rs.σ_edges, rs.σ_degs, rs.σ_degs_sorted,
    rs.σ_sig6, rs.idxTree, rs.autSteps.length, autPairs.map Prod.snd, autPairs⟩

def rootSpecStaticOk (rs : RootSpec) : Bool :=
  (0 < rs.r) &&
  (rs.cσ < 2 ^ (rs.k * (rs.k - 1) / 2)) &&
  (rs.eb == rs.k * rs.r + rs.r * (rs.r - 1) / 2) &&
  (rs.dim ≤ 2 ^ rs.d_log) &&
  checkCodeMeta rs.k rs.cσ rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 &&
  checkIdxTreeTFFast rs.k rs.r rs.cσ rs.eb rs.dim rs.idxTree &&
  autStepsValid rs.k rs.r rs.eb rs.d_log rs.dim (codeAdj rs.cσ) rs.σ_degs rs.idxTree rs.gens rs.autSteps &&
  checkSwapsTree rs.k rs.r rs.eb rs.idxTree

structure LinCutQItem where
  Dq : ℕ
  qTree : BTree ℕ
  wNum : ℕ
  wDen : ℕ

structure LinCutSubgroup where
  useH : Bool
  cH : ℕ
  H_edges : ℕ
  H_degs : List ℕ
  H_degs_sorted : List ℕ
  qItems : List LinCutQItem

structure LinCutSpec where
  k : ℕ
  r : ℕ
  cσ : ℕ
  σ_edges : ℕ
  σ_degs : List ℕ
  σ_degs_sorted : List ℕ
  σ_sig6 : List (ℕ × ℕ × ℕ)
  gens_pv : List (List ℕ)
  autPvSteps : List (List ℕ × Option (ℕ × ℕ))
  subgroups : List LinCutSubgroup

def linCutStaticOk (N : ℕ) (g : LinCutSpec) : Bool :=
  (g.k + g.r + 2 == N) &&
  (g.cσ < 2 ^ (g.k * (g.k - 1) / 2)) &&
  checkCodeMeta g.k g.cσ g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6 &&
  autPvStepsValid g.k (codeAdj g.cσ) g.σ_degs g.gens_pv g.autPvSteps &&
  g.subgroups.all fun sg =>
    (if sg.useH then
      (sg.cH < 2 ^ ((g.k + g.r) * (g.k + g.r - 1) / 2)) &&
      checkCodeMetaNoSig (g.k + g.r) sg.cH sg.H_edges sg.H_degs sg.H_degs_sorted &&
      checkPrefixEq g.k g.cσ sg.cH
     else true) &&
    sg.qItems.all fun qi =>
      (0 < qi.Dq) && (0 < qi.wDen) && checkQBounds g.k qi.Dq qi.qTree

structure SqEdgeEntry where
  isLo : Bool
  qb : QuadBlock

structure SqCutEntry where
  qInv : Bool
  Dq : ℕ
  qTree : BTree ℕ
  qb : QuadBlock

inductive CertItem where
  | linEdgeZero (isLo : Bool) (wNum wDen : ℕ)
  | linEdgePair (m dLo dHi : ℕ) (tree : SigBST (ℕ × ℕ))
  | linCut (spec : LinCutSpec)
  | sos (rs : RootSpec) (qb : QuadBlock)
  | sqEdge (rs : RootSpec) (blocks : List SqEdgeEntry)
  | sqCut (rs : RootSpec) (blocks : List SqCutEntry)

structure RawCert where
  N : ℕ
  rho_lo_num : ℕ
  rho_lo_den : ℕ
  rho_hi_num : ℕ
  rho_hi_den : ℕ
  t_num : ℕ
  t_den : ℕ
  items : List CertItem

def certItemStaticOk (N : ℕ) : CertItem → Bool
  | .linEdgeZero _ _ wDen => (0 < wDen)
  | .linEdgePair m dLo dHi _ => (m + 2 == N) && (0 < dLo) && (0 < dHi)
  | .linCut g => linCutStaticOk N g
  | .sos rs qb =>
    (rs.k + 2 * rs.r ≤ N) && (qb.dim == rs.dim) && rootSpecStaticOk rs &&
    quadBlockStaticOk rs qb
  | .sqEdge rs blocks =>
    (rs.k + 2 * rs.r + 2 ≤ N) && rootSpecStaticOk rs &&
    blocks.all fun b => (b.qb.dim == rs.dim) && quadBlockStaticOk rs b.qb
  | .sqCut rs blocks =>
    (rs.k + 2 * rs.r + 2 ≤ N) && rootSpecStaticOk rs &&
    blocks.all fun b =>
      (b.qb.dim == rs.dim) && (0 < b.Dq) && checkQBounds rs.k b.Dq b.qTree &&
      (if b.qInv then checkQGenInv rs.k b.qTree (rs.gens.map Prod.fst) else !b.qb.foldAut) &&
      quadBlockStaticOk rs b.qb

def certStaticOk (rc : RawCert) : Bool :=
  (2 ≤ rc.N) && (rc.N ≤ 16) &&
  (0 < rc.rho_lo_den) && (rc.rho_lo_num ≤ rc.rho_lo_den) &&
  (0 < rc.rho_hi_den) && (rc.rho_hi_num ≤ rc.rho_hi_den) &&
  (0 < rc.t_den) && (rc.t_num ≤ rc.t_den) &&
  rc.items.all (certItemStaticOk rc.N)

end UnifiedCertData

section UnifiedCertEval

def lookupVerts {N : ℕ} (Φ₀ : List (FVert N)) (pv : List ℕ) (dflt : FVert N) : List (FVert N) :=
  pv.map (fun i => Φ₀.getD i dflt)

def evalLinEdgePairSums {N : ℕ} (verts : List (FVert N)) (tree : SigBST (ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  (chooseL 2 verts).foldl (fun (acc : ℕ × ℕ × ℕ × ℕ) P =>
    match P with
    | [u, v] =>
      let rem := remWoPair u v verts
      let (wLo, wHi) := tree.lookup (0, 0) (fvSumSig rem)
      let eLo := if fvAdj u v then acc.1 + wLo else acc.1
      let nLo := acc.2.1 + wLo
      let eHi := if fvAdj u v then acc.2.2.1 + wHi else acc.2.2.1
      let nHi := acc.2.2.2 + wHi
      (eLo, nLo, eHi, nHi)
    | _ => acc) (0, 0, 0, 0)

def evalLinCutSubgroup {N : ℕ} (k r : ℕ) (autPvs : List (List ℕ))
    (rootPairs : List (List (FVert N) × List (FVert N))) (dflt : FVert N)
    (sg : LinCutSubgroup) : List (ℕ × ℕ) :=
  let init : List (ℕ × ℕ) := sg.qItems.map (fun _ => (0, 0))
  rootPairs.foldl (fun acc (Φ₀, rem) =>
    (chooseL r rem).foldl (fun acc2 A =>
      if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then
        acc2
      else
        let abMask := vertMask A
        let rem2 := rem.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)
        match chooseL 2 rem2 with
        | [[u, v]] =>
          autPvs.foldl (fun acc3 pv =>
            let Φ_e := lookupVerts Φ₀ pv dflt
            let ok := if sg.useH then
                findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
              else true
            if ok then
              List.zipWith (fun (tw, tc) qi =>
                (tw + fvCutWeight qi.qTree qi.Dq Φ_e u v, tc + 1)) acc3 sg.qItems
            else acc3) acc2
        | _ => acc2) acc) init

@[inline] def packedMatLookup (qb : PrepQuadBlock) (ia ib : ℕ) : ℕ :=
  if ia ≤ ib then
    (btGet qb.d_log ia qb.mRowBT >>> ((ib - ia) * qb.packW)) % qb.Bpack
  else
    (btGet qb.d_log ib qb.mRowBT >>> ((ia - ib) * qb.packW)) % qb.Bpack

def matLookup (d_root : ℕ) (qb : PrepQuadBlock) (pfs : List (BTree ℕ)) (c₁ c₂ : ℕ) : ℕ :=
  if qb.useMat then
    if qb.foldAut then
      pfs.length * packedMatLookup qb c₁ c₂
    else
      (pfs.map (fun pfBT =>
        packedMatLookup qb (btGet d_root c₁ pfBT) (btGet d_root c₂ pfBT))).sum
  else
    (pfs.map (fun pfBT =>
      let ia := btGet d_root c₁ pfBT
      let ib := btGet d_root c₂ pfBT
      (qb.vecBTs.map (fun (w, vt) => w * rank1TermNat qb.Dv (btGet qb.d_log ia vt) (btGet qb.d_log ib vt))).sum)).sum

def rawMatLookup (qb : PrepQuadBlock) (ia ib : ℕ) : ℕ :=
  if qb.useMat then
    packedMatLookup qb ia ib
  else
    (qb.vecBTs.map (fun (w, vt) => w * rank1TermNat qb.Dv (btGet qb.d_log ia vt) (btGet qb.d_log ib vt))).sum

def abDisjCand (a b : ℕ × ℕ) : Bool := (a.2 &&& b.2) == 0

def evalRootQuadCands {N : ℕ} (r dim : ℕ) (idxTree : BTree ℕ)
    (Φ₀ rem : List (FVert N)) : List (ℕ × ℕ) :=
  (chooseL r rem).filterMap (fun A =>
    let idx := btVal (extStepAux Φ₀ [] A idxTree)
    if idx < dim then some (idx, vertMask A) else none)

def evalSosSums (rs : PrepRootSpec) (qb : PrepQuadBlock)
    (rootCands : List (List (ℕ × ℕ))) : ℕ × ℕ :=
  if qb.useMat && qb.foldAut then
    rootCands.foldl (fun (accS, accP) cands =>
      let (s, p) := foldSymNat2 abDisjCand (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1) (fun _ _ => 1) cands
      (accS + rs.nAuts * s, accP + p)) (0, 0)
  else
    rootCands.foldl (fun (accS, accP) cands =>
      let (s, p) := foldSymNat2 abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) (fun _ _ => 1) cands
      (accS + s, accP + p)) (0, 0)

def countMaskDisj (abMask : ℕ) (remEdges : List ℕ) : ℕ :=
  remEdges.foldl (fun acc em => if (abMask &&& em) == 0 then acc + 1 else acc) 0

def evalSqEdgeSums (rs : PrepRootSpec) (qb : PrepQuadBlock)
    (rootData : List (List (ℕ × ℕ) × List ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  if qb.useMat && qb.foldAut then
    rootData.foldl (fun (accM, accP, accME, accE) (cands, remEdges) =>
      let (m, p, me, e) := foldSymNatPairProd abDisjCand
        (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1)
        (fun c₁ c₂ => countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands
      (accM + rs.nAuts * m, accP + p, accME + rs.nAuts * me, accE + e)) (0, 0, 0, 0)
  else
    rootData.foldl (fun (accM, accP, accME, accE) (cands, remEdges) =>
      let (m, p, me, e) := foldSymNatPairProd abDisjCand
        (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1)
        (fun c₁ c₂ => countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands
      (accM + m, accP + p, accME + me, accE + e)) (0, 0, 0, 0)

def sumCutMaskDisj {N : ℕ} (qTree : BTree ℕ) (Dq : ℕ) (Φ₀ : List (FVert N)) (abMask : ℕ)
    (remCE : List (ℕ × FVert N × FVert N)) : ℕ :=
  remCE.foldl (fun acc (em, u, v) =>
    if (abMask &&& em) == 0 then acc + fvCutWeight qTree Dq Φ₀ u v else acc) 0

def evalSqCutSums {N : ℕ} (rs : PrepRootSpec) (qInv : Bool) (Dq : ℕ) (qTree : BTree ℕ)
    (qb : PrepQuadBlock) (dflt : FVert N)
    (rootData : List (List (FVert N) × List (ℕ × ℕ) × List (ℕ × FVert N × FVert N))) :
    ℕ × ℕ × ℕ × ℕ :=
  if qInv then
    if qb.useMat && qb.foldAut then
      rootData.foldl (fun (accM, accP, accMW, accW) (Φ₀, cands, remCE) =>
        let (m, p, mw, w) := foldSymNatPairProd abDisjCand
          (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1)
          (fun c₁ c₂ => sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands
        (accM + rs.nAuts * m, accP + p, accMW + rs.nAuts * mw, accW + w)) (0, 0, 0, 0)
    else
      rootData.foldl (fun (accM, accP, accMW, accW) (Φ₀, cands, remCE) =>
        let (m, p, mw, w) := foldSymNatPairProd abDisjCand
          (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1)
          (fun c₁ c₂ => sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands
        (accM + m, accP + p, accMW + mw, accW + w)) (0, 0, 0, 0)
  else
    rootData.foldl (fun (accM, accP, accMW, accW) (Φ₀, cands, remCE) =>
      rs.autPairs.foldl (fun (aM, aP, aMW, aW) (pv, pfBT) =>
        let Φ_e := lookupVerts Φ₀ pv dflt
        let (m, p, mw, w) := foldSymNatPairProd abDisjCand
          (fun c₁ c₂ => rawMatLookup qb (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT))
          (fun c₁ c₂ => sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) remCE) cands
        (aM + m, aP + p, aMW + mw, aW + w)) (accM, accP, accMW, accW)) (0, 0, 0, 0)

inductive PrepItem where
  | linEdgeZero (isLo : Bool) (wNum wDen : ℕ)
  | linEdgePair (m dLo dHi : ℕ) (tree : SigBST (ℕ × ℕ))
  | linCut (k r cσ : ℕ) (σ_edges : ℕ) (σ_degs σ_degs_sorted : List ℕ) (σ_sig6 : List (ℕ × ℕ × ℕ))
      (autPvs : List (List ℕ)) (subgroups : List LinCutSubgroup)
  | sos (rs : PrepRootSpec) (qb : PrepQuadBlock)
  | sqEdge (rs : PrepRootSpec) (blocks : List (Bool × PrepQuadBlock))
  | sqCut (rs : PrepRootSpec) (blocks : List (Bool × ℕ × BTree ℕ × PrepQuadBlock))

def prepItem : CertItem → PrepItem
  | .linEdgeZero isLo wNum wDen => .linEdgeZero isLo wNum wDen
  | .linEdgePair m dLo dHi tree => .linEdgePair m dLo dHi tree
  | .linCut g => .linCut g.k g.r g.cσ g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6
      (g.autPvSteps.map Prod.fst) g.subgroups
  | .sos rs qb => .sos (prepRootSpec rs) (prepQuadBlock qb)
  | .sqEdge rs blocks => .sqEdge (prepRootSpec rs) (blocks.map fun b => (b.isLo, prepQuadBlock b.qb))
  | .sqCut rs blocks => .sqCut (prepRootSpec rs)
      (blocks.map fun b => (b.qInv, b.Dq, b.qTree, prepQuadBlock b.qb))

def certItemDens (N rho_lo_den rho_hi_den t_den : ℕ) : CertItem → List ℕ
  | .linEdgeZero isLo _ wDen => [wDen * (if isLo then rho_lo_den else rho_hi_den) * N * (N - 1)]
  | .linEdgePair _ dLo dHi _ => [dLo * rho_lo_den * N * (N - 1), dHi * rho_hi_den * N * (N - 1)]
  | .linCut g => g.subgroups.flatMap fun sg =>
      sg.qItems.map fun qi => N.factorial * qi.Dq * qi.Dq * t_den * qi.wDen
  | .sos rs qb => [N.descFactorial (rs.k + 2 * rs.r) * qb.Dv * qb.Dv * qb.wDen]
  | .sqEdge rs blocks => blocks.map fun b =>
      N.descFactorial (rs.k + 2 * rs.r + 2) * (if b.isLo then rho_lo_den else rho_hi_den) *
        b.qb.Dv * b.qb.Dv * b.qb.wDen
  | .sqCut rs blocks => blocks.map fun b =>
      N.descFactorial (rs.k + 2 * rs.r + 2) * b.Dq * b.Dq * t_den * b.qb.Dv * b.qb.Dv * b.qb.wDen

structure PrepCert where
  N : ℕ
  rho_lo_num : ℕ
  rho_lo_den : ℕ
  rho_hi_num : ℕ
  rho_hi_den : ℕ
  t_num : ℕ
  t_den : ℕ
  items : List PrepItem
  itemDens : List ℕ
  D_common : ℕ
  itemMults : List ℕ

def prepCert (rc : RawCert) : PrepCert :=
  let dens := rc.items.flatMap (certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den)
  let D_common := dens.foldl Nat.lcm 1
  let itemMults := dens.map (fun d => D_common / d)
  ⟨rc.N, rc.rho_lo_num, rc.rho_lo_den, rc.rho_hi_num, rc.rho_hi_den, rc.t_num, rc.t_den,
    rc.items.map prepItem, dens, D_common, itemMults⟩

def evalPrepItem (pc : PrepCert) (verts : List (FVert pc.N)) (edges : ℕ) (dflt : FVert pc.N) :
    PrepItem → List ℤ
  | .linEdgeZero isLo wNum _ =>
    if isLo then
      [(wNum : ℤ) * ((2 * pc.rho_lo_den * edges : ℤ) - (pc.rho_lo_num * pc.N * (pc.N - 1) : ℤ))]
    else
      [(wNum : ℤ) * ((pc.rho_hi_num * pc.N * (pc.N - 1) : ℤ) - (2 * pc.rho_hi_den * edges : ℤ))]
  | .linEdgePair _ _ _ tree =>
    let (eLo, nLo, eHi, nHi) := evalLinEdgePairSums verts tree
    [(2 : ℤ) * ((pc.rho_lo_den * eLo : ℤ) - (pc.rho_lo_num * nLo : ℤ)),
     (2 : ℤ) * ((pc.rho_hi_num * nHi : ℤ) - (pc.rho_hi_den * eHi : ℤ))]
  | .linCut k r cσ σ_edges σ_degs σ_degs_sorted σ_sig6 autPvs subgroups =>
    let σ_adj := codeAdj cσ
    let rootPairs := (chooseL k verts).filterMap fun R =>
      (findRootWitness k σ_adj σ_edges σ_degs σ_degs_sorted σ_sig6 R).map fun Φ₀ =>
        (Φ₀, remVerts Φ₀ verts)
    let rFac : ℤ := (Nat.factorial r : ℤ)
    subgroups.flatMap fun sg =>
      let sums := evalLinCutSubgroup k r autPvs rootPairs dflt sg
      List.zipWith (fun (tw, tc) qi =>
        (qi.wNum : ℤ) * rFac *
          ((pc.t_den * tw : ℤ) - ((2 * qi.Dq * qi.Dq * pc.t_num * tc : ℕ) : ℤ))) sums sg.qItems
  | .sos rs qb =>
    let σ_adj := codeAdj rs.cσ
    let rootCands := (chooseL rs.k verts).filterMap fun R =>
      (findRootWitness rs.k σ_adj rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).map fun Φ₀ =>
        evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)
    let (totSum, totPairs) := evalSosSums rs qb rootCands
    let cMult := rs.autPfBTs.length * qb.cRaw
    [((Nat.factorial rs.r ^ 2 : ℕ) : ℤ) * ((totSum : ℤ) - ((cMult * totPairs : ℕ) : ℤ))]
  | .sqEdge rs blocks =>
    let σ_adj := codeAdj rs.cσ
    let L := pc.N - (rs.k + 2 * rs.r)
    let rootData := (chooseL rs.k verts).filterMap fun R =>
      (findRootWitness rs.k σ_adj rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).map fun Φ₀ =>
        let rem := remVerts Φ₀ verts
        (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem, remEdgesMask rem)
    blocks.map fun (isLo, qb) =>
      let (totM, totPairs, totME, totE) := evalSqEdgeSums rs qb rootData
      let cMult := rs.autPfBTs.length * qb.cRaw
      let dME : ℤ := (totME : ℤ) - ((cMult * totE : ℕ) : ℤ)
      let dM : ℤ := (totM : ℤ) - ((cMult * totPairs : ℕ) : ℤ)
      if isLo then
        ((Nat.factorial rs.r ^ 2 : ℕ) : ℤ) *
          (2 * (pc.rho_lo_den : ℤ) * dME - ((pc.rho_lo_num * L * (L - 1) : ℕ) : ℤ) * dM)
      else
        ((Nat.factorial rs.r ^ 2 : ℕ) : ℤ) *
          (((pc.rho_hi_num * L * (L - 1) : ℕ) : ℤ) * dM - 2 * (pc.rho_hi_den : ℤ) * dME)
  | .sqCut rs blocks =>
    let σ_adj := codeAdj rs.cσ
    let L := pc.N - (rs.k + 2 * rs.r)
    let rootData := (chooseL rs.k verts).filterMap fun R =>
      (findRootWitness rs.k σ_adj rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).map fun Φ₀ =>
        let rem := remVerts Φ₀ verts
        (Φ₀, evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem, remCutEdgeVerts rem)
    blocks.map fun (qInv, Dq, qTree, qb) =>
      let (totM, totPairs, totMW, totW) := evalSqCutSums rs qInv Dq qTree qb dflt rootData
      let cMult := if qInv then rs.autPfBTs.length * qb.cRaw else qb.cRaw
      let dMW : ℤ := (totMW : ℤ) - ((cMult * totW : ℕ) : ℤ)
      let dM : ℤ := (totM : ℤ) - ((cMult * totPairs : ℕ) : ℤ)
      ((Nat.factorial rs.r ^ 2 : ℕ) : ℤ) *
        ((pc.t_den : ℤ) * dMW - ((Dq * Dq * pc.t_num * L * (L - 1) : ℕ) : ℤ) * dM)

def evalGraphInt (pc : PrepCert) (c : ℕ) : ℤ :=
  let verts := fverts pc.N (mkCodeBT pc.N c)
  match verts with
  | [] => 0
  | dflt :: _ =>
    let edges := fvEdgeCount verts
    let nums := pc.items.flatMap (evalPrepItem pc verts edges dflt)
    (List.zipWith (fun z (m : ℕ) => z * (m : ℤ)) nums pc.itemMults).sum

structure RootCacheKey where
  k : ℕ
  cσ : ℕ
  σ_edges : ℕ
  σ_degs : List ℕ
  σ_degs_sorted : List ℕ
  σ_sig6 : List (ℕ × ℕ × ℕ)

private def rkBeq (a b : RootCacheKey) : Bool :=
  (a.k == b.k) && (a.cσ == b.cσ) && (a.σ_edges == b.σ_edges) &&
    (a.σ_degs == b.σ_degs) && (a.σ_degs_sorted == b.σ_degs_sorted) && (a.σ_sig6 == b.σ_sig6)

instance : BEq RootCacheKey := ⟨rkBeq⟩

lemma rootCacheKey_eq_of_beq {a b : RootCacheKey} (h : (a == b) = true) : a = b := by
  cases a; cases b
  change rkBeq _ _ = true at h
  unfold rkBeq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

def precomputeChooseK {N : ℕ} (verts : List (FVert N)) (k : ℕ) :
    List (List (FVert N) × ℕ × List ℕ) :=
  (chooseL k verts).map (fun R => (R, fvEdgeCount R, fvSortedDegs R))

def computeRootPairsFromChoose {N : ℕ} (verts : List (FVert N))
    (candsK : List (List (FVert N) × ℕ × List ℕ))
    (rk : RootCacheKey) : List (List (FVert N) × List (FVert N)) :=
  let σ_adj := codeAdj rk.cσ
  candsK.filterMap fun (R, ec, sd) =>
    if rk.k == 0 then some ([], remVerts [] verts)
    else if ec != rk.σ_edges then none
    else if sd != rk.σ_degs_sorted then none
    else if (rk.k == 6) && (fvSumSig R != rk.σ_sig6) then none
    else
      (dfsRootStep σ_adj rk.σ_degs (R.map (fun u => (u, fvDeg R u))) rk.k 0 [] []).map fun Φ₀ =>
        (Φ₀, remVerts Φ₀ verts)

def assocFindNat {V : Type*} (k : ℕ) : List (ℕ × V) → Option V
  | [] => none
  | (k', v) :: rest => if k == k' then some v else assocFindNat k rest

def assocFindRK {V : Type*} (k : RootCacheKey) : List (RootCacheKey × V) → Option V
  | [] => none
  | (k', v) :: rest => if k == k' then some v else assocFindRK k rest

def getChooseK {N : ℕ} (verts : List (FVert N)) (k : ℕ)
    (cCache : List (ℕ × List (List (FVert N) × ℕ × List ℕ))) :
    List (List (FVert N) × ℕ × List ℕ) × List (ℕ × List (List (FVert N) × ℕ × List ℕ)) :=
  match assocFindNat k cCache with
  | some v => (v, cCache)
  | none =>
    let v := precomputeChooseK verts k
    (v, (k, v) :: cCache)

def getRootPairs {N : ℕ} (verts : List (FVert N)) (rk : RootCacheKey)
    (cCache : List (ℕ × List (List (FVert N) × ℕ × List ℕ)))
    (rCache : List (RootCacheKey × List (List (FVert N) × List (FVert N)))) :
    List (List (FVert N) × List (FVert N)) ×
      List (ℕ × List (List (FVert N) × ℕ × List ℕ)) ×
      List (RootCacheKey × List (List (FVert N) × List (FVert N))) :=
  match assocFindRK rk rCache with
  | some rps => (rps, cCache, rCache)
  | none =>
    let (ck, cCache') := getChooseK verts rk.k cCache
    let rps := computeRootPairsFromChoose verts ck rk
    (rps, cCache', (rk, rps) :: rCache)

def evalPrepItemWithRoots (pc : PrepCert) (verts : List (FVert pc.N)) (edges : ℕ) (dflt : FVert pc.N)
    (cCache : List (ℕ × List (List (FVert pc.N) × ℕ × List ℕ)))
    (rCache : List (RootCacheKey × List (List (FVert pc.N) × List (FVert pc.N)))) :
    PrepItem →
      List ℤ ×
      List (ℕ × List (List (FVert pc.N) × ℕ × List ℕ)) ×
      List (RootCacheKey × List (List (FVert pc.N) × List (FVert pc.N)))
  | .linCut k r cσ σ_edges σ_degs σ_degs_sorted σ_sig6 autPvs subgroups =>
    let rk : RootCacheKey := ⟨k, cσ, σ_edges, σ_degs, σ_degs_sorted, σ_sig6⟩
    let (rootPairs, cCache', rCache') := getRootPairs verts rk cCache rCache
    let rFac : ℤ := (Nat.factorial r : ℤ)
    let res := subgroups.flatMap fun sg =>
      let sums := evalLinCutSubgroup k r autPvs rootPairs dflt sg
      List.zipWith (fun (tw, tc) qi =>
        (qi.wNum : ℤ) * rFac *
          ((pc.t_den * tw : ℤ) - ((2 * qi.Dq * qi.Dq * pc.t_num * tc : ℕ) : ℤ))) sums sg.qItems
    (res, cCache', rCache')
  | .sos rs qb =>
    let rk : RootCacheKey := ⟨rs.k, rs.cσ, rs.σ_edges, rs.σ_degs, rs.σ_degs_sorted, rs.σ_sig6⟩
    let (rootPairs, cCache', rCache') := getRootPairs verts rk cCache rCache
    let rootCands := rootPairs.map fun (Φ₀, rem) => evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem
    let (totSum, totPairs) := evalSosSums rs qb rootCands
    let cMult := rs.autPfBTs.length * qb.cRaw
    let res := [((Nat.factorial rs.r ^ 2 : ℕ) : ℤ) * ((totSum : ℤ) - ((cMult * totPairs : ℕ) : ℤ))]
    (res, cCache', rCache')
  | .sqEdge rs blocks =>
    let rk : RootCacheKey := ⟨rs.k, rs.cσ, rs.σ_edges, rs.σ_degs, rs.σ_degs_sorted, rs.σ_sig6⟩
    let (rootPairs, cCache', rCache') := getRootPairs verts rk cCache rCache
    let L := pc.N - (rs.k + 2 * rs.r)
    let rootData := rootPairs.map fun (Φ₀, rem) =>
      (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem, remEdgesMask rem)
    let res := blocks.map fun (isLo, qb) =>
      let (totM, totPairs, totME, totE) := evalSqEdgeSums rs qb rootData
      let cMult := rs.autPfBTs.length * qb.cRaw
      let dME : ℤ := (totME : ℤ) - ((cMult * totE : ℕ) : ℤ)
      let dM : ℤ := (totM : ℤ) - ((cMult * totPairs : ℕ) : ℤ)
      if isLo then
        ((Nat.factorial rs.r ^ 2 : ℕ) : ℤ) *
          (2 * (pc.rho_lo_den : ℤ) * dME - ((pc.rho_lo_num * L * (L - 1) : ℕ) : ℤ) * dM)
      else
        ((Nat.factorial rs.r ^ 2 : ℕ) : ℤ) *
          (((pc.rho_hi_num * L * (L - 1) : ℕ) : ℤ) * dM - 2 * (pc.rho_hi_den : ℤ) * dME)
    (res, cCache', rCache')
  | .sqCut rs blocks =>
    let rk : RootCacheKey := ⟨rs.k, rs.cσ, rs.σ_edges, rs.σ_degs, rs.σ_degs_sorted, rs.σ_sig6⟩
    let (rootPairs, cCache', rCache') := getRootPairs verts rk cCache rCache
    let L := pc.N - (rs.k + 2 * rs.r)
    let rootData := rootPairs.map fun (Φ₀, rem) =>
      (Φ₀, evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem, remCutEdgeVerts rem)
    let res := blocks.map fun (qInv, Dq, qTree, qb) =>
      let (totM, totPairs, totMW, totW) := evalSqCutSums rs qInv Dq qTree qb dflt rootData
      let cMult := if qInv then rs.autPfBTs.length * qb.cRaw else qb.cRaw
      let dMW : ℤ := (totMW : ℤ) - ((cMult * totW : ℕ) : ℤ)
      let dM : ℤ := (totM : ℤ) - ((cMult * totPairs : ℕ) : ℤ)
      ((Nat.factorial rs.r ^ 2 : ℕ) : ℤ) *
        ((pc.t_den : ℤ) * dMW - ((Dq * Dq * pc.t_num * L * (L - 1) : ℕ) : ℤ) * dM)
    (res, cCache', rCache')
  | it => (evalPrepItem pc verts edges dflt it, cCache, rCache)

def evalPrepItemsCached (pc : PrepCert) (verts : List (FVert pc.N)) (edges : ℕ) (dflt : FVert pc.N)
    (cCache : List (ℕ × List (List (FVert pc.N) × ℕ × List ℕ)))
    (rCache : List (RootCacheKey × List (List (FVert pc.N) × List (FVert pc.N)))) :
    List PrepItem → List ℤ
  | [] => []
  | it :: rest =>
    let (zs, cCache', rCache') := evalPrepItemWithRoots pc verts edges dflt cCache rCache it
    zs ++ evalPrepItemsCached pc verts edges dflt cCache' rCache' rest

def evalGraphIntFast (pc : PrepCert) (c : ℕ) : ℤ :=
  let verts := fverts pc.N (mkCodeBT pc.N c)
  match verts with
  | [] => 0
  | dflt :: _ =>
    let edges := fvEdgeCount verts
    let nums := evalPrepItemsCached pc verts edges dflt [] [] pc.items
    (List.zipWith (fun z (m : ℕ) => z * (m : ℤ)) nums pc.itemMults).sum

def evalCertCodes (rc : RawCert) (margin : ℕ) (codes : List ℕ) : Bool :=
  let pc := prepCert rc
  codes.all (fun c => evalGraphIntFast pc c + (margin : ℤ) ≤ 0)

def certItemErrCoeff (N : ℕ) : CertItem → ℚ
  | .linEdgeZero _ wNum wDen => ((wNum : ℚ) / wDen) * (4 * (N : ℚ))
  | .linEdgePair _ dLo dHi tree =>
    ((maxBSTFirst tree : ℚ) / dLo + (maxBSTSecond tree : ℚ) / dHi) * (4 * (N : ℚ))
  | .linCut g =>
    (g.subgroups.map fun sg =>
      (sg.qItems.map fun qi => ((qi.wNum : ℚ) / qi.wDen) * (24 * (N : ℚ) ^ 2)).sum).sum
  | .sos _ qb =>
    ((qbWeightsSum qb : ℚ) / qb.wDen) * (20 * (N : ℚ) ^ 2)
  | .sqEdge _ blocks =>
    (blocks.map fun b =>
      ((qbWeightsSum b.qb : ℚ) / b.qb.wDen) * (44 * (N : ℚ) ^ 2)).sum
  | .sqCut _ blocks =>
    (blocks.map fun b =>
      ((qbWeightsSum b.qb : ℚ) / b.qb.wDen) * (44 * (N : ℚ) ^ 2)).sum

def certErrCoeff (rc : RawCert) : ℚ :=
  (rc.items.map (certItemErrCoeff rc.N)).sum

def certCommonDen (rc : RawCert) : ℕ :=
  (rc.items.flatMap (certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den)).foldl Nat.lcm 1

def certMarginOk (rc : RawCert) (margin minRem : ℕ) : Bool :=
  decide (certErrCoeff rc * (certCommonDen rc : ℚ) < (margin : ℚ) * (minRem : ℚ))

end UnifiedCertEval

section UnifiedCertSoundness

private lemma foldl_lcm_pos (xs : List ℕ) (init : ℕ) (hinit : 0 < init) (hxs : ∀ x ∈ xs, 0 < x) :
    0 < xs.foldl Nat.lcm init := by
  induction xs generalizing init with
  | nil => simpa using hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.lcm_pos hinit (hxs x List.mem_cons_self)) fun y hy =>
      hxs y (List.mem_cons_of_mem _ hy)

private lemma foldl_lcm_dvd_init (xs : List ℕ) (init : ℕ) :
    init ∣ xs.foldl Nat.lcm init := by
  induction xs generalizing init with
  | nil => exact dvd_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact dvd_trans (Nat.dvd_lcm_left init x) (ih _)

private lemma foldl_lcm_dvd_mem (xs : List ℕ) (init : ℕ) {d : ℕ} (hd : d ∈ xs) :
    d ∣ xs.foldl Nat.lcm init := by
  induction xs generalizing init with
  | nil => simp at hd
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact dvd_trans (Nat.dvd_lcm_right init d) (foldl_lcm_dvd_init xs _)
    · exact ih _ hmem

private lemma zipWith_mul_div_sum (nums : List ℤ) (dens : List ℕ) (D : ℕ)
    (hlen : nums.length = dens.length) (hD_pos : 0 < D) (hdens_pos : ∀ d ∈ dens, 0 < d)
    (hdvd : ∀ d ∈ dens, d ∣ D) :
    ((List.zipWith (fun z (m : ℕ) => z * (m : ℤ)) nums (dens.map (fun d => D / d))).sum : ℚ) / (D : ℚ) =
      (List.zipWith (fun (z : ℤ) (d : ℕ) => (z : ℚ) / (d : ℚ)) nums dens).sum := by
  induction nums generalizing dens with
  | nil =>
    cases dens with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons z zs ih =>
    cases dens with
    | nil => simp at hlen
    | cons d ds =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hih := ih ds hlen (fun x hx => hdens_pos x (List.mem_cons_of_mem _ hx))
        (fun x hx => hdvd x (List.mem_cons_of_mem _ hx))
      change ((z * ((D / d : ℕ) : ℤ) + (List.zipWith (fun z (m : ℕ) => z * (m : ℤ)) zs (ds.map (fun d => D / d))).sum : ℤ) : ℚ) / (D : ℚ) =
        (z : ℚ) / (d : ℚ) + (List.zipWith (fun (z : ℤ) (d : ℕ) => (z : ℚ) / (d : ℚ)) zs ds).sum
      rw [Int.cast_add, add_div, hih]
      congr 1
      have hd_pos : (0 : ℚ) < d := by exact_mod_cast hdens_pos d List.mem_cons_self
      have hD_pos_q : (0 : ℚ) < D := by exact_mod_cast hD_pos
      have hdvd_d : d ∣ D := hdvd d List.mem_cons_self
      have hmul : (D / d : ℕ) * d = D := Nat.div_mul_cancel hdvd_d
      have hmul_q : ((D / d : ℕ) : ℚ) * (d : ℚ) = (D : ℚ) := by exact_mod_cast hmul
      rw [Int.cast_mul, Int.cast_natCast, div_eq_div_iff hD_pos_q.ne' hd_pos.ne']
      linear_combination (z : ℚ) * hmul_q

private lemma vertMask_self_and_ne_zero {N : ℕ} (A : List (FVert N)) (hA_pos : 0 < A.length) :
    (vertMask A &&& vertMask A == 0) = false := by
  cases A with
  | nil => simp at hA_pos
  | cons x xs =>
    apply Bool.eq_false_iff.mpr
    intro heq
    have heq0 : vertMask (x :: xs) &&& vertMask (x :: xs) = 0 := by simpa using heq
    rw [Nat.and_self] at heq0
    have hbit := congrArg (fun n => n.testBit x.idx.1) heq0
    have ht : (vertMask (x :: xs)).testBit x.idx.1 = true :=
      (vertMask_testBit (x :: xs) x.idx.1).mpr ⟨x, List.mem_cons_self, rfl⟩
    rw [ht] at hbit
    simp at hbit

private lemma fvAdj_eq_decide_codeGraph {N c : ℕ} (hN : N ≤ 16) {u v : FVert N}
    (hu : u ∈ fverts N (mkCodeBT N c)) (hv : v ∈ fverts N (mkCodeBT N c)) :
    fvAdj u v = decide ((codeGraph N c).Adj u.idx v.idx) :=
  fverts_codeGraph_adj hN u hu v hv

private lemma filterMap_if_eq_map {α β : Type*} (xs : List α) (p : α → Bool) (f : α → β)
    (hp : ∀ x ∈ xs, p x = true) :
    xs.filterMap (fun x => if p x then some (f x) else none) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.map_cons, hp x List.mem_cons_self, ↓reduceIte]
    rw [ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))]

private lemma foldl_add_fn_eq_sum {α : Type*} (f : α → ℕ) (xs : List α) :
    xs.foldl (fun acc x => acc + f x) 0 = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add, List.map_cons, List.sum_cons, foldl_add_init', ih]

private lemma foldl_if_fn_eq_sum {α : Type*} (p : α → Bool) (f : α → ℕ) (xs : List α) :
    xs.foldl (fun acc x => if p x then acc + f x else acc) 0 =
      (xs.map (fun x => if p x then f x else 0)).sum := by
  have hfn : (fun acc x => if p x then acc + f x else acc) =
      (fun acc x => acc + if p x then f x else 0) := by
    ext acc x; split_ifs <;> omega
  rw [hfn, foldl_add_fn_eq_sum]

private lemma fvDeg_perm {N : ℕ} {R₁ R₂ : List (FVert N)} (h : R₁.Perm R₂) (u : FVert N) :
    fvDeg R₁ u = fvDeg R₂ u := by
  unfold fvDeg
  rw [foldl_if_fn_eq_sum, foldl_if_fn_eq_sum]
  exact (h.map _).sum_eq

private lemma fvCommon_perm {N : ℕ} {R₁ R₂ : List (FVert N)} (h : R₁.Perm R₂) (u w : FVert N) :
    fvCommon R₁ u w = fvCommon R₂ u w := by
  unfold fvCommon
  rw [foldl_if_fn_eq_sum, foldl_if_fn_eq_sum]
  exact (h.map _).sum_eq

private lemma fvVertSig_perm {N : ℕ} {R₁ R₂ : List (FVert N)} (h : R₁.Perm R₂) (u : FVert N) :
    fvVertSig R₁ u = fvVertSig R₂ u := by
  unfold fvVertSig
  refine Prod.ext (fvDeg_perm h u) (Prod.ext ?_ ?_)
  · dsimp only
    rw [foldl_if_fn_eq_sum]
    conv_rhs => rw [foldl_if_fn_eq_sum]
    have hcongr : R₁.map (fun v => if fvAdj u v = true then 10 ^ fvDeg R₁ v else 0) =
        R₁.map (fun v => if fvAdj u v = true then 10 ^ fvDeg R₂ v else 0) :=
      List.map_congr_left fun v _ => by rw [fvDeg_perm h v]
    have h1 := (h.map (fun v => if fvAdj u v = true then 10 ^ fvDeg R₂ v else 0)).sum_eq
    exact (congrArg List.sum hcongr).trans h1
  · dsimp only
    rw [foldl_if_fn_eq_sum]
    conv_rhs => rw [foldl_if_fn_eq_sum]
    have hcongr : R₁.map (fun w => if ((u.idx != w.idx) && !(fvAdj u w)) = true then (fvCommon R₁ u w) ^ 3 else 0) =
        R₁.map (fun w => if ((u.idx != w.idx) && !(fvAdj u w)) = true then (fvCommon R₂ u w) ^ 3 else 0) :=
      List.map_congr_left fun w _ => by rw [fvCommon_perm h u w]
    have h1 := (h.map (fun w => if ((u.idx != w.idx) && !(fvAdj u w)) = true then (fvCommon R₂ u w) ^ 3 else 0)).sum_eq
    exact (congrArg List.sum hcongr).trans h1

private lemma fvSumSig_perm {N : ℕ} {R₁ R₂ : List (FVert N)} (h : R₁.Perm R₂) :
    fvSumSig R₁ = fvSumSig R₂ := by
  letI := leSig_total
  letI := leSig_trans
  unfold fvSumSig
  refine insertionSort_eq_of_perm leSig leSig_antisymm ?_
  have hcongr : R₁.map (fvVertSig R₁) = R₁.map (fvVertSig R₂) :=
    List.map_congr_left fun u _ => fvVertSig_perm h u
  rw [hcongr]
  exact h.map _

private lemma fvSortedDegs_perm {N : ℕ} {R₁ R₂ : List (FVert N)} (h : R₁.Perm R₂) :
    fvSortedDegs R₁ = fvSortedDegs R₂ := by
  unfold fvSortedDegs
  refine insertionSort_eq_of_perm (· ≤ ·) (fun _ _ h1 h2 => le_antisymm h1 h2) ?_
  have hcongr : R₁.map (fvDeg R₁) = R₁.map (fvDeg R₂) :=
    List.map_congr_left fun u _ => fvDeg_perm h u
  rw [hcongr]
  exact h.map _

private lemma two_mul_fvEdgeCount_eq {N : ℕ} (R : List (FVert N))
    (h_irrefl : ∀ u ∈ R, fvAdj u u = false)
    (h_symm : ∀ u ∈ R, ∀ v ∈ R, fvAdj u v = fvAdj v u) :
    2 * fvEdgeCount R = (R.map (fvDeg R)).sum := by
  induction R with
  | nil => simp [fvEdgeCount]
  | cons x xs ih =>
    simp only [fvEdgeCount, List.map_cons, List.sum_cons]
    have hdx : fvDeg (x :: xs) x = xs.foldl (fun acc y => if fvAdj x y then acc + 1 else acc) 0 := by
      unfold fvDeg
      simp only [List.foldl_cons, h_irrefl x List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    have hdy_sum : (xs.map (fvDeg (x :: xs))).sum =
        (xs.map (fun y => if fvAdj x y then 1 else 0)).sum + (xs.map (fvDeg xs)).sum := by
      have hpt : ∀ y ∈ xs, fvDeg (x :: xs) y = (if fvAdj x y then 1 else 0) + fvDeg xs y := by
        intro y hy
        unfold fvDeg
        rw [List.foldl_cons, h_symm y (List.mem_cons_of_mem _ hy) x List.mem_cons_self,
          foldl_if_init', foldl_if_fn_eq_sum]
      rw [List.map_congr_left hpt, list_sum_add_fn]
    have hxs_deg := ih (fun u hu => h_irrefl u (List.mem_cons_of_mem _ hu))
      (fun u hu v hv => h_symm u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
    rw [hdx, hdy_sum, foldl_if_fn_eq_sum]
    have h1 : (xs.map (fun y => if fvAdj x y then 1 else 0)).sum =
        (xs.map (fun y => if fvAdj x y = true then 1 else 0)).sum := by rfl
    omega

private lemma fvEdgeCount_perm {N : ℕ} {R₁ R₂ : List (FVert N)} (h : R₁.Perm R₂)
    (h_irrefl : ∀ u ∈ R₁, fvAdj u u = false)
    (h_symm : ∀ u ∈ R₁, ∀ v ∈ R₁, fvAdj u v = fvAdj v u) :
    fvEdgeCount R₁ = fvEdgeCount R₂ := by
  have h1 := two_mul_fvEdgeCount_eq R₁ h_irrefl h_symm
  have h2 := two_mul_fvEdgeCount_eq R₂ (fun u hu => h_irrefl u (h.mem_iff.mpr hu))
    (fun u hu v hv => h_symm u (h.mem_iff.mpr hu) v (h.mem_iff.mpr hv))
  have hsum : (R₁.map (fvDeg R₁)).sum = (R₂.map (fvDeg R₂)).sum := by
    rw [List.map_congr_left (fun u _ => fvDeg_perm h u)]
    exact (h.map (fvDeg R₂)).sum_eq
  omega

private lemma fvSumSig_perm_eq_simpleSumSig {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (verts R₁ R₂ : List (FVert N))
    (hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx))
    (hperm : R₁.Perm R₂) (hR₁_sub : ∀ x ∈ R₁, x ∈ verts)
    (hR₂_len : R₂.length = m) (Φ : Fin m ↪ Fin N)
    (hΦ_idx : ∀ i : Fin m, Φ i = (R₂[i.1]'(by omega)).idx) :
    fvSumSig R₁ = simpleSumSig m (G.comap Φ) := by
  rw [fvSumSig_perm hperm]
  exact fvSumSig_eq_simpleSumSig G Φ R₂ hR₂_len (fun i => (hΦ_idx i).symm)
    (fun u hu v hv => hverts_adj u (hR₁_sub u (hperm.mem_iff.mpr hu)) v (hR₁_sub v (hperm.mem_iff.mpr hv)))

open Classical in
private lemma remWoPair_perm_of_compl2 {N : ℕ} {u v : FVert N} {verts A : List (FVert N)}
    (hnd : verts.Nodup) (hnd_idx : (verts.map FVert.idx).Nodup)
    (hu : u ∈ verts) (hv : v ∈ verts) (hA : A ∈ chooseL (N - 2) verts)
    (hset : A.toFinset = verts.toFinset \ ([u, v] : List (FVert N)).toFinset) :
    (remWoPair u v verts).Perm A := by
  have hnd1 : (remWoPair u v verts).Nodup := remWoPair_nodup u v verts hnd
  have hnd2 := mem_chooseL_nodup hnd hA
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).2 fun z => ?_
  rw [← List.mem_toFinset, remWoPair_toFinset u v verts hnd_idx hu hv, ← hset, List.mem_toFinset]

private lemma chooseL_two_filter {α : Type*} (xs : List α) (p : α → Bool) :
    chooseL 2 (xs.filter p) = (chooseL 2 xs).filter (fun P => P.all p) := by
  induction xs with
  | nil => simp [chooseL]
  | cons x xs ih =>
    simp only [List.filter_cons, chooseL_two_cons, List.filter_append]
    by_cases hx : p x = true
    · simp only [hx, ↓reduceIte, chooseL_two_cons]
      congr 1
      clear ih
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.filter_cons, List.map_cons]
        by_cases hy : p y = true <;> simp [hx, hy, ihy]
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, ih]
      have hemp : ((xs.map (fun y => [x, y])).filter (fun P => P.all p)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro P hP
        simp only [List.mem_map] at hP
        rcases hP with ⟨y, _, rfl⟩
        simp [hxf]
      rw [hemp, List.nil_append]

private lemma chooseL_two_fvEdgeCount {N : ℕ} (xs : List (FVert N)) :
    ((chooseL 2 xs).map (fun P => match P with | [u, v] => if fvAdj u v then 1 else 0 | _ => 0)).sum =
      fvEdgeCount xs := by
  induction xs with
  | nil => simp [chooseL, fvEdgeCount]
  | cons x xs ih =>
    rw [chooseL_two_cons, List.map_append, List.sum_append, ih]
    simp only [fvEdgeCount, foldl_if_fn_eq_sum, List.map_map, Function.comp_def]

private lemma chooseL_two_filter_sum {α : Type*} (xs : List α) (p : α → Bool) (f : List α → ℕ) :
    ((chooseL 2 (xs.filter p)).map f).sum =
      ((chooseL 2 xs).map (fun P => if P.all p then f P else 0)).sum := by
  rw [chooseL_two_filter]
  generalize chooseL 2 xs = ps
  induction ps with
  | nil => simp
  | cons P ps ih =>
    simp only [List.filter_cons, List.map_cons]
    by_cases hP : P.all p = true <;> simp [hP, ih]

private lemma lookupVerts_length {N : ℕ} (Φ₀ : List (FVert N)) (pv : List ℕ) (dflt : FVert N) :
    (lookupVerts Φ₀ pv dflt).length = pv.length := by
  simp [lookupVerts]

private lemma lookupVerts_getElem {N k : ℕ} (Φ₀ : List (FVert N)) (pv : List ℕ) (dflt : FVert N)
    (e : Fin k ≃ Fin k) (hΦ_len : Φ₀.length = k) (hpv_len : pv.length = k)
    (he : ∀ i : Fin k, pv.getD i.1 0 = (e i).1) (i : Fin k) :
    (lookupVerts Φ₀ pv dflt)[i.1]'(by simp [lookupVerts, hpv_len]) =
      Φ₀[(e i).1]'(by omega) := by
  have hpv_lt : i.1 < pv.length := by omega
  have hei : pv[i.1]'hpv_lt = (e i).1 := by
    have h := he i
    rwa [List.getD_eq_getElem _ _ hpv_lt] at h
  simp only [lookupVerts, List.getElem_map, hei]
  rw [List.getD_eq_getElem _ _ (by omega)]

private lemma lookupVerts_perm {N k : ℕ} (Φ₀ : List (FVert N)) (pv : List ℕ) (dflt : FVert N)
    (e : Fin k ≃ Fin k) (hΦ_len : Φ₀.length = k) (hpv_len : pv.length = k)
    (he : ∀ i : Fin k, pv.getD i.1 0 = (e i).1) :
    (lookupVerts Φ₀ pv dflt).Perm Φ₀ := by
  have h1 : lookupVerts Φ₀ pv dflt = (List.finRange k).map (fun i => Φ₀[(e i).1]'(by omega)) := by
    refine List.ext_getElem (by simp [lookupVerts, hpv_len]) fun idx h1 h2 => ?_
    have hik : idx < k := by simp [lookupVerts, hpv_len] at h1; exact h1
    simp only [List.getElem_map, List.getElem_finRange]
    exact lookupVerts_getElem Φ₀ pv dflt e hΦ_len hpv_len he ⟨idx, hik⟩
  have h2 : Φ₀ = (List.finRange k).map (fun i : Fin k => Φ₀[i.1]'(by omega)) := by
    refine List.ext_getElem (by simp [hΦ_len]) fun idx h1 h2 => ?_
    simp
  rw [h1]
  conv_rhs => rw [h2]
  have hperm_fin : ((List.finRange k).map e).Perm (List.finRange k) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map e.injective)
      (List.nodup_finRange k)).2 fun x => ?_
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨e.symm x, e.apply_symm_apply x⟩⟩
  have hmap := hperm_fin.map (fun i : Fin k => Φ₀[i.1]'(by omega))
  simpa [List.map_map, Function.comp_def] using hmap

lemma autPvStepsValid_to_equiv {k cσ : ℕ}
    (σ_adj : ℕ → ℕ → Bool) (σ_degs : List ℕ)
    (hσ_adj : ∀ i < k, ∀ j < k, σ_adj i j = codeAdj cσ i j)
    (hσ_degs : ∀ i : Fin k, σ_degs.getD i.1 0 = degOf (codeGraph k cσ) i)
    (gens_pv : List (List ℕ)) (autPvSteps : List (List ℕ × Option (ℕ × ℕ)))
    (hvalid : autPvStepsValid k σ_adj σ_degs gens_pv autPvSteps = true) :
    ∃ e_aut : Fin autPvSteps.length ≃ (codeGraph k cσ ≃g codeGraph k cσ),
      ∀ j : Fin autPvSteps.length,
        let pv := (autPvSteps[j.1]).1
        let e := e_aut j
        pv.length = k ∧ ∀ i : Fin k, pv.getD i.1 0 = (e i).1 := by
  have hmap : autPvSteps.map Prod.fst = findAuts k σ_adj σ_degs := by
    unfold autPvStepsValid at hvalid
    simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
    exact hvalid.1.2
  have hnd : (autPvSteps.map Prod.fst).Nodup := by
    rw [hmap]; exact findAuts_nodup k σ_adj σ_degs
  have hstep : ∀ j : Fin autPvSteps.length,
      ∃ (hlen : (autPvSteps[j.1]).1.length = k) (e : codeGraph k cσ ≃g codeGraph k cσ),
        ∀ i : Fin k, (autPvSteps[j.1]).1.getD i.1 0 = (e i).1 := by
    intro j
    have hmem : (autPvSteps[j.1]).1 ∈ findAuts k σ_adj σ_degs := by
      rw [← hmap, List.mem_map]
      exact ⟨autPvSteps[j.1], List.getElem_mem _, rfl⟩
    obtain ⟨hp_len, _, _, e, he_eq⟩ := findAuts_sound σ_adj σ_degs hσ_adj hmem
    refine ⟨hp_len, e, fun i => ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (he_eq i).symm
  let f : Fin autPvSteps.length → (codeGraph k cσ ≃g codeGraph k cσ) :=
    fun j => (hstep j).choose_spec.choose
  have hf_spec : ∀ j : Fin autPvSteps.length,
      (autPvSteps[j.1]).1.length = k ∧
      ∀ i : Fin k, (autPvSteps[j.1]).1.getD i.1 0 = ((f j) i).1 := fun j =>
    ⟨(hstep j).choose, (hstep j).choose_spec.choose_spec⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ heq => by
    have hpv_eq : (autPvSteps[j₁.1]).1 = (autPvSteps[j₂.1]).1 := by
      refine List.ext_getElem (by rw [(hf_spec j₁).1, (hf_spec j₂).1]) fun i hi1 hi2 => ?_
      have hik : i < k := by rw [(hf_spec j₁).1] at hi1; exact hi1
      have h1 := (hf_spec j₁).2 ⟨i, hik⟩
      have h2 := (hf_spec j₂).2 ⟨i, hik⟩
      rw [heq] at h1
      rw [List.getD_eq_getElem _ _ hi1] at h1
      rw [List.getD_eq_getElem _ _ hi2] at h2
      exact h1.trans h2.symm
    have hidx_eq := hnd.getElem_inj_iff.mp (by
      have hm1 : (autPvSteps.map Prod.fst)[j₁.1]'(by simp) = (autPvSteps[j₁.1]).1 := by simp
      have hm2 : (autPvSteps.map Prod.fst)[j₂.1]'(by simp) = (autPvSteps[j₂.1]).1 := by simp
      exact hm1.trans (hpv_eq.trans hm2.symm))
    exact Fin.ext hidx_eq
  have hf_surj : Function.Surjective f := fun e => by
    have hmem := findAuts_complete σ_adj σ_degs hσ_adj hσ_degs e
    rw [← hmap, List.mem_map] at hmem
    rcases hmem with ⟨row, hrow_mem, hrow_eq⟩
    obtain ⟨idx, hidx, hidx_get⟩ := List.getElem_of_mem hrow_mem
    refine ⟨⟨idx, hidx⟩, ?_⟩
    ext i
    have h1 : (autPvSteps[idx]).1.getD i.1 0 = ((f ⟨idx, hidx⟩) i).1 := (hf_spec ⟨idx, hidx⟩).2 i
    have h2 : row.1.getD i.1 0 = (e i).1 := by
      have := congrArg (fun l : List ℕ => l.getD i.1 0) hrow_eq
      simpa [List.getD, i.isLt] using this
    rw [← hidx_get] at h2
    exact h1.symm.trans h2
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_spec⟩

noncomputable def quadBlockVFun (rs : RootSpec) (qb : QuadBlock) (x : ℕ × List ℕ) (c : ℕ) : ℚ :=
  (((x.2.getD (rs.idxTree.get (c / 2 ^ (rs.k * (rs.k - 1) / 2))) 0 : ℕ) : ℤ) - (qb.Dv : ℤ)) / (qb.Dv : ℚ)

noncomputable def quadBlockMat (rs : RootSpec) (qb : QuadBlock) (a b : ℕ) : ℚ :=
  ((qbVecs qb).map (fun x => ((x.1 : ℚ) / (qb.wDen : ℚ)) * (quadBlockVFun rs qb x a * quadBlockVFun rs qb x b))).sum

noncomputable def qTreePatFn (k Dq : ℕ) (qTree : BTree ℕ) (p : ℕ) : ℚ :=
  if p < 2 ^ k then (((BTree.get p qTree : ℕ) : ℤ) - (Dq : ℤ)) / (Dq : ℚ) else 0

noncomputable def sigTreeLoFn (m dLo : ℕ) (tree : SigBST (ℕ × ℕ)) (c : ℕ) : ℚ :=
  ((tree.lookup (0, 0) (simpleSumSig m (codeGraph m c))).1 : ℚ) / (dLo : ℚ)

noncomputable def sigTreeHiFn (m dHi : ℕ) (tree : SigBST (ℕ × ℕ)) (c : ℕ) : ℚ :=
  ((tree.lookup (0, 0) (simpleSumSig m (codeGraph m c))).2 : ℚ) / (dHi : ℚ)

open Classical in
noncomputable def linCutSubgroupFn (k r wNum wDen : ℕ) (sg : LinCutSubgroup) (c : ℕ) : ℚ :=
  let w : ℚ := (wNum : ℚ) / (wDen : ℚ)
  if sg.useH then
    if ∃ τ : Equiv.Perm (Fin r),
        (codeGraph (k + r) c).comap (liftExtPerm k r τ).toEmbedding = codeGraph (k + r) sg.cH
    then w else 0
  else w

noncomputable def evalCertItemQ (rc : RawCert) (it : CertItem)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  let rho_lo : ℚ := (rc.rho_lo_num : ℚ) / (rc.rho_lo_den : ℚ)
  let rho_hi : ℚ := (rc.rho_hi_num : ℚ) / (rc.rho_hi_den : ℚ)
  let t : ℚ := (rc.t_num : ℚ) / (rc.t_den : ℚ)
  match it with
  | .linEdgeZero isLo wNum wDen =>
    evalLinEdge 0 (fun _ => (wNum : ℚ) / (wDen : ℚ)) (if isLo then rho_lo else rho_hi) (if isLo then 1 else -1) G
  | .linEdgePair m dLo dHi tree =>
    evalLinEdge m (sigTreeLoFn m dLo tree) rho_lo 1 G +
    evalLinEdge m (sigTreeHiFn m dHi tree) rho_hi (-1) G
  | .linCut g =>
    (g.subgroups.map fun sg =>
      (sg.qItems.map fun qi =>
        evalLinCut g.k g.r (codeGraph g.k g.cσ) (linCutSubgroupFn g.k g.r qi.wNum qi.wDen sg)
          (qTreePatFn g.k qi.Dq qi.qTree) t G).sum).sum
  | .sos rs qb =>
    evalSosMat rs.k rs.r (codeGraph rs.k rs.cσ) (quadBlockMat rs qb) G
  | .sqEdge rs blocks =>
    (blocks.map fun b =>
      evalSqEdgeMat rs.k rs.r (codeGraph rs.k rs.cσ) (quadBlockMat rs b.qb)
        (if b.isLo then rho_lo else rho_hi) (if b.isLo then 1 else -1) G).sum
  | .sqCut rs blocks =>
    (blocks.map fun b =>
      evalSqCutMat rs.k rs.r (codeGraph rs.k rs.cσ) (quadBlockMat rs b.qb)
        (qTreePatFn rs.k b.Dq b.qTree) t G).sum

noncomputable def evalCertQ (rc : RawCert)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  (rc.items.map (fun it => evalCertItemQ rc it G)).sum

private lemma evalCertItemQ_iso (rc : RawCert) (it : CertItem)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    evalCertItemQ rc it G₂ = evalCertItemQ rc it G₁ := by
  cases it with
  | linEdgeZero isLo wNum wDen =>
    unfold evalCertItemQ
    exact evalLinEdge_iso 0 _ _ _ G₁ G₂ e
  | linEdgePair m dLo dHi tree =>
    unfold evalCertItemQ
    dsimp only
    rw [evalLinEdge_iso m _ _ _ G₁ G₂ e, evalLinEdge_iso m _ _ _ G₁ G₂ e]
  | linCut g =>
    unfold evalCertItemQ
    refine congrArg List.sum (List.map_congr_left fun sg _ =>
      congrArg List.sum (List.map_congr_left fun qi _ => evalLinCut_iso _ _ _ _ _ _ G₁ G₂ e))
  | sos rs qb =>
    unfold evalCertItemQ
    exact evalSosMat_iso rs.k rs.r _ _ G₁ G₂ e
  | sqEdge rs blocks =>
    unfold evalCertItemQ
    exact congrArg List.sum (List.map_congr_left fun b _ => evalSqEdgeMat_iso _ _ _ _ _ _ G₁ G₂ e)
  | sqCut rs blocks =>
    unfold evalCertItemQ
    exact congrArg List.sum (List.map_congr_left fun b _ => evalSqCutMat_iso _ _ _ _ _ _ G₁ G₂ e)

private lemma embAvg_add {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (f g : (Fin d ↪ V) → ℚ) :
    embAvg (Fin d) V (fun φ => f φ + g φ) = embAvg (Fin d) V f + embAvg (Fin d) V g := by
  unfold embAvg
  rw [Finset.sum_add_distrib, add_div]

private lemma embAvg_sum_list {d : ℕ} {V α : Type*} [Fintype V] [DecidableEq V]
    (xs : List α) (f : α → (Fin d ↪ V) → ℚ) :
    embAvg (Fin d) V (fun φ => (xs.map (fun x => f x φ)).sum) =
      (xs.map (fun x => embAvg (Fin d) V (f x))).sum := by
  induction xs with
  | nil => simp [embAvg]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, embAvg_add, ih]

private lemma evalCertItemQ_compose (rc : RawCert) (it : CertItem)
    (h2 : 2 ≤ rc.N) (hit : certItemStaticOk rc.N it = true)
    {V : Type*} [Fintype V] [DecidableEq V] (hNV : rc.N ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    embAvg (Fin rc.N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      evalCertItemQ rc it (G.comap φ)) = evalCertItemQ rc it G := by
  classical
  have hdec : ∀ (φ : Fin rc.N ↪ V),
      (letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
       evalCertItemQ rc it (G.comap φ)) =
      (letI : DecidableRel (G.comap φ).Adj := Classical.decRel _
       evalCertItemQ rc it (G.comap φ)) := by
    intro φ; congr 1
  cases it with
  | linEdgeZero isLo wNum wDen =>
    unfold evalCertItemQ
    exact evalLinEdge_compose 0 rc.N (by omega) _ _ _ hNV G
  | linEdgePair m dLo dHi tree =>
    simp only [certItemStaticOk, Bool.and_eq_true, beq_iff_eq] at hit
    have hmN : m + 2 ≤ rc.N := by omega
    unfold evalCertItemQ
    dsimp only
    rw [embAvg_add]
    exact congrArg₂ (· + ·) (evalLinEdge_compose m rc.N hmN _ _ _ hNV G)
      (evalLinEdge_compose m rc.N hmN _ _ _ hNV G)
  | linCut g =>
    simp only [certItemStaticOk, linCutStaticOk, Bool.and_eq_true, beq_iff_eq] at hit
    have hkrN : g.k + g.r + 2 ≤ rc.N := by omega
    unfold evalCertItemQ
    dsimp only
    rw [embAvg_sum_list]
    refine congrArg List.sum (List.map_congr_left fun sg _ => ?_)
    rw [embAvg_sum_list]
    exact congrArg List.sum (List.map_congr_left fun qi _ =>
      evalLinCut_compose g.k g.r rc.N hkrN _ _ _ _ hNV G)
  | sos rs qb =>
    simp only [certItemStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hit
    have hkrN : rs.k + rs.r + rs.r ≤ rc.N := by omega
    unfold evalCertItemQ
    exact evalSosMat_compose rs.k rs.r rc.N hkrN _ _ hNV G
  | sqEdge rs blocks =>
    simp only [certItemStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hit
    have hkrN : rs.k + rs.r + rs.r + 2 ≤ rc.N := by omega
    unfold evalCertItemQ
    dsimp only
    rw [embAvg_sum_list]
    exact congrArg List.sum (List.map_congr_left fun b _ =>
      evalSqEdgeMat_compose rs.k rs.r rc.N hkrN _ _ _ _ hNV G)
  | sqCut rs blocks =>
    simp only [certItemStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hit
    have hkrN : rs.k + rs.r + rs.r + 2 ≤ rc.N := by omega
    unfold evalCertItemQ
    dsimp only
    rw [embAvg_sum_list]
    exact congrArg List.sum (List.map_congr_left fun b _ =>
      evalSqCutMat_compose rs.k rs.r rc.N hkrN _ _ _ _ hNV G)

private lemma list_sum_le_sum {α : Type*} (xs : List α) (f g : α → ℚ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma neg_list_sum {α : Type*} (xs : List α) (f : α → ℚ) :
    -(xs.map f).sum = (xs.map (fun x => -f x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, neg_add, ih, List.map_cons, List.sum_cons]

private lemma list_sum_div (xs : List ℚ) (d : ℚ) :
    xs.sum / d = (xs.map (· / d)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.sum_cons, add_div, ih, List.map_cons, List.sum_cons]

private lemma neg_list_sum_div {α : Type*} (xs : List α) (f : α → ℚ) (d : ℚ) :
    -((xs.map f).sum / d) = (xs.map (fun x => -(f x / d))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, add_div, neg_add, ih, List.map_cons, List.sum_cons]

private lemma neg_prod_sum_mul_div {α : Type*} (xs : List (ℚ × α)) (c d : ℚ) :
    -((xs.map Prod.fst).sum * c / d) = (xs.map (fun x => -(x.1 * c / d))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, add_mul, add_div, neg_add, ih, List.map_cons, List.sum_cons]

private lemma evalCertItemQ_lower_bound (rc : RawCert) (it : CertItem)
    (h2 : 2 ≤ rc.N)
    (hrho_lo0 : 0 ≤ (rc.rho_lo_num : ℚ) / rc.rho_lo_den)
    (hrho_lo1 : (rc.rho_lo_num : ℚ) / rc.rho_lo_den ≤ 1)
    (hrho_hi0 : 0 ≤ (rc.rho_hi_num : ℚ) / rc.rho_hi_den)
    (hrho_hi1 : (rc.rho_hi_num : ℚ) / rc.rho_hi_den ≤ 1)
    (ht0 : 0 ≤ (rc.t_num : ℚ) / rc.t_den)
    (ht1 : (rc.t_num : ℚ) / rc.t_den ≤ 1)
    (hit : certItemStaticOk rc.N it = true)
    {V : Type*} [Fintype V] [DecidableEq V] (hVN : 3 * rc.N + 4 ≤ Fintype.card V - rc.N)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hrho_lo : ((rc.rho_lo_num : ℚ) / rc.rho_lo_den) * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) ≤
      2 * ((edgesOn G Finset.univ).card : ℚ))
    (hrho_hi : 2 * ((edgesOn G Finset.univ).card : ℚ) ≤
      ((rc.rho_hi_num : ℚ) / rc.rho_hi_den) * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)))
    (ht : ((rc.t_num : ℚ) / rc.t_den) * ((Fintype.card V : ℚ) ^ 2) ≤ 2 * (minBipDelOn G Finset.univ : ℚ)) :
    -(certItemErrCoeff rc.N it / ((Fintype.card V - rc.N : ℕ) : ℚ)) ≤ evalCertItemQ rc it G := by
  have hsN_nn : (0 : ℚ) ≤ ((Fintype.card V - rc.N : ℕ) : ℚ) := Nat.cast_nonneg _
  have hqb_vecs_bd : ∀ (rs : RootSpec) (qb : QuadBlock),
      quadBlockStaticOk rs qb = true →
      ∀ x ∈ qbVecs qb, 0 ≤ ((x.1 : ℚ) / qb.wDen) ∧ ∀ c, |quadBlockVFun rs qb x c| ≤ 1 := by
    intro rs qb hqb x hx
    simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hqb
    have hDv_pos : (0 : ℚ) < qb.Dv := by exact_mod_cast hqb.1.1.1
    have hw_pos : (0 : ℚ) < qb.wDen := by exact_mod_cast hqb.1.1.2
    refine ⟨div_nonneg (Nat.cast_nonneg _) hw_pos.le, fun c => ?_⟩
    have hvecs_bd : ∀ y ∈ qbVecs qb, y.2.length = qb.dim ∧ ∀ v ∈ y.2, v ≤ 2 * qb.Dv := by
      cases huse : qb.useMat
      · have hqb2 := hqb.2
        simp only [qbVecs, huse, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hqb2 ⊢
        exact hqb2.2
      · have hqb2 := hqb.2
        simp only [qbVecs, huse, ↓reduceIte, Bool.and_eq_true] at hqb2 ⊢
        exact (checkUpperPacked_sound hqb2.1).2.2.2.2.2.1
    have hv_le : x.2.getD (rs.idxTree.get (c / 2 ^ (rs.k * (rs.k - 1) / 2))) 0 ≤ 2 * qb.Dv := by
      set idx := rs.idxTree.get (c / 2 ^ (rs.k * (rs.k - 1) / 2))
      by_cases hlt : idx < x.2.length
      · rw [List.getD_eq_getElem _ _ hlt]
        exact (hvecs_bd x hx).2 _ (List.getElem_mem hlt)
      · rw [List.getD, List.getElem?_eq_none (by omega), Option.getD_none]
        omega
    unfold quadBlockVFun
    rw [abs_div, abs_of_pos hDv_pos, div_le_one hDv_pos, abs_le]
    have hv_q : ((x.2.getD (rs.idxTree.get (c / 2 ^ (rs.k * (rs.k - 1) / 2))) 0 : ℕ) : ℚ) ≤ 2 * (qb.Dv : ℚ) := by
      exact_mod_cast hv_le
    have hv_nn : (0 : ℚ) ≤ ((x.2.getD (rs.idxTree.get (c / 2 ^ (rs.k * (rs.k - 1) / 2))) 0 : ℕ) : ℚ) :=
      Nat.cast_nonneg _
    push_cast
    constructor <;> linarith
  have hq_pat_bd : ∀ (k Dq : ℕ) (qTree : BTree ℕ), 0 < Dq → checkQBounds k Dq qTree = true →
      ∀ p, -1 ≤ qTreePatFn k Dq qTree p ∧ qTreePatFn k Dq qTree p ≤ 1 := fun k Dq qTree hDq hqb p => by
    unfold qTreePatFn
    by_cases hp : p < 2 ^ k
    · simp only [hp, ↓reduceIte]
      have hget := checkQBounds_sound hqb hp
      have hDq_pos : (0 : ℚ) < Dq := by exact_mod_cast hDq
      have hget_q : ((BTree.get p qTree : ℕ) : ℚ) ≤ 2 * (Dq : ℚ) := by exact_mod_cast hget
      have hget_nn : (0 : ℚ) ≤ ((BTree.get p qTree : ℕ) : ℚ) := Nat.cast_nonneg _
      rw [le_div_iff₀ hDq_pos, div_le_iff₀ hDq_pos]
      push_cast
      constructor <;> linarith
    · simp only [hp, ↓reduceIte]
      norm_num
  cases it with
  | linEdgeZero isLo wNum wDen =>
    unfold certItemErrCoeff evalCertItemQ
    have hF0 : ∀ _c : ℕ, (0 : ℚ) ≤ (wNum : ℚ) / wDen := fun _ =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hFB : ∀ _c : ℕ, ((wNum : ℚ) / wDen) ≤ (wNum : ℚ) / wDen := fun _ => le_rfl
    cases isLo
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := sound_lin_edge_hi 0 rc.N (by omega) _ ((wNum : ℚ) / wDen) hF0 hFB hVN G _
        hrho_hi0 hrho_hi1 hrho_hi
      linarith [show ((wNum : ℚ) / wDen) * (4 * (rc.N : ℚ)) / ((Fintype.card V - rc.N : ℕ) : ℚ) =
        ((wNum : ℚ) / wDen) * (4 * (rc.N : ℚ) / ((Fintype.card V - rc.N : ℕ) : ℚ)) by ring]
    · simp only [↓reduceIte]
      have h := sound_lin_edge_lo 0 rc.N (by omega) _ ((wNum : ℚ) / wDen) hF0 hFB hVN G _ hrho_lo
      linarith [show ((wNum : ℚ) / wDen) * (4 * (rc.N : ℚ)) / ((Fintype.card V - rc.N : ℕ) : ℚ) =
        ((wNum : ℚ) / wDen) * (4 * (rc.N : ℚ) / ((Fintype.card V - rc.N : ℕ) : ℚ)) by ring]
  | linEdgePair m dLo dHi tree =>
    simp only [certItemStaticOk, Bool.and_eq_true, beq_iff_eq] at hit
    have hmN : m ≤ rc.N := by omega
    unfold certItemErrCoeff evalCertItemQ
    have h1 := sound_lin_edge_lo m rc.N hmN (sigTreeLoFn m dLo tree) ((maxBSTFirst tree : ℚ) / dLo)
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun c => div_le_div_of_nonneg_right (by exact_mod_cast lookup_le_maxBSTFirst tree _) (Nat.cast_nonneg _))
      hVN G _ hrho_lo
    have h2 := sound_lin_edge_hi m rc.N hmN (sigTreeHiFn m dHi tree) ((maxBSTSecond tree : ℚ) / dHi)
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun c => div_le_div_of_nonneg_right (by exact_mod_cast lookup_le_maxBSTSecond tree _) (Nat.cast_nonneg _))
      hVN G _ hrho_hi0 hrho_hi1 hrho_hi
    have heq : (((maxBSTFirst tree : ℚ) / dLo + (maxBSTSecond tree : ℚ) / dHi) * (4 * (rc.N : ℚ))) /
        ((Fintype.card V - rc.N : ℕ) : ℚ) =
        ((maxBSTFirst tree : ℚ) / dLo) * (4 * (rc.N : ℚ) / ((Fintype.card V - rc.N : ℕ) : ℚ)) +
        ((maxBSTSecond tree : ℚ) / dHi) * (4 * (rc.N : ℚ) / ((Fintype.card V - rc.N : ℕ) : ℚ)) := by ring
    rw [heq]; linarith
  | linCut g =>
    simp only [certItemStaticOk, linCutStaticOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hit
    rcases hit with ⟨⟨⟨⟨hgN, _⟩, _⟩, _⟩, hsg_ok⟩
    unfold certItemErrCoeff evalCertItemQ
    dsimp only
    rw [neg_list_sum_div]
    refine list_sum_le_sum g.subgroups _ _ fun sg hsg => ?_
    rw [neg_list_sum_div]
    refine list_sum_le_sum sg.qItems _ _ fun qi hqi => ?_
    have hqi_ok := ((hsg_ok sg hsg).2 qi hqi)
    simp only [decide_eq_true_eq] at hqi_ok
    rcases hqi_ok with ⟨⟨hDq, _⟩, hqb⟩
    have hf0 : ∀ c, 0 ≤ linCutSubgroupFn g.k g.r qi.wNum qi.wDen sg c := fun c => by
      unfold linCutSubgroupFn
      split_ifs <;> positivity
    have hfB : ∀ c, linCutSubgroupFn g.k g.r qi.wNum qi.wDen sg c ≤ (qi.wNum : ℚ) / qi.wDen := fun c => by
      unfold linCutSubgroupFn
      split_ifs <;> first | exact le_rfl | exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hlc := sound_lin_cut g.k g.r rc.N (by omega) (by omega) (codeGraph g.k g.cσ)
      (linCutSubgroupFn g.k g.r qi.wNum qi.wDen sg) (qTreePatFn g.k qi.Dq qi.qTree)
      ((qi.wNum : ℚ) / qi.wDen) hf0 hfB (hq_pat_bd g.k qi.Dq qi.qTree hDq hqb) hVN G _ ht0 ht1 ht
    linarith [show ((qi.wNum : ℚ) / qi.wDen) * (24 * (rc.N : ℚ) ^ 2) / ((Fintype.card V - rc.N : ℕ) : ℚ) =
      ((qi.wNum : ℚ) / qi.wDen) * (24 * (rc.N : ℚ) ^ 2 / ((Fintype.card V - rc.N : ℕ) : ℚ)) by ring]
  | sos rs qb =>
    simp only [certItemStaticOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    rcases hit with ⟨⟨⟨hkrN, _⟩, _⟩, hqb⟩
    unfold certItemErrCoeff evalCertItemQ
    dsimp only
    let vs := (qbVecs qb).map (fun x => ((x.1 : ℚ) / qb.wDen, quadBlockVFun rs qb x))
    rw [evalSosMat_eq_sum rs.k rs.r (codeGraph rs.k rs.cσ) vs (quadBlockMat rs qb)
      (fun a b => by simp [vs, quadBlockMat, List.map_map, Function.comp_def]) G]
    have hsum_w : ((qbWeightsSum qb : ℚ) / (qb.wDen : ℚ)) = (vs.map Prod.fst).sum := by
      rw [← qbVecs_weights_sum]
      simp only [vs, List.map_map, Function.comp_def]
      induction qbVecs qb with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        rw [ih]
    rw [hsum_w, neg_prod_sum_mul_div]
    refine list_sum_le_sum vs _ _ fun xv hxv => ?_
    simp only [vs, List.mem_map] at hxv
    rcases hxv with ⟨x, hx, rfl⟩
    obtain ⟨hw_nn, hv_bd⟩ := hqb_vecs_bd rs qb hqb x hx
    have hs := sound_sos_rank1 rs.k rs.r rc.N (by omega) (by omega) (codeGraph rs.k rs.cσ)
      (quadBlockVFun rs qb x) 1 hv_bd hVN G
    have hmul := mul_le_mul_of_nonneg_left hs hw_nn
    dsimp only
    rw [show -(((x.1 : ℚ) / qb.wDen) * (20 * (rc.N : ℚ) ^ 2) / ((Fintype.card V - rc.N : ℕ) : ℚ)) =
      ((x.1 : ℚ) / qb.wDen) * -(2 * 1 ^ 2 * (10 * (rc.N : ℚ) ^ 2 / ((Fintype.card V - rc.N : ℕ) : ℚ))) by ring]
    exact hmul
  | sqEdge rs blocks =>
    simp only [certItemStaticOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hit
    rcases hit with ⟨⟨hkrN, _⟩, hblks⟩
    unfold certItemErrCoeff evalCertItemQ
    dsimp only
    rw [neg_list_sum_div]
    refine list_sum_le_sum blocks _ _ fun b hb => ?_
    have hqb := (hblks b hb).2
    let vs := (qbVecs b.qb).map (fun x => ((x.1 : ℚ) / b.qb.wDen, quadBlockVFun rs b.qb x))
    rw [evalSqEdgeMat_eq_sum rs.k rs.r (codeGraph rs.k rs.cσ) vs (quadBlockMat rs b.qb)
      (fun a b' => by simp [vs, quadBlockMat, List.map_map, Function.comp_def]) _ _ G]
    have hsum_w : ((qbWeightsSum b.qb : ℚ) / (b.qb.wDen : ℚ)) = (vs.map Prod.fst).sum := by
      rw [← qbVecs_weights_sum]
      simp only [vs, List.map_map, Function.comp_def]
      induction qbVecs b.qb with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]; rw [ih]
    rw [hsum_w, neg_prod_sum_mul_div]
    refine list_sum_le_sum vs _ _ fun xv hxv => ?_
    simp only [vs, List.mem_map] at hxv
    rcases hxv with ⟨x, hx, rfl⟩
    obtain ⟨hw_nn, hv_bd⟩ := hqb_vecs_bd rs b.qb hqb x hx
    cases hb_lo : b.isLo
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hs := sound_sq_edge_hi rs.k rs.r rc.N (by omega) (by omega) (codeGraph rs.k rs.cσ)
        (quadBlockVFun rs b.qb x) 1 hv_bd hVN G _ hrho_hi0 hrho_hi1 hrho_hi
      have hmul := mul_le_mul_of_nonneg_left hs hw_nn
      rw [show -(((x.1 : ℚ) / b.qb.wDen) * (44 * (rc.N : ℚ) ^ 2) / ((Fintype.card V - rc.N : ℕ) : ℚ)) =
        ((x.1 : ℚ) / b.qb.wDen) * -(1 ^ 2 * (44 * (rc.N : ℚ) ^ 2 / ((Fintype.card V - rc.N : ℕ) : ℚ))) by ring]
      exact hmul
    · simp only [↓reduceIte]
      have hs := sound_sq_edge_lo rs.k rs.r rc.N (by omega) (by omega) (codeGraph rs.k rs.cσ)
        (quadBlockVFun rs b.qb x) 1 hv_bd hVN G _ hrho_lo0 hrho_lo1 hrho_lo
      have hmul := mul_le_mul_of_nonneg_left hs hw_nn
      rw [show -(((x.1 : ℚ) / b.qb.wDen) * (44 * (rc.N : ℚ) ^ 2) / ((Fintype.card V - rc.N : ℕ) : ℚ)) =
        ((x.1 : ℚ) / b.qb.wDen) * -(1 ^ 2 * (44 * (rc.N : ℚ) ^ 2 / ((Fintype.card V - rc.N : ℕ) : ℚ))) by ring]
      exact hmul
  | sqCut rs blocks =>
    simp only [certItemStaticOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hit
    rcases hit with ⟨⟨hkrN, _⟩, hblks⟩
    unfold certItemErrCoeff evalCertItemQ
    dsimp only
    rw [neg_list_sum_div]
    refine list_sum_le_sum blocks _ _ fun b hb => ?_
    have hb_ok := hblks b hb
    rcases hb_ok with ⟨⟨⟨⟨_, hDq⟩, hqb_q⟩, _⟩, hqb⟩
    let vs := (qbVecs b.qb).map (fun x => ((x.1 : ℚ) / b.qb.wDen, quadBlockVFun rs b.qb x))
    rw [evalSqCutMat_eq_sum rs.k rs.r (codeGraph rs.k rs.cσ) vs (quadBlockMat rs b.qb)
      (fun a b' => by simp [vs, quadBlockMat, List.map_map, Function.comp_def]) _ _ G]
    have hsum_w : ((qbWeightsSum b.qb : ℚ) / (b.qb.wDen : ℚ)) = (vs.map Prod.fst).sum := by
      rw [← qbVecs_weights_sum]
      simp only [vs, List.map_map, Function.comp_def]
      induction qbVecs b.qb with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]; rw [ih]
    rw [hsum_w, neg_prod_sum_mul_div]
    refine list_sum_le_sum vs _ _ fun xv hxv => ?_
    simp only [vs, List.mem_map] at hxv
    rcases hxv with ⟨x, hx, rfl⟩
    obtain ⟨hw_nn, hv_bd⟩ := hqb_vecs_bd rs b.qb hqb x hx
    have hs := sound_sq_cut rs.k rs.r rc.N (by omega) (by omega) (codeGraph rs.k rs.cσ)
      (quadBlockVFun rs b.qb x) (qTreePatFn rs.k b.Dq b.qTree) 1 hv_bd
      (hq_pat_bd rs.k b.Dq b.qTree hDq hqb_q) hVN G _ ht0 ht1 ht
    have hmul := mul_le_mul_of_nonneg_left hs hw_nn
    dsimp only
    rw [show -(((x.1 : ℚ) / b.qb.wDen) * (44 * (rc.N : ℚ) ^ 2) / ((Fintype.card V - rc.N : ℕ) : ℚ)) =
      ((x.1 : ℚ) / b.qb.wDen) * -(1 ^ 2 * (44 * (rc.N : ℚ) ^ 2 / ((Fintype.card V - rc.N : ℕ) : ℚ))) by ring]
    exact hmul

private def qbMatInt (qb : QuadBlock) (ia ib : ℕ) : ℤ :=
  ((qbVecs qb).map (fun x =>
    (x.1 : ℤ) * (((x.2.getD ia 0 : ℕ) : ℤ) - (qb.Dv : ℤ)) * (((x.2.getD ib 0 : ℕ) : ℤ) - (qb.Dv : ℤ)))).sum

private lemma qbMatInt_symm (qb : QuadBlock) (ia ib : ℕ) :
    qbMatInt qb ia ib = qbMatInt qb ib ia := by
  unfold qbMatInt
  refine congrArg List.sum (List.map_congr_left fun x _ => by ring)

private lemma qbMatInt_cast (rs : RootSpec) (qb : QuadBlock) (c₁ c₂ : ℕ)
    (hDv : 0 < qb.Dv) (hw : 0 < qb.wDen) :
    (qbMatInt qb (rs.idxTree.get (c₁ / 2 ^ (rs.k * (rs.k - 1) / 2)))
        (rs.idxTree.get (c₂ / 2 ^ (rs.k * (rs.k - 1) / 2))) : ℚ) /
        ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) =
      quadBlockMat rs qb c₁ c₂ := by
  unfold qbMatInt quadBlockMat quadBlockVFun
  set ia := rs.idxTree.get (c₁ / 2 ^ (rs.k * (rs.k - 1) / 2))
  set ib := rs.idxTree.get (c₂ / 2 ^ (rs.k * (rs.k - 1) / 2))
  have hDv0 : (qb.Dv : ℚ) ≠ 0 := by exact_mod_cast hDv.ne'
  have hw0 : (qb.wDen : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  induction qbVecs qb with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
    congr 1
    push_cast
    field_simp [hDv0, hw0]

private lemma rawMatLookup_sound (qb : QuadBlock) (rs : RootSpec)
    (hqb : quadBlockStaticOk rs qb = true)
    {ia ib : ℕ} (hia : ia < qb.dim) (hib : ib < qb.dim) :
    ((rawMatLookup (prepQuadBlock qb) ia ib : ℤ) - ((prepQuadBlock qb).cRaw : ℤ)) =
      qbMatInt qb ia ib := by
  simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hqb
  rcases hqb with ⟨⟨⟨_, _⟩, hpow⟩, hqb2⟩
  have hia2 : ia < 2 ^ qb.d_log := lt_of_lt_of_le hia hpow
  have hib2 : ib < 2 ^ qb.d_log := lt_of_lt_of_le hib hpow
  cases huse : qb.useMat
  · simp only [huse, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hqb2
    have hvecs := hqb2.2
    unfold rawMatLookup prepQuadBlock qbWeightsSum
    simp only [huse, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
    have hc : ((qb.Dv * qb.Dv * (qb.vecs.map Prod.fst).sum : ℕ) : ℤ) =
        (qb.vecs.map (fun x => (x.1 : ℤ) * ((qb.Dv * qb.Dv : ℕ) : ℤ))).sum := by
      have h1 : (qb.vecs.map Prod.fst).sum * (qb.Dv * qb.Dv) =
          (qb.vecs.map (fun x => x.1 * (qb.Dv * qb.Dv))).sum := by
        induction qb.vecs with
        | nil => simp
        | cons y ys ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
      rw [Nat.mul_comm (qb.Dv * qb.Dv) _, h1, list_nat_sum_cast, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => by simp)
    simp only [list_nat_sum_cast, List.map_map, Function.comp_def]
    rw [hc]
    have hdiff : ∀ (l : List (ℕ × List ℕ)) (f g : ℕ × List ℕ → ℤ),
        (l.map f).sum - (l.map g).sum = (l.map (fun x => f x - g x)).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
    rw [hdiff]
    unfold qbMatInt qbVecs
    simp only [huse, Bool.false_eq_true, ↓reduceIte]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    have hx_ok := hvecs x hx
    have hga : btGet qb.d_log ia (btOfList 0 qb.d_log x.2) = x.2.getD ia 0 := by
      rw [btGet_eq_get qb.d_log ia _ hia2, btOfList_get 0 qb.d_log x.2 ia hia2]
    have hgb : btGet qb.d_log ib (btOfList 0 qb.d_log x.2) = x.2.getD ib 0 := by
      rw [btGet_eq_get qb.d_log ib _ hib2, btOfList_get 0 qb.d_log x.2 ib hib2]
    have ha_le : x.2.getD ia 0 ≤ 2 * qb.Dv := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hx_ok.2 _ (List.getElem_mem _)
    have hb_le : x.2.getD ib 0 ≤ 2 * qb.Dv := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hx_ok.2 _ (List.getElem_mem _)
    rw [hga, hgb]
    have hr1 := rank1TermNat_cast qb.Dv (x.2.getD ia 0) (x.2.getD ib 0) ha_le hb_le
    push_cast
    linear_combination (x.1 : ℤ) * hr1
  · simp only [huse, ↓reduceIte, Bool.and_eq_true] at hqb2
    have hup := checkUpperPacked_sound hqb2.1
    have hm_len : qb.mPacked.length = qb.dim := hup.2.2.2.1
    unfold rawMatLookup packedMatLookup prepQuadBlock qbWeightsSum
    simp only [huse, ↓reduceIte]
    by_cases hle : ia ≤ ib
    · simp only [hle, ↓reduceIte]
      have hget : btGet qb.d_log ia (btOfList 0 qb.d_log qb.mPacked) = qb.mPacked[ia]! := by
        rw [btGet_eq_get qb.d_log ia _ hia2, btOfList_get 0 qb.d_log qb.mPacked ia hia2,
          List.getD_eq_getElem _ _ (by omega), List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hget]
      simpa [qbMatInt, qbVecs, huse] using hup.2.2.2.2.2.2.1 ia ib hia hle hib
    · have hib_le : ib ≤ ia := by omega
      simp only [hle, ↓reduceIte]
      have hget : btGet qb.d_log ib (btOfList 0 qb.d_log qb.mPacked) = qb.mPacked[ib]! := by
        rw [btGet_eq_get qb.d_log ib _ hib2, btOfList_get 0 qb.d_log qb.mPacked ib hib2,
          List.getD_eq_getElem _ _ (by omega), List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hget, qbMatInt_symm]
      simpa [qbMatInt, qbVecs, huse] using hup.2.2.2.2.2.2.1 ib ia hib hib_le hia

private lemma matLookup_sound (rs : RootSpec) (qb : QuadBlock)
    (hrs : rootSpecStaticOk rs = true) (hdim : qb.dim = rs.dim)
    (hqb : quadBlockStaticOk rs qb = true)
    (hpfs : ∀ st ∈ rs.autSteps, st.2.1.length = rs.dim ∧ ∀ x ∈ st.2.1, x < rs.dim)
    {ia ib : ℕ} (hia : ia < rs.dim) (hib : ib < rs.dim) :
    ((matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs ia ib : ℤ) -
        (((prepRootSpec rs).autPfBTs.length * (prepQuadBlock qb).cRaw : ℕ) : ℤ)) =
      (rs.autSteps.map (fun st => qbMatInt qb (st.2.1.getD ia 0) (st.2.1.getD ib 0))).sum := by
  have hia' : ia < qb.dim := hdim ▸ hia
  have hib' : ib < qb.dim := hdim ▸ hib
  have hrs_raw := hrs
  simp only [rootSpecStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hrs_raw
  have hrs_pow : rs.dim ≤ 2 ^ rs.d_log := hrs_raw.1.1.1.1.2
  have hautValid := hrs_raw.1.2
  have hia2_rs : ia < 2 ^ rs.d_log := lt_of_lt_of_le hia hrs_pow
  have hib2_rs : ib < 2 ^ rs.d_log := lt_of_lt_of_le hib hrs_pow
  have hpfs_get : ∀ st ∈ rs.autSteps,
      btGet rs.d_log ia (btOfList rs.dim rs.d_log st.2.1) = st.2.1.getD ia 0 ∧
      btGet rs.d_log ib (btOfList rs.dim rs.d_log st.2.1) = st.2.1.getD ib 0 ∧
      st.2.1.getD ia 0 < qb.dim ∧ st.2.1.getD ib 0 < qb.dim := fun st hst => by
    have hs := hpfs st hst
    have hga : btGet rs.d_log ia (btOfList rs.dim rs.d_log st.2.1) = st.2.1.getD ia rs.dim := by
      rw [btGet_eq_get rs.d_log ia _ hia2_rs, btOfList_get rs.dim rs.d_log st.2.1 ia hia2_rs]
    have hgb : btGet rs.d_log ib (btOfList rs.dim rs.d_log st.2.1) = st.2.1.getD ib rs.dim := by
      rw [btGet_eq_get rs.d_log ib _ hib2_rs, btOfList_get rs.dim rs.d_log st.2.1 ib hib2_rs]
    have ha_lt : ia < st.2.1.length := by omega
    have hb_lt : ib < st.2.1.length := by omega
    rw [List.getD_eq_getElem _ _ ha_lt] at hga ⊢
    rw [List.getD_eq_getElem _ _ hb_lt] at hgb ⊢
    refine ⟨hga, hgb, ?_, ?_⟩
    · rw [hdim]; exact hs.2 _ (List.getElem_mem ha_lt)
    · rw [hdim]; exact hs.2 _ (List.getElem_mem hb_lt)
  have hqb_raw := hqb
  simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hqb_raw
  rcases hqb_raw with ⟨⟨⟨_, _⟩, hqb_pow⟩, hqb2⟩
  cases huse : qb.useMat
  · simp only [huse, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hqb2
    have hfold : qb.foldAut = false := hqb2.1
    unfold matLookup prepRootSpec prepQuadBlock qbWeightsSum
    simp only [huse, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def, List.length_map]
    have hc : ((rs.autSteps.length * (qb.Dv * qb.Dv * (qb.vecs.map Prod.fst).sum) : ℕ) : ℤ) =
        (rs.autSteps.map (fun _ => ((qb.Dv * qb.Dv * (qb.vecs.map Prod.fst).sum : ℕ) : ℤ))).sum := by
      simp [List.sum_replicate, nsmul_eq_mul]
    simp only [list_nat_sum_cast, List.map_map, Function.comp_def]
    rw [hc]
    have hdiff : ∀ (l : List (List ℕ × List ℕ × Option (ℕ × ℕ)))
        (f g : List ℕ × List ℕ × Option (ℕ × ℕ) → ℤ),
        (l.map f).sum - (l.map g).sum = (l.map (fun x => f x - g x)).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
    rw [hdiff]
    refine congrArg List.sum (List.map_congr_left fun st hst => ?_)
    obtain ⟨hga, hgb, ha_qb, hb_qb⟩ := hpfs_get st hst
    rw [hga, hgb]
    have hraw := rawMatLookup_sound qb rs hqb ha_qb hb_qb
    unfold rawMatLookup prepQuadBlock qbWeightsSum at hraw
    simp only [huse, Bool.false_eq_true, ↓reduceIte, list_nat_sum_cast, List.map_map,
      Function.comp_def] at hraw
    exact hraw
  · simp only [huse, ↓reduceIte, Bool.and_eq_true] at hqb2
    have hup := checkUpperPacked_sound hqb2.1
    cases hfold : qb.foldAut
    · unfold matLookup prepRootSpec prepQuadBlock qbWeightsSum
      simp only [huse, hfold, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def, List.length_map]
      have hc : ((rs.autSteps.length * (qb.Dv * qb.Dv * (qb.pVecs.map Prod.fst).sum) : ℕ) : ℤ) =
          (rs.autSteps.map (fun _ => ((qb.Dv * qb.Dv * (qb.pVecs.map Prod.fst).sum : ℕ) : ℤ))).sum := by
        simp [List.sum_replicate, nsmul_eq_mul]
      simp only [list_nat_sum_cast, List.map_map, Function.comp_def]
      rw [hc]
      have hdiff : ∀ (l : List (List ℕ × List ℕ × Option (ℕ × ℕ)))
          (f g : List ℕ × List ℕ × Option (ℕ × ℕ) → ℤ),
          (l.map f).sum - (l.map g).sum = (l.map (fun x => f x - g x)).sum := by
        intro l f g; induction l with
        | nil => simp
        | cons y ys ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
      rw [hdiff]
      refine congrArg List.sum (List.map_congr_left fun st hst => ?_)
      obtain ⟨hga, hgb, ha_qb, hb_qb⟩ := hpfs_get st hst
      rw [hga, hgb]
      have hraw := rawMatLookup_sound qb rs hqb ha_qb hb_qb
      unfold rawMatLookup prepQuadBlock qbWeightsSum at hraw
      simp only [huse, ↓reduceIte] at hraw
      exact hraw
    · have hfold_chk : checkAutSlicesStatic qb.dim qb.d_log qb.Dv qb.chunkW qb.pVecs qb.pCols
          qb.sliceSpec rs.gens qb.genSlices = true := by
        simpa [hfold] using hqb2.2
      have hgens_inv := checkAutSlicesStatic_sound hup.2.2.2.2.2.1 (hup.2.2.2.2.1 hfold)
        (hup.2.2.2.2.2.2.2 hfold) hfold_chk
      have hchk_steps : checkAutStepsAux rs.k rs.dim rs.d_log (rs.gens.map Prod.fst)
          (rs.gens.map (fun g => btOfList rs.dim rs.d_log g.2)) rs.autSteps 0 rs.autSteps = true := by
        unfold autStepsValid at hautValid
        simp only [Bool.and_eq_true] at hautValid
        exact hautValid.2
      have hgens_qb : ∀ g ∈ rs.gens, g.2.length = rs.dim ∧ (∀ x ∈ g.2, x < rs.dim) ∧
          ∀ u v, u < rs.dim → v < rs.dim →
            qbMatInt qb (g.2.getD u 0) (g.2.getD v 0) = qbMatInt qb u v := by
        intro g hg
        obtain ⟨hl, hlt, heq⟩ := hgens_inv g hg
        refine ⟨hdim ▸ hl, fun x hx => hdim ▸ hlt x hx, fun u v hu hv => ?_⟩
        have heq' := heq u v (hdim ▸ hu) (hdim ▸ hv)
        simpa [qbMatInt, qbVecs, huse, qbMatIntVecs] using heq'
      have hst_inv := lift_gens_inv_to_autSteps hrs_pow hchk_steps hgens_qb
      have huse_p : (prepQuadBlock qb).useMat = true := by simp [prepQuadBlock, huse]
      have hfold_p : (prepQuadBlock qb).foldAut = true := by simp [prepQuadBlock, huse, hfold]
      have hraw := rawMatLookup_sound qb rs hqb hia' hib'
      unfold rawMatLookup at hraw
      simp only [huse_p, ↓reduceIte] at hraw
      have hsum_eq : (rs.autSteps.map (fun st => qbMatInt qb (st.2.1.getD ia 0) (st.2.1.getD ib 0))).sum =
          (rs.autSteps.length : ℤ) * qbMatInt qb ia ib := by
        have hcongr : rs.autSteps.map (fun st => qbMatInt qb (st.2.1.getD ia 0) (st.2.1.getD ib 0)) =
            List.replicate rs.autSteps.length (qbMatInt qb ia ib) := by
          refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
          simp only [List.getElem_map, List.getElem_replicate]
          exact hst_inv _ (List.getElem_mem _) ia ib hia hib
        rw [hcongr, List.sum_replicate, nsmul_eq_mul]
      rw [hsum_eq]
      unfold matLookup prepRootSpec
      dsimp only
      simp only [huse_p, hfold_p, ↓reduceIte, List.length_map]
      push_cast
      rw [← hraw]
      ring

private lemma list_map_div_sum {α : Type*} (xs : List α) (f : α → ℚ) (d : ℚ) :
    (xs.map (fun x => f x / d)).sum = (xs.map f).sum / d := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, ih, ← add_div, List.map_cons, List.sum_cons]

private lemma simpleSumSig_codeGraph_graphToCode (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    simpleSumSig m (codeGraph m (graphToCode m G)) = simpleSumSig m G :=
  simpleSumSig_iso _ G ⟨Equiv.refl _, fun {a b} => by rw [codeGraph_graphToCode]; rfl⟩

private lemma embAvg_fin_equiv {m n : ℕ} (e : Fin m ≃ Fin n) {V : Type*} [Fintype V] [DecidableEq V]
    (f : (Fin m ↪ V) → ℚ) :
    embAvg (Fin m) V f = embAvg (Fin n) V (fun ψ => f (e.toEmbedding.trans ψ)) := by
  let eqv : (Fin n ↪ V) ≃ (Fin m ↪ V) :=
    { toFun := fun ψ => e.toEmbedding.trans ψ
      invFun := fun φ => e.symm.toEmbedding.trans φ
      left_inv := fun ψ => by ext i; simp
      right_inv := fun φ => by ext i; simp }
  unfold embAvg
  rw [Fintype.card_congr eqv]
  congr 1
  exact (Fintype.sum_equiv eqv (fun ψ => f (e.toEmbedding.trans ψ)) f (fun _ => rfl)).symm

private noncomputable def fvertsEquivFin (N c : ℕ) :
    {x : FVert N // x ∈ fverts N (mkCodeBT N c)} ≃ Fin N :=
  let verts := fverts N (mkCodeBT N c)
  have hnd : (verts.map FVert.idx).Nodup := fverts_idx_nodup N _
  let f : {x : FVert N // x ∈ verts} → Fin N := fun x => x.1.idx
  have hinj : Function.Injective f := fun x₁ x₂ heq => by
    obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp x₁.2
    obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp x₂.2
    have hm1 : (verts.map FVert.idx)[i₁]'(by simp [hi₁]) = x₁.1.idx := by simp [h1]
    have hm2 : (verts.map FVert.idx)[i₂]'(by simp [hi₂]) = x₂.1.idx := by simp [h2]
    have hieq := hnd.getElem_inj_iff.mp (hm1.trans (heq.trans hm2.symm))
    apply Subtype.ext
    rw [← h1, ← h2]
    congr 1
  have hsurj : Function.Surjective f := fun i => by
    have hmem : i ∈ verts.map FVert.idx := by
      rw [fverts_idx_eq]; exact List.mem_finRange i
    obtain ⟨x, hx, hxi⟩ := List.mem_map.mp hmem
    exact ⟨⟨x, hx⟩, hxi⟩
  Equiv.ofBijective f ⟨hinj, hsurj⟩

private lemma fvertsEquivFin_apply (N c : ℕ) (x : {x : FVert N // x ∈ fverts N (mkCodeBT N c)}) :
    fvertsEquivFin N c x = x.1.idx := rfl

open Classical in
private lemma embAvg_fverts_equiv {d N c : ℕ} (f : (Fin d ↪ Fin N) → ℚ) :
    embAvg (Fin d) (Fin N) f =
      embAvg (Fin d) {x : FVert N // x ∈ fverts N (mkCodeBT N c)}
        (fun η => f (η.trans (fvertsEquivFin N c).toEmbedding)) := by
  let eqv : (Fin d ↪ {x : FVert N // x ∈ fverts N (mkCodeBT N c)}) ≃ (Fin d ↪ Fin N) :=
    { toFun := fun η => η.trans (fvertsEquivFin N c).toEmbedding
      invFun := fun φ => φ.trans (fvertsEquivFin N c).symm.toEmbedding
      left_inv := fun η => by ext i; exact congrArg Subtype.val ((fvertsEquivFin N c).left_inv (η i))
      right_inv := fun φ => by ext i; exact congrArg Fin.val ((fvertsEquivFin N c).right_inv (φ i)) }
  unfold embAvg
  rw [Fintype.card_congr eqv]
  congr 1
  exact (Fintype.sum_equiv eqv (fun η => f (η.trans (fvertsEquivFin N c).toEmbedding)) f (fun _ => rfl)).symm

private lemma card_fin_emb_fin (d N : ℕ) :
    (Fintype.card (Fin d ↪ Fin N) : ℚ) = (N.descFactorial d : ℚ) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private lemma evalLinEdgePairSums_eq {N : ℕ} (verts : List (FVert N)) (tree : SigBST (ℕ × ℕ)) :
    let f1 : List (FVert N) → ℕ := fun P => match P with
      | [u, v] => if fvAdj u v then (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).1 else 0
      | _ => 0
    let f2 : List (FVert N) → ℕ := fun P => match P with
      | [u, v] => (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).1
      | _ => 0
    let f3 : List (FVert N) → ℕ := fun P => match P with
      | [u, v] => if fvAdj u v then (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).2 else 0
      | _ => 0
    let f4 : List (FVert N) → ℕ := fun P => match P with
      | [u, v] => (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).2
      | _ => 0
    evalLinEdgePairSums verts tree =
      (((chooseL 2 verts).map f1).sum, ((chooseL 2 verts).map f2).sum,
       ((chooseL 2 verts).map f3).sum, ((chooseL 2 verts).map f4).sum) := by
  unfold evalLinEdgePairSums
  suffices h : ∀ (ps : List (List (FVert N))) (a b c d : ℕ),
      ps.foldl (fun acc P => match P with
        | [u, v] =>
          let (wLo, wHi) := tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))
          (if fvAdj u v then acc.1 + wLo else acc.1, acc.2.1 + wLo,
           if fvAdj u v then acc.2.2.1 + wHi else acc.2.2.1, acc.2.2.2 + wHi)
        | _ => acc) (a, b, c, d) =
      (a + (ps.map (fun P => match P with | [u, v] => if fvAdj u v then (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).1 else 0 | _ => 0)).sum,
       b + (ps.map (fun P => match P with | [u, v] => (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).1 | _ => 0)).sum,
       c + (ps.map (fun P => match P with | [u, v] => if fvAdj u v then (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).2 else 0 | _ => 0)).sum,
       d + (ps.map (fun P => match P with | [u, v] => (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).2 | _ => 0)).sum) by
    simpa using h (chooseL 2 verts) 0 0 0 0
  intro ps
  induction ps with
  | nil => intro a b c d; simp
  | cons P ps ih =>
    intro a b c d
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩
    · simp [ih]
    · simp [ih]
    · dsimp only
      rcases hlu : tree.lookup (0, 0) (fvSumSig (remWoPair u v verts)) with ⟨wLo, wHi⟩
      cases hadj : fvAdj u v
      · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        simp only [hlu, Nat.zero_add, Nat.add_assoc]
      · simp only [hadj, ↓reduceIte]
        rw [ih]
        simp only [hlu, Nat.add_assoc]
    · simp [ih]

open Classical in
private lemma evalPrepItem_linEdgeZero (rc : RawCert) (h2 : 2 ≤ rc.N) (h16 : rc.N ≤ 16)
    (hlo_pos : 0 < rc.rho_lo_den) (hhi_pos : 0 < rc.rho_hi_den)
    (c : ℕ) (isLo : Bool) (wNum wDen : ℕ) (hw_pos : 0 < wDen)
    (dflt : FVert rc.N) :
    let pc := prepCert rc
    let verts := fverts rc.N (mkCodeBT rc.N c)
    let nums := evalPrepItem pc verts (fvEdgeCount verts) dflt (prepItem (.linEdgeZero isLo wNum wDen))
    let dens := certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den (.linEdgeZero isLo wNum wDen)
    nums.length = dens.length ∧
    (List.zipWith (fun (z : ℤ) (d : ℕ) => (z : ℚ) / (d : ℚ)) nums dens).sum =
      evalCertItemQ rc (.linEdgeZero isLo wNum wDen) (codeGraph rc.N c) := by
  dsimp only
  set verts := fverts rc.N (mkCodeBT rc.N c)
  set G := codeGraph rc.N c
  have hverts_nd : verts.Nodup := List.Nodup.of_map FVert.idx (fverts_idx_nodup rc.N _)
  have hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx) :=
    fverts_codeGraph_adj h16
  have hsum_adj : (∑ ψ : Fin 2 ↪ Fin rc.N, if G.Adj (ψ 0) (ψ 1) then (1 : ℚ) else 0) =
      2 * (fvEdgeCount verts : ℚ) := by
    let eqv : (Fin 2 ↪ {x : FVert rc.N // x ∈ verts}) ≃ (Fin 2 ↪ Fin rc.N) :=
      { toFun := fun η => η.trans (fvertsEquivFin rc.N c).toEmbedding
        invFun := fun φ => φ.trans (fvertsEquivFin rc.N c).symm.toEmbedding
        left_inv := fun η => by ext i; exact congrArg Subtype.val ((fvertsEquivFin rc.N c).left_inv (η i))
        right_inv := fun φ => by ext i; exact congrArg Fin.val ((fvertsEquivFin rc.N c).right_inv (φ i)) }
    rw [← Fintype.sum_equiv eqv _ (fun ψ => if G.Adj (ψ 0) (ψ 1) then (1 : ℚ) else 0) (fun _ => rfl)]
    have hch := sum_fin_emb_eq_chooseL_list 2 verts hverts_nd
      (fun η => if G.Adj (η 0).1.idx (η 1).1.idx then (1 : ℚ) else 0)
      (fun P => match P with | [u, v] => if fvAdj u v then (1 : ℚ) else 0 | _ => 0)
      (fun P => by
        have hlen := mem_chooseL_length P.2
        rcases hP : P.1 with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> try (simp [hP] at hlen)
        have hu : u ∈ verts := mem_chooseL_subset P.2 (by simp [hP])
        have hv : v ∈ verts := mem_chooseL_subset P.2 (by simp [hP])
        simp only [embOfChooseL, embOfList_apply, hP]
        rw [hverts_adj u hu v hv]
        by_cases hadj : G.Adj u.idx v.idx <;> simp [hadj])
      (fun τ η => by
        have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
        rcases hfin2 (τ 0) with h0 | h0 <;> rcases hfin2 (τ 1) with h1 | h1
        · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
        · simp [h0, h1]
        · simp [h0, h1, G.adj_comm]
        · exact absurd (τ.injective (h0.trans h1.symm)) (by decide))
    have hch2 : ((chooseL 2 verts).map (fun P => match P with | [u, v] => if fvAdj u v then (1 : ℚ) else 0 | _ => 0)).sum =
        (fvEdgeCount verts : ℚ) := by
      rw [← chooseL_two_fvEdgeCount verts]
      clear hch
      induction chooseL 2 verts with
      | nil => simp
      | cons P ps ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
        congr 1
        rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩
        · simp
        · simp
        · by_cases hfv : fvAdj u v <;> simp [hfv]
        · simp
    have hcongr_eqv : (∑ x : Fin 2 ↪ {x : FVert rc.N // x ∈ verts},
          if G.Adj ((eqv x) 0) ((eqv x) 1) then (1 : ℚ) else 0) =
        ∑ η : Fin 2 ↪ {x : FVert rc.N // x ∈ verts},
          if G.Adj (η 0).1.idx (η 1).1.idx then (1 : ℚ) else 0 := rfl
    rw [hcongr_eqv, hch, hch2]
    norm_num
  have hcard : (Fintype.card (Fin 2 ↪ Fin rc.N) : ℚ) = (rc.N : ℚ) * ((rc.N : ℚ) - 1) := by
    rw [card_fin_emb_fin, Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_one]
    ring
  have hN0 : (rc.N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : ((rc.N - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw0 : (wDen : ℚ) ≠ 0 := by exact_mod_cast hw_pos.ne'
  have hlo0 : (rc.rho_lo_den : ℚ) ≠ 0 := by exact_mod_cast hlo_pos.ne'
  have hhi0 : (rc.rho_hi_den : ℚ) ≠ 0 := by exact_mod_cast hhi_pos.ne'
  have hN1_eq : ((rc.N - 1 : ℕ) : ℚ) = (rc.N : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have havg_eval : ∀ (rho sgn : ℚ),
      evalLinEdge 0 (fun _ => (wNum : ℚ) / wDen) rho sgn G =
        sgn * (((wNum : ℚ) / wDen) * ((2 * (fvEdgeCount verts : ℚ) - rho * ((rc.N : ℚ) * ((rc.N : ℚ) - 1))) /
          ((rc.N : ℚ) * ((rc.N : ℚ) - 1)))) := by
    intro rho sgn
    unfold evalLinEdge embAvg
    have hsum_inner : (∑ ψ : Fin 2 ↪ Fin rc.N,
        ((wNum : ℚ) / wDen) * ((if G.Adj (ψ ⟨0, by omega⟩) (ψ ⟨0 + 1, by omega⟩) then (1 : ℚ) else 0) - rho)) =
        ((wNum : ℚ) / wDen) * (2 * (fvEdgeCount verts : ℚ) - rho * ((rc.N : ℚ) * ((rc.N : ℚ) - 1))) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard, show (∑ ψ : Fin 2 ↪ Fin rc.N, if G.Adj (ψ ⟨0, by omega⟩) (ψ ⟨0 + 1, by omega⟩) then (1 : ℚ) else 0) =
          ∑ ψ : Fin 2 ↪ Fin rc.N, if G.Adj (ψ 0) (ψ 1) then (1 : ℚ) else 0 from rfl, hsum_adj]
      ring
    rw [hsum_inner, hcard, mul_div_assoc]
  cases isLo
  · refine ⟨rfl, ?_⟩
    dsimp only [prepCert, evalPrepItem, prepItem, certItemDens, evalCertItemQ]
    rw [havg_eval]
    simp only [Bool.false_eq_true, ↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.sum_cons, List.sum_nil, add_zero]
    push_cast
    rw [hN1_eq]
    field_simp [hN0, hN1, hw0, hhi0]
    ring
  · refine ⟨rfl, ?_⟩
    dsimp only [prepCert, evalPrepItem, prepItem, certItemDens, evalCertItemQ]
    rw [havg_eval]
    simp only [↓reduceIte, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
      List.sum_nil, add_zero]
    push_cast
    rw [hN1_eq]
    field_simp [hN0, hN1, hw0, hlo0]

private lemma embAvg_const {α β : Type*} [Fintype α] [Fintype β] [Nonempty (α ↪ β)] (c : ℚ) :
    embAvg α β (fun _ => c) = c := by
  unfold embAvg
  have hpos : (Fintype.card (α ↪ β) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hpos]

open Classical in
private lemma evalPrepItem_linEdgePair (rc : RawCert) (h2 : 2 ≤ rc.N) (h16 : rc.N ≤ 16)
    (hlo_pos : 0 < rc.rho_lo_den) (hhi_pos : 0 < rc.rho_hi_den)
    (c m dLo dHi : ℕ) (hm : m + 2 = rc.N) (hdLo : 0 < dLo) (hdHi : 0 < dHi)
    (tree : SigBST (ℕ × ℕ)) (dflt : FVert rc.N) :
    let pc := prepCert rc
    let verts := fverts rc.N (mkCodeBT rc.N c)
    let nums := evalPrepItem pc verts (fvEdgeCount verts) dflt (prepItem (.linEdgePair m dLo dHi tree))
    let dens := certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den (.linEdgePair m dLo dHi tree)
    nums.length = dens.length ∧
    (List.zipWith (fun (z : ℤ) (d : ℕ) => (z : ℚ) / (d : ℚ)) nums dens).sum =
      evalCertItemQ rc (.linEdgePair m dLo dHi tree) (codeGraph rc.N c) := by
  dsimp only
  set verts := fverts rc.N (mkCodeBT rc.N c)
  set G := codeGraph rc.N c
  have hverts_len : verts.length = rc.N := fverts_length rc.N _
  have hverts_nd : verts.Nodup := List.Nodup.of_map FVert.idx (fverts_idx_nodup rc.N _)
  have hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup rc.N _
  have hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx) :=
    fverts_codeGraph_adj h16
  let flip : Fin (m + 2) ≃ Fin (2 + m) :=
    { toFun := fun i => if hi : i.1 < m then ⟨2 + i.1, by omega⟩ else ⟨i.1 - m, by omega⟩
      invFun := fun i => if hi : i.1 < 2 then ⟨m + i.1, by omega⟩ else ⟨i.1 - 2, by omega⟩
      left_inv := fun i => by
        by_cases hi : i.1 < m
        · have hnot : ¬ (2 + i.1 < 2) := by omega
          simp [hi, hnot]
        · have hlt : i.1 - m < 2 := by omega
          simp [hi, hlt, show m + (i.1 - m) = i.1 by omega]
      right_inv := fun i => by
        by_cases hi : i.1 < 2
        · have hnot : ¬ (m + i.1 < m) := by omega
          simp [hi, hnot]
        · have hlt : i.1 - 2 < m := by omega
          simp [hi, hlt, show 2 + (i.1 - 2) = i.1 by omega] }
  have h_emb_eval : ∀ (f : ℕ → ℚ) (rho sgn : ℚ)
      (hf_iso : ∀ (G₁ G₂ : SimpleGraph (Fin m)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
        G₁ ≃g G₂ → f (graphToCode m G₁) = f (graphToCode m G₂))
      (fL : List (FVert rc.N) → ℚ)
      (hfL : ∀ u v, u ∈ verts → v ∈ verts → u.idx ≠ v.idx →
        ∀ Φ_rem : Fin m ↪ Fin rc.N, (∀ i : Fin m, ∃ z ∈ remWoPair u v verts, Φ_rem i = z.idx) →
        f (graphToCode m (G.comap Φ_rem)) = fL [u, v]),
      evalLinEdge m f rho sgn G =
        sgn * (((chooseL 2 verts).map (fun P => match P with
          | [u, v] => 2 * fL [u, v] * ((if fvAdj u v then (1 : ℚ) else 0) - rho)
          | _ => 0)).sum / ((rc.N : ℚ) * ((rc.N : ℚ) - 1))) := by
    intro f rho sgn hf_iso fL hfL
    unfold evalLinEdge
    rw [embAvg_fin_equiv flip]
    rw [embAvg_split_head 2 m (by rw [Fintype.card_fin]; omega)]
    have hsplit_inner : ∀ e : Fin 2 ↪ Fin rc.N,
        embAvg (Fin m) {x : Fin rc.N // x ∉ Finset.univ.image e} (fun η =>
          f (codeOfEmb G (embTake m (m + 2) (by omega) (flip.toEmbedding.trans (joinEmb e η)))) *
          ((if G.Adj ((flip.toEmbedding.trans (joinEmb e η)) ⟨m, by omega⟩)
              ((flip.toEmbedding.trans (joinEmb e η)) ⟨m + 1, by omega⟩) then (1 : ℚ) else 0) - rho)) =
        embAvg (Fin m) {x : Fin rc.N // x ∉ Finset.univ.image e} (fun η =>
          f (graphToCode m (G.comap (η.trans (Function.Embedding.subtype _)))) *
          ((if G.Adj (e 0) (e 1) then (1 : ℚ) else 0) - rho)) := by
      intro e
      congr 1; ext η
      have hnot_m : ¬ (m < m) := Nat.lt_irrefl m
      have hnot_m1 : ¬ (m + 1 < m) := by omega
      have he0 : (flip.toEmbedding.trans (joinEmb e η)) ⟨m, by omega⟩ = e 0 := by
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, flip, Equiv.coe_fn_mk,
          hnot_m, ↓reduceDIte]
        have hm2 : m - m < 2 := by omega
        change (if h : m - m < 2 then e ⟨m - m, h⟩ else _) = e 0
        simp
      have he1 : (flip.toEmbedding.trans (joinEmb e η)) ⟨m + 1, by omega⟩ = e 1 := by
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, flip, Equiv.coe_fn_mk,
          hnot_m1, ↓reduceDIte]
        have hm2 : (m + 1) - m < 2 := by omega
        change (if h : (m + 1) - m < 2 then e ⟨(m + 1) - m, h⟩ else _) = e 1
        simp [show (m + 1) - m = 1 by omega]
      have htake : embTake m (m + 2) (by omega) (flip.toEmbedding.trans (joinEmb e η)) =
          η.trans (Function.Embedding.subtype _) := by
        apply Function.Embedding.ext
        intro i
        have hi : i.1 < m := i.isLt
        have hnot2 : ¬ (2 + i.1 < 2) := by omega
        simp only [embTake, Function.Embedding.coeFn_mk, Function.Embedding.trans_apply,
          flip, Equiv.coe_fn_mk, hi, ↓reduceDIte, Function.Embedding.coe_subtype]
        change (if h : 2 + i.1 < 2 then _ else (η ⟨2 + i.1 - 2, _⟩).1) = (η i).1
        simp [hnot2]
      rw [he0, he1, htake]
      rfl
    simp_rw [hsplit_inner]
    rw [embAvg_fverts_equiv (N := rc.N) (c := c)]
    have hcard2 : (Fintype.card (Fin 2 ↪ {x : FVert rc.N // x ∈ verts}) : ℚ) =
        (rc.N : ℚ) * ((rc.N : ℚ) - 1) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_congr (fvertsEquivFin rc.N c),
        Fintype.card_fin, Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have hinner_const : ∀ (P : {P : List (FVert rc.N) // P ∈ chooseL 2 verts}) (τ : Equiv.Perm (Fin 2)),
        let e : Fin 2 ↪ Fin rc.N :=
          ((τ.toEmbedding).trans (embOfChooseL verts hverts_nd P)).trans (fvertsEquivFin rc.N c).toEmbedding
        embAvg (Fin m) {x : Fin rc.N // x ∉ Finset.univ.image e} (fun η =>
          f (graphToCode m (G.comap (η.trans (Function.Embedding.subtype _)))) *
          ((if G.Adj (e 0) (e 1) then (1 : ℚ) else 0) - rho)) =
        match P.1 with
        | [u, v] => fL [u, v] * ((if fvAdj u v then (1 : ℚ) else 0) - rho)
        | _ => 0 := by
      rintro ⟨P_val, hP_mem⟩ τ e
      have hP_len := mem_chooseL_length hP_mem
      rcases P_val with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> try (simp at hP_len)
      dsimp only
      have hu : u ∈ verts := mem_chooseL_subset hP_mem (by simp)
      have hv : v ∈ verts := mem_chooseL_subset hP_mem (by simp)
      have huv_ne : u.idx ≠ v.idx := by
        have hP_nd := mem_chooseL_nodup hverts_nd hP_mem
        have hne : u ≠ v := (List.nodup_cons.mp hP_nd).1 |> fun h1 => by simpa using h1
        intro heq
        obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
        obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
        have hi : (verts.map FVert.idx)[iu]'(by simp [hiu]) = (verts.map FVert.idx)[iv]'(by simp [hiv]) := by
          simpa using heq
        exact hne (by simp [hverts_nd_idx.getElem_inj_iff.mp hi])
      have he_im : Finset.univ.image e = {u.idx, v.idx} := by
        ext x
        simp only [e, Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, embOfChooseL, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
          rcases hfin2 (τ i) with h0 | h1
          · left; rw [h0]; rfl
          · right; rw [h1]; rfl
        · rintro (rfl | rfl)
          · refine ⟨τ.symm ⟨0, by decide⟩, ?_⟩
            rw [Equiv.apply_symm_apply]; rfl
          · refine ⟨τ.symm ⟨1, by decide⟩, ?_⟩
            rw [Equiv.apply_symm_apply]; rfl
      have hrem_len : (remWoPair u v verts).length = m := by
        have hnd_r := remWoPair_nodup u v verts hverts_nd
        have h1 : (remWoPair u v verts).length = (remWoPair u v verts).toFinset.card :=
          (List.toFinset_card_of_nodup hnd_r).symm
        have h2 := remWoPair_toFinset u v verts hverts_nd_idx hu hv
        have hsub : ([u, v] : List (FVert rc.N)).toFinset ⊆ verts.toFinset := by
          intro z hz; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
        have huv_card : ([u, v] : List (FVert rc.N)).toFinset.card = 2 := by
          have hne : u ≠ v := fun heq => huv_ne (congrArg FVert.idx heq)
          simp [Finset.card_insert_of_notMem, hne]
        rw [h1, h2, Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hverts_nd, hverts_len, huv_card]
        omega
      have hrem_nd : ((remWoPair u v verts).map FVert.idx).Nodup :=
        hverts_nd_idx.sublist (List.filter_sublist.map FVert.idx)
      have hrem_not : ∀ z ∈ remWoPair u v verts, z.idx ∉ Finset.univ.image e := fun z hz => by
        rw [he_im, Finset.mem_insert, Finset.mem_singleton, not_or]
        have hz' : z ∈ (remWoPair u v verts).toFinset := List.mem_toFinset.mpr hz
        rw [remWoPair_toFinset u v verts hverts_nd_idx hu hv, Finset.mem_sdiff] at hz'
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz'
        constructor <;> intro hbad
        · obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp hz'.1
          obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
          have hi : (verts.map FVert.idx)[iz]'(by simp [hiz]) = (verts.map FVert.idx)[iu]'(by simp [hiu]) := by
            simpa using hbad
          exact hz'.2.1 (by simp [hverts_nd_idx.getElem_inj_iff.mp hi])
        · obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp hz'.1
          obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
          have hi : (verts.map FVert.idx)[iz]'(by simp [hiz]) = (verts.map FVert.idx)[iv]'(by simp [hiv]) := by
            simpa using hbad
          exact hz'.2.2 (by simp [hverts_nd_idx.getElem_inj_iff.mp hi])
      let Φ_sub : Fin m ↪ {x : Fin rc.N // x ∉ Finset.univ.image e} :=
        { toFun := fun i => ⟨((remWoPair u v verts)[i.1]'(by omega)).idx,
            hrem_not _ (List.getElem_mem _)⟩
          inj' := fun i₁ i₂ heq => by
            have hval := congrArg Subtype.val heq
            have hi : ((remWoPair u v verts).map FVert.idx)[i₁.1]'(by simp [hrem_len]) =
                ((remWoPair u v verts).map FVert.idx)[i₂.1]'(by simp [hrem_len]) := by simpa using hval
            exact Fin.ext (hrem_nd.getElem_inj_iff.mp hi) }
      let Φ_rem : Fin m ↪ Fin rc.N := Φ_sub.trans (Function.Embedding.subtype _)
      have hcard_rem : Fintype.card {x : Fin rc.N // x ∉ Finset.univ.image e} = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
          Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
        omega
      haveI : Nonempty (Fin m ↪ {x : Fin rc.N // x ∉ Finset.univ.image e}) := ⟨Φ_sub⟩
      have hconst_η : ∀ η : Fin m ↪ {x : Fin rc.N // x ∉ Finset.univ.image e},
          f (graphToCode m (G.comap (η.trans (Function.Embedding.subtype _)))) = fL [u, v] := by
        intro η
        have hbij_η : Function.Bijective η :=
          (Fintype.bijective_iff_injective_and_card η).mpr ⟨η.injective, by rw [Fintype.card_fin, hcard_rem]⟩
        have hbij_Φ : Function.Bijective Φ_sub :=
          (Fintype.bijective_iff_injective_and_card Φ_sub).mpr ⟨Φ_sub.injective, by rw [Fintype.card_fin, hcard_rem]⟩
        let π : Fin m ≃ Fin m := (Equiv.ofBijective η hbij_η).trans (Equiv.ofBijective Φ_sub hbij_Φ).symm
        have hiso : G.comap (η.trans (Function.Embedding.subtype _)) ≃g G.comap Φ_rem :=
          { toEquiv := π
            map_rel_iff' := fun {a b} => by
              have hπ : ∀ i : Fin m, Φ_sub (π i) = η i := fun i =>
                (Equiv.ofBijective Φ_sub hbij_Φ).apply_symm_apply _
              have ha := congrArg Subtype.val (hπ a)
              have hb := congrArg Subtype.val (hπ b)
              simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply,
                Function.Embedding.coe_subtype, Φ_rem]
              rw [ha, hb] }
        rw [hf_iso _ _ hiso]
        exact hfL u v hu hv huv_ne Φ_rem (fun i => ⟨(remWoPair u v verts)[i.1]'(by omega),
          List.getElem_mem _, rfl⟩)
      have hadj_e : decide (G.Adj (e 0) (e 1)) = fvAdj u v := by
        rw [hverts_adj u hu v hv]
        have h0 : e 0 = u.idx ∨ e 0 = v.idx := by
          have : e 0 ∈ Finset.univ.image e := Finset.mem_image_of_mem e (Finset.mem_univ 0)
          rw [he_im, Finset.mem_insert, Finset.mem_singleton] at this; exact this
        have h1 : e 1 = u.idx ∨ e 1 = v.idx := by
          have : e 1 ∈ Finset.univ.image e := Finset.mem_image_of_mem e (Finset.mem_univ 1)
          rw [he_im, Finset.mem_insert, Finset.mem_singleton] at this; exact this
        have hne_01 : e 0 ≠ e 1 := e.injective.ne (by decide)
        have hprop : G.Adj (e 0) (e 1) ↔ G.Adj u.idx v.idx := by
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
          · exact absurd (h0.trans h1.symm) hne_01
          · rw [h0, h1]
          · rw [h0, h1]; exact ⟨fun h => SimpleGraph.Adj.symm h, fun h => SimpleGraph.Adj.symm h⟩
          · exact absurd (h0.trans h1.symm) hne_01
        simp [hprop]
      have hfn_eq : (fun η : Fin m ↪ {x : Fin rc.N // x ∉ Finset.univ.image e} =>
          f (graphToCode m (G.comap (η.trans (Function.Embedding.subtype _)))) *
          ((if G.Adj (e 0) (e 1) then (1 : ℚ) else 0) - rho)) =
          fun _ => fL [u, v] * ((if fvAdj u v then (1 : ℚ) else 0) - rho) := by
        ext η
        rw [hconst_η η]
        have hif : (if G.Adj (e 0) (e 1) then (1 : ℚ) else 0) = if fvAdj u v then (1 : ℚ) else 0 := by
          by_cases hG : G.Adj (e 0) (e 1)
          · have hfv : fvAdj u v = true := by rw [← hadj_e]; simp [hG]
            simp [hG, hfv]
          · have hfv : fvAdj u v = false := by rw [← hadj_e]; simp [hG]
            simp [hG, hfv]
        rw [hif]
      rw [hfn_eq, embAvg_const]
    have houter : (∑ η : Fin 2 ↪ {x : FVert rc.N // x ∈ verts},
        embAvg (Fin m) {x : Fin rc.N // x ∉ Finset.univ.image (η.trans (fvertsEquivFin rc.N c).toEmbedding)}
          (fun η' => f (graphToCode m (G.comap (η'.trans (Function.Embedding.subtype _)))) *
            ((if G.Adj ((η.trans (fvertsEquivFin rc.N c).toEmbedding) 0)
                ((η.trans (fvertsEquivFin rc.N c).toEmbedding) 1) then (1 : ℚ) else 0) - rho))) =
        ((chooseL 2 verts).map (fun P => match P with
          | [u, v] => 2 * fL [u, v] * ((if fvAdj u v then (1 : ℚ) else 0) - rho)
          | _ => 0)).sum := by
      have hsum_emb := sum_fin_emb_eq_chooseL 2 verts hverts_nd (fun η =>
        embAvg (Fin m) {x : Fin rc.N // x ∉ Finset.univ.image (η.trans (fvertsEquivFin rc.N c).toEmbedding)}
          (fun η' => f (graphToCode m (G.comap (η'.trans (Function.Embedding.subtype _)))) *
            ((if G.Adj ((η.trans (fvertsEquivFin rc.N c).toEmbedding) 0)
                ((η.trans (fvertsEquivFin rc.N c).toEmbedding) 1) then (1 : ℚ) else 0) - rho)))
      rw [hsum_emb]
      have hmap : (chooseL 2 verts).attach.map (fun P =>
          ∑ τ : Equiv.Perm (Fin 2),
            embAvg (Fin m) {x : Fin rc.N // x ∉ Finset.univ.image
              (((τ.toEmbedding).trans (embOfChooseL verts hverts_nd P)).trans (fvertsEquivFin rc.N c).toEmbedding)}
              (fun η' => f (graphToCode m (G.comap (η'.trans (Function.Embedding.subtype _)))) *
                ((if G.Adj ((((τ.toEmbedding).trans (embOfChooseL verts hverts_nd P)).trans
                    (fvertsEquivFin rc.N c).toEmbedding) 0)
                  ((((τ.toEmbedding).trans (embOfChooseL verts hverts_nd P)).trans
                    (fvertsEquivFin rc.N c).toEmbedding) 1) then (1 : ℚ) else 0) - rho))) =
          (chooseL 2 verts).attach.map (fun P => match P.1 with
            | [u, v] => 2 * fL [u, v] * ((if fvAdj u v then (1 : ℚ) else 0) - rho)
            | _ => 0) := by
        refine List.map_congr_left fun P _ => ?_
        have hlen := mem_chooseL_length P.2
        rcases hP : P.1 with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> try (simp [hP] at hlen)
        have hsum_τ : ∑ _τ : Equiv.Perm (Fin 2),
            (match P.1 with | [u, v] => fL [u, v] * ((if fvAdj u v then (1 : ℚ) else 0) - rho) | _ => 0) =
            2 * fL [u, v] * ((if fvAdj u v then (1 : ℚ) else 0) - rho) := by
          rw [hP, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          norm_num; ring
        have hcongr : ∑ τ : Equiv.Perm (Fin 2),
            embAvg (Fin m) {x : Fin rc.N // x ∉ Finset.univ.image
              (((τ.toEmbedding).trans (embOfChooseL verts hverts_nd P)).trans (fvertsEquivFin rc.N c).toEmbedding)}
              (fun η' => f (graphToCode m (G.comap (η'.trans (Function.Embedding.subtype _)))) *
                ((if G.Adj ((((τ.toEmbedding).trans (embOfChooseL verts hverts_nd P)).trans
                    (fvertsEquivFin rc.N c).toEmbedding) 0)
                  ((((τ.toEmbedding).trans (embOfChooseL verts hverts_nd P)).trans
                    (fvertsEquivFin rc.N c).toEmbedding) 1) then (1 : ℚ) else 0) - rho)) =
            ∑ _τ : Equiv.Perm (Fin 2),
              (match P.1 with | [u, v] => fL [u, v] * ((if fvAdj u v then (1 : ℚ) else 0) - rho) | _ => 0) :=
          Finset.sum_congr rfl fun τ _ => hinner_const P τ
        rw [hcongr, hsum_τ]
      rw [hmap]
      exact congrArg List.sum (list_map_attach_val (chooseL 2 verts) (fun Q => match Q with
        | [u, v] => 2 * fL [u, v] * ((if fvAdj u v then (1 : ℚ) else 0) - rho)
        | _ => 0))
    congr 1
    rw [show embAvg (Fin 2) {x : FVert rc.N // x ∈ verts} _ =
      (∑ η : Fin 2 ↪ {x : FVert rc.N // x ∈ verts},
        embAvg (Fin m) {x : Fin rc.N // x ∉ Finset.univ.image (η.trans (fvertsEquivFin rc.N c).toEmbedding)}
          (fun η' => f (graphToCode m (G.comap (η'.trans (Function.Embedding.subtype _)))) *
            ((if G.Adj ((η.trans (fvertsEquivFin rc.N c).toEmbedding) 0)
                ((η.trans (fvertsEquivFin rc.N c).toEmbedding) 1) then (1 : ℚ) else 0) - rho))) /
      (Fintype.card (Fin 2 ↪ {x : FVert rc.N // x ∈ verts}) : ℚ) from rfl]
    rw [houter, hcard2]
  have h_fvSumSig_rem : ∀ (u v : FVert rc.N), u ∈ verts → v ∈ verts → u.idx ≠ v.idx →
      ∀ Φ_rem : Fin m ↪ Fin rc.N, (∀ i : Fin m, ∃ z ∈ remWoPair u v verts, Φ_rem i = z.idx) →
      simpleSumSig m (G.comap Φ_rem) = fvSumSig (remWoPair u v verts) := by
    intro u v hu hv huv_ne Φ_rem hΦ
    have hne : u ≠ v := fun h => huv_ne (congrArg FVert.idx h)
    have hnd_r : (remWoPair u v verts).Nodup := remWoPair_nodup u v verts hverts_nd
    have hnd_r_idx : ((remWoPair u v verts).map FVert.idx).Nodup :=
      hverts_nd_idx.sublist (List.filter_sublist.map FVert.idx)
    have hlen : (remWoPair u v verts).length = m := by
      have h1 : (remWoPair u v verts).length = (remWoPair u v verts).toFinset.card :=
        (List.toFinset_card_of_nodup hnd_r).symm
      have h2 := remWoPair_toFinset u v verts hverts_nd_idx hu hv
      have hsub : ([u, v] : List (FVert rc.N)).toFinset ⊆ verts.toFinset := by
        intro z hz; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
      have huv_card : ([u, v] : List (FVert rc.N)).toFinset.card = 2 := by
        simp [Finset.card_insert_of_notMem, hne]
      rw [h1, h2, Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hverts_nd, hverts_len, huv_card]
      omega
    let Φ_r : Fin m ↪ Fin rc.N :=
      { toFun := fun i => ((remWoPair u v verts)[i.1]'(by omega)).idx
        inj' := fun i₁ i₂ heq => by
          have hi : ((remWoPair u v verts).map FVert.idx)[i₁.1]'(by simp [hlen]) =
              ((remWoPair u v verts).map FVert.idx)[i₂.1]'(by simp [hlen]) := by simpa using heq
          exact Fin.ext (hnd_r_idx.getElem_inj_iff.mp hi) }
    let S_idx := ((remWoPair u v verts).map FVert.idx).toFinset
    have hS_card : S_idx.card = m := by
      rw [List.toFinset_card_of_nodup hnd_r_idx, List.length_map, hlen]
    let f1 : Fin m → {x : Fin rc.N // x ∈ S_idx} := fun i =>
      ⟨Φ_rem i, by
        obtain ⟨z, hz, hzi⟩ := hΦ i
        rw [hzi, List.mem_toFinset, List.mem_map]
        exact ⟨z, hz, rfl⟩⟩
    let f2 : Fin m → {x : Fin rc.N // x ∈ S_idx} := fun i =>
      ⟨Φ_r i, by
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨(remWoPair u v verts)[i.1]'(by omega), List.getElem_mem _, rfl⟩⟩
    have hf1_bij : Function.Bijective f1 :=
      (Fintype.bijective_iff_injective_and_card f1).mpr
        ⟨fun i₁ i₂ h => Φ_rem.injective (congrArg Subtype.val h), by simp [hS_card]⟩
    have hf2_bij : Function.Bijective f2 :=
      (Fintype.bijective_iff_injective_and_card f2).mpr
        ⟨fun i₁ i₂ h => Φ_r.injective (congrArg Subtype.val h), by simp [hS_card]⟩
    let π : Fin m ≃ Fin m := (Equiv.ofBijective f1 hf1_bij).trans (Equiv.ofBijective f2 hf2_bij).symm
    have hiso : G.comap Φ_rem ≃g G.comap Φ_r :=
      { toEquiv := π
        map_rel_iff' := fun {a b} => by
          have hπ : ∀ i : Fin m, f2 (π i) = f1 i := fun i =>
            (Equiv.ofBijective f2 hf2_bij).apply_symm_apply _
          have ha : Φ_r (π a) = Φ_rem a := congrArg Subtype.val (hπ a)
          have hb : Φ_r (π b) = Φ_rem b := congrArg Subtype.val (hπ b)
          simp only [SimpleGraph.comap_adj]
          rw [ha, hb] }
    rw [simpleSumSig_iso _ _ hiso]
    exact (fvSumSig_eq_simpleSumSig G Φ_r (remWoPair u v verts) hlen (fun _ => rfl)
      (fun x hx y hy => hverts_adj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)).symm
  have hlo := h_emb_eval (sigTreeLoFn m dLo tree) ((rc.rho_lo_num : ℚ) / rc.rho_lo_den) 1
    (fun G₁ G₂ _ _ e => by
      unfold sigTreeLoFn
      rw [simpleSumSig_codeGraph_graphToCode, simpleSumSig_codeGraph_graphToCode, simpleSumSig_iso G₁ G₂ e])
    (fun P => match P with
      | [u, v] => ((tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).1 : ℚ) / dLo
      | _ => 0)
    (fun u v hu hv huv_ne Φ_rem hΦ => by
      unfold sigTreeLoFn
      rw [simpleSumSig_codeGraph_graphToCode, h_fvSumSig_rem u v hu hv huv_ne Φ_rem hΦ])
  have hhi := h_emb_eval (sigTreeHiFn m dHi tree) ((rc.rho_hi_num : ℚ) / rc.rho_hi_den) (-1)
    (fun G₁ G₂ _ _ e => by
      unfold sigTreeHiFn
      rw [simpleSumSig_codeGraph_graphToCode, simpleSumSig_codeGraph_graphToCode, simpleSumSig_iso G₁ G₂ e])
    (fun P => match P with
      | [u, v] => ((tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).2 : ℚ) / dHi
      | _ => 0)
    (fun u v hu hv huv_ne Φ_rem hΦ => by
      unfold sigTreeHiFn
      rw [simpleSumSig_codeGraph_graphToCode, h_fvSumSig_rem u v hu hv huv_ne Φ_rem hΦ])
  have hlo_den0 : (rc.rho_lo_den : ℚ) ≠ 0 := by exact_mod_cast hlo_pos.ne'
  have hhi_den0 : (rc.rho_hi_den : ℚ) ≠ 0 := by exact_mod_cast hhi_pos.ne'
  have hdLo0 : (dLo : ℚ) ≠ 0 := by exact_mod_cast hdLo.ne'
  have hdHi0 : (dHi : ℚ) ≠ 0 := by exact_mod_cast hdHi.ne'
  have hN0 : (rc.N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_0 : ((rc.N : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) < rc.N := by exact_mod_cast (by omega : 1 < rc.N)
    linarith
  have hN1_eq : ((rc.N - 1 : ℕ) : ℚ) = (rc.N : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsums := evalLinEdgePairSums_eq verts tree
  dsimp only at hsums
  set f1 : List (FVert rc.N) → ℕ := fun P => match P with
    | [u, v] => if fvAdj u v then (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).1 else 0
    | _ => 0
  set f2 : List (FVert rc.N) → ℕ := fun P => match P with
    | [u, v] => (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).1
    | _ => 0
  set f3 : List (FVert rc.N) → ℕ := fun P => match P with
    | [u, v] => if fvAdj u v then (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).2 else 0
    | _ => 0
  set f4 : List (FVert rc.N) → ℕ := fun P => match P with
    | [u, v] => (tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).2
    | _ => 0
  have hlo_sum : 1 * (((chooseL 2 verts).map (fun P => match P with
      | [u, v] => 2 * (((tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).1 : ℚ) / dLo) *
          ((if fvAdj u v then (1 : ℚ) else 0) - (rc.rho_lo_num : ℚ) / rc.rho_lo_den)
      | _ => 0)).sum / ((rc.N : ℚ) * ((rc.N : ℚ) - 1))) =
      ((2 : ℤ) * ((rc.rho_lo_den * ((chooseL 2 verts).map f1).sum : ℤ) -
        (rc.rho_lo_num * ((chooseL 2 verts).map f2).sum : ℤ)) : ℚ) /
      ((dLo * rc.rho_lo_den * rc.N * (rc.N - 1) : ℕ) : ℚ) := by
    have hpt : (chooseL 2 verts).map (fun P => match P with
        | [u, v] => 2 * (((tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).1 : ℚ) / dLo) *
            ((if fvAdj u v then (1 : ℚ) else 0) - (rc.rho_lo_num : ℚ) / rc.rho_lo_den)
        | _ => 0) =
        (chooseL 2 verts).map (fun P =>
          (2 * ((rc.rho_lo_den : ℚ) * (f1 P : ℚ) - (rc.rho_lo_num : ℚ) * (f2 P : ℚ))) /
            ((dLo : ℚ) * (rc.rho_lo_den : ℚ))) := by
      refine List.map_congr_left fun P _ => ?_
      rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩
      · simp [f1, f2]
      · simp [f1, f2]
      · dsimp only [f1, f2]
        cases fvAdj u v <;> { simp; field_simp [hdLo0, hlo_den0]; try ring }
      · simp [f1, f2]
    rw [one_mul, hpt, list_map_div_sum]
    have hnum_eq : ((chooseL 2 verts).map (fun P =>
        2 * ((rc.rho_lo_den : ℚ) * (f1 P : ℚ) - (rc.rho_lo_num : ℚ) * (f2 P : ℚ)))).sum =
        2 * ((rc.rho_lo_den : ℚ) * (((chooseL 2 verts).map f1).sum : ℚ) -
          (rc.rho_lo_num : ℚ) * (((chooseL 2 verts).map f2).sum : ℚ)) := by
      induction (chooseL 2 verts) with
      | nil => simp
      | cons P ps ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
        rw [ih]; ring
    rw [hnum_eq]
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul]
    rw [hN1_eq]
    field_simp [hdLo0, hlo_den0, hN0, hN1_0]
  have hhi_sum : (-1 : ℚ) * (((chooseL 2 verts).map (fun P => match P with
      | [u, v] => 2 * (((tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).2 : ℚ) / dHi) *
          ((if fvAdj u v then (1 : ℚ) else 0) - (rc.rho_hi_num : ℚ) / rc.rho_hi_den)
      | _ => 0)).sum / ((rc.N : ℚ) * ((rc.N : ℚ) - 1))) =
      ((2 : ℤ) * ((rc.rho_hi_num * ((chooseL 2 verts).map f4).sum : ℤ) -
        (rc.rho_hi_den * ((chooseL 2 verts).map f3).sum : ℤ)) : ℚ) /
      ((dHi * rc.rho_hi_den * rc.N * (rc.N - 1) : ℕ) : ℚ) := by
    have hpt : (chooseL 2 verts).map (fun P => match P with
        | [u, v] => 2 * (((tree.lookup (0, 0) (fvSumSig (remWoPair u v verts))).2 : ℚ) / dHi) *
            ((if fvAdj u v then (1 : ℚ) else 0) - (rc.rho_hi_num : ℚ) / rc.rho_hi_den)
        | _ => 0) =
        (chooseL 2 verts).map (fun P =>
          (2 * ((rc.rho_hi_den : ℚ) * (f3 P : ℚ) - (rc.rho_hi_num : ℚ) * (f4 P : ℚ))) /
            ((dHi : ℚ) * (rc.rho_hi_den : ℚ))) := by
      refine List.map_congr_left fun P _ => ?_
      rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩
      · simp [f3, f4]
      · simp [f3, f4]
      · dsimp only [f3, f4]
        cases fvAdj u v <;> { simp; field_simp [hdHi0, hhi_den0]; try ring }
      · simp [f3, f4]
    rw [hpt, list_map_div_sum]
    have hnum_eq : ((chooseL 2 verts).map (fun P =>
        2 * ((rc.rho_hi_den : ℚ) * (f3 P : ℚ) - (rc.rho_hi_num : ℚ) * (f4 P : ℚ)))).sum =
        2 * ((rc.rho_hi_den : ℚ) * (((chooseL 2 verts).map f3).sum : ℚ) -
          (rc.rho_hi_num : ℚ) * (((chooseL 2 verts).map f4).sum : ℚ)) := by
      induction (chooseL 2 verts) with
      | nil => simp
      | cons P ps ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
        rw [ih]; ring
    rw [hnum_eq]
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul]
    rw [hN1_eq]
    field_simp [hdHi0, hhi_den0, hN0, hN1_0]
    ring
  dsimp only [prepCert, evalPrepItem, prepItem, certItemDens, evalCertItemQ]
  rw [hsums]
  refine ⟨rfl, ?_⟩
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, add_zero]
  rw [hlo, hhi, hlo_sum, hhi_sum]
  simp only [Int.cast_mul, Int.cast_sub]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg₂ (· / ·) (congrArg₂ (· * ·) rfl (congrArg₂ (· - ·) ?_ ?_)) rfl
    · refine congrArg (fun s : ℕ => ((rc.rho_lo_den : ℤ) : ℚ) * ((s : ℤ) : ℚ))
        (congrArg List.sum (List.map_congr_left fun P _ => ?_))
      rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> simp [f1]
    · refine congrArg (fun s : ℕ => ((rc.rho_lo_num : ℤ) : ℚ) * ((s : ℤ) : ℚ))
        (congrArg List.sum (List.map_congr_left fun P _ => ?_))
      rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> simp [f2]
  · refine congrArg₂ (· / ·) (congrArg₂ (· * ·) rfl (congrArg₂ (· - ·) ?_ ?_)) rfl
    · refine congrArg (fun s : ℕ => ((rc.rho_hi_num : ℤ) : ℚ) * ((s : ℤ) : ℚ))
        (congrArg List.sum (List.map_congr_left fun P _ => ?_))
      rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> simp [f4]
    · refine congrArg (fun s : ℕ => ((rc.rho_hi_den : ℤ) : ℚ) * ((s : ℤ) : ℚ))
        (congrArg List.sum (List.map_congr_left fun P _ => ?_))
      rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> simp [f3]

-- ==========================================================================
-- Shared Bridges for `linCut`, `sos`, `sqEdge`, `sqCut`
-- ==========================================================================

private lemma list_sum_map_add {α : Type*} (xs : List α) (f g : α → ℚ) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_map_comm {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    clear f
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [ih]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hadd := list_sum_map_add ys (fun y => f x y) (fun y => (xs.map (fun x' => f x' y)).sum)
    simpa [List.map_cons, List.sum_cons] using hadd.symm

private lemma list_sum_flatten_map {α β : Type*} (xs : List α) (f : α → List β) (g : β → ℚ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_flatMap {α : Type*} (xs : List α) (f : α → List ℚ) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_zipWith_append_eq {α β γ : Type*} (g : α → β → γ)
    (a₁ a₂ : List α) (b₁ b₂ : List β) (h : a₁.length = b₁.length) :
    List.zipWith g (a₁ ++ a₂) (b₁ ++ b₂) = List.zipWith g a₁ b₁ ++ List.zipWith g a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil =>
    cases b₁ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b₁ with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, List.zipWith_cons_cons, ih ys h]

private lemma list_zipWith_flatMap_same {α β γ δ : Type*} (l : List α)
    (f₁ : α → List β) (f₂ : α → List γ) (g : β → γ → δ)
    (hlen : ∀ a ∈ l, (f₁ a).length = (f₂ a).length) :
    List.zipWith g (l.flatMap f₁) (l.flatMap f₂) =
      l.flatMap (fun a => List.zipWith g (f₁ a) (f₂ a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [list_zipWith_append_eq _ _ _ _ _ (hlen a List.mem_cons_self),
      ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx))]

private lemma list_zipWith_map_left_same {α β γ : Type*} (f : β → α → γ) (g : α → β) (l : List α) :
    List.zipWith f (l.map g) l = l.map (fun x => f (g x) x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma list_zipWith_map_map {α β γ δ : Type*} (f : β → γ → δ) (g : α → β) (h : α → γ) (l : List α) :
    List.zipWith f (l.map g) (l.map h) = l.map (fun x => f (g x) (h x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma list_map_filterMap_option_sum {α β : Type*} (l : List α)
    (w : α → Option β) (g : β → ℚ) :
    ((l.filterMap w).map g).sum =
      (l.map (fun x => match w x with | none => 0 | some y => g y)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : w x with
    | none => simp [hx, ih]
    | some y => simp [hx, ih]

private lemma list_map_filterMap_option_sum_nat {α β : Type*} (l : List α)
    (w : α → Option β) (g : β → ℕ) :
    ((l.filterMap w).map g).sum =
      (l.map (fun x => match w x with | none => 0 | some y => g y)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : w x with
    | none => simp [hx, ih]
    | some y => simp [hx, ih]

private lemma list_nat_sum_map_cast {α : Type*} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℚ) = (l.map (fun x => (f x : ℚ))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_nat_sum_map_int_cast {α : Type*} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℤ) = (l.map (fun x => (f x : ℤ))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_sub_sum_eq {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map f).sum - (l.map g).sum = (l.map (fun x => f x - g x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

private lemma list_mul_sum_nat {α : Type*} (c : ℕ) (l : List α) (f : α → ℕ) :
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma foldl_add_pair_eq_sum {α : Type*} (f g : α → ℕ) (xs : List α) :
    xs.foldl (fun (acc : ℕ × ℕ) x => (acc.1 + f x, acc.2 + g x)) (0, 0) =
      ((xs.map f).sum, (xs.map g).sum) := by
  have h : ∀ (init : ℕ × ℕ),
      xs.foldl (fun (acc : ℕ × ℕ) x => (acc.1 + f x, acc.2 + g x)) init =
        (init.1 + (xs.map f).sum, init.2 + (xs.map g).sum) := by
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ext <;> dsimp only <;> omega
  simpa using h (0, 0)

private lemma foldl_add_quad_eq_sum {α : Type*} (f1 f2 f3 f4 : α → ℕ) (xs : List α) :
    xs.foldl (fun (acc : ℕ × ℕ × ℕ × ℕ) x =>
        (acc.1 + f1 x, acc.2.1 + f2 x, acc.2.2.1 + f3 x, acc.2.2.2 + f4 x)) (0, 0, 0, 0) =
      ((xs.map f1).sum, (xs.map f2).sum, (xs.map f3).sum, (xs.map f4).sum) := by
  have h : ∀ (init : ℕ × ℕ × ℕ × ℕ),
      xs.foldl (fun (acc : ℕ × ℕ × ℕ × ℕ) x =>
          (acc.1 + f1 x, acc.2.1 + f2 x, acc.2.2.1 + f3 x, acc.2.2.2 + f4 x)) init =
        (init.1 + (xs.map f1).sum, init.2.1 + (xs.map f2).sum,
         init.2.2.1 + (xs.map f3).sum, init.2.2.2 + (xs.map f4).sum) := by
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ext <;> dsimp only <;> omega
  simpa using h (0, 0, 0, 0)

open Classical in
private noncomputable def remEquiv {N k : ℕ} (verts Φ₀ : List (FVert N))
    (hverts_nd : (verts.map FVert.idx).Nodup)
    (hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx)
    (hΦ_len : Φ₀.length = k)
    (Φ : Fin k ↪ Fin N)
    (hΦ_idx : ∀ i : Fin k, Φ i = (Φ₀[i.1]'(by omega)).idx) :
    {z : FVert N // z ∈ remVerts Φ₀ verts} ≃ {x : Fin N // x ∉ Finset.univ.image Φ} :=
  let f : {z : FVert N // z ∈ remVerts Φ₀ verts} → {x : Fin N // x ∉ Finset.univ.image Φ} :=
    fun z => ⟨z.1.idx, by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      have hrem := (remVerts_mem_iff Φ₀ verts z.1).mp z.2
      apply hrem.2
      rw [← hi, hΦ_idx i, List.mem_map]
      exact ⟨Φ₀[i.1]'(by omega), List.getElem_mem _, rfl⟩⟩
  have hfinj : Function.Injective f := fun z₁ z₂ heq => by
    have hz1 : z₁.1 ∈ verts := (remVerts_sublist Φ₀ verts).subset z₁.2
    have hz2 : z₂.1 ∈ verts := (remVerts_sublist Φ₀ verts).subset z₂.2
    obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp hz1
    obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp hz2
    have heq' : (verts.map FVert.idx)[i₁]'(by simp [hi₁]) =
        (verts.map FVert.idx)[i₂]'(by simp [hi₂]) := by
      simp only [List.getElem_map, h1, h2]
      exact congrArg Subtype.val heq
    have hieq := hverts_nd.getElem_inj_iff.mp heq'
    exact Subtype.ext (by rw [← h1, ← h2]; congr 1)
  have hfsurj : Function.Surjective f := fun ⟨x, hx⟩ => by
    obtain ⟨z, hz, hzx⟩ := List.mem_map.mp (hverts_idx x)
    have hni : z.idx ∉ Φ₀.map FVert.idx := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨w, hw, hwz⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      apply hx
      refine Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [hΦ_idx ⟨i, by omega⟩, hwz, hzx]
    exact ⟨⟨z, (remVerts_mem_iff Φ₀ verts z).mpr ⟨hz, hni⟩⟩, Subtype.ext hzx⟩
  Equiv.ofBijective f ⟨hfinj, hfsurj⟩

@[simp] private lemma remEquiv_val {N k : ℕ} (verts Φ₀ : List (FVert N))
    (hverts_nd : (verts.map FVert.idx).Nodup)
    (hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx)
    (hΦ_len : Φ₀.length = k) (Φ : Fin k ↪ Fin N)
    (hΦ_idx : ∀ i : Fin k, Φ i = (Φ₀[i.1]'(by omega)).idx)
    (z : {z : FVert N // z ∈ remVerts Φ₀ verts}) :
    (remEquiv verts Φ₀ hverts_nd hverts_idx hΦ_len Φ hΦ_idx z).1 = z.1.idx := rfl

open Classical in
private lemma embAvg_head_sum_filter {k d N : ℕ} (hkd : k + d ≤ N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (σ : SimpleGraph (Fin k))
    (H : (Fin (k + d) ↪ Fin N) → ℚ) :
    embAvg (Fin (k + d)) (Fin N) (fun ψ =>
      (if G.comap (embTake k (k + d) (by omega) ψ) = σ then (1 : ℚ) else 0) * H ψ) =
    (∑ Φ : Fin k ↪ Fin N, if G.comap Φ = σ then
      ∑ η : Fin d ↪ {x : Fin N // x ∉ Finset.univ.image Φ}, H (joinEmb Φ η) else 0) /
        (N.descFactorial (k + d) : ℚ) := by
  have hNV : k + d ≤ Fintype.card (Fin N) := by simp [hkd]
  rw [embAvg_split_head k d hNV]
  unfold embAvg
  have hcard_kd : Fintype.card (Fin (k + d) ↪ Fin N) = N.descFactorial (k + d) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hcard_k : Fintype.card (Fin k ↪ Fin N) = N.descFactorial k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hcard_rem : ∀ Φ : Fin k ↪ Fin N,
      Fintype.card (Fin d ↪ {x : Fin N // x ∉ Finset.univ.image Φ}) = (N - k).descFactorial d := by
    intro Φ
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_coe, Finset.card_image_of_injective _ Φ.injective, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have htake : ∀ (Φ : Fin k ↪ Fin N) (η : Fin d ↪ {x : Fin N // x ∉ Finset.univ.image Φ}),
      embTake k (k + d) (by omega) (joinEmb Φ η) = Φ := fun Φ η => by
    ext i; simp [i.isLt]
  have hinner : ∀ Φ : Fin k ↪ Fin N,
      (∑ η : Fin d ↪ {x : Fin N // x ∉ Finset.univ.image Φ},
        (if G.comap (embTake k (k + d) (by omega) (joinEmb Φ η)) = σ then (1 : ℚ) else 0) *
          H (joinEmb Φ η)) / (Fintype.card (Fin d ↪ {x : Fin N // x ∉ Finset.univ.image Φ}) : ℚ) =
      (if G.comap Φ = σ then
        ∑ η : Fin d ↪ {x : Fin N // x ∉ Finset.univ.image Φ}, H (joinEmb Φ η) else 0) /
        ((N - k).descFactorial d : ℚ) := by
    intro Φ
    rw [hcard_rem Φ]
    congr 1
    by_cases hσ : G.comap Φ = σ
    · simp only [hσ, ↓reduceIte]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [htake Φ η]
      simp [hσ]
    · simp only [hσ, ↓reduceIte]
      refine Finset.sum_eq_zero fun η _ => ?_
      rw [htake Φ η]
      simp [hσ]
  simp_rw [hinner]
  rw [← Finset.sum_div, div_div, hcard_k, ← Nat.cast_mul, Nat.mul_comm, ← descFactorial_add N k d]

private def embTake2 {r : ℕ} {U : Type*} (η : Fin (r + 2) ↪ U) : Fin r ↪ U :=
  embTake r (r + 2) (by omega) η

private def embTail2R (r : ℕ) {U : Type*} (η : Fin (r + 2) ↪ U) : Fin 2 ↪ U where
  toFun j := η ⟨r + j.1, by omega⟩
  inj' j₁ j₂ h := Fin.ext (by have := Fin.mk.inj (η.injective h); omega)

private def finEmbSplitR2Equiv (r : ℕ) {U : Type*} [DecidableEq U] :
    (Fin (r + 2) ↪ U) ≃
      {p : (Fin r ↪ U) × (Fin 2 ↪ U) // Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)} where
  toFun η :=
    ⟨(embTake2 η, embTail2R r η), by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, hij⟩
      have := Fin.mk.inj (η.injective hij)
      omega⟩
  invFun p :=
    { toFun := fun i => if hi : i.1 < r then p.1.1 ⟨i.1, hi⟩ else p.1.2 ⟨i.1 - r, by omega⟩
      inj' := fun i₁ i₂ hij => by
        by_cases h1 : i₁.1 < r <;> by_cases h2 : i₂.1 < r
        · simp only [h1, h2, ↓reduceDIte] at hij
          exact Fin.ext (Fin.mk.inj (p.1.1.injective hij))
        · simp only [h1, h2, ↓reduceDIte] at hij
          exfalso
          exact Finset.disjoint_left.mp p.2
            (Finset.mem_image.mpr ⟨⟨i₁.1, h1⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨i₂.1 - r, by omega⟩, Finset.mem_univ _, hij.symm⟩)
        · simp only [h1, h2, ↓reduceDIte] at hij
          exfalso
          exact Finset.disjoint_left.mp p.2
            (Finset.mem_image.mpr ⟨⟨i₂.1, h2⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨i₁.1 - r, by omega⟩, Finset.mem_univ _, hij⟩)
        · simp only [h1, h2, ↓reduceDIte] at hij
          have := Fin.mk.inj (p.1.2.injective hij)
          exact Fin.ext (by omega) }
  left_inv η := by
    apply Function.Embedding.ext; intro i
    by_cases hi : i.1 < r
    · simp only [hi, ↓reduceDIte, Function.Embedding.coeFn_mk]
      rfl
    · simp only [hi, ↓reduceDIte, Function.Embedding.coeFn_mk]
      change η ⟨r + (i.1 - r), _⟩ = η i
      have hle : r ≤ i.1 := Nat.le_of_not_lt hi
      exact congrArg η (Fin.ext (Nat.add_sub_cancel' hle))
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · apply Function.Embedding.ext; intro j
      change (if hi : j.1 < r then p.1.1 ⟨j.1, hi⟩ else p.1.2 ⟨j.1 - r, by omega⟩) = p.1.1 j
      simp [j.isLt]
    · apply Function.Embedding.ext; intro j
      change (if hi : r + j.1 < r then p.1.1 ⟨r + j.1, hi⟩ else p.1.2 ⟨(r + j.1) - r, by omega⟩) = p.1.2 j
      have hnot : ¬ (r + j.1 < r) := by omega
      simp [hnot]

private lemma perm_image_eq_finset {k : ℕ} {V : Type*} [DecidableEq V]
    (Φ : Fin k ↪ V) (e : Equiv.Perm (Fin k)) :
    Finset.univ.image (e.toEmbedding.trans Φ) = Finset.univ.image Φ := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩

private lemma joinEmb_lt {k d : ℕ} {V : Type*} [DecidableEq V] (Φ : Fin k ↪ V)
    (η : Fin d ↪ {x : V // x ∉ Finset.univ.image Φ}) (i : Fin (k + d)) (hi : i.1 < k) :
    joinEmb Φ η i = Φ ⟨i.1, hi⟩ := by
  change (if hi' : i.1 < k then Φ ⟨i.1, hi'⟩ else _) = Φ ⟨i.1, hi⟩
  simp [hi]

private lemma joinEmb_ge {k d : ℕ} {V : Type*} [DecidableEq V] (Φ : Fin k ↪ V)
    (η : Fin d ↪ {x : V // x ∉ Finset.univ.image Φ}) (i : Fin (k + d)) (hi : ¬ i.1 < k) :
    joinEmb Φ η i = (η ⟨i.1 - k, by have := i.isLt; omega⟩).1 := by
  change (if hi' : i.1 < k then _ else (η ⟨i.1 - k, _⟩).1) = _
  simp [hi]

private lemma joinEmb_eq_of_eq_on {N k d : ℕ} {Φ₁ Φ₂ : Fin k ↪ Fin N}
    {η₁ : Fin d ↪ {x : Fin N // x ∉ Finset.univ.image Φ₁}}
    {η₂ : Fin d ↪ {x : Fin N // x ∉ Finset.univ.image Φ₂}}
    (hΦ : ∀ i, Φ₁ i = Φ₂ i) (hη : ∀ j, (η₁ j).1 = (η₂ j).1) :
    joinEmb Φ₁ η₁ = joinEmb Φ₂ η₂ := by
  apply Function.Embedding.ext; intro i
  by_cases hi : i.1 < k
  · simp [joinEmb_lt, hi, hΦ ⟨i.1, hi⟩]
  · simp [joinEmb_ge, hi, hη ⟨i.1 - k, by omega⟩]

private lemma liftRootPerm_joinEmb {N k r : ℕ}
    (Φ : Fin k ↪ Fin N) (e : Equiv.Perm (Fin k))
    (η : Fin r ↪ {x : Fin N // x ∉ Finset.univ.image Φ})
    (η' : Fin r ↪ {x : Fin N // x ∉ Finset.univ.image (e.toEmbedding.trans Φ)})
    (hη : ∀ j, (η' j).1 = (η j).1) :
    (liftRootPerm k r e).toEmbedding.trans (joinEmb Φ η) =
      joinEmb (e.toEmbedding.trans Φ) η' := by
  apply Function.Embedding.ext; intro i
  by_cases hi : i.1 < k
  · have h1 : (liftRootPerm k r e i).1 = (e ⟨i.1, hi⟩).1 := by simp [liftRootPerm, hi]
    have hlt1 : (liftRootPerm k r e i).1 < k := by rw [h1]; exact (e ⟨i.1, hi⟩).isLt
    change joinEmb Φ η (liftRootPerm k r e i) = joinEmb (e.toEmbedding.trans Φ) η' i
    rw [joinEmb_lt Φ η _ hlt1, joinEmb_lt (e.toEmbedding.trans Φ) η' i hi]
    simp [h1]
  · have h1 : liftRootPerm k r e i = i := by simp [liftRootPerm, hi]
    change joinEmb Φ η (liftRootPerm k r e i) = joinEmb (e.toEmbedding.trans Φ) η' i
    rw [h1, joinEmb_ge Φ η i hi, joinEmb_ge (e.toEmbedding.trans Φ) η' i hi]
    exact (hη _).symm

-- ==========================================================================
-- `linCut` Bridge
-- ==========================================================================

private def evalLinCutOne {N : ℕ} (k r : ℕ) (autPvs : List (List ℕ))
    (rootPairs : List (List (FVert N) × List (FVert N))) (dflt : FVert N)
    (sg : LinCutSubgroup) (qi : LinCutQItem) : ℕ × ℕ :=
  rootPairs.foldl (fun acc (Φ₀, rem) =>
    (chooseL r rem).foldl (fun acc2 A =>
      if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then
        acc2
      else
        let abMask := vertMask A
        let rem2 := rem.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)
        match chooseL 2 rem2 with
        | [[u, v]] =>
          autPvs.foldl (fun (tw, tc) pv =>
            let Φ_e := lookupVerts Φ₀ pv dflt
            let ok := if sg.useH then
                findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
              else true
            if ok then (tw + fvCutWeight qi.qTree qi.Dq Φ_e u v, tc + 1) else (tw, tc)) acc2
        | _ => acc2) acc) (0, 0)

private lemma evalLinCutSubgroup_eq_map {N : ℕ} (k r : ℕ) (autPvs : List (List ℕ))
    (rootPairs : List (List (FVert N) × List (FVert N))) (dflt : FVert N)
    (sg : LinCutSubgroup) :
    evalLinCutSubgroup k r autPvs rootPairs dflt sg =
      sg.qItems.map (evalLinCutOne k r autPvs rootPairs dflt sg) := by
  have hgen : ∀ (rps : List (List (FVert N) × List (FVert N)))
      (g : LinCutQItem → ℕ × ℕ),
      rps.foldl (fun acc (Φ₀, rem) =>
        (chooseL r rem).foldl (fun acc2 A =>
          if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then
            acc2
          else
            let abMask := vertMask A
            let rem2 := rem.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)
            match chooseL 2 rem2 with
            | [[u, v]] =>
              autPvs.foldl (fun acc3 pv =>
                let Φ_e := lookupVerts Φ₀ pv dflt
                let ok := if sg.useH then
                    findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
                  else true
                if ok then
                  List.zipWith (fun (tw, tc) qi =>
                    (tw + fvCutWeight qi.qTree qi.Dq Φ_e u v, tc + 1)) acc3 sg.qItems
                else acc3) acc2
            | _ => acc2) acc) (sg.qItems.map g) =
      sg.qItems.map (fun qi =>
        rps.foldl (fun acc (Φ₀, rem) =>
          (chooseL r rem).foldl (fun acc2 A =>
            if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then
              acc2
            else
              let abMask := vertMask A
              let rem2 := rem.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)
              match chooseL 2 rem2 with
              | [[u, v]] =>
                autPvs.foldl (fun (tw, tc) pv =>
                  let Φ_e := lookupVerts Φ₀ pv dflt
                  let ok := if sg.useH then
                      findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
                    else true
                  if ok then (tw + fvCutWeight qi.qTree qi.Dq Φ_e u v, tc + 1) else (tw, tc)) acc2
              | _ => acc2) acc) (g qi)) := by
    intro rps
    induction rps with
    | nil => intro g; rfl
    | cons rp rps ih =>
      intro g
      rcases rp with ⟨Φ₀, rem⟩
      simp only [List.foldl_cons]
      have hmid : ∀ (As : List (List (FVert N))) (g2 : LinCutQItem → ℕ × ℕ),
          As.foldl (fun acc2 A =>
            if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then
              acc2
            else
              let abMask := vertMask A
              let rem2 := rem.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)
              match chooseL 2 rem2 with
              | [[u, v]] =>
                autPvs.foldl (fun acc3 pv =>
                  let Φ_e := lookupVerts Φ₀ pv dflt
                  let ok := if sg.useH then
                      findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
                    else true
                  if ok then
                    List.zipWith (fun (tw, tc) qi =>
                      (tw + fvCutWeight qi.qTree qi.Dq Φ_e u v, tc + 1)) acc3 sg.qItems
                  else acc3) acc2
              | _ => acc2) (sg.qItems.map g2) =
          sg.qItems.map (fun qi =>
            As.foldl (fun acc2 A =>
              if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then
                acc2
              else
                let abMask := vertMask A
                let rem2 := rem.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)
                match chooseL 2 rem2 with
                | [[u, v]] =>
                  autPvs.foldl (fun (tw, tc) pv =>
                    let Φ_e := lookupVerts Φ₀ pv dflt
                    let ok := if sg.useH then
                        findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
                      else true
                    if ok then (tw + fvCutWeight qi.qTree qi.Dq Φ_e u v, tc + 1) else (tw, tc)) acc2
                | _ => acc2) (g2 qi)) := by
        intro As
        induction As with
        | nil => intro g2; rfl
        | cons A As ihA =>
          intro g2
          simp only [List.foldl_cons]
          by_cases hskip : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = true
          · simp only [hskip, ↓reduceIte]
            exact ihA g2
          · have hskip_f : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = false :=
              Bool.eq_false_iff.mpr hskip
            simp only [hskip_f, Bool.false_eq_true, ↓reduceIte]
            set rem2 := rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)
            cases hch : chooseL 2 rem2 with
            | nil => exact ihA g2
            | cons P rest =>
              cases P with
              | nil => exact ihA g2
              | cons u t1 =>
                cases t1 with
                | nil => exact ihA g2
                | cons v t2 =>
                  cases t2 with
                  | cons _ _ => exact ihA g2
                  | nil =>
                    cases rest with
                    | cons _ _ => exact ihA g2
                    | nil =>
                      dsimp only
                      have hin : ∀ (pvs : List (List ℕ)) (g3 : LinCutQItem → ℕ × ℕ),
                          pvs.foldl (fun acc3 pv =>
                            let Φ_e := lookupVerts Φ₀ pv dflt
                            let ok := if sg.useH then
                                findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
                              else true
                            if ok then
                              List.zipWith (fun acc qi =>
                                (acc.1 + fvCutWeight qi.qTree qi.Dq Φ_e u v, acc.2 + 1)) acc3 sg.qItems
                            else acc3) (sg.qItems.map g3) =
                          sg.qItems.map (fun qi =>
                            pvs.foldl (fun acc pv =>
                              let Φ_e := lookupVerts Φ₀ pv dflt
                              let ok := if sg.useH then
                                  findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
                                else true
                              if ok then (acc.1 + fvCutWeight qi.qTree qi.Dq Φ_e u v, acc.2 + 1) else acc) (g3 qi)) := by
                        intro pvs
                        induction pvs with
                        | nil => intro g3; rfl
                        | cons pv pvs ihp =>
                          intro g3
                          simp only [List.foldl_cons]
                          by_cases hok : (if sg.useH then
                              findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
                                (lookupVerts Φ₀ pv dflt) A else true) = true
                          · simp only [hok, ↓reduceIte]
                            rw [list_zipWith_map_left_same]
                            exact ihp (fun qi => ((g3 qi).1 + fvCutWeight qi.qTree qi.Dq (lookupVerts Φ₀ pv dflt) u v, (g3 qi).2 + 1))
                          · have hok_f : (if sg.useH then
                                findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
                                  (lookupVerts Φ₀ pv dflt) A else true) = false := Bool.eq_false_iff.mpr hok
                            simp only [hok_f, Bool.false_eq_true, ↓reduceIte]
                            exact ihp g3
                      rw [hin autPvs g2]
                      exact ihA _
      rw [hmid (chooseL r rem) g]
      exact ih _
  exact hgen rootPairs (fun _ => (0, 0))

private lemma evalLinCutOne_eq_sums {N : ℕ} (k r : ℕ) (autPvs : List (List ℕ))
    (rootPairs : List (List (FVert N) × List (FVert N))) (dflt : FVert N)
    (sg : LinCutSubgroup) (qi : LinCutQItem) :
    evalLinCutOne k r autPvs rootPairs dflt sg qi =
      ((rootPairs.map (fun (Φ₀, rem) =>
        ((chooseL r rem).map (fun A =>
          if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then 0
          else match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
            | [[u, v]] => (autPvs.map (fun pv =>
                let Φ_e := lookupVerts Φ₀ pv dflt
                if (if sg.useH then findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
                then fvCutWeight qi.qTree qi.Dq Φ_e u v else 0)).sum
            | _ => 0)).sum)).sum,
       (rootPairs.map (fun (Φ₀, rem) =>
        ((chooseL r rem).map (fun A =>
          if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then 0
          else match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
            | [[u, v]] => (autPvs.map (fun pv =>
                let Φ_e := lookupVerts Φ₀ pv dflt
                if (if sg.useH then findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
                then 1 else 0)).sum
            | _ => 0)).sum)).sum) := by
  have hgen : ∀ (rps : List (List (FVert N) × List (FVert N))) (init : ℕ × ℕ),
      rps.foldl (fun acc (Φ₀, rem) =>
        (chooseL r rem).foldl (fun acc2 A =>
          if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then
            acc2
          else
            let abMask := vertMask A
            let rem2 := rem.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)
            match chooseL 2 rem2 with
            | [[u, v]] =>
              autPvs.foldl (fun (tw, tc) pv =>
                let Φ_e := lookupVerts Φ₀ pv dflt
                let ok := if sg.useH then
                    findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
                  else true
                if ok then (tw + fvCutWeight qi.qTree qi.Dq Φ_e u v, tc + 1) else (tw, tc)) acc2
            | _ => acc2) acc) init =
      (init.1 + (rps.map (fun (Φ₀, rem) =>
        ((chooseL r rem).map (fun A =>
          if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then 0
          else match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
            | [[u, v]] => (autPvs.map (fun pv =>
                let Φ_e := lookupVerts Φ₀ pv dflt
                if (if sg.useH then findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
                then fvCutWeight qi.qTree qi.Dq Φ_e u v else 0)).sum
            | _ => 0)).sum)).sum,
       init.2 + (rps.map (fun (Φ₀, rem) =>
        ((chooseL r rem).map (fun A =>
          if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then 0
          else match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
            | [[u, v]] => (autPvs.map (fun pv =>
                let Φ_e := lookupVerts Φ₀ pv dflt
                if (if sg.useH then findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
                then 1 else 0)).sum
            | _ => 0)).sum)).sum) := by
    intro rps
    induction rps with
    | nil => intro init; simp
    | cons rp rps ih =>
      intro init
      rcases rp with ⟨Φ₀, rem⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hmid : ∀ (As : List (List (FVert N))) (init2 : ℕ × ℕ),
          As.foldl (fun acc2 A =>
            if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then
              acc2
            else
              let abMask := vertMask A
              let rem2 := rem.filter (fun z => (abMask &&& (1 <<< z.idx.1)) == 0)
              match chooseL 2 rem2 with
              | [[u, v]] =>
                autPvs.foldl (fun (tw, tc) pv =>
                  let Φ_e := lookupVerts Φ₀ pv dflt
                  let ok := if sg.useH then
                      findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
                    else true
                  if ok then (tw + fvCutWeight qi.qTree qi.Dq Φ_e u v, tc + 1) else (tw, tc)) acc2
              | _ => acc2) init2 =
          (init2.1 + (As.map (fun A =>
            if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then 0
            else match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
              | [[u, v]] => (autPvs.map (fun pv =>
                  let Φ_e := lookupVerts Φ₀ pv dflt
                  if (if sg.useH then findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
                  then fvCutWeight qi.qTree qi.Dq Φ_e u v else 0)).sum
              | _ => 0)).sum,
           init2.2 + (As.map (fun A =>
            if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then 0
            else match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
              | [[u, v]] => (autPvs.map (fun pv =>
                  let Φ_e := lookupVerts Φ₀ pv dflt
                  if (if sg.useH then findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
                  then 1 else 0)).sum
              | _ => 0)).sum) := by
        intro As
        induction As with
        | nil => intro init2; simp
        | cons A As ihA =>
          intro init2
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          by_cases hskip : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = true
          · simp only [hskip, ↓reduceIte]
            rw [ihA]
            ext <;> dsimp only <;> omega
          · have hskip_f : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = false :=
              Bool.eq_false_iff.mpr hskip
            simp only [hskip_f, Bool.false_eq_true, ↓reduceIte]
            cases hch : chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
            | nil => rw [ihA]; ext <;> dsimp only <;> omega
            | cons P rest =>
              cases P with
              | nil => rw [ihA]; ext <;> dsimp only <;> omega
              | cons u t1 =>
                cases t1 with
                | nil => rw [ihA]; ext <;> dsimp only <;> omega
                | cons v t2 =>
                  cases t2 with
                  | cons _ _ => rw [ihA]; ext <;> dsimp only <;> omega
                  | nil =>
                    cases rest with
                    | cons _ _ => rw [ihA]; ext <;> dsimp only <;> omega
                    | nil =>
                      dsimp only
                      have hin : ∀ (pvs : List (List ℕ)) (init3 : ℕ × ℕ),
                          pvs.foldl (fun acc3 pv =>
                            let Φ_e := lookupVerts Φ₀ pv dflt
                            let ok := if sg.useH then
                                findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A
                              else true
                            if ok then (acc3.1 + fvCutWeight qi.qTree qi.Dq Φ_e u v, acc3.2 + 1) else acc3) init3 =
                          (init3.1 + (pvs.map (fun pv =>
                            let Φ_e := lookupVerts Φ₀ pv dflt
                            if (if sg.useH then findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
                            then fvCutWeight qi.qTree qi.Dq Φ_e u v else 0)).sum,
                           init3.2 + (pvs.map (fun pv =>
                            let Φ_e := lookupVerts Φ₀ pv dflt
                            if (if sg.useH then findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
                            then 1 else 0)).sum) := by
                        intro pvs
                        induction pvs with
                        | nil => intro init3; simp
                        | cons pv pvs ihp =>
                          intro init3
                          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
                          by_cases hok : (if sg.useH then
                              findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
                                (lookupVerts Φ₀ pv dflt) A else true) = true
                          · simp only [hok, ↓reduceIte]
                            rw [ihp]; ext <;> dsimp only <;> omega
                          · have hok_f : (if sg.useH then
                                findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
                                  (lookupVerts Φ₀ pv dflt) A else true) = false := Bool.eq_false_iff.mpr hok
                            simp only [hok_f, Bool.false_eq_true, ↓reduceIte]
                            rw [ihp]; ext <;> dsimp only <;> omega
                      rw [hin autPvs init2, ihA]
                      ext <;> dsimp only <;> omega
      rw [hmid (chooseL r rem) init, ih]
      ext <;> dsimp only <;> omega
  simpa [evalLinCutOne] using hgen rootPairs (0, 0)

open Classical in
private lemma embAvg_head_sum_filter_assoc {k d n N : ℕ} (hn : n = k + d) (hnN : n ≤ N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (σ : SimpleGraph (Fin k))
    (H : (Fin n ↪ Fin N) → ℚ) :
    embAvg (Fin n) (Fin N) (fun ψ =>
      (if G.comap (embTake k n (by omega) ψ) = σ then (1 : ℚ) else 0) * H ψ) =
    (∑ Φ : Fin k ↪ Fin N, if G.comap Φ = σ then
      ∑ η : Fin d ↪ {x : Fin N // x ∉ Finset.univ.image Φ},
        H ((finCongr hn).toEmbedding.trans (joinEmb Φ η)) else 0) /
      (N.descFactorial n : ℚ) := by
  let eqv : (Fin n ↪ Fin N) ≃ (Fin (k + d) ↪ Fin N) :=
    { toFun := fun ψ => (finCongr hn).symm.toEmbedding.trans ψ
      invFun := fun ψ' => (finCongr hn).toEmbedding.trans ψ'
      left_inv := fun ψ => by apply Function.Embedding.ext; intro i; simp
      right_inv := fun ψ' => by apply Function.Embedding.ext; intro i; simp }
  have htake : ∀ ψ' : Fin (k + d) ↪ Fin N,
      embTake k n (by omega) ((finCongr hn).toEmbedding.trans ψ') =
        embTake k (k + d) (by omega) ψ' := fun ψ' => by
    apply Function.Embedding.ext; intro i; rfl
  have hdesc : N.descFactorial n = N.descFactorial (k + d) := by rw [hn]
  have havg : embAvg (Fin n) (Fin N) (fun ψ =>
      (if G.comap (embTake k n (by omega) ψ) = σ then (1 : ℚ) else 0) * H ψ) =
      embAvg (Fin (k + d)) (Fin N) (fun ψ' =>
        (if G.comap (embTake k (k + d) (by omega) ψ') = σ then (1 : ℚ) else 0) *
          H ((finCongr hn).toEmbedding.trans ψ')) := by
    unfold embAvg
    have hc1 : Fintype.card (Fin n ↪ Fin N) = N.descFactorial n := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have hc2 : Fintype.card (Fin (k + d) ↪ Fin N) = N.descFactorial (k + d) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    rw [hc1, hc2, hdesc]
    congr 1
    exact (Fintype.sum_equiv eqv.symm _ _ fun ψ' => by
      dsimp only [eqv, Equiv.coe_fn_symm_mk]
      simp only [htake ψ']).symm
  rw [havg, embAvg_head_sum_filter (k := k) (d := d) (by omega) G σ
    (fun ψ' => H ((finCongr hn).toEmbedding.trans ψ')), ← hdesc]

open Classical in
private lemma linCut_aut_bij {k cσ m : ℕ}
    (e_aut : Fin m ≃ (codeGraph k cσ ≃g codeGraph k cσ))
    (F : Equiv.Perm (Fin k) → ℚ) :
    (∑ e : Equiv.Perm (Fin k),
      if (∀ a b : Fin k, (codeGraph k cσ).Adj (e a) (e b) ↔ (codeGraph k cσ).Adj a b) then
        F e
      else 0) =
    ∑ j : Fin m, F (e_aut j).toEquiv := by
  let S := Finset.univ.filter (fun e : Equiv.Perm (Fin k) =>
    ∀ a b : Fin k, (codeGraph k cσ).Adj (e a) (e b) ↔ (codeGraph k cσ).Adj a b)
  let eqvG : {e : Equiv.Perm (Fin k) //
      ∀ a b : Fin k, (codeGraph k cσ).Adj (e a) (e b) ↔ (codeGraph k cσ).Adj a b} ≃
      (codeGraph k cσ ≃g codeGraph k cσ) :=
    { toFun := fun ⟨e, he⟩ => ⟨e, fun {a b} => he a b⟩
      invFun := fun e => ⟨e.toEquiv, fun a b => e.map_rel_iff⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun e => by ext x; rfl }
  have h1 : (∑ e : Equiv.Perm (Fin k),
      if (∀ a b : Fin k, (codeGraph k cσ).Adj (e a) (e b) ↔ (codeGraph k cσ).Adj a b) then
        F e
      else 0) =
      ∑ e : {e : Equiv.Perm (Fin k) //
        ∀ a b : Fin k, (codeGraph k cσ).Adj (e a) (e b) ↔ (codeGraph k cσ).Adj a b},
        F e.1 := by
    rw [← Finset.sum_subtype S (fun _ => by simp [S]) F, Finset.sum_filter]
  rw [h1]
  exact (Fintype.sum_equiv (e_aut.trans eqvG.symm) _ (fun e => F e.1) (fun j => rfl)).symm

open Classical in
private lemma linCut_rem2_spec {N r : ℕ} {rem A : List (FVert N)}
    (hrem_nd : rem.Nodup) (hrem_nd_idx : (rem.map FVert.idx).Nodup)
    (hrem_len : rem.length = r + 2) (hA : A ∈ chooseL r rem) :
    ∃ u v : FVert N,
      rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0) = [u, v] ∧
      u ∈ rem ∧ v ∈ rem ∧ u ∉ A ∧ v ∉ A ∧ u ≠ v ∧
      chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) = [[u, v]] := by
  set rem2 := rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)
  have hrem2_nd : rem2.Nodup := hrem_nd.sublist List.filter_sublist
  have hrem2_mem : ∀ z, z ∈ rem2 ↔ z ∈ rem ∧ z ∉ A := fun z => by
    simp only [rem2, List.mem_filter]
    have hland := vertMask_land_eq_zero_iff A [z]
    rw [vertMask_singleton] at hland
    rw [hland, Finset.disjoint_left]
    constructor
    · rintro ⟨hz, hdisj⟩
      refine ⟨hz, fun hzA => ?_⟩
      have h1 : z.idx ∈ (A.map FVert.idx).toFinset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hzA, rfl⟩)
      have h2 : z.idx ∈ ([z].map FVert.idx).toFinset := List.mem_toFinset.mpr (by simp)
      exact hdisj h1 h2
    · rintro ⟨hz, hzA⟩
      refine ⟨hz, fun i hi_A hi_z => ?_⟩
      rw [List.mem_toFinset, List.mem_map] at hi_A hi_z
      rcases hi_A with ⟨a, ha, rfl⟩
      rcases hi_z with ⟨w, hw, hw_eq⟩
      rcases List.mem_singleton.mp hw with rfl
      have ha_rem : a ∈ rem := mem_chooseL_subset hA ha
      obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp hz
      obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha_rem
      have heq : (rem.map FVert.idx)[ia]'(by simp [hia]) =
          (rem.map FVert.idx)[iz]'(by simp [hiz]) := by
        simp only [List.getElem_map]; exact hw_eq.symm
      have hidx := hrem_nd_idx.getElem_inj_iff.mp heq
      subst hidx
      exact hzA ha
  have hrem2_fs : rem2.toFinset = rem.toFinset \ A.toFinset := by
    ext z; simp only [hrem2_mem, List.mem_toFinset, Finset.mem_sdiff]
  have hA_sub : A.toFinset ⊆ rem.toFinset := fun z hz =>
    List.mem_toFinset.mpr (mem_chooseL_subset hA (List.mem_toFinset.mp hz))
  have hlen2 : rem2.length = 2 := by
    rw [← List.toFinset_card_of_nodup hrem2_nd, hrem2_fs,
      Finset.card_sdiff_of_subset hA_sub, List.toFinset_card_of_nodup hrem_nd,
      List.toFinset_card_of_nodup (mem_chooseL_nodup hrem_nd hA),
      mem_chooseL_length hA, hrem_len]
    omega
  rcases hrem2_eq : rem2 with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> simp [hrem2_eq] at hlen2
  have hnd_uv : ([u, v] : List (FVert N)).Nodup := hrem2_eq ▸ hrem2_nd
  have hne : u ≠ v := fun h => (List.nodup_cons.mp hnd_uv).1 (by simp [h])
  have hu_mem : u ∈ rem ∧ u ∉ A := (hrem2_mem u).1 (by rw [hrem2_eq]; simp)
  have hv_mem : v ∈ rem ∧ v ∉ A := (hrem2_mem v).1 (by rw [hrem2_eq]; simp)
  refine ⟨u, v, rfl, hu_mem.1, hv_mem.1, hu_mem.2, hv_mem.2, hne, ?_⟩
  simp [chooseL, chooseL_one_eq]

open Classical in
private lemma linCut_find_ok {N k r cσ : ℕ} (hk16 : k + r ≤ 16)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (verts Φ₀ : List (FVert N)) (sg : LinCutSubgroup) (wNum wDen : ℕ) (dflt : FVert N)
    (hsg_H : (if sg.useH then
        (sg.cH < 2 ^ ((k + r) * (k + r - 1) / 2)) &&
        checkCodeMetaNoSig (k + r) sg.cH sg.H_edges sg.H_degs sg.H_degs_sorted &&
        checkPrefixEq k cσ sg.cH
      else true) = true)
    (hverts_nd_idx : (verts.map FVert.idx).Nodup)
    (hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx)
    (hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx))
    (hΦ_len : Φ₀.length = k)
    (hΦ_nd_idx : (Φ₀.map FVert.idx).Nodup)
    (hΦ_sub_verts : ∀ x ∈ Φ₀, x ∈ verts)
    (hrem_nd : (remVerts Φ₀ verts).Nodup) (hrem_nd_idx : ((remVerts Φ₀ verts).map FVert.idx).Nodup)
    (Φ : Fin k ↪ Fin N) (hΦ_idx : ∀ i : Fin k, Φ i = (Φ₀[i.1]'(by omega)).idx)
    (hΦ_iso : G.comap Φ = codeGraph k cσ)
    (e : codeGraph k cσ ≃g codeGraph k cσ) (pv : List ℕ)
    (hpv_len : pv.length = k) (hpv_eq : ∀ i : Fin k, pv.getD i.1 0 = (e i).1)
    (A : {A : List (FVert N) // A ∈ chooseL r (remVerts Φ₀ verts)}) :
    let Φ_e := lookupVerts Φ₀ pv dflt
    let Φ' := e.toEquiv.toEmbedding.trans Φ
    let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
    let η_A : Fin r ↪ {x : Fin N // x ∉ Finset.univ.image Φ'} :=
      (embOfChooseL (remVerts Φ₀ verts) hrem_nd A).trans
        ((eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
          change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image (e.toEquiv.toEmbedding.trans Φ)
          rw [perm_image_eq_finset Φ e.toEquiv]))).toEmbedding)
    linCutSubgroupFn k r wNum wDen sg (codeOfEmb G (joinEmb Φ' η_A)) =
      if (if sg.useH then
          findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A.1
        else true)
      then (wNum : ℚ) / wDen else 0 := by
  dsimp only [linCutSubgroupFn]
  cases huse : sg.useH
  · simp
  · simp only [↓reduceIte]
    have hsg_H' := hsg_H
    simp only [huse, ↓reduceIte, Bool.and_eq_true] at hsg_H'
    rcases hsg_H' with ⟨⟨_, hH_meta⟩, hpref⟩
    obtain ⟨hH_edges, hH_degs, hH_degs_sorted⟩ := checkCodeMetaNoSig_sound hk16 hH_meta
    have hpref_sound := checkPrefixEq_sound hpref
    set Φ_e := lookupVerts Φ₀ pv dflt
    set Φ' := e.toEquiv.toEmbedding.trans Φ
    have hΦ_e_len : Φ_e.length = k := by rw [lookupVerts_length, hpv_len]
    have hΦ_e_perm : Φ_e.Perm Φ₀ := lookupVerts_perm Φ₀ pv dflt e.toEquiv hΦ_len hpv_len hpv_eq
    have hΦ_e_idx : ∀ i : Fin k, Φ' i = (Φ_e[i.1]'(by omega)).idx := fun i => by
      rw [lookupVerts_getElem Φ₀ pv dflt e.toEquiv hΦ_len hpv_len hpv_eq i]
      exact hΦ_idx (e i)
    have hΦ_e_sub : ∀ x ∈ Φ_e, x ∈ verts := fun x hx =>
      hΦ_sub_verts x (hΦ_e_perm.mem_iff.mp hx)
    have hA_sub_rem : ∀ x ∈ A.1, x ∈ remVerts Φ₀ verts := fun x hx => mem_chooseL_subset A.2 hx
    have hA_sub_verts : ∀ x ∈ A.1, x ∈ verts := fun x hx =>
      (remVerts_sublist Φ₀ verts).subset (hA_sub_rem x hx)
    have hdisj_idx : Disjoint (Φ_e.map FVert.idx).toFinset (A.1.map FVert.idx).toFinset := by
      rw [Finset.disjoint_left]
      intro i hiΦ hiA
      rw [List.mem_toFinset, List.mem_map] at hiA
      rcases hiA with ⟨a, ha, rfl⟩
      have ha_rem' := (remVerts_mem_iff Φ₀ verts a).mp (hA_sub_rem a ha)
      rw [List.mem_toFinset, List.mem_map] at hiΦ
      rcases hiΦ with ⟨w, hw, hw_eq⟩
      exact ha_rem'.2 (List.mem_map.mpr ⟨w, hΦ_e_perm.mem_iff.mp hw, hw_eq⟩)
    have hnd_idx : ((Φ_e ++ A.1).map FVert.idx).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hΦ_nd_idx.perm (hΦ_e_perm.symm.map FVert.idx),
        hrem_nd_idx.sublist ((mem_chooseL_sublist A.2).map FVert.idx), ?_⟩
      intro i hi j hj heq
      subst heq
      exact Finset.disjoint_left.mp hdisj_idx (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)
    have hΦA_adj : ∀ u ∈ Φ_e ++ A.1, ∀ v ∈ Φ_e ++ A.1, fvAdj u v = decide (G.Adj u.idx v.idx) := by
      intro u hu v hv
      rw [List.mem_append] at hu hv
      exact hverts_adj u (hu.elim (fun hx => hΦ_e_sub _ hx) (fun hx => hA_sub_verts _ hx))
        v (hv.elim (fun hx => hΦ_e_sub _ hx) (fun hx => hA_sub_verts _ hx))
    have hΦ_root : ∀ p q (hpq : p < q) (hq : q < k),
        fvAdj (Φ_e[q]'(by omega)) (Φ_e[p]'(by omega)) = codeAdj sg.cH q p := by
      intro p q hpq hq
      have hq_mem : Φ_e[q]'(by omega) ∈ verts := hΦ_e_sub _ (List.getElem_mem _)
      have hp_mem : Φ_e[p]'(by omega) ∈ verts := hΦ_e_sub _ (List.getElem_mem _)
      rw [hverts_adj _ hq_mem _ hp_mem, ← hΦ_e_idx ⟨q, hq⟩, ← hΦ_e_idx ⟨p, by omega⟩]
      have hcomp_adj : G.Adj (Φ' ⟨q, hq⟩) (Φ' ⟨p, by omega⟩) ↔
          (codeGraph k cσ).Adj ⟨q, hq⟩ ⟨p, by omega⟩ := by
        change G.Adj (Φ (e ⟨q, hq⟩)) (Φ (e ⟨p, by omega⟩)) ↔ _
        change (G.comap Φ).Adj (e ⟨q, hq⟩) (e ⟨p, by omega⟩) ↔ _
        rw [hΦ_iso, e.map_rel_iff]
      have hdec : decide (G.Adj (Φ' ⟨q, hq⟩) (Φ' ⟨p, by omega⟩)) = codeAdj cσ q p :=
        Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, hcomp_adj]; exact Iff.rfl)
      rw [hdec, hpref_sound p q hpq hq]
    let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
    let η_A : Fin r ↪ {x : Fin N // x ∉ Finset.univ.image Φ'} :=
      (embOfChooseL (remVerts Φ₀ verts) hrem_nd A).trans
        ((eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
          change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image (e.toEquiv.toEmbedding.trans Φ)
          rw [perm_image_eq_finset Φ e.toEquiv]))).toEmbedding)
    have hiff := findFlagExt_iff G (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
      (fun _ _ _ _ => rfl) hH_edges hH_degs_sorted hH_degs Φ_e A.1
      hΦ_e_len (mem_chooseL_length A.2) hnd_idx hΦA_adj Φ'
      hΦ_e_idx hΦ_root η_A (fun _ => rfl)
    by_cases hok : findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A.1 = true
    · rw [if_pos hok, if_pos (hiff.mp hok)]
    · have hex : ¬ ∃ τ : Equiv.Perm (Fin r),
          (codeGraph (k + r) (codeOfEmb G (joinEmb Φ' η_A))).comap
            (liftExtPerm k r τ).toEmbedding = codeGraph (k + r) sg.cH :=
        fun h => hok (hiff.mpr h)
      rw [if_neg hok, if_neg hex]

open Classical in
private lemma linCut_f_sub_ext_inv {N k r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (sg : LinCutSubgroup) (wNum wDen : ℕ) (Φ' : Fin k ↪ Fin N) (τ : Equiv.Perm (Fin r))
    (η : Fin r ↪ {x : Fin N // x ∉ Finset.univ.image Φ'}) :
    linCutSubgroupFn k r wNum wDen sg (codeOfEmb G (joinEmb Φ' ((τ.toEmbedding).trans η))) =
      linCutSubgroupFn k r wNum wDen sg (codeOfEmb G (joinEmb Φ' η)) := by
  dsimp only [linCutSubgroupFn]
  cases sg.useH
  · rfl
  · simp only [↓reduceIte]
    have hcomap : codeGraph (k + r) (codeOfEmb G (joinEmb Φ' ((τ.toEmbedding).trans η))) =
        (codeGraph (k + r) (codeOfEmb G (joinEmb Φ' η))).comap (liftExtPerm k r τ).toEmbedding := by
      unfold codeOfEmb
      rw [codeGraph_graphToCode, codeGraph_graphToCode]
      ext a b
      simp only [SimpleGraph.comap_adj, Equiv.coe_toEmbedding]
      rw [← joinEmb_comp_liftExtPerm]
      rfl
    rw [hcomap]
    have hex_iff : (∃ σ : Equiv.Perm (Fin r),
        ((codeGraph (k + r) (codeOfEmb G (joinEmb Φ' η))).comap
          (liftExtPerm k r τ).toEmbedding).comap (liftExtPerm k r σ).toEmbedding =
          codeGraph (k + r) sg.cH) ↔
        (∃ ρ : Equiv.Perm (Fin r),
          (codeGraph (k + r) (codeOfEmb G (joinEmb Φ' η))).comap
            (liftExtPerm k r ρ).toEmbedding = codeGraph (k + r) sg.cH) := by
      have hmul : ∀ σ₁ σ₂ : Equiv.Perm (Fin r),
          ((codeGraph (k + r) (codeOfEmb G (joinEmb Φ' η))).comap
            (liftExtPerm k r σ₁).toEmbedding).comap (liftExtPerm k r σ₂).toEmbedding =
          (codeGraph (k + r) (codeOfEmb G (joinEmb Φ' η))).comap
            (liftExtPerm k r (σ₁ * σ₂)).toEmbedding := by
        intro σ₁ σ₂
        ext a b
        simp only [SimpleGraph.comap_adj, Function.Embedding.coeFn_mk, Equiv.coe_toEmbedding]
        have harg : ∀ x : Fin (k + r),
            liftExtPerm k r σ₁ (liftExtPerm k r σ₂ x) =
              liftExtPerm k r (σ₁ * σ₂) x := fun x => by
          by_cases hx : x.1 < k
          · simp [liftExtPerm, hx]
          · have hge : ¬ (k + (σ₂ ⟨x.1 - k, by omega⟩).1 < k) := by omega
            simp [liftExtPerm, hx, hge]
        rw [harg a, harg b]
      constructor
      · rintro ⟨σ, hσ⟩
        exact ⟨τ * σ, by rwa [← hmul τ σ]⟩
      · rintro ⟨ρ, hρ⟩
        exact ⟨τ⁻¹ * ρ, by rw [hmul, mul_inv_cancel_left]; exact hρ⟩
    by_cases h1 : ∃ ρ : Equiv.Perm (Fin r),
        (codeGraph (k + r) (codeOfEmb G (joinEmb Φ' η))).comap
          (liftExtPerm k r ρ).toEmbedding = codeGraph (k + r) sg.cH
    · rw [if_pos (hex_iff.mpr h1), if_pos h1]
    · rw [if_neg (fun h => h1 (hex_iff.mp h)), if_neg h1]

private lemma linCut_prefilter_zero {N k r : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (verts Φ₀ rem : List (FVert N)) (sg : LinCutSubgroup) (dflt : FVert N)
    (hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx))
    (hΦ_len : Φ₀.length = k) (hΦ_sub_verts : ∀ x ∈ Φ₀, x ∈ verts)
    (hrem_def : rem = remVerts Φ₀ verts)
    (e : Equiv.Perm (Fin k)) (pv : List ℕ) (hpv_len : pv.length = k)
    (hpv_eq : ∀ i : Fin k, pv.getD i.1 0 = (e i).1)
    {A : List (FVert N)} (hA : A ∈ chooseL r rem)
    (hskip : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = true) :
    findFlagExt k r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
      (lookupVerts Φ₀ pv dflt) A = false := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hskip
  rcases hskip with ⟨_, hne⟩
  set Φ_e := lookupVerts Φ₀ pv dflt
  have hΦ_e_perm : Φ_e.Perm Φ₀ := lookupVerts_perm Φ₀ pv dflt e hΦ_len hpv_len hpv_eq
  have hperm_app : (Φ₀ ++ A).Perm (Φ_e ++ A) := hΦ_e_perm.symm.append_right A
  have hΦA_sub : ∀ x ∈ Φ₀ ++ A, x ∈ verts := fun x hx => by
    rw [List.mem_append] at hx
    exact hx.elim (fun h => hΦ_sub_verts _ h)
      (fun hxA => (hrem_def ▸ remVerts_sublist Φ₀ verts).subset (mem_chooseL_subset hA hxA))
  have hed : fvEdgeCount (Φ₀ ++ A) = fvEdgeCount (Φ_e ++ A) :=
    fvEdgeCount_perm hperm_app
      (fun u hu => by rw [hverts_adj u (hΦA_sub u hu) u (hΦA_sub u hu)]; simp)
      (fun u hu v hv => by
        rw [hverts_adj u (hΦA_sub u hu) v (hΦA_sub v hv),
            hverts_adj v (hΦA_sub v hv) u (hΦA_sub u hu)]
        exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using SimpleGraph.adj_comm G u.idx v.idx))
  have hdg : fvSortedDegs (Φ₀ ++ A) = fvSortedDegs (Φ_e ++ A) := fvSortedDegs_perm hperm_app
  unfold findFlagExt
  rcases hne with hed_ne | hdg_ne
  · have : (fvEdgeCount (Φ_e ++ A) != sg.H_edges) = true := bne_iff_ne.mpr (hed ▸ hed_ne)
    simp [this]
  · have : (fvSortedDegs (Φ_e ++ A) != sg.H_degs_sorted) = true := bne_iff_ne.mpr (hdg ▸ hdg_ne)
    simp [this]

private lemma linCut_fin_list_sum (l : List (List ℕ × Option (ℕ × ℕ))) (f : List ℕ → ℚ) :
    (∑ j : Fin l.length, f (l[j.1]).1) = ((l.map Prod.fst).map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ,
      List.getElem_cons_succ, List.map_cons, List.sum_cons]
    congr 1

open Classical in
private lemma linCut_per_j (rc : RawCert) (h16 : rc.N ≤ 16) (c : ℕ)
    (g : LinCutSpec) (sg : LinCutSubgroup) (qi : LinCutQItem) (dflt : FVert rc.N)
    (hkrN : g.k + g.r + 2 = rc.N)
    (hsg_H : (if sg.useH then
        (sg.cH < 2 ^ ((g.k + g.r) * (g.k + g.r - 1) / 2)) &&
        checkCodeMetaNoSig (g.k + g.r) sg.cH sg.H_edges sg.H_degs sg.H_degs_sorted &&
        checkPrefixEq g.k g.cσ sg.cH
      else true) = true)
    (hDq_pos : 0 < qi.Dq) (hq_bds : checkQBounds g.k qi.Dq qi.qTree = true)
    (hverts_nd : (fverts rc.N (mkCodeBT rc.N c)).Nodup)
    (hverts_nd_idx : ((fverts rc.N (mkCodeBT rc.N c)).map FVert.idx).Nodup)
    (hverts_idx : ∀ i : Fin rc.N, i ∈ (fverts rc.N (mkCodeBT rc.N c)).map FVert.idx)
    (e_aut : Fin g.autPvSteps.length ≃ (codeGraph g.k g.cσ ≃g codeGraph g.k g.cσ))
    (he_aut : ∀ j : Fin g.autPvSteps.length,
      (g.autPvSteps[j.1]).1.length = g.k ∧ ∀ i : Fin g.k, (g.autPvSteps[j.1]).1.getD i.1 0 = (e_aut j i).1)
    (R : List (FVert rc.N)) (hR : R ∈ chooseL g.k (fverts rc.N (mkCodeBT rc.N c)))
    (Φ₀ : List (FVert rc.N)) (hΦ_len : Φ₀.length = g.k) (hΦ_perm : Φ₀.Perm R)
    (Φ : Fin g.k ↪ Fin rc.N) (hΦ_idx : ∀ i : Fin g.k, Φ i = (Φ₀[i.1]'(by omega)).idx)
    (hΦ_iso : (codeGraph rc.N c).comap Φ = codeGraph g.k g.cσ)
    (j : Fin g.autPvSteps.length) :
    let verts := fverts rc.N (mkCodeBT rc.N c)
    let G := codeGraph rc.N c
    let rem := remVerts Φ₀ verts
    let q_pat := qTreePatFn g.k qi.Dq qi.qTree
    let f_sub := linCutSubgroupFn g.k g.r qi.wNum qi.wDen sg
    let pv := (g.autPvSteps[j.1]).1
    let e := e_aut j
    let Φ_e := lookupVerts Φ₀ pv dflt
    let Φ' := e.toEquiv.toEmbedding.trans Φ
    (∑ η' : Fin (g.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ'},
        f_sub (codeOfEmb G (joinEmb Φ' (embTake g.r (g.r + 2) (by omega) η'))) *
        (if G.Adj ((joinEmb Φ' η') ⟨g.k + g.r, by omega⟩)
            ((joinEmb Φ' η') ⟨g.k + g.r + 1, by omega⟩)
         then (1 + q_pat (patMask G Φ' ((joinEmb Φ' η') ⟨g.k + g.r, by omega⟩)) *
            q_pat (patMask G Φ' ((joinEmb Φ' η') ⟨g.k + g.r + 1, by omega⟩))) / 2
         else 0)) =
      ((g.r.factorial : ℚ) / ((qi.Dq : ℚ) ^ 2)) *
        ((chooseL g.r rem).map (fun A =>
          match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
          | [[u, v]] =>
            if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
            then ((qi.wNum : ℚ) / qi.wDen) * (fvCutWeight qi.qTree qi.Dq Φ_e u v : ℚ) else 0
          | _ => 0)).sum ∧
    (∑ η : Fin g.r ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ'},
        f_sub (codeOfEmb G (joinEmb Φ' η))) =
      (g.r.factorial : ℚ) *
        ((chooseL g.r rem).map (fun A =>
          if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
          then ((qi.wNum : ℚ) / qi.wDen) else 0)).sum := by
  dsimp only
  set verts := fverts rc.N (mkCodeBT rc.N c)
  set G := codeGraph rc.N c
  set rem := remVerts Φ₀ verts
  set pv := (g.autPvSteps[j.1]).1
  set e := e_aut j
  set Φ_e := lookupVerts Φ₀ pv dflt
  set Φ' := e.toEquiv.toEmbedding.trans Φ
  set q_pat := qTreePatFn g.k qi.Dq qi.qTree
  set f_sub := linCutSubgroupFn g.k g.r qi.wNum qi.wDen sg
  have hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx) :=
    fverts_codeGraph_adj h16
  have hR_nd_idx : (R.map FVert.idx).Nodup := hverts_nd_idx.sublist ((mem_chooseL_sublist hR).map FVert.idx)
  have hΦ_nd_idx : (Φ₀.map FVert.idx).Nodup := hR_nd_idx.perm (hΦ_perm.symm.map FVert.idx)
  have hΦ_sub_verts : ∀ x ∈ Φ₀, x ∈ verts := fun x hx =>
    mem_chooseL_subset hR (hΦ_perm.mem_iff.mp hx)
  have hrem_nd : rem.Nodup := remVerts_nodup Φ₀ verts hverts_nd
  have hrem_nd_idx : (rem.map FVert.idx).Nodup := remVerts_idx_nodup Φ₀ verts hverts_nd_idx
  have hrem_len : rem.length = g.r + 2 := by
    have hverts_len : verts.length = rc.N := fverts_length rc.N _
    rw [remVerts_length Φ₀ verts hverts_nd_idx hΦ_nd_idx (fun x hx => List.mem_map.mpr ⟨x, hΦ_sub_verts x hx, rfl⟩),
      hverts_len, hΦ_len]
    omega
  have hpv_spec := he_aut j
  have hΦ_e_len : Φ_e.length = g.k := by rw [lookupVerts_length, hpv_spec.1]
  have hΦ_e_perm : Φ_e.Perm Φ₀ := lookupVerts_perm Φ₀ pv dflt e.toEquiv hΦ_len hpv_spec.1 hpv_spec.2
  have hΦ_e_idx : ∀ i : Fin g.k, Φ' i = (Φ_e[i.1]'(by omega)).idx := fun i => by
    rw [lookupVerts_getElem Φ₀ pv dflt e.toEquiv hΦ_len hpv_spec.1 hpv_spec.2 i]
    exact hΦ_idx (e i)
  have hΦ_e_mem : ∀ x ∈ Φ_e, x ∈ verts := fun x hx =>
    hΦ_sub_verts x (hΦ_e_perm.mem_iff.mp hx)
  have hkr16 : g.k + g.r ≤ 16 := by omega
  have h_find_ok : ∀ A : {A : List (FVert rc.N) // A ∈ chooseL g.r rem},
      f_sub (codeOfEmb G (joinEmb Φ' ((embOfChooseL rem hrem_nd A).trans
        (((remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx).trans
          (Equiv.subtypeEquivRight (fun x => by
            change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image (e.toEquiv.toEmbedding.trans Φ)
            rw [perm_image_eq_finset Φ e.toEquiv]))).toEmbedding)))) =
        if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A.1 else true)
        then (qi.wNum : ℚ) / qi.wDen else 0 := fun A =>
    linCut_find_ok hkr16 G verts Φ₀ sg qi.wNum qi.wDen dflt hsg_H hverts_nd_idx hverts_idx
      hverts_adj hΦ_len hΦ_nd_idx hΦ_sub_verts hrem_nd hrem_nd_idx Φ hΦ_idx hΦ_iso
      e pv hpv_spec.1 hpv_spec.2 A
  have hq_pat_cast : ∀ (u v : FVert rc.N), u ∈ verts → v ∈ verts →
      ((fvCutWeight qi.qTree qi.Dq Φ_e u v : ℚ) / (2 * (qi.Dq : ℚ) ^ 2)) =
        if G.Adj u.idx v.idx then
          (1 + q_pat (patMask G Φ' u.idx) * q_pat (patMask G Φ' v.idx)) / 2
        else 0 := fun u v hu_mem hv_mem => by
    have hpu_lt : patMaskFv Φ_e u < 2 ^ g.k := by
      unfold patMaskFv; rw [← hΦ_e_len]
      simpa using bitsToNat_lt (Φ_e.map (fun r => fvAdj u r))
    have hpv_lt : patMaskFv Φ_e v < 2 ^ g.k := by
      unfold patMaskFv; rw [← hΦ_e_len]
      simpa using bitsToNat_lt (Φ_e.map (fun r => fvAdj v r))
    have hbu : btVal (foldStep (fun r => fvAdj u r) Φ_e qi.qTree) ≤ 2 * qi.Dq := by
      rw [foldStep_patMaskFv]; exact checkQBounds_sound hq_bds hpu_lt
    have hbv : btVal (foldStep (fun r => fvAdj v r) Φ_e qi.qTree) ≤ 2 * qi.Dq := by
      rw [foldStep_patMaskFv]; exact checkQBounds_sound hq_bds hpv_lt
    rw [fvCutWeight_cast qi.qTree qi.Dq hDq_pos Φ_e u v hbu hbv]
    have hpu_eq : patMaskFv Φ_e u = patMask G Φ' u.idx :=
      patMaskFv_eq_patMask G Φ_e hΦ_e_len Φ' (fun i => (hΦ_e_idx i).symm) u
        (fun r hr => hverts_adj u hu_mem r (hΦ_e_mem r hr))
    have hpv_eq : patMaskFv Φ_e v = patMask G Φ' v.idx :=
      patMaskFv_eq_patMask G Φ_e hΦ_e_len Φ' (fun i => (hΦ_e_idx i).symm) v
        (fun r hr => hverts_adj v hv_mem r (hΦ_e_mem r hr))
    rw [foldStep_patMaskFv, foldStep_patMaskFv, hpu_eq, hpv_eq, hverts_adj u hu_mem v hv_mem]
    by_cases hadj : G.Adj u.idx v.idx
    · simp only [hadj, decide_true, ↓reduceIte]
      have hmu_lt : patMask G Φ' u.idx < 2 ^ g.k := hpu_eq ▸ hpu_lt
      have hmv_lt : patMask G Φ' v.idx < 2 ^ g.k := hpv_eq ▸ hpv_lt
      simp only [q_pat, qTreePatFn, hmu_lt, hmv_lt, ↓reduceIte]
      push_cast; ring
    · simp [hadj]
  let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
  let eqvRem' : {z : FVert rc.N // z ∈ rem} ≃ {x : Fin rc.N // x ∉ Finset.univ.image Φ'} :=
    eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
      change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image (e.toEquiv.toEmbedding.trans Φ)
      rw [perm_image_eq_finset Φ e.toEquiv]))
  let eqvEmbR : (Fin g.r ↪ {z : FVert rc.N // z ∈ rem}) ≃
      (Fin g.r ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ'}) :=
    { toFun := fun η => η.trans eqvRem'.toEmbedding
      invFun := fun η => η.trans eqvRem'.symm.toEmbedding
      left_inv := fun η => by apply Function.Embedding.ext; intro i; exact eqvRem'.left_inv (η i)
      right_inv := fun η => by apply Function.Embedding.ext; intro i; exact eqvRem'.right_inv (η i) }
  let eqvEmbR2 : (Fin (g.r + 2) ↪ {z : FVert rc.N // z ∈ rem}) ≃
      (Fin (g.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ'}) :=
    { toFun := fun η => η.trans eqvRem'.toEmbedding
      invFun := fun η => η.trans eqvRem'.symm.toEmbedding
      left_inv := fun η => by apply Function.Embedding.ext; intro i; exact eqvRem'.left_inv (η i)
      right_inv := fun η => by apply Function.Embedding.ext; intro i; exact eqvRem'.right_inv (η i) }
  constructor
  · let W_cut : Fin rc.N → Fin rc.N → ℚ := fun x y =>
      if G.Adj x y then (1 + q_pat (patMask G Φ' x) * q_pat (patMask G Φ' y)) / 2 else 0
    have hW_symm : ∀ x y, W_cut y x = W_cut x y := fun x y => by
      dsimp only [W_cut]
      by_cases hxy : G.Adj x y
      · have hyx : G.Adj y x := hxy.symm
        simp only [hxy, hyx, ↓reduceIte]
        rw [mul_comm]
      · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
        simp only [hxy, hyx, ↓reduceIte]
    rw [← Fintype.sum_equiv eqvEmbR2
      (fun η₀ =>
        f_sub (codeOfEmb G (joinEmb Φ' (embTake g.r (g.r + 2) (by omega) (eqvEmbR2 η₀)))) *
        (if G.Adj ((joinEmb Φ' (eqvEmbR2 η₀)) ⟨g.k + g.r, by omega⟩)
            ((joinEmb Φ' (eqvEmbR2 η₀)) ⟨g.k + g.r + 1, by omega⟩)
         then (1 + q_pat (patMask G Φ' ((joinEmb Φ' (eqvEmbR2 η₀)) ⟨g.k + g.r, by omega⟩)) *
            q_pat (patMask G Φ' ((joinEmb Φ' (eqvEmbR2 η₀)) ⟨g.k + g.r + 1, by omega⟩))) / 2
         else 0))
      (fun η' =>
        f_sub (codeOfEmb G (joinEmb Φ' (embTake g.r (g.r + 2) (by omega) η'))) *
        (if G.Adj ((joinEmb Φ' η') ⟨g.k + g.r, by omega⟩)
            ((joinEmb Φ' η') ⟨g.k + g.r + 1, by omega⟩)
         then (1 + q_pat (patMask G Φ' ((joinEmb Φ' η') ⟨g.k + g.r, by omega⟩)) *
            q_pat (patMask G Φ' ((joinEmb Φ' η') ⟨g.k + g.r + 1, by omega⟩))) / 2
         else 0)) (fun _ => rfl)]
    rw [Fintype.sum_equiv (finEmbSplitR2Equiv g.r)
      (fun η₀ =>
        f_sub (codeOfEmb G (joinEmb Φ' (embTake g.r (g.r + 2) (by omega) (eqvEmbR2 η₀)))) *
        (if G.Adj ((joinEmb Φ' (eqvEmbR2 η₀)) ⟨g.k + g.r, by omega⟩)
            ((joinEmb Φ' (eqvEmbR2 η₀)) ⟨g.k + g.r + 1, by omega⟩)
         then (1 + q_pat (patMask G Φ' ((joinEmb Φ' (eqvEmbR2 η₀)) ⟨g.k + g.r, by omega⟩)) *
            q_pat (patMask G Φ' ((joinEmb Φ' (eqvEmbR2 η₀)) ⟨g.k + g.r + 1, by omega⟩))) / 2
         else 0))
      (fun p => f_sub (codeOfEmb G (joinEmb Φ' (p.1.1.trans eqvRem'.toEmbedding))) *
        W_cut (p.1.2 0).1.idx (p.1.2 1).1.idx)
      (fun η₀ => by
        dsimp only [eqvEmbR2, Equiv.coe_fn_mk, finEmbSplitR2Equiv, embTake2, embTail2R, W_cut]
        have h1 : embTake g.r (g.r + 2) (by omega) (η₀.trans eqvRem'.toEmbedding) =
            (embTake g.r (g.r + 2) (by omega) η₀).trans eqvRem'.toEmbedding := by
          apply Function.Embedding.ext; intro i; rfl
        have h2 : (joinEmb Φ' (η₀.trans eqvRem'.toEmbedding)) ⟨g.k + g.r, by omega⟩ =
            (η₀ ⟨g.r, by omega⟩).1.idx := by
          rw [joinEmb_ge Φ' (η₀.trans eqvRem'.toEmbedding) ⟨g.k + g.r, by omega⟩ (by dsimp only; omega)]
          exact congrArg (fun k : Fin (g.r + 2) => (η₀ k).1.idx) (Fin.ext (by dsimp only; omega))
        have h3 : (joinEmb Φ' (η₀.trans eqvRem'.toEmbedding)) ⟨g.k + g.r + 1, by omega⟩ =
            (η₀ ⟨g.r + 1, by omega⟩).1.idx := by
          rw [joinEmb_ge Φ' (η₀.trans eqvRem'.toEmbedding) ⟨g.k + g.r + 1, by omega⟩ (by dsimp only; omega)]
          exact congrArg (fun k : Fin (g.r + 2) => (η₀ k).1.idx) (Fin.ext (by dsimp only; omega))
        simp only [h1, h2, h3]; rfl)]
    let S_pair := Finset.univ.filter fun p : (Fin g.r ↪ {z : FVert rc.N // z ∈ rem}) ×
        (Fin 2 ↪ {z : FVert rc.N // z ∈ rem}) =>
      Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)
    rw [← Finset.sum_subtype S_pair (fun _ => by simp [S_pair])
      (fun p => f_sub (codeOfEmb G (joinEmb Φ' (p.1.trans eqvRem'.toEmbedding))) *
        W_cut (p.2 0).1.idx (p.2 1).1.idx),
      Finset.sum_filter, Fintype.sum_prod_type]
    have h_outer := sum_fin_emb_eq_chooseL_list g.r rem hrem_nd
      (fun η_A => ∑ η_P : Fin 2 ↪ {z : FVert rc.N // z ∈ rem},
        if Disjoint (Finset.univ.image η_A) (Finset.univ.image η_P) then
          f_sub (codeOfEmb G (joinEmb Φ' (η_A.trans eqvRem'.toEmbedding))) *
            W_cut (η_P 0).1.idx (η_P 1).1.idx
        else 0)
      (fun A =>
        match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
        | [[u, v]] =>
          (if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
           then ((qi.wNum : ℚ) / qi.wDen) * (fvCutWeight qi.qTree qi.Dq Φ_e u v : ℚ) else 0) /
            ((qi.Dq : ℚ) ^ 2)
        | _ => 0)
      (fun A => by
        obtain ⟨u, v, _, hu_rem, hv_rem, _, _, _, hch_eq⟩ :=
          linCut_rem2_spec hrem_nd hrem_nd_idx hrem_len A.2
        rw [hch_eq]
        dsimp only
        have hdisj_emb : ∀ η_P : Fin 2 ↪ {z : FVert rc.N // z ∈ rem},
            Disjoint (Finset.univ.image (embOfChooseL rem hrem_nd A)) (Finset.univ.image η_P) ↔
              Disjoint A.1.toFinset (Finset.univ.image (fun i => (η_P i).1)) := fun η_P => by
          rw [Finset.disjoint_left, Finset.disjoint_left]
          constructor
          · intro h x hxA hxη
            rcases Finset.mem_image.mp hxη with ⟨i, _, hi⟩
            have h_mem_rem : x ∈ rem := mem_chooseL_subset A.2 (List.mem_toFinset.mp hxA)
            have hx_im : (⟨x, h_mem_rem⟩ : {z // z ∈ rem}) ∈
                Finset.univ.image (embOfChooseL rem hrem_nd A) := by
              have := embOfChooseL_image rem hrem_nd A
              have hmem_im : x ∈ Finset.univ.image (fun i => (embOfChooseL rem hrem_nd A i).1) := by
                rw [this]; exact hxA
              rcases Finset.mem_image.mp hmem_im with ⟨j, _, hj⟩
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Subtype.ext hj⟩
            exact h hx_im (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Subtype.ext hi⟩)
          · intro h x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨i, _, hi⟩
            have h1 : (embOfChooseL rem hrem_nd A j).1 ∈ A.1.toFinset := by
              rw [← embOfChooseL_image rem hrem_nd A]
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            exact h h1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩)
        have h_inner_P := sum_fin_emb_eq_chooseL_list 2 rem hrem_nd
          (fun η_P => if Disjoint (Finset.univ.image (embOfChooseL rem hrem_nd A)) (Finset.univ.image η_P) then
              W_cut (η_P 0).1.idx (η_P 1).1.idx else 0)
          (fun P => match P with
            | [x, y] => if Disjoint A.1.toFinset P.toFinset then W_cut x.idx y.idx else 0
            | _ => 0)
          (fun P => by
            have hlenP : P.1.length = 2 := mem_chooseL_length P.2
            rcases hP_eq : P.1 with _ | ⟨x, _ | ⟨y, _ | ⟨w, l⟩⟩⟩ <;> simp [hP_eq] at hlenP
            have h0 : (embOfChooseL rem hrem_nd P ⟨0, by omega⟩).1 = x := by
              simp [embOfChooseL, embOfList_apply, hP_eq]
            have h1 : (embOfChooseL rem hrem_nd P ⟨1, by omega⟩).1 = y := by
              simp [embOfChooseL, embOfList_apply, hP_eq]
            have him_eq : Finset.univ.image (fun i : Fin 2 => (embOfChooseL rem hrem_nd P i).1) = P.1.toFinset :=
              embOfChooseL_image rem hrem_nd P
            have hdisj_P : Disjoint (Finset.univ.image (embOfChooseL rem hrem_nd A))
                (Finset.univ.image (embOfChooseL rem hrem_nd P)) ↔ Disjoint A.1.toFinset P.1.toFinset := by
              rw [hdisj_emb, him_eq]
            simp only [hP_eq] at hdisj_P ⊢
            simp only [hdisj_P]
            split_ifs <;> simp [embOfChooseL, embOfList_apply, hP_eq])
          (fun τ η_P => by
            have him : Finset.univ.image ((τ.toEmbedding).trans η_P) = Finset.univ.image η_P := by
              ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and,
                Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
              exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
            rw [him]
            split_ifs
            · have h01 : τ 0 = 0 ∧ τ 1 = 1 ∨ τ 0 = 1 ∧ τ 1 = 0 := by
                have hlt0 := (τ 0).isLt
                have hlt1 := (τ 1).isLt
                by_cases h0 : (τ 0).1 = 0 <;> by_cases h1 : (τ 1).1 = 0
                · exact absurd (τ.injective (a₁ := 0) (a₂ := 1) (Fin.ext (by omega))) (by decide)
                · exact Or.inl ⟨Fin.ext h0, Fin.ext (by omega)⟩
                · exact Or.inr ⟨Fin.ext (by omega), Fin.ext h1⟩
                · exact absurd (τ.injective (a₁ := 0) (a₂ := 1) (Fin.ext (by omega))) (by decide)
              rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
              · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h0, h1]
              · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h0, h1]
                exact hW_symm _ _
            · rfl)
        let pA : FVert rc.N → Bool := fun z => (vertMask A.1 &&& (1 <<< z.idx.1)) == 0
        have hpA_iff : ∀ z ∈ rem, pA z = true ↔ z ∉ A.1 := fun z hz => by
          have hland := vertMask_land_eq_zero_iff A.1 [z]
          rw [vertMask_singleton] at hland
          change (vertMask A.1 &&& 1 <<< z.idx.1 == 0) = true ↔ z ∉ A.1
          rw [hland, Finset.disjoint_left]
          constructor
          · intro hdisj hzA
            have h1 : z.idx ∈ (A.1.map FVert.idx).toFinset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hzA, rfl⟩)
            have h2 : z.idx ∈ ([z].map FVert.idx).toFinset := List.mem_toFinset.mpr (by simp)
            exact hdisj h1 h2
          · intro hzA i hi_A hi_z
            rw [List.mem_toFinset, List.mem_map] at hi_A hi_z
            rcases hi_A with ⟨a, ha, rfl⟩
            rcases hi_z with ⟨w, hw, hw_eq⟩
            rcases List.mem_singleton.mp hw with rfl
            have ha_rem : a ∈ rem := mem_chooseL_subset A.2 ha
            obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp hz
            obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha_rem
            have heq : (rem.map FVert.idx)[ia]'(by simp [hia]) =
                (rem.map FVert.idx)[iz]'(by simp [hiz]) := by
              simp only [List.getElem_map]; exact hw_eq.symm
            have hidx := hrem_nd_idx.getElem_inj_iff.mp heq
            subst hidx
            exact hzA ha
        have hP_all_disj : ∀ P ∈ chooseL 2 rem,
            P.all pA = true ↔ Disjoint A.1.toFinset P.toFinset := fun P hP => by
          have hP_sub : ∀ z ∈ P, z ∈ rem := fun z hz => mem_chooseL_subset hP hz
          simp only [List.all_eq_true, Finset.disjoint_left, List.mem_toFinset]
          constructor
          · intro hall z hzA hzP
            exact ((hpA_iff z (hP_sub z hzP)).mp (hall z hzP)) hzA
          · intro hdisj z hzP
            exact (hpA_iff z (hP_sub z hzP)).mpr (fun hzA => hdisj hzA hzP)
        have hsum_P_filter : ((chooseL 2 rem).map (fun P => match P with
              | [x, y] => if Disjoint A.1.toFinset P.toFinset then W_cut x.idx y.idx else 0
              | _ => 0)).sum =
            W_cut u.idx v.idx := by
          have hcong : (chooseL 2 rem).map (fun P => match P with
                | [x, y] => if Disjoint A.1.toFinset P.toFinset then W_cut x.idx y.idx else 0
                | _ => 0) =
              (chooseL 2 rem).map (fun P => if P.all pA then
                (match P with | [x, y] => W_cut x.idx y.idx | _ => 0) else 0) := by
            refine List.map_congr_left fun P hP => ?_
            have hlenP : P.length = 2 := mem_chooseL_length hP
            rcases hP_eq : P with _ | ⟨x, _ | ⟨y, _ | ⟨w, l⟩⟩⟩ <;> simp [hP_eq] at hlenP
            have hiff_P := hP_all_disj P hP
            simp only [hP_eq] at hiff_P ⊢
            by_cases hall : ([x, y] : List (FVert rc.N)).all pA = true
            · rw [if_pos (hiff_P.mp hall), if_pos hall]
            · rw [if_neg (fun h => hall (hiff_P.mpr h)), if_neg hall]
          rw [hcong]
          have hflt2 : ((chooseL 2 rem).filter (fun P => P.all pA)) = [[u, v]] := by
            rw [← chooseL_two_filter]
            exact hch_eq
          have h_zero_map : ∀ (l : List (List (FVert rc.N))) (g_val : List (FVert rc.N) → ℚ),
              ((l.map (fun P => if P.all pA then g_val P else 0)).sum) =
                (((l.filter (fun P => P.all pA)).map g_val).sum) := by
            intro l g_val
            induction l with
            | nil => simp
            | cons Q Qs ihQ =>
              simp only [List.filter_cons, List.map_cons]
              by_cases hQ : Q.all pA = true
              · simp only [if_pos hQ, hQ, ↓reduceIte, List.map_cons, List.sum_cons, ihQ]
              · simp only [if_neg hQ, Bool.false_eq_true, ↓reduceIte, List.sum_cons, ihQ, zero_add]
          rw [h_zero_map, hflt2]
          simp
        have h_factor_A : (∑ η_P : Fin 2 ↪ {z : FVert rc.N // z ∈ rem},
            if Disjoint (Finset.univ.image (embOfChooseL rem hrem_nd A)) (Finset.univ.image η_P) then
              f_sub (codeOfEmb G (joinEmb Φ' ((embOfChooseL rem hrem_nd A).trans eqvRem'.toEmbedding))) *
                W_cut (η_P 0).1.idx (η_P 1).1.idx
            else 0) =
            f_sub (codeOfEmb G (joinEmb Φ' ((embOfChooseL rem hrem_nd A).trans eqvRem'.toEmbedding))) *
              ((∑ η_P : Fin 2 ↪ {z : FVert rc.N // z ∈ rem},
                if Disjoint (Finset.univ.image (embOfChooseL rem hrem_nd A)) (Finset.univ.image η_P) then
                  W_cut (η_P 0).1.idx (η_P 1).1.idx
                else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun η_P _ => ?_
          split_ifs <;> ring
        rw [h_factor_A, h_inner_P, hsum_P_filter, h_find_ok A]
        have hu_mem : u ∈ verts := (remVerts_sublist Φ₀ verts).subset hu_rem
        have hv_mem : v ∈ verts := (remVerts_sublist Φ₀ verts).subset hv_rem
        have hW_uv : W_cut u.idx v.idx =
            (fvCutWeight qi.qTree qi.Dq Φ_e u v : ℚ) / (2 * (qi.Dq : ℚ) ^ 2) := by
          simpa [W_cut] using (hq_pat_cast u v hu_mem hv_mem).symm
        rw [hW_uv]
        have h2fac : (Nat.factorial 2 : ℚ) = 2 := by norm_num
        rw [h2fac]
        have hDq_pos_q : (0 : ℚ) < qi.Dq := by exact_mod_cast hDq_pos
        by_cases hcond : (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A.1 else true) = true
        · simp only [if_pos hcond]; field_simp
        · simp only [if_neg hcond, zero_mul, zero_div])
      (fun τ η_A => by
        have him : Finset.univ.image ((τ.toEmbedding).trans η_A) = Finset.univ.image η_A := by
          ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and,
            Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
        refine Finset.sum_congr rfl fun η_P _ => ?_
        rw [him]
        split_ifs
        · have htrans : ((τ.toEmbedding).trans η_A).trans eqvRem'.toEmbedding =
              (τ.toEmbedding).trans (η_A.trans eqvRem'.toEmbedding) := rfl
          dsimp only [f_sub]
          rw [htrans, linCut_f_sub_ext_inv]
        · rfl)
    rw [h_outer]
    have hinv_dq : ∀ l : List (List (FVert rc.N)),
        (l.map (fun A =>
          match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
          | [[u, v]] =>
            (if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
             then ((qi.wNum : ℚ) / qi.wDen) * (fvCutWeight qi.qTree qi.Dq Φ_e u v : ℚ) else 0) /
              ((qi.Dq : ℚ) ^ 2)
          | _ => 0)).sum =
        (1 / ((qi.Dq : ℚ) ^ 2)) *
        (l.map (fun A =>
          match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
          | [[u, v]] =>
            if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
            then ((qi.wNum : ℚ) / qi.wDen) * (fvCutWeight qi.qTree qi.Dq Φ_e u v : ℚ) else 0
          | _ => 0)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons A As ihA =>
        simp only [List.map_cons, List.sum_cons, ihA]
        cases chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
        | nil => ring
        | cons P rest =>
          cases P with
          | nil => ring
          | cons u t1 =>
            cases t1 with
            | nil => ring
            | cons v t2 =>
              cases t2 with
              | cons _ _ => ring
              | nil =>
                cases rest with
                | cons _ _ => ring
                | nil =>
                  by_cases hcond : (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true) = true
                  · simp [hcond]; ring
                  · simp [hcond]
    rw [hinv_dq (chooseL g.r rem)]
    ring
  · rw [← Fintype.sum_equiv eqvEmbR
      (fun η₀ => f_sub (codeOfEmb G (joinEmb Φ' (eqvEmbR η₀))))
      (fun η => f_sub (codeOfEmb G (joinEmb Φ' η))) (fun _ => rfl)]
    dsimp only [eqvEmbR, Equiv.coe_fn_mk]
    have h2 := sum_fin_emb_eq_chooseL_list g.r rem hrem_nd
      (fun η₀ => f_sub (codeOfEmb G (joinEmb Φ' (η₀.trans eqvRem'.toEmbedding))))
      (fun A =>
        ((qi.wNum : ℚ) / qi.wDen) *
        (if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
         then (1 : ℚ) else 0))
      (fun A => by rw [h_find_ok A]; split_ifs <;> ring)
      (fun τ η₀ => by
        have htrans : ((τ.toEmbedding).trans η₀).trans eqvRem'.toEmbedding =
            (τ.toEmbedding).trans (η₀.trans eqvRem'.toEmbedding) := rfl
        dsimp only [f_sub]
        rw [htrans, linCut_f_sub_ext_inv])
    rw [h2]
    refine congrArg (fun x => (g.r.factorial : ℚ) * x)
      (congrArg List.sum (List.map_congr_left fun A _ => ?_))
    split_ifs <;> ring

open Classical in
private lemma linCut_per_root (rc : RawCert) (h16 : rc.N ≤ 16) (c : ℕ)
    (g : LinCutSpec) (sg : LinCutSubgroup) (qi : LinCutQItem) (dflt : FVert rc.N)
    (hkrN : g.k + g.r + 2 = rc.N)
    (hsg_H : (if sg.useH then
        (sg.cH < 2 ^ ((g.k + g.r) * (g.k + g.r - 1) / 2)) &&
        checkCodeMetaNoSig (g.k + g.r) sg.cH sg.H_edges sg.H_degs sg.H_degs_sorted &&
        checkPrefixEq g.k g.cσ sg.cH
      else true) = true)
    (hDq_pos : 0 < qi.Dq) (hq_bds : checkQBounds g.k qi.Dq qi.qTree = true)
    (hverts_nd : (fverts rc.N (mkCodeBT rc.N c)).Nodup)
    (hverts_nd_idx : ((fverts rc.N (mkCodeBT rc.N c)).map FVert.idx).Nodup)
    (hverts_idx : ∀ i : Fin rc.N, i ∈ (fverts rc.N (mkCodeBT rc.N c)).map FVert.idx)
    (e_aut : Fin g.autPvSteps.length ≃ (codeGraph g.k g.cσ ≃g codeGraph g.k g.cσ))
    (he_aut : ∀ j : Fin g.autPvSteps.length,
      (g.autPvSteps[j.1]).1.length = g.k ∧ ∀ i : Fin g.k, (g.autPvSteps[j.1]).1.getD i.1 0 = (e_aut j i).1)
    (R : List (FVert rc.N)) (hR : R ∈ chooseL g.k (fverts rc.N (mkCodeBT rc.N c)))
    (Φ₀ : List (FVert rc.N)) (hΦ_len : Φ₀.length = g.k) (hΦ_perm : Φ₀.Perm R)
    (Φ : Fin g.k ↪ Fin rc.N) (hΦ_idx : ∀ i : Fin g.k, Φ i = (Φ₀[i.1]'(by omega)).idx)
    (hΦ_iso : (codeGraph rc.N c).comap Φ = codeGraph g.k g.cσ) :
    let verts := fverts rc.N (mkCodeBT rc.N c)
    let G := codeGraph rc.N c
    let rem := remVerts Φ₀ verts
    let q_pat := qTreePatFn g.k qi.Dq qi.qTree
    let f_sub := linCutSubgroupFn g.k g.r qi.wNum qi.wDen sg
    (∑ e : Equiv.Perm (Fin g.k),
      if (∀ a b : Fin g.k, (codeGraph g.k g.cσ).Adj (e a) (e b) ↔ (codeGraph g.k g.cσ).Adj a b) then
        ∑ η' : Fin (g.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image (e.toEmbedding.trans Φ)},
          f_sub (codeOfEmb G (joinEmb (e.toEmbedding.trans Φ) (embTake g.r (g.r + 2) (by omega) η'))) *
          (if G.Adj ((joinEmb (e.toEmbedding.trans Φ) η') ⟨g.k + g.r, by omega⟩)
              ((joinEmb (e.toEmbedding.trans Φ) η') ⟨g.k + g.r + 1, by omega⟩)
           then (1 + q_pat (patMask G (e.toEmbedding.trans Φ)
              ((joinEmb (e.toEmbedding.trans Φ) η') ⟨g.k + g.r, by omega⟩)) *
              q_pat (patMask G (e.toEmbedding.trans Φ)
              ((joinEmb (e.toEmbedding.trans Φ) η') ⟨g.k + g.r + 1, by omega⟩))) / 2
           else 0)
      else 0) =
      ((g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen) / ((qi.Dq : ℚ) ^ 2)) *
        ((((chooseL g.r rem).map (fun A =>
          if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then 0
          else match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
            | [[u, v]] => ((g.autPvSteps.map Prod.fst).map (fun pv =>
                let Φ_e := lookupVerts Φ₀ pv dflt
                if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
                then fvCutWeight qi.qTree qi.Dq Φ_e u v else 0)).sum
            | _ => 0)).sum : ℕ) : ℚ) ∧
    (∑ e : Equiv.Perm (Fin g.k),
      if (∀ a b : Fin g.k, (codeGraph g.k g.cσ).Adj (e a) (e b) ↔ (codeGraph g.k g.cσ).Adj a b) then
        ∑ η : Fin g.r ↪ {x : Fin rc.N // x ∉ Finset.univ.image (e.toEmbedding.trans Φ)},
          f_sub (codeOfEmb G (joinEmb (e.toEmbedding.trans Φ) η))
      else 0) =
      ((g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen)) *
        ((((chooseL g.r rem).map (fun A =>
          if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then 0
          else match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
            | [[u, v]] => ((g.autPvSteps.map Prod.fst).map (fun pv =>
                let Φ_e := lookupVerts Φ₀ pv dflt
                if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
                then 1 else 0)).sum
            | _ => 0)).sum : ℕ) : ℚ) := by
  dsimp only
  set verts := fverts rc.N (mkCodeBT rc.N c)
  set G := codeGraph rc.N c
  set rem := remVerts Φ₀ verts
  set q_pat := qTreePatFn g.k qi.Dq qi.qTree
  set f_sub := linCutSubgroupFn g.k g.r qi.wNum qi.wDen sg
  have hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx) :=
    fverts_codeGraph_adj h16
  have hR_nd_idx : (R.map FVert.idx).Nodup := hverts_nd_idx.sublist ((mem_chooseL_sublist hR).map FVert.idx)
  have hΦ_nd_idx : (Φ₀.map FVert.idx).Nodup := hR_nd_idx.perm (hΦ_perm.symm.map FVert.idx)
  have hΦ_sub_verts : ∀ x ∈ Φ₀, x ∈ verts := fun x hx =>
    mem_chooseL_subset hR (hΦ_perm.mem_iff.mp hx)
  have hrem_nd : rem.Nodup := remVerts_nodup Φ₀ verts hverts_nd
  have hrem_nd_idx : (rem.map FVert.idx).Nodup := remVerts_idx_nodup Φ₀ verts hverts_nd_idx
  have hrem_len : rem.length = g.r + 2 := by
    have hverts_len : verts.length = rc.N := fverts_length rc.N _
    rw [remVerts_length Φ₀ verts hverts_nd_idx hΦ_nd_idx (fun x hx => List.mem_map.mpr ⟨x, hΦ_sub_verts x hx, rfl⟩),
      hverts_len, hΦ_len]
    omega
  have h_per_j := fun j => linCut_per_j rc h16 c g sg qi dflt hkrN hsg_H hDq_pos hq_bds
    hverts_nd hverts_nd_idx hverts_idx e_aut he_aut R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso j
  have h_prefilter_zero : ∀ A ∈ chooseL g.r rem,
      (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = true →
      ∀ j : Fin g.autPvSteps.length,
        findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
          (lookupVerts Φ₀ (g.autPvSteps[j.1]).1 dflt) A = false := fun A hA hskip j =>
    linCut_prefilter_zero G verts Φ₀ rem sg dflt hverts_adj hΦ_len hΦ_sub_verts rfl
      (e_aut j).toEquiv (g.autPvSteps[j.1]).1 (he_aut j).1 (he_aut j).2 hA hskip
  constructor
  · rw [linCut_aut_bij e_aut (fun e =>
      ∑ η' : Fin (g.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image (e.toEmbedding.trans Φ)},
        f_sub (codeOfEmb G (joinEmb (e.toEmbedding.trans Φ) (embTake g.r (g.r + 2) (by omega) η'))) *
        (if G.Adj ((joinEmb (e.toEmbedding.trans Φ) η') ⟨g.k + g.r, by omega⟩)
            ((joinEmb (e.toEmbedding.trans Φ) η') ⟨g.k + g.r + 1, by omega⟩)
         then (1 + q_pat (patMask G (e.toEmbedding.trans Φ)
            ((joinEmb (e.toEmbedding.trans Φ) η') ⟨g.k + g.r, by omega⟩)) *
            q_pat (patMask G (e.toEmbedding.trans Φ)
            ((joinEmb (e.toEmbedding.trans Φ) η') ⟨g.k + g.r + 1, by omega⟩))) / 2
         else 0))]
    have hsum_j1 : (∑ j : Fin g.autPvSteps.length,
        ∑ η' : Fin (g.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image ((e_aut j).toEquiv.toEmbedding.trans Φ)},
          f_sub (codeOfEmb G (joinEmb ((e_aut j).toEquiv.toEmbedding.trans Φ) (embTake g.r (g.r + 2) (by omega) η'))) *
          (if G.Adj ((joinEmb ((e_aut j).toEquiv.toEmbedding.trans Φ) η') ⟨g.k + g.r, by omega⟩)
              ((joinEmb ((e_aut j).toEquiv.toEmbedding.trans Φ) η') ⟨g.k + g.r + 1, by omega⟩)
           then (1 + q_pat (patMask G ((e_aut j).toEquiv.toEmbedding.trans Φ)
              ((joinEmb ((e_aut j).toEquiv.toEmbedding.trans Φ) η') ⟨g.k + g.r, by omega⟩)) *
              q_pat (patMask G ((e_aut j).toEquiv.toEmbedding.trans Φ)
              ((joinEmb ((e_aut j).toEquiv.toEmbedding.trans Φ) η') ⟨g.k + g.r + 1, by omega⟩))) / 2
           else 0)) =
        ∑ j : Fin g.autPvSteps.length,
          ((g.r.factorial : ℚ) / ((qi.Dq : ℚ) ^ 2)) *
            ((chooseL g.r rem).map (fun A =>
              match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
              | [[u, v]] =>
                if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
                    (lookupVerts Φ₀ (g.autPvSteps[j.1]).1 dflt) A else true)
                then ((qi.wNum : ℚ) / qi.wDen) *
                  (fvCutWeight qi.qTree qi.Dq (lookupVerts Φ₀ (g.autPvSteps[j.1]).1 dflt) u v : ℚ)
                else 0
              | _ => 0)).sum :=
      Finset.sum_congr rfl fun j _ => (h_per_j j).1
    rw [hsum_j1]
    rw [← Finset.mul_sum, linCut_fin_list_sum g.autPvSteps (fun pv =>
      ((chooseL g.r rem).map (fun A =>
        match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
        | [[u, v]] =>
          if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
              (lookupVerts Φ₀ pv dflt) A else true)
          then ((qi.wNum : ℚ) / qi.wDen) * (fvCutWeight qi.qTree qi.Dq (lookupVerts Φ₀ pv dflt) u v : ℚ) else 0
        | _ => 0)).sum), list_sum_map_comm]
    have hcoeff : (g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen) / ((qi.Dq : ℚ) ^ 2) =
        ((g.r.factorial : ℚ) / ((qi.Dq : ℚ) ^ 2)) * ((qi.wNum : ℚ) / qi.wDen) := by ring
    rw [list_nat_sum_map_cast, hcoeff, mul_assoc]
    refine congrArg (fun x => ((g.r.factorial : ℚ) / (qi.Dq : ℚ) ^ 2) * x) ?_
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun A hA => ?_)
    obtain ⟨u, v, _, _, _, _, _, _, hch_eq⟩ := linCut_rem2_spec hrem_nd hrem_nd_idx hrem_len hA
    by_cases hskip : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = true
    · simp only [hskip, ↓reduceIte, Nat.cast_zero, mul_zero]
      have hzero : ∀ pv ∈ g.autPvSteps.map Prod.fst,
          (match chooseL 2 (rem.filter (fun z => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
          | [[u, v]] =>
            if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
                (lookupVerts Φ₀ pv dflt) A else true)
            then ((qi.wNum : ℚ) / qi.wDen) * (fvCutWeight qi.qTree qi.Dq (lookupVerts Φ₀ pv dflt) u v : ℚ) else 0
          | _ => 0) = 0 := by
        intro pv hpv
        rw [List.mem_map] at hpv
        rcases hpv with ⟨step, hstep_mem, rfl⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hstep_mem
        have hff := h_prefilter_zero A hA hskip ⟨idx, hidx⟩
        rw [hidx_eq] at hff
        have huse : sg.useH = true := ((Bool.and_eq_true _ _).mp hskip).1
        rw [hch_eq]
        simp [huse, hff]
      rw [List.map_congr_left hzero, List.map_const', List.sum_replicate, nsmul_zero]
    · have hskip_f : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = false :=
        Bool.eq_false_iff.mpr hskip
      simp only [hskip_f, Bool.false_eq_true, ↓reduceIte, hch_eq]
      rw [list_nat_sum_map_cast, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun pv _ => ?_)
      by_cases hcond : (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
          (lookupVerts Φ₀ pv dflt) A else true) = true
      · simp [hcond]
      · simp [hcond]
  · rw [linCut_aut_bij e_aut (fun e =>
      ∑ η : Fin g.r ↪ {x : Fin rc.N // x ∉ Finset.univ.image (e.toEmbedding.trans Φ)},
        f_sub (codeOfEmb G (joinEmb (e.toEmbedding.trans Φ) η)))]
    have hsum_j2 : (∑ j : Fin g.autPvSteps.length,
        ∑ η : Fin g.r ↪ {x : Fin rc.N // x ∉ Finset.univ.image ((e_aut j).toEquiv.toEmbedding.trans Φ)},
          f_sub (codeOfEmb G (joinEmb ((e_aut j).toEquiv.toEmbedding.trans Φ) η))) =
        ∑ j : Fin g.autPvSteps.length,
          (g.r.factorial : ℚ) *
            ((chooseL g.r rem).map (fun A =>
              if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
                  (lookupVerts Φ₀ (g.autPvSteps[j.1]).1 dflt) A else true)
              then ((qi.wNum : ℚ) / qi.wDen) else 0)).sum :=
      Finset.sum_congr rfl fun j _ => (h_per_j j).2
    rw [hsum_j2]
    rw [← Finset.mul_sum, linCut_fin_list_sum g.autPvSteps (fun pv =>
      ((chooseL g.r rem).map (fun A =>
        if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
            (lookupVerts Φ₀ pv dflt) A else true)
        then ((qi.wNum : ℚ) / qi.wDen) else 0)).sum), list_sum_map_comm]
    rw [list_nat_sum_map_cast, mul_assoc]
    refine congrArg (fun x => (g.r.factorial : ℚ) * x) ?_
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun A hA => ?_)
    obtain ⟨u, v, _, _, _, _, _, _, hch_eq⟩ := linCut_rem2_spec hrem_nd hrem_nd_idx hrem_len hA
    by_cases hskip : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = true
    · simp only [hskip, ↓reduceIte, Nat.cast_zero, mul_zero]
      have hzero : ∀ pv ∈ g.autPvSteps.map Prod.fst,
          (if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted
              (lookupVerts Φ₀ pv dflt) A else true)
           then ((qi.wNum : ℚ) / qi.wDen) else 0) = 0 := by
        intro pv hpv
        rw [List.mem_map] at hpv
        rcases hpv with ⟨step, hstep_mem, rfl⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hstep_mem
        have hff := h_prefilter_zero A hA hskip ⟨idx, hidx⟩
        rw [hidx_eq] at hff
        have huse : sg.useH = true := ((Bool.and_eq_true _ _).mp hskip).1
        simp [huse, hff]
      rw [List.map_congr_left hzero, List.map_const', List.sum_replicate, nsmul_zero]
    · have hskip_f : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = false :=
        Bool.eq_false_iff.mpr hskip
      simp only [hskip_f, Bool.false_eq_true, ↓reduceIte, hch_eq]
      rw [list_nat_sum_map_cast, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun pv _ => ?_)
      split_ifs <;> simp

private lemma list_filterMap_pair_map_sum {α β γ : Type*} (l : List α)
    (w : α → Option β) (g : β → γ) (f : β → γ → ℕ) :
    ((l.filterMap (fun x => match w x with | none => none | some y => some (y, g y))).map
      (fun (y, z) => f y z)).sum =
    ((l.filterMap w).map (fun y => f y (g y))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : w x <;> simp [hx, ih]

private lemma list_map_filterMap_elim_sum {α β : Type*} (l : List α)
    (w : α → Option β) (g : β → ℚ) :
    ((l.filterMap w).map g).sum =
      (l.map (fun x => (w x).elim 0 g)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : w x <;> simp [hx, ih]

private lemma list_filterMap_option_map {α β γ : Type*} (l : List α)
    (w : α → Option β) (f : β → γ) :
    l.filterMap (fun x => (w x).map f) = (l.filterMap w).map f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : w x <;> simp [hx, ih]

open Classical in
private lemma linCut_embAvg_match {N k r : ℕ} (hk : k + r + 2 ≤ N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (σ : SimpleGraph (Fin k))
    (f_sub q_pat : ℕ → ℚ) (t : ℚ) :
    evalLinCut k r σ f_sub q_pat t G =
    ((∑ Φ : Fin k ↪ Fin N, if G.comap Φ = σ then
      ∑ η' : Fin (r + 2) ↪ {x : Fin N // x ∉ Finset.univ.image Φ},
        f_sub (codeOfEmb G (joinEmb Φ (embTake r (r + 2) (by omega) η'))) *
        (if G.Adj ((joinEmb Φ η') ⟨k + r, by omega⟩) ((joinEmb Φ η') ⟨k + r + 1, by omega⟩) then
          (1 + q_pat (patMask G Φ ((joinEmb Φ η') ⟨k + r, by omega⟩)) *
            q_pat (patMask G Φ ((joinEmb Φ η') ⟨k + r + 1, by omega⟩))) / 2
        else 0)
     else 0) / (N.descFactorial (k + r + 2) : ℚ)) -
    t * ((∑ Φ : Fin k ↪ Fin N, if G.comap Φ = σ then
      ∑ η : Fin r ↪ {x : Fin N // x ∉ Finset.univ.image Φ},
        f_sub (codeOfEmb G (joinEmb Φ η))
      else 0) / (N.descFactorial (k + r) : ℚ)) := by
  unfold evalLinCut
  have hn : k + r + 2 = k + (r + 2) := by omega
  have h1 := embAvg_head_sum_filter_assoc hn hk G σ
    (fun ψ => f_sub (codeOfEmb G (embTake (k + r) (k + r + 2) (by omega) ψ)) *
      (if G.Adj (ψ ⟨k + r, by omega⟩) (ψ ⟨k + r + 1, by omega⟩) then
        (1 + q_pat (patMask G (embTake k (k + r + 2) (by omega) ψ) (ψ ⟨k + r, by omega⟩)) *
          q_pat (patMask G (embTake k (k + r + 2) (by omega) ψ) (ψ ⟨k + r + 1, by omega⟩))) / 2
      else 0))
  have h1_assoc : embAvg (Fin (k + r + 2)) (Fin N) (fun ψ =>
      let Φ := embTake k (k + r + 2) (by omega) ψ
      let u := ψ ⟨k + r, by omega⟩
      let v := ψ ⟨k + r + 1, by omega⟩
      (if G.comap Φ = σ then (1 : ℚ) else 0) *
        f_sub (codeOfEmb G (embTake (k + r) (k + r + 2) (by omega) ψ)) *
        (if G.Adj u v then (1 + q_pat (patMask G Φ u) * q_pat (patMask G Φ v)) / 2 else 0)) =
      (∑ Φ : Fin k ↪ Fin N, if G.comap Φ = σ then
        ∑ η' : Fin (r + 2) ↪ {x : Fin N // x ∉ Finset.univ.image Φ},
          f_sub (codeOfEmb G (embTake (k + r) (k + r + 2) (by omega)
            ((finCongr hn).toEmbedding.trans (joinEmb Φ η')))) *
          (if G.Adj (((finCongr hn).toEmbedding.trans (joinEmb Φ η')) ⟨k + r, by omega⟩)
              (((finCongr hn).toEmbedding.trans (joinEmb Φ η')) ⟨k + r + 1, by omega⟩) then
            (1 + q_pat (patMask G (embTake k (k + r + 2) (by omega)
                  ((finCongr hn).toEmbedding.trans (joinEmb Φ η')))
                (((finCongr hn).toEmbedding.trans (joinEmb Φ η')) ⟨k + r, by omega⟩)) *
              q_pat (patMask G (embTake k (k + r + 2) (by omega)
                  ((finCongr hn).toEmbedding.trans (joinEmb Φ η')))
                (((finCongr hn).toEmbedding.trans (joinEmb Φ η')) ⟨k + r + 1, by omega⟩))) / 2
          else 0)
       else 0) / (N.descFactorial (k + r + 2) : ℚ) := by
    rw [← h1]
    congr 1; ext ψ; dsimp only; ring
  have h2 := embAvg_head_sum_filter (k := k) (d := r) (by omega) G σ
    (fun ψ => f_sub (codeOfEmb G ψ))
  rw [h1_assoc, h2]
  congr 1
  refine congrArg (· / (N.descFactorial (k + r + 2) : ℚ)) (Finset.sum_congr rfl fun Φ _ => ?_)
  split_ifs with hσ
  · refine Finset.sum_congr rfl fun η' _ => ?_
    have htake_kr : embTake (k + r) (k + r + 2) (by omega)
        ((finCongr hn).toEmbedding.trans (joinEmb Φ η')) =
        joinEmb Φ (embTake r (r + 2) (by omega) η') := by
      apply Function.Embedding.ext; intro i
      change (joinEmb Φ η') ⟨i.1, by omega⟩ = joinEmb Φ (embTake r (r + 2) (by omega) η') i
      by_cases hi : i.1 < k
      · simp [hi]
      · simp [hi]
    have htake_k : embTake k (k + r + 2) (by omega)
        ((finCongr hn).toEmbedding.trans (joinEmb Φ η')) = Φ := by
      apply Function.Embedding.ext; intro i
      change (joinEmb Φ η') ⟨i.1, by omega⟩ = Φ i
      simp [i.isLt]
    have ha1 : ((finCongr hn).toEmbedding.trans (joinEmb Φ η')) ⟨k + r, by omega⟩ =
        (joinEmb Φ η') ⟨k + r, by omega⟩ := rfl
    have ha2 : ((finCongr hn).toEmbedding.trans (joinEmb Φ η')) ⟨k + r + 1, by omega⟩ =
        (joinEmb Φ η') ⟨k + r + 1, by omega⟩ := rfl
    rw [htake_kr, htake_k, ha1, ha2]
  · rfl

open Classical in
private lemma evalPrepItem_linCut (rc : RawCert) (h2 : 2 ≤ rc.N) (h16 : rc.N ≤ 16)
    (ht_pos : 0 < rc.t_den) (c : ℕ) (g : LinCutSpec)
    (hg_ok : linCutStaticOk rc.N g = true) (dflt : FVert rc.N) :
    let pc := prepCert rc
    let verts := fverts rc.N (mkCodeBT rc.N c)
    let nums := evalPrepItem pc verts (fvEdgeCount verts) dflt (prepItem (.linCut g))
    let dens := certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den (.linCut g)
    nums.length = dens.length ∧
    (List.zipWith (fun (z : ℤ) (d : ℕ) => (z : ℚ) / (d : ℚ)) nums dens).sum =
      evalCertItemQ rc (.linCut g) (codeGraph rc.N c) := by
  dsimp only
  set verts := fverts rc.N (mkCodeBT rc.N c)
  set G := codeGraph rc.N c
  have hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup rc.N _
  have hverts_nd : verts.Nodup := List.Nodup.of_map FVert.idx hverts_nd_idx
  have hverts_idx : ∀ i : Fin rc.N, i ∈ verts.map FVert.idx := fun i => by
    rw [fverts_idx_eq]; exact List.mem_finRange i
  have hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx) :=
    fverts_codeGraph_adj h16
  have hg_raw := hg_ok
  unfold linCutStaticOk at hg_raw
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hg_raw
  rcases hg_raw with ⟨⟨⟨⟨hkrN, _⟩, hmeta⟩, hautValid⟩, hsgs_ok⟩
  have hk16 : g.k ≤ 16 := by omega
  obtain ⟨hσ_edges, hσ_degs, hσ_degs_sorted, hσ_sig6⟩ := checkCodeMeta_sound hk16 hmeta
  have hσ_adj : ∀ i < g.k, ∀ j < g.k, codeAdj g.cσ i j = codeAdj g.cσ i j := fun _ _ _ _ => rfl
  obtain ⟨e_aut, he_aut⟩ := autPvStepsValid_to_equiv (codeAdj g.cσ) g.σ_degs hσ_adj hσ_degs
    g.gens_pv g.autPvSteps hautValid
  dsimp only [prepCert, evalPrepItem, prepItem, certItemDens, evalCertItemQ]
  set rootPairs : List (List (FVert rc.N) × List (FVert rc.N)) :=
    (chooseL g.k verts).filterMap fun R =>
      (findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6 R).map fun Φ₀ =>
        (Φ₀, remVerts Φ₀ verts)
  have hlen_sg : ∀ (rps : List (List (FVert rc.N) × List (FVert rc.N))) (sg : LinCutSubgroup),
      (List.zipWith (fun x qi => (qi.wNum : ℤ) * (g.r.factorial : ℤ) *
          ((rc.t_den * x.1 : ℤ) - ((2 * qi.Dq * qi.Dq * rc.t_num * x.2 : ℕ) : ℤ)))
        (evalLinCutSubgroup g.k g.r (g.autPvSteps.map Prod.fst) rps dflt sg) sg.qItems).length =
      (sg.qItems.map fun qi => rc.N.factorial * qi.Dq * qi.Dq * rc.t_den * qi.wDen).length := by
    intro rps sg
    rw [evalLinCutSubgroup_eq_map, list_zipWith_map_left_same]
    simp
  refine ⟨?_, ?_⟩
  · simp only [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun sg _ => hlen_sg _ sg
  · rw [list_zipWith_flatMap_same g.subgroups _ _ _ (fun sg _ => hlen_sg _ sg), list_sum_flatMap]
    refine congrArg List.sum (List.map_congr_left fun sg hsg => ?_)
    rcases hsgs_ok sg hsg with ⟨hsg_H, hqis_ok⟩
    rw [evalLinCutSubgroup_eq_map, list_zipWith_map_left_same, list_zipWith_map_map]
    refine congrArg List.sum (List.map_congr_left fun qi hqi => ?_)
    rcases hqis_ok qi hqi with ⟨⟨hDq_pos, hwDen_pos⟩, hq_bds⟩
    simp only [decide_eq_true_eq] at hDq_pos hwDen_pos
    set res := evalLinCutOne g.k g.r (g.autPvSteps.map Prod.fst) rootPairs dflt sg qi
    let q_pat := qTreePatFn g.k qi.Dq qi.qTree
    let f_sub := linCutSubgroupFn g.k g.r qi.wNum qi.wDen sg
    let Fw : List (FVert rc.N) → ℕ := fun Φ₀ =>
      ((chooseL g.r (remVerts Φ₀ verts)).map (fun A =>
        if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then 0
        else match chooseL 2 ((remVerts Φ₀ verts).filter (fun (z : FVert rc.N) => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
          | [[u, v]] => ((g.autPvSteps.map Prod.fst).map (fun pv =>
              let Φ_e := lookupVerts Φ₀ pv dflt
              if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
              then fvCutWeight qi.qTree qi.Dq Φ_e u v else 0)).sum
          | _ => 0)).sum
    let Fc : List (FVert rc.N) → ℕ := fun Φ₀ =>
      ((chooseL g.r (remVerts Φ₀ verts)).map (fun A =>
        if sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted)) then 0
        else match chooseL 2 ((remVerts Φ₀ verts).filter (fun (z : FVert rc.N) => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
          | [[u, v]] => ((g.autPvSteps.map Prod.fst).map (fun pv =>
              let Φ_e := lookupVerts Φ₀ pv dflt
              if (if sg.useH then findFlagExt g.k g.r (codeAdj sg.cH) sg.H_edges sg.H_degs sg.H_degs_sorted Φ_e A else true)
              then 1 else 0)).sum
          | _ => 0)).sum
    have h_per_root := fun R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso =>
      linCut_per_root rc h16 c g sg qi dflt hkrN hsg_H hDq_pos hq_bds
        hverts_nd hverts_nd_idx hverts_idx e_aut he_aut R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso
    have h_term1_roots := sum_root_emb_eq_chooseL_auts G verts hverts_nd_idx hverts_idx hverts_adj
      (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6
      (fun _ _ _ _ => rfl) hσ_edges hσ_degs_sorted hσ_degs hσ_sig6
      (fun Φ => ∑ η' : Fin (g.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
        f_sub (codeOfEmb G (joinEmb Φ (embTake g.r (g.r + 2) (by omega) η'))) *
        (if G.Adj ((joinEmb Φ η') ⟨g.k + g.r, by omega⟩)
            ((joinEmb Φ η') ⟨g.k + g.r + 1, by omega⟩)
         then (1 + q_pat (patMask G Φ ((joinEmb Φ η') ⟨g.k + g.r, by omega⟩)) *
            q_pat (patMask G Φ ((joinEmb Φ η') ⟨g.k + g.r + 1, by omega⟩))) / 2
         else 0))
      (fun Φ₀ => ((g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen) / ((qi.Dq : ℚ) ^ 2)) * (Fw Φ₀ : ℚ))
      (fun R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso =>
        (h_per_root R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso).1)
    have h_term2_roots := sum_root_emb_eq_chooseL_auts G verts hverts_nd_idx hverts_idx hverts_adj
      (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6
      (fun _ _ _ _ => rfl) hσ_edges hσ_degs_sorted hσ_degs hσ_sig6
      (fun Φ => ∑ η : Fin g.r ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
        f_sub (codeOfEmb G (joinEmb Φ η)))
      (fun Φ₀ => ((g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen)) * (Fc Φ₀ : ℚ))
      (fun R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso =>
        (h_per_root R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso).2)
    have hrootPairs_eq : rootPairs = ((chooseL g.k verts).filterMap
        (findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6)).map
        (fun Φ₀ => (Φ₀, remVerts Φ₀ verts)) :=
      list_filterMap_option_map (chooseL g.k verts)
        (findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6)
        (fun Φ₀ => (Φ₀, remVerts Φ₀ verts))
    have hres_eq : res = ((((chooseL g.k verts).filterMap
        (findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6)).map Fw).sum,
        (((chooseL g.k verts).filterMap
        (findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6)).map Fc).sum) := by
      dsimp only [res]
      rw [evalLinCutOne_eq_sums, hrootPairs_eq]
      ext <;> dsimp only <;> rw [List.map_map] <;>
        refine congrArg List.sum (List.map_congr_left fun Φ₀ _ => ?_) <;>
        (dsimp only [Function.comp_def, Fw, Fc]
         refine congrArg List.sum (List.map_congr_left fun A _ => ?_)
         by_cases hskip : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = true
         · simp only [hskip, ↓reduceIte]
         · have hskip_f : (sg.useH && ((fvEdgeCount (Φ₀ ++ A) != sg.H_edges) || (fvSortedDegs (Φ₀ ++ A) != sg.H_degs_sorted))) = false :=
             Bool.eq_false_iff.mpr hskip
           simp only [hskip_f, Bool.false_eq_true, ↓reduceIte]
           cases chooseL 2 ((remVerts Φ₀ verts).filter (fun (z : FVert rc.N) => (vertMask A &&& (1 <<< z.idx.1)) == 0)) with
           | nil => rfl
           | cons P rest =>
             cases P with
             | nil => rfl
             | cons u t1 =>
               cases t1 with
               | nil => rfl
               | cons v t2 =>
                 cases t2 with
                 | cons _ _ => rfl
                 | nil =>
                   cases rest <;> rfl)
    have h_term1_tw : (∑ Φ : Fin g.k ↪ Fin rc.N, if G.comap Φ = codeGraph g.k g.cσ then
        ∑ η' : Fin (g.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
          f_sub (codeOfEmb G (joinEmb Φ (embTake g.r (g.r + 2) (by omega) η'))) *
          (if G.Adj ((joinEmb Φ η') ⟨g.k + g.r, by omega⟩)
              ((joinEmb Φ η') ⟨g.k + g.r + 1, by omega⟩)
           then (1 + q_pat (patMask G Φ ((joinEmb Φ η') ⟨g.k + g.r, by omega⟩)) *
              q_pat (patMask G Φ ((joinEmb Φ η') ⟨g.k + g.r + 1, by omega⟩))) / 2
           else 0)
        else 0) =
        ((g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen) / ((qi.Dq : ℚ) ^ 2)) * (res.1 : ℚ) := by
      rw [h_term1_roots]
      trans ((chooseL g.k verts).map (fun R =>
          (findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6 R).elim 0
            (fun Φ₀ => ((g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen) / ((qi.Dq : ℚ) ^ 2)) * (Fw Φ₀ : ℚ)))).sum
      · exact congrArg List.sum (List.map_congr_left fun R _ => by
          cases findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6 R <;> rfl)
      · rw [← list_map_filterMap_elim_sum (chooseL g.k verts)
          (findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6)
          (fun Φ₀ => ((g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen) / ((qi.Dq : ℚ) ^ 2)) * (Fw Φ₀ : ℚ)),
          List.sum_map_mul_left, ← list_nat_sum_map_cast, hres_eq]
    have h_term2_tc : (∑ Φ : Fin g.k ↪ Fin rc.N, if G.comap Φ = codeGraph g.k g.cσ then
        ∑ η : Fin g.r ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
          f_sub (codeOfEmb G (joinEmb Φ η))
        else 0) =
        ((g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen)) * (res.2 : ℚ) := by
      rw [h_term2_roots]
      trans ((chooseL g.k verts).map (fun R =>
          (findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6 R).elim 0
            (fun Φ₀ => ((g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen)) * (Fc Φ₀ : ℚ)))).sum
      · exact congrArg List.sum (List.map_congr_left fun R _ => by
          cases findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6 R <;> rfl)
      · rw [← list_map_filterMap_elim_sum (chooseL g.k verts)
          (findRootWitness g.k (codeAdj g.cσ) g.σ_edges g.σ_degs g.σ_degs_sorted g.σ_sig6)
          (fun Φ₀ => ((g.r.factorial : ℚ) * ((qi.wNum : ℚ) / qi.wDen)) * (Fc Φ₀ : ℚ)),
          List.sum_map_mul_left, ← list_nat_sum_map_cast, hres_eq]
    rw [linCut_embAvg_match (N := rc.N) (k := g.k) (r := g.r) (by omega) (codeGraph rc.N c)
      (codeGraph g.k g.cσ) (linCutSubgroupFn g.k g.r qi.wNum qi.wDen sg)
      (qTreePatFn g.k qi.Dq qi.qTree) ((rc.t_num : ℚ) / (rc.t_den : ℚ))]
    change _ = _ / (rc.N.descFactorial (g.k + g.r + 2) : ℚ) -
        ((rc.t_num : ℚ) / (rc.t_den : ℚ)) * (_ / (rc.N.descFactorial (g.k + g.r) : ℚ))
    rw [h_term1_tw, h_term2_tc]
    have hdf1 : rc.N.descFactorial (g.k + g.r + 2) = rc.N.factorial := by
      rw [hkrN, Nat.descFactorial_self]
    have hdf2 : 2 * rc.N.descFactorial (g.k + g.r) = rc.N.factorial := by
      have hadd := descFactorial_add rc.N (g.k + g.r) 2
      have hsub : rc.N - (g.k + g.r) = 2 := by omega
      rw [hkrN, Nat.descFactorial_self, hsub, show (2 : ℕ).descFactorial 2 = 2 by decide] at hadd
      omega
    have hfac_pos : (0 : ℚ) < (rc.N.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos rc.N
    have hdf2_q : (rc.N.descFactorial (g.k + g.r) : ℚ) = (rc.N.factorial : ℚ) / 2 := by
      have h : ((2 * rc.N.descFactorial (g.k + g.r) : ℕ) : ℚ) = (rc.N.factorial : ℚ) := by
        exact_mod_cast hdf2
      push_cast at h
      linarith
    have hDq_pos_q : (0 : ℚ) < qi.Dq := by exact_mod_cast hDq_pos
    have hwDen_pos_q : (0 : ℚ) < qi.wDen := by exact_mod_cast hwDen_pos
    have ht_pos_q : (0 : ℚ) < rc.t_den := by exact_mod_cast ht_pos
    rw [hdf1, hdf2_q]
    push_cast
    field_simp

-- ==========================================================================
-- `sos`, `sqEdge`, `sqCut` Bridges
-- ==========================================================================

private lemma foldl_add_quad_init {α : Type*} (f1 f2 f3 f4 : α → ℕ) (xs : List α)
    (init : ℕ × ℕ × ℕ × ℕ) :
    xs.foldl (fun (a1, a2, a3, a4) x => (a1 + f1 x, a2 + f2 x, a3 + f3 x, a4 + f4 x)) init =
      (init.1 + (xs.map f1).sum, init.2.1 + (xs.map f2).sum,
       init.2.2.1 + (xs.map f3).sum, init.2.2.2 + (xs.map f4).sum) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    simp only [Nat.add_assoc]

private lemma evalSosSums_eq (rs : PrepRootSpec) (qb : PrepQuadBlock)
    (hn : rs.nAuts = rs.autPfBTs.length)
    (rootCands : List (List (ℕ × ℕ))) :
    evalSosSums rs qb rootCands =
      ((rootCands.map (fun cands =>
        foldSymNat false abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) cands)).sum,
       (rootCands.map (fun cands =>
        foldSymNat false abDisjCand (fun _ _ => 1) cands)).sum) := by
  unfold evalSosSums
  by_cases huf : (qb.useMat && qb.foldAut) = true
  · have huf' := huf
    rw [Bool.and_eq_true] at huf'
    simp only [huf, ↓reduceIte]
    have hm : ∀ cands : List (ℕ × ℕ),
        foldSymNat false abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) cands =
          rs.nAuts * foldSymNat false abDisjCand (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1) cands := by
      intro cands
      unfold matLookup
      simp only [huf'.1, huf'.2, ↓reduceIte, hn, foldSymNat_mul_left]
    have hfl : ∀ (xs : List (List (ℕ × ℕ))) (init : ℕ × ℕ),
        xs.foldl (fun (accS, accP) cands =>
          let (s, p) := foldSymNat2 abDisjCand (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1) (fun _ _ => 1) cands
          (accS + rs.nAuts * s, accP + p)) init =
          (init.1 + rs.nAuts * (xs.map (fun cands =>
              foldSymNat false abDisjCand (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1) cands)).sum,
           init.2 + (xs.map (fun cands => foldSymNat false abDisjCand (fun _ _ => 1) cands)).sum) := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        rw [List.foldl_cons, ih]
        simp only [List.map_cons, List.sum_cons, foldSymNat2_eq]
        ext <;> dsimp only <;> ring
    rw [hfl rootCands (0, 0), Nat.zero_add, Nat.zero_add, list_mul_sum_nat]
    exact Prod.ext (congrArg List.sum (List.map_congr_left fun cands _ => (hm cands).symm)) rfl
  · have huf_f : (qb.useMat && qb.foldAut) = false := Bool.eq_false_iff.mpr huf
    simp only [huf_f, Bool.false_eq_true, ↓reduceIte]
    have hfl : ∀ (xs : List (List (ℕ × ℕ))) (init : ℕ × ℕ),
        xs.foldl (fun (accS, accP) cands =>
          let (s, p) := foldSymNat2 abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) (fun _ _ => 1) cands
          (accS + s, accP + p)) init =
          (init.1 + (xs.map (fun cands =>
              foldSymNat false abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) cands)).sum,
           init.2 + (xs.map (fun cands => foldSymNat false abDisjCand (fun _ _ => 1) cands)).sum) := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        rw [List.foldl_cons, ih]
        simp only [List.map_cons, List.sum_cons, foldSymNat2_eq]
        ext <;> dsimp only <;> ring
    simpa using hfl rootCands (0, 0)

private lemma evalSqEdgeSums_eq (rs : PrepRootSpec) (qb : PrepQuadBlock)
    (hn : rs.nAuts = rs.autPfBTs.length)
    (rootData : List (List (ℕ × ℕ) × List ℕ)) :
    evalSqEdgeSums rs qb rootData =
      ((rootData.map (fun (cands, _) =>
        foldSymNat false abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) cands)).sum,
       (rootData.map (fun (cands, _) =>
        foldSymNat false abDisjCand (fun _ _ => 1) cands)).sum,
       (rootData.map (fun (cands, remEdges) =>
        foldSymNat false abDisjCand (fun c₁ c₂ =>
          matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1 * countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands)).sum,
       (rootData.map (fun (cands, remEdges) =>
        foldSymNat false abDisjCand (fun c₁ c₂ =>
          countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands)).sum) := by
  unfold evalSqEdgeSums
  by_cases huf : (qb.useMat && qb.foldAut) = true
  · have huf' := huf
    rw [Bool.and_eq_true] at huf'
    simp only [huf, ↓reduceIte]
    have hm1 : ∀ cands : List (ℕ × ℕ),
        foldSymNat false abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) cands =
          rs.nAuts * foldSymNat false abDisjCand (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1) cands := by
      intro cands; unfold matLookup; simp only [huf'.1, huf'.2, ↓reduceIte, hn, foldSymNat_mul_left]
    have hm2 : ∀ (cands : List (ℕ × ℕ)) (remEdges : List ℕ),
        foldSymNat false abDisjCand (fun c₁ c₂ =>
          matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1 * countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands =
          rs.nAuts * foldSymNat false abDisjCand (fun c₁ c₂ =>
            packedMatLookup qb c₁.1 c₂.1 * countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands := by
      intro cands remEdges; unfold matLookup
      simp only [huf'.1, huf'.2, ↓reduceIte, hn, Nat.mul_assoc, foldSymNat_mul_left]
    have hfl : ∀ (xs : List (List (ℕ × ℕ) × List ℕ)) (init : ℕ × ℕ × ℕ × ℕ),
        xs.foldl (fun (accM, accP, accME, accE) (cands, remEdges) =>
          let (m, p, me, e) := foldSymNatPairProd abDisjCand
            (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1)
            (fun c₁ c₂ => countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands
          (accM + rs.nAuts * m, accP + p, accME + rs.nAuts * me, accE + e)) init =
          (init.1 + rs.nAuts * (xs.map (fun (cands, _) =>
              foldSymNat false abDisjCand (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1) cands)).sum,
           init.2.1 + (xs.map (fun (cands, _) => foldSymNat false abDisjCand (fun _ _ => 1) cands)).sum,
           init.2.2.1 + rs.nAuts * (xs.map (fun (cands, remEdges) =>
              foldSymNat false abDisjCand (fun c₁ c₂ =>
                packedMatLookup qb c₁.1 c₂.1 * countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands)).sum,
           init.2.2.2 + (xs.map (fun (cands, remEdges) =>
              foldSymNat false abDisjCand (fun c₁ c₂ => countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands)).sum) := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        rcases x with ⟨cands, remEdges⟩
        rw [List.foldl_cons, ih]
        simp only [List.map_cons, List.sum_cons, foldSymNatPairProd_eq]
        ext <;> dsimp only <;> ring
    rw [hfl rootData (0, 0, 0, 0), Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add,
      list_mul_sum_nat, list_mul_sum_nat]
    refine Prod.ext (congrArg List.sum (List.map_congr_left fun (cands, _) _ => (hm1 cands).symm))
      (Prod.ext rfl (Prod.ext (congrArg List.sum (List.map_congr_left fun (cands, remEdges) _ =>
        (hm2 cands remEdges).symm)) rfl))
  · have huf_f : (qb.useMat && qb.foldAut) = false := Bool.eq_false_iff.mpr huf
    simp only [huf_f, Bool.false_eq_true, ↓reduceIte, foldSymNatPairProd_eq]
    simpa using foldl_add_quad_init
      (fun (cands, _) => foldSymNat false abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) cands)
      (fun (cands, _) => foldSymNat false abDisjCand (fun _ _ => 1) cands)
      (fun (cands, remEdges) => foldSymNat false abDisjCand (fun c₁ c₂ =>
        matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1 * countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands)
      (fun (cands, remEdges) => foldSymNat false abDisjCand (fun c₁ c₂ =>
        countMaskDisj (c₁.2 ||| c₂.2) remEdges) cands)
      rootData (0, 0, 0, 0)

private lemma evalSqCutSums_true_eq {N : ℕ} (rs : PrepRootSpec) (Dq : ℕ) (qTree : BTree ℕ)
    (qb : PrepQuadBlock) (dflt : FVert N)
    (hn : rs.nAuts = rs.autPfBTs.length)
    (rootData : List (List (FVert N) × List (ℕ × ℕ) × List (ℕ × FVert N × FVert N))) :
    evalSqCutSums rs true Dq qTree qb dflt rootData =
      ((rootData.map (fun (_, cands, _) =>
        foldSymNat false abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) cands)).sum,
       (rootData.map (fun (_, cands, _) =>
        foldSymNat false abDisjCand (fun _ _ => 1) cands)).sum,
       (rootData.map (fun (Φ₀, cands, remCE) =>
        foldSymNat false abDisjCand (fun c₁ c₂ =>
          matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1 * sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands)).sum,
       (rootData.map (fun (Φ₀, cands, remCE) =>
        foldSymNat false abDisjCand (fun c₁ c₂ =>
          sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands)).sum) := by
  unfold evalSqCutSums
  simp only [↓reduceIte]
  by_cases huf : (qb.useMat && qb.foldAut) = true
  · have huf' := huf
    rw [Bool.and_eq_true] at huf'
    simp only [huf, ↓reduceIte]
    have hm1 : ∀ cands : List (ℕ × ℕ),
        foldSymNat false abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) cands =
          rs.nAuts * foldSymNat false abDisjCand (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1) cands := by
      intro cands; unfold matLookup; simp only [huf'.1, huf'.2, ↓reduceIte, hn, foldSymNat_mul_left]
    have hm2 : ∀ (Φ₀ : List (FVert N)) (cands : List (ℕ × ℕ)) (remCE : List (ℕ × FVert N × FVert N)),
        foldSymNat false abDisjCand (fun c₁ c₂ =>
          matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1 * sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands =
          rs.nAuts * foldSymNat false abDisjCand (fun c₁ c₂ =>
            packedMatLookup qb c₁.1 c₂.1 * sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands := by
      intro Φ₀ cands remCE; unfold matLookup
      simp only [huf'.1, huf'.2, ↓reduceIte, hn, Nat.mul_assoc, foldSymNat_mul_left]
    have hfl : ∀ (xs : List (List (FVert N) × List (ℕ × ℕ) × List (ℕ × FVert N × FVert N))) (init : ℕ × ℕ × ℕ × ℕ),
        xs.foldl (fun (accM, accP, accMW, accW) (Φ₀, cands, remCE) =>
          let (m, p, mw, w) := foldSymNatPairProd abDisjCand
            (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1)
            (fun c₁ c₂ => sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands
          (accM + rs.nAuts * m, accP + p, accMW + rs.nAuts * mw, accW + w)) init =
          (init.1 + rs.nAuts * (xs.map (fun (_, cands, _) =>
              foldSymNat false abDisjCand (fun c₁ c₂ => packedMatLookup qb c₁.1 c₂.1) cands)).sum,
           init.2.1 + (xs.map (fun (_, cands, _) => foldSymNat false abDisjCand (fun _ _ => 1) cands)).sum,
           init.2.2.1 + rs.nAuts * (xs.map (fun (Φ₀, cands, remCE) =>
              foldSymNat false abDisjCand (fun c₁ c₂ =>
                packedMatLookup qb c₁.1 c₂.1 * sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands)).sum,
           init.2.2.2 + (xs.map (fun (Φ₀, cands, remCE) =>
              foldSymNat false abDisjCand (fun c₁ c₂ => sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands)).sum) := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        rcases x with ⟨Φ₀, cands, remCE⟩
        rw [List.foldl_cons, ih]
        simp only [List.map_cons, List.sum_cons, foldSymNatPairProd_eq]
        ext <;> dsimp only <;> ring
    rw [hfl rootData (0, 0, 0, 0), Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add,
      list_mul_sum_nat, list_mul_sum_nat]
    refine Prod.ext (congrArg List.sum (List.map_congr_left fun (_, cands, _) _ => (hm1 cands).symm))
      (Prod.ext rfl (Prod.ext (congrArg List.sum (List.map_congr_left fun (Φ₀, cands, remCE) _ =>
        (hm2 Φ₀ cands remCE).symm)) rfl))
  · have huf_f : (qb.useMat && qb.foldAut) = false := Bool.eq_false_iff.mpr huf
    simp only [huf_f, Bool.false_eq_true, ↓reduceIte, foldSymNatPairProd_eq]
    simpa using foldl_add_quad_init
      (fun (_, cands, _) => foldSymNat false abDisjCand (fun c₁ c₂ => matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1) cands)
      (fun (_, cands, _) => foldSymNat false abDisjCand (fun _ _ => 1) cands)
      (fun (Φ₀, cands, remCE) => foldSymNat false abDisjCand (fun c₁ c₂ =>
        matLookup rs.d_log qb rs.autPfBTs c₁.1 c₂.1 * sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands)
      (fun (Φ₀, cands, remCE) => foldSymNat false abDisjCand (fun c₁ c₂ =>
        sumCutMaskDisj qTree Dq Φ₀ (c₁.2 ||| c₂.2) remCE) cands)
      rootData (0, 0, 0, 0)

private lemma evalSqCutSums_false_eq {N : ℕ} (rs : PrepRootSpec) (Dq : ℕ) (qTree : BTree ℕ)
    (qb : PrepQuadBlock) (dflt : FVert N)
    (rootData : List (List (FVert N) × List (ℕ × ℕ) × List (ℕ × FVert N × FVert N))) :
    evalSqCutSums rs false Dq qTree qb dflt rootData =
      ((rootData.map (fun (_, cands, _) =>
        (rs.autPairs.map (fun (_, pfBT) =>
          foldSymNat false abDisjCand (fun c₁ c₂ =>
            rawMatLookup qb (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT)) cands)).sum)).sum,
       (rootData.map (fun (_, cands, _) =>
        (rs.autPairs.map (fun (_, _) =>
          foldSymNat false abDisjCand (fun _ _ => 1) cands)).sum)).sum,
       (rootData.map (fun (Φ₀, cands, remCE) =>
        (rs.autPairs.map (fun (pv, pfBT) =>
          let Φ_e := lookupVerts Φ₀ pv dflt
          foldSymNat false abDisjCand (fun c₁ c₂ =>
            rawMatLookup qb (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT) *
              sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) remCE) cands)).sum)).sum,
       (rootData.map (fun (Φ₀, cands, remCE) =>
        (rs.autPairs.map (fun (pv, _) =>
          let Φ_e := lookupVerts Φ₀ pv dflt
          foldSymNat false abDisjCand (fun c₁ c₂ =>
            sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) remCE) cands)).sum)).sum) := by
  unfold evalSqCutSums
  simp only [Bool.false_eq_true, ↓reduceIte, foldSymNatPairProd_eq]
  have hfold : ∀ (rd : List (List (FVert N) × List (ℕ × ℕ) × List (ℕ × FVert N × FVert N)))
      (init : ℕ × ℕ × ℕ × ℕ),
      rd.foldl (fun (accM, accP, accMW, accW) (Φ₀, cands, remCE) =>
        rs.autPairs.foldl (fun (aM, aP, aMW, aW) (pv, pfBT) =>
          let Φ_e := lookupVerts Φ₀ pv dflt
          let m := foldSymNat false abDisjCand (fun c₁ c₂ =>
            rawMatLookup qb (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT)) cands
          let p := foldSymNat false abDisjCand (fun _ _ => 1) cands
          let mw := foldSymNat false abDisjCand (fun c₁ c₂ =>
            rawMatLookup qb (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT) *
              sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) remCE) cands
          let w := foldSymNat false abDisjCand (fun c₁ c₂ =>
            sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) remCE) cands
          (aM + m, aP + p, aMW + mw, aW + w)) (accM, accP, accMW, accW)) init =
      (init.1 + (rd.map (fun (_, cands, _) => (rs.autPairs.map (fun (_, pfBT) =>
          foldSymNat false abDisjCand (fun c₁ c₂ =>
            rawMatLookup qb (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT)) cands)).sum)).sum,
       init.2.1 + (rd.map (fun (_, cands, _) => (rs.autPairs.map (fun (_, _) =>
          foldSymNat false abDisjCand (fun _ _ => 1) cands)).sum)).sum,
       init.2.2.1 + (rd.map (fun (Φ₀, cands, remCE) => (rs.autPairs.map (fun (pv, pfBT) =>
          let Φ_e := lookupVerts Φ₀ pv dflt
          foldSymNat false abDisjCand (fun c₁ c₂ =>
            rawMatLookup qb (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT) *
              sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) remCE) cands)).sum)).sum,
       init.2.2.2 + (rd.map (fun (Φ₀, cands, remCE) => (rs.autPairs.map (fun (pv, _) =>
          let Φ_e := lookupVerts Φ₀ pv dflt
          foldSymNat false abDisjCand (fun c₁ c₂ =>
            sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) remCE) cands)).sum)).sum) := by
    intro rd
    induction rd with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      rcases x with ⟨Φ₀, cands, remCE⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hin := foldl_add_quad_init
        (fun (_, pfBT) => foldSymNat false abDisjCand (fun c₁ c₂ =>
          rawMatLookup qb (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT)) cands)
        (fun (_, _) => foldSymNat false abDisjCand (fun _ _ => 1) cands)
        (fun (pv, pfBT) =>
          let Φ_e := lookupVerts Φ₀ pv dflt
          foldSymNat false abDisjCand (fun c₁ c₂ =>
            rawMatLookup qb (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT) *
              sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) remCE) cands)
        (fun (pv, _) =>
          let Φ_e := lookupVerts Φ₀ pv dflt
          foldSymNat false abDisjCand (fun c₁ c₂ =>
            sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) remCE) cands)
        rs.autPairs (init.1, init.2.1, init.2.2.1, init.2.2.2)
      dsimp only at hin ⊢
      rw [hin, ih]
      ext <;> dsimp only <;> omega
  simpa using hfold rootData (0, 0, 0, 0)

private lemma sumCutMaskDisj_eq_sum {N : ℕ} (qTree : BTree ℕ) (Dq : ℕ) (Φ₀ : List (FVert N))
    (abMask : ℕ) (rem : List (FVert N)) :
    sumCutMaskDisj qTree Dq Φ₀ abMask (remCutEdgeVerts rem) =
      ((chooseL 2 rem).map (fun P =>
        if P.all (fun z => (abMask &&& (1 <<< z.idx.1)) == 0) then
          match P with | [u, v] => fvCutWeight qTree Dq Φ₀ u v | _ => 0
        else 0)).sum := by
  unfold sumCutMaskDisj
  have h1 : (remCutEdgeVerts rem).foldl
      (fun acc (em, u, v) => if (abMask &&& em) == 0 then acc + fvCutWeight qTree Dq Φ₀ u v else acc) 0 =
      ((remCutEdgeVerts rem).map (fun (em, u, v) =>
        (em, fvCutWeight qTree Dq Φ₀ u v))).foldl
        (fun acc (em, w) => if (abMask &&& em) == 0 then acc + w else acc) 0 := by
    rw [List.foldl_map]
  rw [h1, remCutEdgeVerts_sum_eq, chooseL_two_filter_sum]

private lemma countMaskDisj_eq_sum {N : ℕ} (abMask : ℕ) (rem : List (FVert N)) :
    countMaskDisj abMask (remEdgesMask rem) =
      ((chooseL 2 rem).map (fun P =>
        if P.all (fun z => (abMask &&& (1 <<< z.idx.1)) == 0) then
          match P with | [u, v] => if fvAdj u v then 1 else 0 | _ => 0
        else 0)).sum := by
  unfold countMaskDisj
  rw [remEdgesMask_count_eq_fvEdgeCount, ← chooseL_two_fvEdgeCount, chooseL_two_filter_sum]

private lemma fvCutWeight_eq_qTreePatFn {N k : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (verts : List (FVert N)) (hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx))
    (qTree : BTree ℕ) (Dq : ℕ) (hDq : 0 < Dq) (hqb : checkQBounds k Dq qTree = true)
    (Φ₀ : List (FVert N)) (hΦ_len : Φ₀.length = k) (hΦ_sub : ∀ r ∈ Φ₀, r ∈ verts)
    (Φ : Fin k ↪ Fin N) (hΦ_idx : ∀ i : Fin k, Φ i = (Φ₀[i.1]'(by omega)).idx)
    {u v : FVert N} (hu : u ∈ verts) (hv : v ∈ verts) :
    ((fvCutWeight qTree Dq Φ₀ u v : ℚ) / (2 * (Dq : ℚ) ^ 2)) =
      if G.Adj u.idx v.idx then
        (1 + qTreePatFn k Dq qTree (patMask G Φ u.idx) *
             qTreePatFn k Dq qTree (patMask G Φ v.idx)) / 2
      else 0 := by
  have hpu_lt : patMaskFv Φ₀ u < 2 ^ k := by
    unfold patMaskFv; rw [← hΦ_len]; simpa using bitsToNat_lt (Φ₀.map (fun r => fvAdj u r))
  have hpv_lt : patMaskFv Φ₀ v < 2 ^ k := by
    unfold patMaskFv; rw [← hΦ_len]; simpa using bitsToNat_lt (Φ₀.map (fun r => fvAdj v r))
  have hbu : btVal (foldStep (fun r => fvAdj u r) Φ₀ qTree) ≤ 2 * Dq := by
    rw [foldStep_patMaskFv]; exact checkQBounds_sound hqb hpu_lt
  have hbv : btVal (foldStep (fun r => fvAdj v r) Φ₀ qTree) ≤ 2 * Dq := by
    rw [foldStep_patMaskFv]; exact checkQBounds_sound hqb hpv_lt
  rw [fvCutWeight_cast qTree Dq hDq Φ₀ u v hbu hbv]
  have hpu_eq : patMaskFv Φ₀ u = patMask G Φ u.idx :=
    patMaskFv_eq_patMask G Φ₀ hΦ_len Φ (fun i => (hΦ_idx i).symm) u
      (fun r hr => hverts_adj u hu r (hΦ_sub r hr))
  have hpv_eq : patMaskFv Φ₀ v = patMask G Φ v.idx :=
    patMaskFv_eq_patMask G Φ₀ hΦ_len Φ (fun i => (hΦ_idx i).symm) v
      (fun r hr => hverts_adj v hv r (hΦ_sub r hr))
  rw [foldStep_patMaskFv, foldStep_patMaskFv, hpu_eq, hpv_eq, hverts_adj u hu v hv]
  by_cases hadj : G.Adj u.idx v.idx
  · simp only [hadj, decide_true, ↓reduceIte]
    have hmu_lt : patMask G Φ u.idx < 2 ^ k := hpu_eq ▸ hpu_lt
    have hmv_lt : patMask G Φ v.idx < 2 ^ k := hpv_eq ▸ hpv_lt
    simp only [qTreePatFn, hmu_lt, hmv_lt, ↓reduceIte]
    push_cast; ring
  · simp [hadj]

private lemma patMask_lt_two_pow {N k : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (Φ : Fin k ↪ Fin N) (u : Fin N) :
    patMask G Φ u < 2 ^ k := by
  unfold patMask
  have hle : ∑ i : Fin k, (if G.Adj u (Φ i) then 2 ^ i.1 else 0) ≤ ∑ i : Fin k, 2 ^ i.1 :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> simp
  have aux : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 ^ i = 2 ^ m - 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ']; omega
  have hsum2 : ∑ i : Fin k, 2 ^ i.1 = 2 ^ k - 1 := by
    have := aux k
    rwa [← Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)] at this
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

open Classical in
private lemma chooseL_disj_vertMask_iff {N r₁ r₂ : ℕ} {rem L₁ L₂ : List (FVert N)}
    (hrem_nd_idx : (rem.map FVert.idx).Nodup)
    (hL₁ : L₁ ∈ chooseL r₁ rem) (hL₂ : L₂ ∈ chooseL r₂ rem) :
    ((vertMask L₁ &&& vertMask L₂ == 0) = true) ↔ Disjoint L₁.toFinset L₂.toFinset := by
  rw [vertMask_land_eq_zero_iff L₁ L₂, Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h x hx1 hx2
    rw [List.mem_toFinset] at hx1 hx2
    exact h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx1, rfl⟩))
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx2, rfl⟩))
  · intro h i hi1 hi2
    rw [List.mem_toFinset, List.mem_map] at hi1 hi2
    rcases hi1 with ⟨x, hx1, rfl⟩
    rcases hi2 with ⟨y, hy2, hyx⟩
    obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp (mem_chooseL_subset hL₁ hx1)
    obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp (mem_chooseL_subset hL₂ hy2)
    have heq : (rem.map FVert.idx)[iy]'(by simp [hiy]) =
        (rem.map FVert.idx)[ix]'(by simp [hix]) := by
      simp only [List.getElem_map]; exact hyx
    have hidx := hrem_nd_idx.getElem_inj_iff.mp heq
    subst hidx
    exact h (List.mem_toFinset.mpr hx1) (List.mem_toFinset.mpr hy2)

open Classical in
private lemma all_disj_vertMask_or_iff {N r : ℕ} {rem L₁ L₂ P : List (FVert N)}
    (hrem_nd_idx : (rem.map FVert.idx).Nodup)
    (hL₁ : L₁ ∈ chooseL r rem) (hL₂ : L₂ ∈ chooseL r rem) (hP : P ∈ chooseL 2 rem) :
    P.all (fun z => ((vertMask L₁ ||| vertMask L₂) &&& (1 <<< z.idx.1)) == 0) = true ↔
      Disjoint P.toFinset (L₁.toFinset ∪ L₂.toFinset) := by
  have h1 : ∀ z ∈ rem,
      ((((vertMask L₁ ||| vertMask L₂) &&& (1 <<< z.idx.1)) == 0) = true) ↔
        z ∉ L₁ ∧ z ∉ L₂ := fun z hz => by
    have hz_mem1 : [z] ∈ chooseL 1 rem := by
      rw [chooseL_one_eq]; exact List.mem_map.mpr ⟨z, hz, rfl⟩
    rw [Nat.and_comm, land_or_eq_zero_iff, Bool.and_eq_true, Nat.and_comm, Nat.and_comm (1 <<< z.idx.1)]
    have hz1 := chooseL_disj_vertMask_iff (r₁ := r) (r₂ := 1) hrem_nd_idx hL₁ hz_mem1
    have hz2 := chooseL_disj_vertMask_iff (r₁ := r) (r₂ := 1) hrem_nd_idx hL₂ hz_mem1
    rw [vertMask_singleton] at hz1 hz2
    rw [hz1, hz2]
    simp only [Finset.disjoint_right, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  simp only [List.all_eq_true, Finset.disjoint_left, Finset.mem_union, List.mem_toFinset]
  constructor
  · intro hall z hzP hmem
    have hz_rem : z ∈ rem := mem_chooseL_subset hP hzP
    have hnot := (h1 z hz_rem).mp (hall z hzP)
    exact hmem.elim hnot.1 hnot.2
  · intro hdisj z hzP
    have hz_rem : z ∈ rem := mem_chooseL_subset hP hzP
    refine (h1 z hz_rem).mpr ⟨fun hz1 => hdisj hzP (Or.inl hz1), fun hz2 => hdisj hzP (Or.inr hz2)⟩

open Classical in
private lemma foldSymNat_sub_mul_cast {N r : ℕ} (rem : List (FVert N))
    (hrem_nd_idx : (rem.map FVert.idx).Nodup) (hr_pos : 0 < r)
    (idx : List (FVert N) → ℕ) (f w : ℕ × ℕ → ℕ × ℕ → ℕ) (cMult : ℕ)
    (hsymm_f : ∀ L₁ ∈ chooseL r rem, ∀ L₂ ∈ chooseL r rem,
      f (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) = f (idx L₂, vertMask L₂) (idx L₁, vertMask L₁))
    (hsymm_w : ∀ L₁ ∈ chooseL r rem, ∀ L₂ ∈ chooseL r rem,
      w (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) = w (idx L₂, vertMask L₂) (idx L₁, vertMask L₁)) :
    let cands := (chooseL r rem).map (fun A => (idx A, vertMask A))
    (((foldSymNat false abDisjCand (fun c₁ c₂ => f c₁ c₂ * w c₁ c₂) cands : ℤ) -
        ((cMult * foldSymNat false abDisjCand w cands : ℕ) : ℤ)) : ℚ) =
      ((chooseL r rem).map (fun L₁ =>
        ((chooseL r rem).map (fun L₂ =>
          if Disjoint L₁.toFinset L₂.toFinset then
            (((f (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) : ℤ) - (cMult : ℤ)) : ℚ) *
              (w (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) : ℚ)
          else 0)).sum)).sum := by
  dsimp only
  set cands := (chooseL r rem).map (fun A => (idx A, vertMask A))
  have hdiag : ∀ a ∈ cands, abDisjCand a a = false := fun a ha => by
    rcases List.mem_map.mp ha with ⟨A, hA, rfl⟩
    have hA_len : A.length = r := mem_chooseL_length hA
    exact vertMask_self_and_ne_zero A (by omega)
  have hsymm_d : ∀ a ∈ cands, ∀ b ∈ cands, abDisjCand a b = abDisjCand b a := fun a _ b _ => by
    simp [abDisjCand, Nat.and_comm]
  have hsymm_fw : ∀ a ∈ cands, ∀ b ∈ cands, f a b * w a b = f b a * w b a := fun a ha b hb => by
    rcases List.mem_map.mp ha with ⟨L₁, hL₁, rfl⟩
    rcases List.mem_map.mp hb with ⟨L₂, hL₂, rfl⟩
    rw [hsymm_f L₁ hL₁ L₂ hL₂, hsymm_w L₁ hL₁ L₂ hL₂]
  have hsymm_w' : ∀ a ∈ cands, ∀ b ∈ cands, w a b = w b a := fun a ha b hb => by
    rcases List.mem_map.mp ha with ⟨L₁, hL₁, rfl⟩
    rcases List.mem_map.mp hb with ⟨L₂, hL₂, rfl⟩
    exact hsymm_w L₁ hL₁ L₂ hL₂
  rw [foldSymNat_eq_double_sum false abDisjCand (fun c₁ c₂ => f c₁ c₂ * w c₁ c₂) cands hdiag hsymm_d hsymm_fw,
    foldSymNat_eq_double_sum false abDisjCand w cands hdiag hsymm_d hsymm_w']
  simp only [cands, List.map_map, Function.comp_def]
  rw [list_mul_sum_nat]
  have hmul2 : (chooseL r rem).map (fun x =>
      cMult * ((chooseL r rem).map (fun y =>
        if abDisjCand (idx x, vertMask x) (idx y, vertMask y) then
          w (idx x, vertMask x) (idx y, vertMask y)
        else 0)).sum) =
      (chooseL r rem).map (fun x =>
        ((chooseL r rem).map (fun y =>
          if abDisjCand (idx x, vertMask x) (idx y, vertMask y) then
            cMult * w (idx x, vertMask x) (idx y, vertMask y)
          else 0)).sum) := by
    refine List.map_congr_left fun x _ => ?_
    rw [list_mul_sum_nat]
    congr 1
    exact List.map_congr_left fun y _ => by split_ifs <;> omega
  rw [hmul2, list_nat_sum_map_int_cast, list_nat_sum_map_int_cast, ← Int.cast_sub, list_sub_sum_eq]
  have hsub_inner : ((chooseL r rem).map (fun x =>
      (((chooseL r rem).map (fun y =>
        if abDisjCand (idx x, vertMask x) (idx y, vertMask y) then
          f (idx x, vertMask x) (idx y, vertMask y) * w (idx x, vertMask x) (idx y, vertMask y)
        else 0)).sum : ℤ) -
      (((chooseL r rem).map (fun y =>
        if abDisjCand (idx x, vertMask x) (idx y, vertMask y) then
          cMult * w (idx x, vertMask x) (idx y, vertMask y)
        else 0)).sum : ℤ))).sum =
      ((chooseL r rem).map (fun L₁ =>
        ((chooseL r rem).map (fun L₂ =>
          if Disjoint L₁.toFinset L₂.toFinset then
            ((f (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) : ℤ) - (cMult : ℤ)) *
              (w (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) : ℤ)
          else 0)).sum)).sum := by
    refine congrArg List.sum (List.map_congr_left fun L₁ hL₁ => ?_)
    rw [list_nat_sum_map_int_cast, list_nat_sum_map_int_cast, list_sub_sum_eq]
    refine congrArg List.sum (List.map_congr_left fun L₂ hL₂ => ?_)
    have hdisj := chooseL_disj_vertMask_iff hrem_nd_idx hL₁ hL₂
    dsimp only [abDisjCand]
    by_cases hd : Disjoint L₁.toFinset L₂.toFinset
    · have hbt : ((vertMask L₁ &&& vertMask L₂ == 0) = true) := hdisj.mpr hd
      simp only [hd, hbt, ↓reduceIte]
      push_cast; ring
    · have hbf : (vertMask L₁ &&& vertMask L₂ == 0) = false :=
        Bool.eq_false_iff.mpr fun h => hd (hdisj.mp h)
      simp only [hd, hbf, Bool.false_eq_true, ↓reduceIte]
      ring
  rw [hsub_inner]
  have hcast_double : ∀ (l₁ l₂ : List (List (FVert N))),
      (((l₁.map (fun L₁ => (l₂.map (fun L₂ =>
        if Disjoint L₁.toFinset L₂.toFinset then
          ((f (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) : ℤ) - (cMult : ℤ)) *
            (w (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) : ℤ)
        else 0)).sum)).sum : ℤ) : ℚ) =
      (l₁.map (fun L₁ => (l₂.map (fun L₂ =>
        if Disjoint L₁.toFinset L₂.toFinset then
          (((f (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) : ℤ) - (cMult : ℤ)) : ℚ) *
            (w (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) : ℚ)
        else 0)).sum)).sum := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
      congr 1
      clear ih
      induction l₂ with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, ihy]
        congr 1
        split_ifs <;> simp [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  exact hcast_double (chooseL r rem) (chooseL r rem)

open Classical in
private lemma foldSymNat_sub_cast {N r : ℕ} (rem : List (FVert N))
    (hrem_nd_idx : (rem.map FVert.idx).Nodup) (hr_pos : 0 < r)
    (idx : List (FVert N) → ℕ) (f : ℕ × ℕ → ℕ × ℕ → ℕ) (cMult : ℕ)
    (hsymm_f : ∀ L₁ ∈ chooseL r rem, ∀ L₂ ∈ chooseL r rem,
      f (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) = f (idx L₂, vertMask L₂) (idx L₁, vertMask L₁)) :
    let cands := (chooseL r rem).map (fun A => (idx A, vertMask A))
    (((foldSymNat false abDisjCand f cands : ℤ) -
        ((cMult * foldSymNat false abDisjCand (fun _ _ => 1) cands : ℕ) : ℤ)) : ℚ) =
      ((chooseL r rem).map (fun L₁ =>
        ((chooseL r rem).map (fun L₂ =>
          if Disjoint L₁.toFinset L₂.toFinset then
            (((f (idx L₁, vertMask L₁) (idx L₂, vertMask L₂) : ℤ) - (cMult : ℤ)) : ℚ)
          else 0)).sum)).sum := by
  have h := foldSymNat_sub_mul_cast rem hrem_nd_idx hr_pos idx f (fun _ _ => 1) cMult hsymm_f (fun _ _ _ _ => rfl)
  simpa using h

private lemma descFactorial_two_mul_step (N m : ℕ) (_hm : m + 2 ≤ N) :
    N.descFactorial (m + 2) = N.descFactorial m * ((N - m) * (N - m - 1)) := by
  have h := descFactorial_add N m 2
  rw [h]
  congr 1
  rw [Nat.descFactorial_succ, Nat.descFactorial_one]
  ring

private lemma btGet_btOfList_lt {dim d_log idx : ℕ} (xs : List ℕ)
    (hpow : dim ≤ 2 ^ d_log) (hidx : idx < dim) (hlen : xs.length = dim) :
    btGet d_log idx (btOfList dim d_log xs) = xs.getD idx 0 := by
  have hidx2 : idx < 2 ^ d_log := lt_of_lt_of_le hidx hpow
  rw [btGet_eq_get d_log idx _ hidx2, btOfList_get dim d_log xs idx hidx2,
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

private lemma extCodeOfGraph_comap_eq_codeOfEmb_div {N k r : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (Φ : Fin k ↪ Fin N) (η : Fin r ↪ {x : Fin N // x ∉ Finset.univ.image Φ})
    [DecidableRel (G.comap (joinEmb Φ η)).Adj] :
    extCodeOfGraph k r (G.comap (joinEmb Φ η)) = codeOfEmb G (joinEmb Φ η) / 2 ^ (k * (k - 1) / 2) := by
  unfold extCodeOfGraph codeOfEmb
  congr 1
  unfold graphToCode
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hadj : (G.comap (joinEmb Φ η)).Adj i j <;> simp [hadj]

private lemma list_sum_int_cast {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map (fun x => (f x : ℚ))).sum = ((l.map f).sum : ℚ) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

open Classical in
private lemma quad_root_cands_props {N c : ℕ} (h16 : N ≤ 16) (rs : RootSpec)
    (hrs : rootSpecStaticOk rs = true) (hkrN : rs.k + 2 * rs.r ≤ N)
    (htf : (codeGraph N c).CliqueFree 3) :
    ∃ e_aut : Fin rs.autSteps.length ≃ (codeGraph rs.k rs.cσ ≃g codeGraph rs.k rs.cσ),
      (∀ j : Fin rs.autSteps.length,
        let (pv, pf, _) := rs.autSteps[j.1]
        let e := e_aut j
        pf.length = rs.dim ∧ (∀ x ∈ pf, x < rs.dim) ∧
        pv.length = rs.k ∧ (∀ i : Fin rs.k, pv.getD i.1 0 = (e i).1)) ∧
      (∀ (R : List (FVert N)) (_hR : R ∈ chooseL rs.k (fverts N (mkCodeBT N c)))
         (Φ₀ : List (FVert N)) (hΦ_len : Φ₀.length = rs.k) (hΦ_perm : Φ₀.Perm R)
         (Φ : Fin rs.k ↪ Fin N) (hΦ_idx : ∀ i : Fin rs.k, Φ i = (Φ₀[i.1]'(by omega)).idx)
         (hΦ_iso : (codeGraph N c).comap Φ = codeGraph rs.k rs.cσ),
         let verts := fverts N (mkCodeBT N c)
         let G := codeGraph N c
         let rem := remVerts Φ₀ verts
         (rem.Nodup ∧ (rem.map FVert.idx).Nodup) ∧
         (∀ A ∈ chooseL rs.r rem, btVal (extStepAux Φ₀ [] A rs.idxTree) < rs.dim) ∧
         evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem =
           (chooseL rs.r rem).map (fun A => (btVal (extStepAux Φ₀ [] A rs.idxTree), vertMask A)) ∧
         (∀ (j : Fin rs.autSteps.length) (A : {A : List (FVert N) // A ∈ chooseL rs.r rem}),
           let hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup N _
           let hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx := fun i => by
             rw [fverts_idx_eq]; exact List.mem_finRange i
           let hrem_nd : rem.Nodup := remVerts_nodup Φ₀ verts (List.Nodup.of_map FVert.idx hverts_nd_idx)
           let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
           let Φ' := (e_aut j).toEquiv.toEmbedding.trans Φ
           let eqvRem' : {z : FVert N // z ∈ rem} ≃ {x : Fin N // x ∉ Finset.univ.image Φ'} :=
             eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
               change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image ((e_aut j).toEquiv.toEmbedding.trans Φ)
               rw [perm_image_eq_finset Φ (e_aut j).toEquiv]))
           let η_A := (embOfChooseL rem hrem_nd A).trans eqvRem'.toEmbedding
           rs.idxTree.get (codeOfEmb G (joinEmb Φ' η_A) / 2 ^ (rs.k * (rs.k - 1) / 2)) =
             (rs.autSteps[j.1]).2.1.getD (btVal (extStepAux Φ₀ [] A.1 rs.idxTree)) 0 ∧
           rs.idxTree.get (codeOfEmb G (joinEmb Φ' η_A) / 2 ^ (rs.k * (rs.k - 1) / 2)) < rs.dim) ∧
         (∀ (Φ' : Fin rs.k ↪ Fin N) (τ : Equiv.Perm (Fin rs.r))
            (η : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ'}),
           rs.idxTree.get (codeOfEmb G (joinEmb Φ' ((τ.toEmbedding).trans η)) / 2 ^ (rs.k * (rs.k - 1) / 2)) =
             rs.idxTree.get (codeOfEmb G (joinEmb Φ' η) / 2 ^ (rs.k * (rs.k - 1) / 2)))) := by
  have hrs_raw := hrs
  simp only [rootSpecStaticOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrs_raw
  rcases hrs_raw with ⟨⟨⟨⟨⟨⟨⟨_hr_pos, hcσ_lt⟩, heb⟩, _hdim⟩, hmeta⟩, hidxTree⟩, hautValid⟩, hswaps⟩
  have hk16 : rs.k ≤ 16 := by omega
  obtain ⟨hσ_edges, hσ_degs, hσ_degs_sorted, hσ_sig6⟩ := checkCodeMeta_sound hk16 hmeta
  obtain ⟨e_aut, he_aut⟩ := autStepsValid_to_equiv heb (codeAdj rs.cσ) rs.σ_degs
    (fun _ _ _ _ => rfl) hσ_degs rs.idxTree rs.gens rs.autSteps hautValid
  refine ⟨e_aut, fun j => ?_, ?_⟩
  · have hj := he_aut j
    exact ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1⟩
  · intro R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso
    dsimp only
    set verts := fverts N (mkCodeBT N c)
    set G := codeGraph N c
    set rem := remVerts Φ₀ verts
    have hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup N _
    have hverts_nd : verts.Nodup := List.Nodup.of_map FVert.idx hverts_nd_idx
    have hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx := fun i => by
      rw [fverts_idx_eq]; exact List.mem_finRange i
    have hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx) :=
      fverts_codeGraph_adj h16
    have hrem_nd : rem.Nodup := remVerts_nodup Φ₀ verts hverts_nd
    have hrem_nd_idx : (rem.map FVert.idx).Nodup := remVerts_idx_nodup Φ₀ verts hverts_nd_idx
    have hΦ_sub_verts : ∀ x ∈ Φ₀, x ∈ verts := fun x hx =>
      mem_chooseL_subset hR (hΦ_perm.mem_iff.mp hx)
    let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
    have hlt_dim : ∀ A ∈ chooseL rs.r rem, btVal (extStepAux Φ₀ [] A rs.idxTree) < rs.dim := by
      intro A hA
      let η_A : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ} :=
        (embOfChooseL rem hrem_nd ⟨A, hA⟩).trans eqvRem.toEmbedding
      have hA_len : A.length = rs.r := mem_chooseL_length hA
      have hA_idx : ∀ i : Fin rs.r, (A[i.1]'(by omega)).idx = (η_A i).1 := fun _ => rfl
      have hΦA_adj : ∀ u ∈ Φ₀ ++ A, ∀ v ∈ Φ₀ ++ A, fvAdj u v = decide (G.Adj u.idx v.idx) := by
        intro u hu v hv
        have hsub : ∀ w ∈ Φ₀ ++ A, w ∈ verts := fun w hw => by
          rw [List.mem_append] at hw
          exact hw.elim (fun h => hΦ_sub_verts w h)
            (fun h => (remVerts_sublist Φ₀ verts).subset (mem_chooseL_subset hA h))
        exact hverts_adj u (hsub u hu) v (hsub v hv)
      rw [extStepAux_eq_codeOfEmb_div G Φ η_A Φ₀ A hΦ_len hA_len (fun i => (hΦ_idx i).symm) hA_idx hΦA_adj rs.idxTree]
      have hpref : (G.comap (joinEmb Φ η_A)).comap (embTake rs.k (rs.k + rs.r) (by omega) (Function.Embedding.refl _)) =
          codeGraph rs.k rs.cσ := by
        rw [← hΦ_iso]
        ext a b
        simp [SimpleGraph.comap_adj, joinEmb_lt]
      rw [← extCodeOfGraph_comap_eq_codeOfEmb_div G Φ η_A]
      exact checkIdxTreeTFFast_sound hcσ_lt heb rs.idxTree hidxTree (G.comap (joinEmb Φ η_A)) hpref
        (cliqueFree_comap htf (joinEmb Φ η_A))
    have hcand_map : evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem =
        (chooseL rs.r rem).map (fun A => (btVal (extStepAux Φ₀ [] A rs.idxTree), vertMask A)) := by
      unfold evalRootQuadCands
      rw [show (fun A => let idx := btVal (extStepAux Φ₀ [] A rs.idxTree);
          if idx < rs.dim then some (idx, vertMask A) else none) =
        (fun A => if decide (btVal (extStepAux Φ₀ [] A rs.idxTree) < rs.dim) = true then
          some (btVal (extStepAux Φ₀ [] A rs.idxTree), vertMask A) else none) from
        funext fun A => by dsimp only; simp]
      exact filterMap_if_eq_map (chooseL rs.r rem) _ _ (fun A hA => decide_eq_true (hlt_dim A hA))
    refine ⟨⟨hrem_nd, hrem_nd_idx⟩, hlt_dim, hcand_map, ?_, ?_⟩
    · intro j A
      let η_A0 : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ} :=
        (embOfChooseL rem hrem_nd A).trans eqvRem.toEmbedding
      let Φ' := (e_aut j).toEquiv.toEmbedding.trans Φ
      let eqvRem' : {z : FVert N // z ∈ rem} ≃ {x : Fin N // x ∉ Finset.univ.image Φ'} :=
        eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
          change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image ((e_aut j).toEquiv.toEmbedding.trans Φ)
          rw [perm_image_eq_finset Φ (e_aut j).toEquiv]))
      let η_A := (embOfChooseL rem hrem_nd A).trans eqvRem'.toEmbedding
      have hA_len : A.1.length = rs.r := mem_chooseL_length A.2
      have hA_idx : ∀ i : Fin rs.r, (A.1[i.1]'(by omega)).idx = (η_A0 i).1 := fun _ => rfl
      have hΦA_adj : ∀ u ∈ Φ₀ ++ A.1, ∀ v ∈ Φ₀ ++ A.1, fvAdj u v = decide (G.Adj u.idx v.idx) := by
        intro u hu v hv
        have hsub : ∀ w ∈ Φ₀ ++ A.1, w ∈ verts := fun w hw => by
          rw [List.mem_append] at hw
          exact hw.elim (fun h => hΦ_sub_verts w h)
            (fun h => (remVerts_sublist Φ₀ verts).subset (mem_chooseL_subset A.2 h))
        exact hverts_adj u (hsub u hu) v (hsub v hv)
      have hbt : btVal (extStepAux Φ₀ [] A.1 rs.idxTree) =
          rs.idxTree.get (codeOfEmb G (joinEmb Φ η_A0) / 2 ^ (rs.k * (rs.k - 1) / 2)) :=
        extStepAux_eq_codeOfEmb_div G Φ η_A0 Φ₀ A.1 hΦ_len hA_len (fun i => (hΦ_idx i).symm) hA_idx hΦA_adj rs.idxTree
      let G0 := G.comap (joinEmb Φ η_A0)
      have hj := he_aut j
      rcases hj with ⟨hpflen, _, _, _, hj_idx⟩
      have h0_lt : rs.idxTree.get (extCodeOfGraph rs.k rs.r G0) < rs.dim := by
        rw [extCodeOfGraph_comap_eq_codeOfEmb_div G Φ η_A0, ← hbt]
        exact hlt_dim A.1 A.2
      have hstep := hj_idx G0 h0_lt
      have hlift : (liftRootPerm rs.k rs.r (e_aut j)).toEmbedding.trans (joinEmb Φ η_A0) =
          joinEmb Φ' η_A :=
        liftRootPerm_joinEmb Φ (e_aut j).toEquiv η_A0 η_A (fun _ => rfl)
      let G' := G.comap (joinEmb Φ' η_A)
      have hG'_eq : G0.comap (liftRootPerm rs.k rs.r (e_aut j)).toEmbedding = G' := by
        ext a b
        simp only [G0, G', SimpleGraph.comap_adj, Equiv.coe_toEmbedding]
        rw [← hlift]
        rfl
      have hext_eq : extCodeOfGraph rs.k rs.r (G0.comap (liftRootPerm rs.k rs.r (e_aut j)).toEmbedding) =
          codeOfEmb G (joinEmb Φ' η_A) / 2 ^ (rs.k * (rs.k - 1) / 2) :=
        (extCodeOfGraph_congr hG'_eq).trans (extCodeOfGraph_comap_eq_codeOfEmb_div G Φ' η_A)
      have hgetD_eq : (rs.autSteps[j.1]).2.1.getD (rs.idxTree.get (extCodeOfGraph rs.k rs.r G0)) rs.dim =
          (rs.autSteps[j.1]).2.1.getD (btVal (extStepAux Φ₀ [] A.1 rs.idxTree)) 0 := by
        have hpflen' : rs.autSteps[j.1].2.1.length = rs.dim := by simpa using hpflen
        have hid_eq : rs.idxTree.get (extCodeOfGraph rs.k rs.r G0) = btVal (extStepAux Φ₀ [] A.1 rs.idxTree) := by
          rw [extCodeOfGraph_comap_eq_codeOfEmb_div G Φ η_A0, ← hbt]
        rw [hid_eq, List.getD_eq_getElem _ _ (by rw [hpflen']; exact hlt_dim A.1 A.2),
          List.getD_eq_getElem _ _ (by rw [hpflen']; exact hlt_dim A.1 A.2)]
      rw [← hext_eq]
      exact ⟨hstep.1.trans hgetD_eq, hstep.2⟩
    · intro Φ' τ η
      let G1 := G.comap (joinEmb Φ' η)
      let G2 := G.comap (joinEmb Φ' ((τ.toEmbedding).trans η))
      have hG2_eq : G2 = G1.comap (liftExtPerm rs.k rs.r τ).toEmbedding := by
        ext a b
        simp only [G1, G2, SimpleGraph.comap_adj, Equiv.coe_toEmbedding]
        rw [← joinEmb_comp_liftExtPerm]
        rfl
      rw [← extCodeOfGraph_comap_eq_codeOfEmb_div G Φ' ((τ.toEmbedding).trans η),
        ← extCodeOfGraph_comap_eq_codeOfEmb_div G Φ' η]
      change rs.idxTree.get (extCodeOfGraph rs.k rs.r G2) = rs.idxTree.get (extCodeOfGraph rs.k rs.r G1)
      rw [extCodeOfGraph_congr hG2_eq]
      exact checkSwapsTree_sound rs.k rs.r rs.idxTree (heb ▸ hswaps) G1 τ

open Classical in
private lemma sos_embAvg_match {N k r : ℕ} (hk : k + r + r ≤ N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (σ : SimpleGraph (Fin k))
    (M : ℕ → ℕ → ℚ) :
    evalSosMat k r σ M G =
      (∑ Φ : Fin k ↪ Fin N, if G.comap Φ = σ then
        ∑ η : Fin (r + r) ↪ {x : Fin N // x ∉ Finset.univ.image Φ},
          M (codeOfEmb G (joinEmb Φ (embTake r (r + r) (by omega) η)))
            (codeOfEmb G (joinEmb Φ (embTailR r η)))
       else 0) / (N.descFactorial (k + r + r) : ℚ) := by
  unfold evalSosMat
  have hn : k + r + r = k + (r + r) := by omega
  rw [embAvg_head_sum_filter_assoc hn hk G σ
    (fun ψ => M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
      (codeOfEmb G (embRight k r 0 ψ)))]
  congr 1
  refine Finset.sum_congr rfl fun Φ _ => ?_
  split_ifs with hσ
  · refine Finset.sum_congr rfl fun η _ => ?_
    have htake : embTake (k + r) (k + r + r) (by omega)
        ((finCongr hn).toEmbedding.trans (joinEmb Φ η)) =
        joinEmb Φ (embTake r (r + r) (by omega) η) := by
      apply Function.Embedding.ext; intro i
      change (joinEmb Φ η) ⟨i.1, by omega⟩ = joinEmb Φ (embTake r (r + r) (by omega) η) i
      by_cases hi : i.1 < k <;> simp [hi]
    have hright : embRight k r 0 ((finCongr hn).toEmbedding.trans (joinEmb Φ η)) =
        joinEmb Φ (embTailR r η) := by
      apply Function.Embedding.ext; intro i
      simp only [embRight, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Function.Embedding.coeFn_mk, finCongr_apply, Fin.val_cast]
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceIte]
        rw [joinEmb_lt Φ η _ hi, joinEmb_lt Φ _ i hi]
        simp only [Fin.val_cast]
      · simp only [hi, ↓reduceIte]
        rw [joinEmb_ge Φ η _ (by dsimp; omega), joinEmb_ge Φ _ i hi, embTailR_apply]
        exact congrArg (fun x => (η x).1) (Fin.ext (by dsimp; omega))
    rw [htake, hright]
  · rfl

open Classical in
private lemma sq_triple_embAvg_match {N k r : ℕ} (hk : k + r + r + 2 ≤ N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (σ : SimpleGraph (Fin k))
    (M : ℕ → ℕ → ℚ) (w : (Fin k ↪ Fin N) → Fin N → Fin N → ℚ) :
    embAvg (Fin (k + r + r + 2)) (Fin N) (fun ψ =>
      let Φ := embTake k (k + r + r + 2) (by omega) ψ
      let u := ψ ⟨k + r + r, by omega⟩
      let v := ψ ⟨k + r + r + 1, by omega⟩
      (if G.comap Φ = σ then (1 : ℚ) else 0) *
        M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
          (codeOfEmb G (embRight k r 2 ψ)) * w Φ u v) =
      (∑ Φ : Fin k ↪ Fin N, if G.comap Φ = σ then
        ∑ η : Fin (r + r + 2) ↪ {x : Fin N // x ∉ Finset.univ.image Φ},
          M (codeOfEmb G (joinEmb Φ (embTake r (r + r) (by omega) (embTake (r + r) (r + r + 2) (by omega) η))))
            (codeOfEmb G (joinEmb Φ (embTailR r (embTake (r + r) (r + r + 2) (by omega) η)))) *
            w Φ ((embTail2OfTriple r η 0).1) ((embTail2OfTriple r η 1).1)
       else 0) / (N.descFactorial (k + r + r + 2) : ℚ) := by
  have hn : k + r + r + 2 = k + (r + r + 2) := by omega
  have h1 := embAvg_head_sum_filter_assoc hn hk G σ
    (fun ψ => M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
      (codeOfEmb G (embRight k r 2 ψ)) *
      w (embTake k (k + r + r + 2) (by omega) ψ) (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩))
  have h1_assoc : embAvg (Fin (k + r + r + 2)) (Fin N) (fun ψ =>
      let Φ := embTake k (k + r + r + 2) (by omega) ψ
      let u := ψ ⟨k + r + r, by omega⟩
      let v := ψ ⟨k + r + r + 1, by omega⟩
      (if G.comap Φ = σ then (1 : ℚ) else 0) *
        M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
          (codeOfEmb G (embRight k r 2 ψ)) * w Φ u v) =
      (∑ Φ : Fin k ↪ Fin N, if G.comap Φ = σ then
        ∑ η : Fin (r + r + 2) ↪ {x : Fin N // x ∉ Finset.univ.image Φ},
          M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega)
              ((finCongr hn).toEmbedding.trans (joinEmb Φ η))))
            (codeOfEmb G (embRight k r 2 ((finCongr hn).toEmbedding.trans (joinEmb Φ η)))) *
            w (embTake k (k + r + r + 2) (by omega) ((finCongr hn).toEmbedding.trans (joinEmb Φ η)))
              (((finCongr hn).toEmbedding.trans (joinEmb Φ η)) ⟨k + r + r, by omega⟩)
              (((finCongr hn).toEmbedding.trans (joinEmb Φ η)) ⟨k + r + r + 1, by omega⟩)
       else 0) / (N.descFactorial (k + r + r + 2) : ℚ) := by
    rw [← h1]
    congr 1; ext ψ; dsimp only; ring
  rw [h1_assoc]
  congr 1
  refine Finset.sum_congr rfl fun Φ _ => ?_
  split_ifs with hσ
  · refine Finset.sum_congr rfl fun η _ => ?_
    have htake_k : embTake k (k + r + r + 2) (by omega)
        ((finCongr hn).toEmbedding.trans (joinEmb Φ η)) = Φ := by
      apply Function.Embedding.ext; intro i
      change (joinEmb Φ η) ⟨i.1, by omega⟩ = Φ i
      simp [i.isLt]
    have htake_kr : embTake (k + r) (k + r + r + 2) (by omega)
        ((finCongr hn).toEmbedding.trans (joinEmb Φ η)) =
        joinEmb Φ (embTake r (r + r) (by omega) (embTake (r + r) (r + r + 2) (by omega) η)) := by
      apply Function.Embedding.ext; intro i
      change (joinEmb Φ η) ⟨i.1, by omega⟩ =
        joinEmb Φ (embTake r (r + r) (by omega) (embTake (r + r) (r + r + 2) (by omega) η)) i
      by_cases hi : i.1 < k <;> simp [hi]
    have hright : embRight k r 2 ((finCongr hn).toEmbedding.trans (joinEmb Φ η)) =
        joinEmb Φ (embTailR r (embTake (r + r) (r + r + 2) (by omega) η)) := by
      apply Function.Embedding.ext; intro i
      simp only [embRight, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Function.Embedding.coeFn_mk, finCongr_apply, Fin.val_cast]
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceIte]
        rw [joinEmb_lt Φ η _ hi, joinEmb_lt Φ _ i hi]
        simp only [Fin.val_cast]
      · simp only [hi, ↓reduceIte]
        rw [joinEmb_ge Φ η _ (by dsimp; omega), joinEmb_ge Φ _ i hi, embTailR_apply]
        change (η _).1 = (η _).1
        exact congrArg (fun x => (η x).1) (Fin.ext (by dsimp; omega))
    have hu : ((finCongr hn).toEmbedding.trans (joinEmb Φ η)) ⟨k + r + r, by omega⟩ =
        (embTail2OfTriple r η 0).1 := by
      change (joinEmb Φ η) ⟨k + r + r, by omega⟩ = (embTail2OfTriple r η 0).1
      rw [joinEmb_ge Φ η _ (by dsimp; omega), embTail2OfTriple_apply]
      exact congrArg (fun x => (η x).1) (Fin.ext (by dsimp; omega))
    have hv : ((finCongr hn).toEmbedding.trans (joinEmb Φ η)) ⟨k + r + r + 1, by omega⟩ =
        (embTail2OfTriple r η 1).1 := by
      change (joinEmb Φ η) ⟨k + r + r + 1, by omega⟩ = (embTail2OfTriple r η 1).1
      rw [joinEmb_ge Φ η _ (by dsimp; omega), embTail2OfTriple_apply]
      exact congrArg (fun x => (η x).1) (Fin.ext (by dsimp; omega))
    rw [htake_k, htake_kr, hright, hu, hv]
  · rfl

private lemma fin_list_sum_gen {α : Type*} (l : List α) (f : α → ℚ) :
    (∑ j : Fin l.length, f l[j.1]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [Fin.sum_univ_succ, ih]

open Classical in
private lemma quad_pair_sum_for_root {N c : ℕ} (h16 : N ≤ 16) (rs : RootSpec) (qb : QuadBlock)
    (hrs : rootSpecStaticOk rs = true) (hdim : qb.dim = rs.dim)
    (hqb : quadBlockStaticOk rs qb = true)
    (hkrN : rs.k + 2 * rs.r ≤ N) (htf : (codeGraph N c).CliqueFree 3)
    (e_aut : Fin rs.autSteps.length ≃ (codeGraph rs.k rs.cσ ≃g codeGraph rs.k rs.cσ))
    (he_aut : ∀ j : Fin rs.autSteps.length,
      let (pv, pf, _) := rs.autSteps[j.1]
      let e := e_aut j
      pf.length = rs.dim ∧ (∀ x ∈ pf, x < rs.dim) ∧
      pv.length = rs.k ∧ (∀ i : Fin rs.k, pv.getD i.1 0 = (e i).1))
    (R : List (FVert N)) (hR : R ∈ chooseL rs.k (fverts N (mkCodeBT N c)))
    (Φ₀ : List (FVert N)) (hΦ_len : Φ₀.length = rs.k) (hΦ_perm : Φ₀.Perm R)
    (Φ : Fin rs.k ↪ Fin N) (hΦ_idx : ∀ i : Fin rs.k, Φ i = (Φ₀[i.1]'(by omega)).idx)
    (hΦ_iso : (codeGraph N c).comap Φ = codeGraph rs.k rs.cσ)
    (hcands_eq : ∀ (j : Fin rs.autSteps.length) (A : {A : List (FVert N) // A ∈ chooseL rs.r (remVerts Φ₀ (fverts N (mkCodeBT N c)))}),
      let verts := fverts N (mkCodeBT N c)
      let G := codeGraph N c
      let rem := remVerts Φ₀ verts
      let hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup N _
      let hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx := fun i => by rw [fverts_idx_eq]; exact List.mem_finRange i
      let hrem_nd : rem.Nodup := remVerts_nodup Φ₀ verts (List.Nodup.of_map FVert.idx hverts_nd_idx)
      let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
      let Φ' := (e_aut j).toEquiv.toEmbedding.trans Φ
      let eqvRem' : {z : FVert N // z ∈ rem} ≃ {x : Fin N // x ∉ Finset.univ.image Φ'} :=
        eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
          change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image ((e_aut j).toEquiv.toEmbedding.trans Φ)
          rw [perm_image_eq_finset Φ (e_aut j).toEquiv]))
      let η_A := (embOfChooseL rem hrem_nd A).trans eqvRem'.toEmbedding
      rs.idxTree.get (codeOfEmb G (joinEmb Φ' η_A) / 2 ^ (rs.k * (rs.k - 1) / 2)) =
        (rs.autSteps[j.1]).2.1.getD (btVal (extStepAux Φ₀ [] A.1 rs.idxTree)) 0 ∧
      rs.idxTree.get (codeOfEmb G (joinEmb Φ' η_A) / 2 ^ (rs.k * (rs.k - 1) / 2)) < rs.dim)
    (hlt_dim : ∀ A ∈ chooseL rs.r (remVerts Φ₀ (fverts N (mkCodeBT N c))),
      btVal (extStepAux Φ₀ [] A rs.idxTree) < rs.dim)
    (hswap_idx : ∀ (Φ' : Fin rs.k ↪ Fin N) (τ : Equiv.Perm (Fin rs.r))
       (η : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ'}),
      rs.idxTree.get (codeOfEmb (codeGraph N c) (joinEmb Φ' ((τ.toEmbedding).trans η)) / 2 ^ (rs.k * (rs.k - 1) / 2)) =
        rs.idxTree.get (codeOfEmb (codeGraph N c) (joinEmb Φ' η) / 2 ^ (rs.k * (rs.k - 1) / 2))) :
    let verts := fverts N (mkCodeBT N c)
    let G := codeGraph N c
    let rem := remVerts Φ₀ verts
    let cands := (chooseL rs.r rem).map (fun A => (btVal (extStepAux Φ₀ [] A rs.idxTree), vertMask A))
    let cMult := (prepRootSpec rs).autPfBTs.length * (prepQuadBlock qb).cRaw
    (∑ e : Equiv.Perm (Fin rs.k),
      if (∀ a b : Fin rs.k, (codeGraph rs.k rs.cσ).Adj (e a) (e b) ↔ (codeGraph rs.k rs.cσ).Adj a b) then
        ∑ η : Fin (rs.r + rs.r) ↪ {x : Fin N // x ∉ Finset.univ.image (e.toEmbedding.trans Φ)},
          quadBlockMat rs qb
            (codeOfEmb G (joinEmb (e.toEmbedding.trans Φ) (embTake rs.r (rs.r + rs.r) (by omega) η)))
            (codeOfEmb G (joinEmb (e.toEmbedding.trans Φ) (embTailR rs.r η)))
      else 0) =
      (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ)) *
        (((foldSymNat false abDisjCand (fun c₁ c₂ =>
              matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs c₁.1 c₂.1) cands : ℤ) -
            ((cMult * foldSymNat false abDisjCand (fun _ _ => 1) cands : ℕ) : ℤ)) : ℚ) := by
  dsimp only
  set verts := fverts N (mkCodeBT N c)
  set G := codeGraph N c
  set rem := remVerts Φ₀ verts
  set cands := (chooseL rs.r rem).map (fun A => (btVal (extStepAux Φ₀ [] A rs.idxTree), vertMask A))
  set cMult := (prepRootSpec rs).autPfBTs.length * (prepQuadBlock qb).cRaw
  have hhrs := hrs
  simp only [rootSpecStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hhrs
  have hr_pos : 0 < rs.r := hhrs.1.1.1.1.1.1.1
  have hqb_raw := hqb
  simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hqb_raw
  have hDv_pos : 0 < qb.Dv := hqb_raw.1.1.1
  have hw_pos : 0 < qb.wDen := hqb_raw.1.1.2
  have hden_pos : (0 : ℚ) < ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hDv_pos hDv_pos) hw_pos
  have hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup N _
  have hverts_nd : verts.Nodup := List.Nodup.of_map FVert.idx hverts_nd_idx
  have hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx := fun i => by
    rw [fverts_idx_eq]; exact List.mem_finRange i
  have hrem_nd : rem.Nodup := remVerts_nodup Φ₀ verts hverts_nd
  have hrem_nd_idx : (rem.map FVert.idx).Nodup := remVerts_idx_nodup Φ₀ verts hverts_nd_idx
  let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
  have hpfs : ∀ st ∈ rs.autSteps, st.2.1.length = rs.dim ∧ ∀ x ∈ st.2.1, x < rs.dim := by
    intro st hst
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hst
    exact ⟨(he_aut ⟨idx, hidx⟩).1, (he_aut ⟨idx, hidx⟩).2.1⟩
  have hmat_symm : ∀ L₁ ∈ chooseL rs.r rem, ∀ L₂ ∈ chooseL rs.r rem,
      matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
          (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) =
        matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
          (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) := by
    intro L₁ hL₁ L₂ hL₂
    have hm12 := matLookup_sound rs qb hrs hdim hqb hpfs (hlt_dim L₁ hL₁) (hlt_dim L₂ hL₂)
    have hm21 := matLookup_sound rs qb hrs hdim hqb hpfs (hlt_dim L₂ hL₂) (hlt_dim L₁ hL₁)
    have hsum_symm : (rs.autSteps.map (fun st =>
        qbMatInt qb (st.2.1.getD (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) 0)
          (st.2.1.getD (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) 0))).sum =
        (rs.autSteps.map (fun st =>
          qbMatInt qb (st.2.1.getD (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) 0)
            (st.2.1.getD (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) 0))).sum :=
      congrArg List.sum (List.map_congr_left fun st _ => qbMatInt_symm qb _ _)
    omega
  rw [linCut_aut_bij e_aut]
  let Φ' : Fin rs.autSteps.length → (Fin rs.k ↪ Fin N) := fun j => (e_aut j).toEquiv.toEmbedding.trans Φ
  let eqvRem' : ∀ j : Fin rs.autSteps.length,
      {z : FVert N // z ∈ rem} ≃ {x : Fin N // x ∉ Finset.univ.image (Φ' j)} := fun j =>
    eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
      change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image (Φ' j)
      rw [perm_image_eq_finset Φ (e_aut j).toEquiv]))
  let eqvEmb : ∀ j : Fin rs.autSteps.length,
      (Fin (rs.r + rs.r) ↪ {z : FVert N // z ∈ rem}) ≃
        (Fin (rs.r + rs.r) ↪ {x : Fin N // x ∉ Finset.univ.image (Φ' j)}) := fun j =>
    { toFun := fun η => η.trans (eqvRem' j).toEmbedding
      invFun := fun η => η.trans (eqvRem' j).symm.toEmbedding
      left_inv := fun η => by apply Function.Embedding.ext; intro i; exact (eqvRem' j).left_inv (η i)
      right_inv := fun η => by apply Function.Embedding.ext; intro i; exact (eqvRem' j).right_inv (η i) }
  have hsum_rem : (∑ j : Fin rs.autSteps.length,
      ∑ η : Fin (rs.r + rs.r) ↪ {x : Fin N // x ∉ Finset.univ.image (Φ' j)},
        quadBlockMat rs qb
          (codeOfEmb G (joinEmb (Φ' j) (embTake rs.r (rs.r + rs.r) (by omega) η)))
          (codeOfEmb G (joinEmb (Φ' j) (embTailR rs.r η)))) =
      ∑ η : Fin (rs.r + rs.r) ↪ {z : FVert N // z ∈ rem},
        ∑ j : Fin rs.autSteps.length,
          quadBlockMat rs qb
            (codeOfEmb G (joinEmb (Φ' j) ((embTake rs.r (rs.r + rs.r) (by omega) η).trans (eqvRem' j).toEmbedding)))
            (codeOfEmb G (joinEmb (Φ' j) ((embTailR rs.r η).trans (eqvRem' j).toEmbedding))) := by
    have h1 : ∀ j : Fin rs.autSteps.length,
        (∑ η : Fin (rs.r + rs.r) ↪ {x : Fin N // x ∉ Finset.univ.image (Φ' j)},
          quadBlockMat rs qb
            (codeOfEmb G (joinEmb (Φ' j) (embTake rs.r (rs.r + rs.r) (by omega) η)))
            (codeOfEmb G (joinEmb (Φ' j) (embTailR rs.r η)))) =
        ∑ η : Fin (rs.r + rs.r) ↪ {z : FVert N // z ∈ rem},
          quadBlockMat rs qb
            (codeOfEmb G (joinEmb (Φ' j) ((embTake rs.r (rs.r + rs.r) (by omega) η).trans (eqvRem' j).toEmbedding)))
            (codeOfEmb G (joinEmb (Φ' j) ((embTailR rs.r η).trans (eqvRem' j).toEmbedding))) := fun j =>
      (Fintype.sum_equiv (eqvEmb j) _ _ fun _ => rfl).symm
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hsum_rem]
  have hM_swap1 : ∀ (Φ'' : Fin rs.k ↪ Fin N) (τ : Equiv.Perm (Fin rs.r))
      (η_A η_B : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ''}),
      quadBlockMat rs qb (codeOfEmb G (joinEmb Φ'' ((τ.toEmbedding).trans η_A))) (codeOfEmb G (joinEmb Φ'' η_B)) =
        quadBlockMat rs qb (codeOfEmb G (joinEmb Φ'' η_A)) (codeOfEmb G (joinEmb Φ'' η_B)) := by
    intro Φ'' τ η_A η_B
    unfold quadBlockMat quadBlockVFun
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [hswap_idx Φ'' τ η_A]
  have hM_swap2 : ∀ (Φ'' : Fin rs.k ↪ Fin N) (τ : Equiv.Perm (Fin rs.r))
      (η_A η_B : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ''}),
      quadBlockMat rs qb (codeOfEmb G (joinEmb Φ'' η_A)) (codeOfEmb G (joinEmb Φ'' ((τ.toEmbedding).trans η_B))) =
        quadBlockMat rs qb (codeOfEmb G (joinEmb Φ'' η_A)) (codeOfEmb G (joinEmb Φ'' η_B)) := by
    intro Φ'' τ η_A η_B
    unfold quadBlockMat quadBlockVFun
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [hswap_idx Φ'' τ η_B]
  let g : (Fin rs.r ↪ {z : FVert N // z ∈ rem}) → (Fin rs.r ↪ {z : FVert N // z ∈ rem}) → ℚ :=
    fun η_A η_B => ∑ j : Fin rs.autSteps.length,
      quadBlockMat rs qb
        (codeOfEmb G (joinEmb (Φ' j) (η_A.trans (eqvRem' j).toEmbedding)))
        (codeOfEmb G (joinEmb (Φ' j) (η_B.trans (eqvRem' j).toEmbedding)))
  have hdp := sum_disj_pairs_eq_chooseL rs.r rem hrem_nd g
    (fun L₁ L₂ => (((matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
        (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) /
      ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ))
    (fun L₁ L₂ _ => by
      dsimp only [g]
      have hterm : ∀ j : Fin rs.autSteps.length,
          quadBlockMat rs qb
            (codeOfEmb G (joinEmb (Φ' j) ((embOfChooseL rem hrem_nd L₁).trans (eqvRem' j).toEmbedding)))
            (codeOfEmb G (joinEmb (Φ' j) ((embOfChooseL rem hrem_nd L₂).trans (eqvRem' j).toEmbedding))) =
          (qbMatInt qb
            ((rs.autSteps[j.1]).2.1.getD (btVal (extStepAux Φ₀ [] L₁.1 rs.idxTree)) 0)
            ((rs.autSteps[j.1]).2.1.getD (btVal (extStepAux Φ₀ [] L₂.1 rs.idxTree)) 0) : ℚ) /
            ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) := fun j => by
        rw [← qbMatInt_cast rs qb _ _ hDv_pos hw_pos,
          (hcands_eq j L₁).1, (hcands_eq j L₂).1]
      simp_rw [hterm, ← Finset.sum_div]
      congr 1
      rw [fin_list_sum_gen rs.autSteps (fun st =>
        (qbMatInt qb (st.2.1.getD (btVal (extStepAux Φ₀ [] L₁.1 rs.idxTree)) 0)
          (st.2.1.getD (btVal (extStepAux Φ₀ [] L₂.1 rs.idxTree)) 0) : ℚ))]
      rw [list_sum_int_cast, ← matLookup_sound rs qb hrs hdim hqb hpfs (hlt_dim L₁.1 L₁.2) (hlt_dim L₂.1 L₂.2)])
    (fun τ A B => by
      dsimp only [g]
      refine Finset.sum_congr rfl fun j _ => ?_
      change quadBlockMat rs qb (codeOfEmb G (joinEmb (Φ' j) ((τ.toEmbedding).trans (A.trans (eqvRem' j).toEmbedding)))) _ = _
      exact hM_swap1 (Φ' j) τ _ _)
    (fun τ A B => by
      dsimp only [g]
      refine Finset.sum_congr rfl fun j _ => ?_
      change quadBlockMat rs qb _ (codeOfEmb G (joinEmb (Φ' j) ((τ.toEmbedding).trans (B.trans (eqvRem' j).toEmbedding)))) = _
      exact hM_swap2 (Φ' j) τ _ _)
  change (∑ η : Fin (rs.r + rs.r) ↪ {z : FVert N // z ∈ rem},
      g (embTake rs.r (rs.r + rs.r) (by omega) η) (embTailR rs.r η)) = _
  rw [hdp]
  have hpull_div : ((chooseL rs.r rem).map (fun L₁ =>
      ((chooseL rs.r rem).map (fun L₂ =>
        if Disjoint L₁.toFinset L₂.toFinset then
          (((matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
              (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) : ℤ) -
            (cMult : ℤ) : ℤ) : ℚ) / ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ)
        else 0)).sum)).sum =
      ((chooseL rs.r rem).map (fun L₁ =>
        ((chooseL rs.r rem).map (fun L₂ =>
          if Disjoint L₁.toFinset L₂.toFinset then
            (((matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
                (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) : ℤ) -
              (cMult : ℤ) : ℤ) : ℚ)
          else 0)).sum)).sum / ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) := by
    rw [← list_map_div_sum]
    refine congrArg List.sum (List.map_congr_left fun L₁ _ => ?_)
    rw [← list_map_div_sum]
    refine congrArg List.sum (List.map_congr_left fun L₂ _ => ?_)
    split_ifs <;> simp
  rw [hpull_div, foldSymNat_sub_cast rem hrem_nd_idx hr_pos (fun A => btVal (extStepAux Φ₀ [] A rs.idxTree))
    (fun c₁ c₂ => matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs c₁.1 c₂.1)
    cMult hmat_symm]
  dsimp only [cands, cMult]
  push_cast
  ring

open Classical in
private lemma evalPrepItem_sos (rc : RawCert) (h2 : 2 ≤ rc.N) (h16 : rc.N ≤ 16)
    (c : ℕ) (htf : (codeGraph rc.N c).CliqueFree 3)
    (rs : RootSpec) (qb : QuadBlock)
    (hit : certItemStaticOk rc.N (.sos rs qb) = true) (dflt : FVert rc.N) :
    let pc := prepCert rc
    let verts := fverts rc.N (mkCodeBT rc.N c)
    let nums := evalPrepItem pc verts (fvEdgeCount verts) dflt (prepItem (.sos rs qb))
    let dens := certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den (.sos rs qb)
    nums.length = dens.length ∧
    (List.zipWith (fun (z : ℤ) (d : ℕ) => (z : ℚ) / (d : ℚ)) nums dens).sum =
      evalCertItemQ rc (.sos rs qb) (codeGraph rc.N c) := by
  dsimp only
  simp only [certItemStaticOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
  rcases hit with ⟨⟨⟨hkrN, hdim⟩, hrs⟩, hqb⟩
  have hrs_raw := hrs
  simp only [rootSpecStaticOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrs_raw
  rcases hrs_raw with ⟨⟨⟨⟨⟨⟨⟨hr_pos, hcσ_lt⟩, heb⟩, _⟩, hmeta⟩, _⟩, _⟩, _⟩
  have hk16 : rs.k ≤ 16 := by omega
  obtain ⟨hσ_edges, hσ_degs, hσ_degs_sorted, hσ_sig6⟩ := checkCodeMeta_sound hk16 hmeta
  have hqb_raw := hqb
  simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hqb_raw
  have hDv_pos : 0 < qb.Dv := hqb_raw.1.1.1
  have hw_pos : 0 < qb.wDen := hqb_raw.1.1.2
  have hdf_pos : 0 < rc.N.descFactorial (rs.k + 2 * rs.r) :=
    Nat.descFactorial_pos.mpr (by omega)
  set verts := fverts rc.N (mkCodeBT rc.N c)
  set G := codeGraph rc.N c
  have hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup rc.N _
  have hverts_idx : ∀ i : Fin rc.N, i ∈ verts.map FVert.idx := fun i => by
    rw [fverts_idx_eq]; exact List.mem_finRange i
  have hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx) :=
    fverts_codeGraph_adj h16
  obtain ⟨e_aut, he_aut, hroot_props⟩ := quad_root_cands_props h16 rs hrs hkrN htf
  dsimp only [prepCert, evalPrepItem, prepItem, certItemDens, evalCertItemQ]
  refine ⟨rfl, ?_⟩
  simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, add_zero]
  set rootCands := (chooseL rs.k verts).filterMap fun R =>
    (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).map fun Φ₀ =>
      evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)
  set sums := evalSosSums (prepRootSpec rs) (prepQuadBlock qb) rootCands
  set cMult := (prepRootSpec rs).autPfBTs.length * (prepQuadBlock qb).cRaw
  have hrootCands_eq : rootCands = ((chooseL rs.k verts).filterMap
      (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)).map
      (fun Φ₀ => evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)) :=
    list_filterMap_option_map (chooseL rs.k verts)
      (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)
      (fun Φ₀ => evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts))
  let F_num : List (FVert rc.N) → ℤ := fun Φ₀ =>
    let cands := evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)
    (foldSymNat false abDisjCand (fun c₁ c₂ =>
      matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs c₁.1 c₂.1) cands : ℤ) -
    ((cMult * foldSymNat false abDisjCand (fun _ _ => 1) cands : ℕ) : ℤ)
  have hsums_sub : ((sums.1 : ℤ) - ((cMult * sums.2 : ℕ) : ℤ)) =
      (((chooseL rs.k verts).filterMap
        (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)).map F_num).sum := by
    dsimp only [sums]
    rw [evalSosSums_eq _ _ (by simp [prepRootSpec]), hrootCands_eq, List.map_map, List.map_map]
    simp only [Function.comp_def]
    rw [list_mul_sum_nat, list_nat_sum_map_int_cast, list_nat_sum_map_int_cast, list_sub_sum_eq]
    rfl
  have hper_root := sum_root_emb_eq_chooseL_auts G verts hverts_nd_idx hverts_idx hverts_adj
    (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6
    (fun _ _ _ _ => rfl) hσ_edges hσ_degs_sorted hσ_degs hσ_sig6
    (fun Φ => ∑ η : Fin (rs.r + rs.r) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
      quadBlockMat rs qb
        (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) η)))
        (codeOfEmb G (joinEmb Φ (embTailR rs.r η))))
    (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ)) * (F_num Φ₀ : ℚ))
    (fun R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso => by
      obtain ⟨_, hlt_dim, hcand_map, hcands_eq, hswap_idx⟩ :=
        hroot_props R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso
      have hqp := quad_pair_sum_for_root h16 rs qb hrs hdim hqb hkrN htf e_aut he_aut
        R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso hcands_eq hlt_dim hswap_idx
      dsimp only at hqp
      rw [hqp]
      dsimp only [F_num, cMult]
      rw [hcand_map]
      simp only [Int.cast_sub, Int.cast_natCast])
  have hlhs_rc : ((chooseL (prepRootSpec rs).k verts).filterMap fun R =>
      (findRootWitness (prepRootSpec rs).k (codeAdj (prepRootSpec rs).cσ) (prepRootSpec rs).σ_edges
        (prepRootSpec rs).σ_degs (prepRootSpec rs).σ_degs_sorted (prepRootSpec rs).σ_sig6 R).map fun Φ₀ =>
        evalRootQuadCands (prepRootSpec rs).r (prepRootSpec rs).dim (prepRootSpec rs).idxTree Φ₀ (remVerts Φ₀ verts)) =
      rootCands := rfl
  have hr_def : (prepRootSpec rs).r = rs.r := rfl
  have hsums_def : evalSosSums (prepRootSpec rs) (prepQuadBlock qb) rootCands = sums := rfl
  have hsum_cast : (∑ Φ : Fin rs.k ↪ Fin rc.N, if G.comap Φ = codeGraph rs.k rs.cσ then
      ∑ η : Fin (rs.r + rs.r) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
        quadBlockMat rs qb
          (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) η)))
          (codeOfEmb G (joinEmb Φ (embTailR rs.r η)))
      else 0) =
      (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ)) *
        (((sums.1 : ℤ) - ((cMult * sums.2 : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [hper_root]
    trans ((chooseL rs.k verts).map (fun R =>
        (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).elim 0
          (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ)) * (F_num Φ₀ : ℚ)))).sum
    · exact congrArg List.sum (List.map_congr_left fun R _ => by
        cases findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R <;> rfl)
    · rw [← list_map_filterMap_elim_sum (chooseL rs.k verts)
        (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)
        (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ)) * (F_num Φ₀ : ℚ)),
        List.sum_map_mul_left, hsums_sub]
      congr 1
      clear hper_root hsums_sub
      induction (chooseL rs.k verts).filterMap
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6) with
      | nil => simp
      | cons x xs ih => simp [ih]
  rw [hlhs_rc, hr_def, hsums_def, sos_embAvg_match (N := rc.N) (k := rs.k) (r := rs.r) (by omega) G (codeGraph rs.k rs.cσ)
    (quadBlockMat rs qb)]
  change _ = _ / (rc.N.descFactorial (rs.k + rs.r + rs.r) : ℚ)
  rw [hsum_cast, show rs.k + 2 * rs.r = rs.k + rs.r + rs.r by omega]
  have hdf_q : (0 : ℚ) < (rc.N.descFactorial (rs.k + rs.r + rs.r) : ℚ) := by
    exact_mod_cast show 0 < rc.N.descFactorial (rs.k + rs.r + rs.r) by
      rw [show rs.k + rs.r + rs.r = rs.k + 2 * rs.r by omega]; exact hdf_pos
  have hDv_q : (0 : ℚ) < qb.Dv := by exact_mod_cast hDv_pos
  have hw_q : (0 : ℚ) < qb.wDen := by exact_mod_cast hw_pos
  push_cast
  field_simp

private def fvPairMaskSum {N : ℕ} (w : FVert N → FVert N → ℕ) (mask : ℕ) (rem : List (FVert N)) : ℕ :=
  ((chooseL 2 rem).map (fun P =>
    if P.all (fun z => (mask &&& (1 <<< z.idx.1)) == 0) then
      match P with | [u, v] => w u v | _ => 0
    else 0)).sum

private lemma countMaskDisj_eq_fvPairMaskSum {N : ℕ} (abMask : ℕ) (rem : List (FVert N)) :
    fvPairMaskSum (fun u v => if fvAdj u v then 1 else 0) abMask rem =
      countMaskDisj abMask (remEdgesMask rem) := by
  rw [countMaskDisj_eq_sum]
  unfold fvPairMaskSum
  refine congrArg List.sum (List.map_congr_left fun P _ => ?_)
  by_cases h1 : P.all (fun z => (abMask &&& (1 <<< z.idx.1)) == 0) = true
  · simp only [h1, ↓reduceIte]
  · simp [h1]

private lemma sumCutMaskDisj_eq_fvPairMaskSum {N : ℕ} (qTree : BTree ℕ) (Dq : ℕ)
    (Φ₀ : List (FVert N)) (abMask : ℕ) (rem : List (FVert N)) :
    fvPairMaskSum (fun u v => fvCutWeight qTree Dq Φ₀ u v) abMask rem =
      sumCutMaskDisj qTree Dq Φ₀ abMask (remCutEdgeVerts rem) := by
  rw [sumCutMaskDisj_eq_sum]
  unfold fvPairMaskSum
  refine congrArg List.sum (List.map_congr_left fun P _ => ?_)
  by_cases h1 : P.all (fun z => (abMask &&& (1 <<< z.idx.1)) == 0) = true
  · simp only [h1, ↓reduceIte]
  · simp [h1]

open Classical in
private lemma quad_triple_sum_for_root_mat {N c : ℕ} (h16 : N ≤ 16) (rs : RootSpec) (qb : QuadBlock)
    (hrs : rootSpecStaticOk rs = true) (hdim : qb.dim = rs.dim)
    (hqb : quadBlockStaticOk rs qb = true)
    (hkrN : rs.k + 2 * rs.r + 2 ≤ N) (htf : (codeGraph N c).CliqueFree 3)
    (e_aut : Fin rs.autSteps.length ≃ (codeGraph rs.k rs.cσ ≃g codeGraph rs.k rs.cσ))
    (he_aut : ∀ j : Fin rs.autSteps.length,
      let (pv, pf, _) := rs.autSteps[j.1]
      let e := e_aut j
      pf.length = rs.dim ∧ (∀ x ∈ pf, x < rs.dim) ∧
      pv.length = rs.k ∧ (∀ i : Fin rs.k, pv.getD i.1 0 = (e i).1))
    (R : List (FVert N)) (hR : R ∈ chooseL rs.k (fverts N (mkCodeBT N c)))
    (Φ₀ : List (FVert N)) (hΦ_len : Φ₀.length = rs.k) (hΦ_perm : Φ₀.Perm R)
    (Φ : Fin rs.k ↪ Fin N) (hΦ_idx : ∀ i : Fin rs.k, Φ i = (Φ₀[i.1]'(by omega)).idx)
    (hΦ_iso : (codeGraph N c).comap Φ = codeGraph rs.k rs.cσ)
    (hcands_eq : ∀ (j : Fin rs.autSteps.length) (A : {A : List (FVert N) // A ∈ chooseL rs.r (remVerts Φ₀ (fverts N (mkCodeBT N c)))}),
      let verts := fverts N (mkCodeBT N c)
      let G := codeGraph N c
      let rem := remVerts Φ₀ verts
      let hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup N _
      let hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx := fun i => by rw [fverts_idx_eq]; exact List.mem_finRange i
      let hrem_nd : rem.Nodup := remVerts_nodup Φ₀ verts (List.Nodup.of_map FVert.idx hverts_nd_idx)
      let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
      let Φ' := (e_aut j).toEquiv.toEmbedding.trans Φ
      let eqvRem' : {z : FVert N // z ∈ rem} ≃ {x : Fin N // x ∉ Finset.univ.image Φ'} :=
        eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
          change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image ((e_aut j).toEquiv.toEmbedding.trans Φ)
          rw [perm_image_eq_finset Φ (e_aut j).toEquiv]))
      let η_A := (embOfChooseL rem hrem_nd A).trans eqvRem'.toEmbedding
      rs.idxTree.get (codeOfEmb G (joinEmb Φ' η_A) / 2 ^ (rs.k * (rs.k - 1) / 2)) =
        (rs.autSteps[j.1]).2.1.getD (btVal (extStepAux Φ₀ [] A.1 rs.idxTree)) 0 ∧
      rs.idxTree.get (codeOfEmb G (joinEmb Φ' η_A) / 2 ^ (rs.k * (rs.k - 1) / 2)) < rs.dim)
    (hlt_dim : ∀ A ∈ chooseL rs.r (remVerts Φ₀ (fverts N (mkCodeBT N c))),
      btVal (extStepAux Φ₀ [] A rs.idxTree) < rs.dim)
    (hswap_idx : ∀ (Φ' : Fin rs.k ↪ Fin N) (τ : Equiv.Perm (Fin rs.r))
       (η : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ'}),
      rs.idxTree.get (codeOfEmb (codeGraph N c) (joinEmb Φ' ((τ.toEmbedding).trans η)) / 2 ^ (rs.k * (rs.k - 1) / 2)) =
        rs.idxTree.get (codeOfEmb (codeGraph N c) (joinEmb Φ' η) / 2 ^ (rs.k * (rs.k - 1) / 2)))
    (w_fn : FVert N → FVert N → ℕ)
    (hw_symm : ∀ u ∈ remVerts Φ₀ (fverts N (mkCodeBT N c)),
      ∀ v ∈ remVerts Φ₀ (fverts N (mkCodeBT N c)), w_fn v u = w_fn u v)
    (w_den : ℚ) (hw_den_pos : 0 < w_den)
    (w_emb : (Fin rs.k ↪ Fin N) → Fin N → Fin N → ℚ)
    (hw_emb_inv : ∀ (j : Fin rs.autSteps.length) (u v : FVert N),
      u ∈ remVerts Φ₀ (fverts N (mkCodeBT N c)) →
      v ∈ remVerts Φ₀ (fverts N (mkCodeBT N c)) →
      w_emb ((e_aut j).toEquiv.toEmbedding.trans Φ) u.idx v.idx = (w_fn u v : ℚ) / w_den) :
    let verts := fverts N (mkCodeBT N c)
    let G := codeGraph N c
    let rem := remVerts Φ₀ verts
    let cands := (chooseL rs.r rem).map (fun A => (btVal (extStepAux Φ₀ [] A rs.idxTree), vertMask A))
    let cMult := (prepRootSpec rs).autPfBTs.length * (prepQuadBlock qb).cRaw
    let w_cand : ℕ × ℕ → ℕ × ℕ → ℕ := fun c₁ c₂ =>
      fvPairMaskSum w_fn (c₁.2 ||| c₂.2) rem
    (∑ e : Equiv.Perm (Fin rs.k),
      if (∀ a b : Fin rs.k, (codeGraph rs.k rs.cσ).Adj (e a) (e b) ↔ (codeGraph rs.k rs.cσ).Adj a b) then
        ∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin N // x ∉ Finset.univ.image (e.toEmbedding.trans Φ)},
          quadBlockMat rs qb
            (codeOfEmb G (joinEmb (e.toEmbedding.trans Φ) (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
            (codeOfEmb G (joinEmb (e.toEmbedding.trans Φ) (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
            w_emb (e.toEmbedding.trans Φ) ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1)
      else 0) =
      ((2 * (rs.r.factorial ^ 2 : ℕ) : ℚ) / (((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) * w_den)) *
        (((foldSymNat false abDisjCand (fun c₁ c₂ =>
              matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs c₁.1 c₂.1 * w_cand c₁ c₂) cands : ℤ) -
            ((cMult * foldSymNat false abDisjCand w_cand cands : ℕ) : ℤ)) : ℚ) := by
  dsimp only
  set verts := fverts N (mkCodeBT N c)
  set G := codeGraph N c
  set rem := remVerts Φ₀ verts
  set cands := (chooseL rs.r rem).map (fun A => (btVal (extStepAux Φ₀ [] A rs.idxTree), vertMask A))
  set cMult := (prepRootSpec rs).autPfBTs.length * (prepQuadBlock qb).cRaw
  let w_cand : ℕ × ℕ → ℕ × ℕ → ℕ := fun c₁ c₂ =>
    fvPairMaskSum w_fn (c₁.2 ||| c₂.2) rem
  have hhrs := hrs
  simp only [rootSpecStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hhrs
  have hr_pos : 0 < rs.r := hhrs.1.1.1.1.1.1.1
  have hqb_raw := hqb
  simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hqb_raw
  have hDv_pos : 0 < qb.Dv := hqb_raw.1.1.1
  have hw_pos : 0 < qb.wDen := hqb_raw.1.1.2
  have hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup N _
  have hverts_nd : verts.Nodup := List.Nodup.of_map FVert.idx hverts_nd_idx
  have hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx := fun i => by
    rw [fverts_idx_eq]; exact List.mem_finRange i
  have hrem_nd : rem.Nodup := remVerts_nodup Φ₀ verts hverts_nd
  have hrem_nd_idx : (rem.map FVert.idx).Nodup := remVerts_idx_nodup Φ₀ verts hverts_nd_idx
  let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
  have hpfs : ∀ st ∈ rs.autSteps, st.2.1.length = rs.dim ∧ ∀ x ∈ st.2.1, x < rs.dim := by
    intro st hst
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hst
    exact ⟨(he_aut ⟨idx, hidx⟩).1, (he_aut ⟨idx, hidx⟩).2.1⟩
  have hmat_symm : ∀ L₁ ∈ chooseL rs.r rem, ∀ L₂ ∈ chooseL rs.r rem,
      matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
          (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) =
        matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
          (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) := by
    intro L₁ hL₁ L₂ hL₂
    have hm12 := matLookup_sound rs qb hrs hdim hqb hpfs (hlt_dim L₁ hL₁) (hlt_dim L₂ hL₂)
    have hm21 := matLookup_sound rs qb hrs hdim hqb hpfs (hlt_dim L₂ hL₂) (hlt_dim L₁ hL₁)
    have hsum_symm : (rs.autSteps.map (fun st =>
        qbMatInt qb (st.2.1.getD (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) 0)
          (st.2.1.getD (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) 0))).sum =
        (rs.autSteps.map (fun st =>
          qbMatInt qb (st.2.1.getD (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) 0)
            (st.2.1.getD (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) 0))).sum :=
      congrArg List.sum (List.map_congr_left fun st _ => qbMatInt_symm qb _ _)
    omega
  have hwc_symm : ∀ L₁ ∈ chooseL rs.r rem, ∀ L₂ ∈ chooseL rs.r rem,
      w_cand (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁)
          (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂) =
        w_cand (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂)
          (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁) := by
    intro L₁ _ L₂ _
    dsimp only [w_cand]
    simp only [Nat.or_comm (vertMask L₁) (vertMask L₂)]
  rw [linCut_aut_bij e_aut]
  let Φ' : Fin rs.autSteps.length → (Fin rs.k ↪ Fin N) := fun j => (e_aut j).toEquiv.toEmbedding.trans Φ
  let eqvRem' : ∀ j : Fin rs.autSteps.length,
      {z : FVert N // z ∈ rem} ≃ {x : Fin N // x ∉ Finset.univ.image (Φ' j)} := fun j =>
    eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
      change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image (Φ' j)
      rw [perm_image_eq_finset Φ (e_aut j).toEquiv]))
  let eqvEmb : ∀ j : Fin rs.autSteps.length,
      (Fin (rs.r + rs.r + 2) ↪ {z : FVert N // z ∈ rem}) ≃
        (Fin (rs.r + rs.r + 2) ↪ {x : Fin N // x ∉ Finset.univ.image (Φ' j)}) := fun j =>
    { toFun := fun η => η.trans (eqvRem' j).toEmbedding
      invFun := fun η => η.trans (eqvRem' j).symm.toEmbedding
      left_inv := fun η => by apply Function.Embedding.ext; intro i; exact (eqvRem' j).left_inv (η i)
      right_inv := fun η => by apply Function.Embedding.ext; intro i; exact (eqvRem' j).right_inv (η i) }
  have hsum_rem : (∑ j : Fin rs.autSteps.length,
      ∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin N // x ∉ Finset.univ.image (Φ' j)},
        quadBlockMat rs qb
          (codeOfEmb G (joinEmb (Φ' j) (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
          (codeOfEmb G (joinEmb (Φ' j) (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
          w_emb (Φ' j) ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1)) =
      ∑ η : Fin (rs.r + rs.r + 2) ↪ {z : FVert N // z ∈ rem},
        (∑ j : Fin rs.autSteps.length,
          quadBlockMat rs qb
            (codeOfEmb G (joinEmb (Φ' j) ((embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)).trans (eqvRem' j).toEmbedding)))
            (codeOfEmb G (joinEmb (Φ' j) ((embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)).trans (eqvRem' j).toEmbedding)))) *
          (((w_fn (embTail2OfTriple rs.r η 0).1 (embTail2OfTriple rs.r η 1).1 : ℚ) / w_den)) := by
    have h1 : ∀ j : Fin rs.autSteps.length,
        (∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin N // x ∉ Finset.univ.image (Φ' j)},
          quadBlockMat rs qb
            (codeOfEmb G (joinEmb (Φ' j) (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
            (codeOfEmb G (joinEmb (Φ' j) (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
            w_emb (Φ' j) ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1)) =
        ∑ η : Fin (rs.r + rs.r + 2) ↪ {z : FVert N // z ∈ rem},
          quadBlockMat rs qb
            (codeOfEmb G (joinEmb (Φ' j) ((embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)).trans (eqvRem' j).toEmbedding)))
            (codeOfEmb G (joinEmb (Φ' j) ((embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)).trans (eqvRem' j).toEmbedding))) *
            (((w_fn (embTail2OfTriple rs.r η 0).1 (embTail2OfTriple rs.r η 1).1 : ℚ) / w_den)) := fun j => by
      rw [← Fintype.sum_equiv (eqvEmb j) _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun η _ => ?_
      have hwj := hw_emb_inv j (embTail2OfTriple rs.r η 0).1 (embTail2OfTriple rs.r η 1).1
        ((embTail2OfTriple rs.r η 0).2) ((embTail2OfTriple rs.r η 1).2)
      congr 1
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => (Finset.sum_mul _ _ _).symm
  rw [hsum_rem]
  have hM_swap1 : ∀ (Φ'' : Fin rs.k ↪ Fin N) (τ : Equiv.Perm (Fin rs.r))
      (η_A η_B : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ''}),
      quadBlockMat rs qb (codeOfEmb G (joinEmb Φ'' ((τ.toEmbedding).trans η_A))) (codeOfEmb G (joinEmb Φ'' η_B)) =
        quadBlockMat rs qb (codeOfEmb G (joinEmb Φ'' η_A)) (codeOfEmb G (joinEmb Φ'' η_B)) := by
    intro Φ'' τ η_A η_B
    unfold quadBlockMat quadBlockVFun
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [hswap_idx Φ'' τ η_A]
  have hM_swap2 : ∀ (Φ'' : Fin rs.k ↪ Fin N) (τ : Equiv.Perm (Fin rs.r))
      (η_A η_B : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ''}),
      quadBlockMat rs qb (codeOfEmb G (joinEmb Φ'' η_A)) (codeOfEmb G (joinEmb Φ'' ((τ.toEmbedding).trans η_B))) =
        quadBlockMat rs qb (codeOfEmb G (joinEmb Φ'' η_A)) (codeOfEmb G (joinEmb Φ'' η_B)) := by
    intro Φ'' τ η_A η_B
    unfold quadBlockMat quadBlockVFun
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [hswap_idx Φ'' τ η_B]
  let g : (Fin rs.r ↪ {z : FVert N // z ∈ rem}) → (Fin rs.r ↪ {z : FVert N // z ∈ rem}) → ℚ :=
    fun η_A η_B => ∑ j : Fin rs.autSteps.length,
      quadBlockMat rs qb
        (codeOfEmb G (joinEmb (Φ' j) (η_A.trans (eqvRem' j).toEmbedding)))
        (codeOfEmb G (joinEmb (Φ' j) (η_B.trans (eqvRem' j).toEmbedding)))
  let w_p : (Fin 2 ↪ {z : FVert N // z ∈ rem}) → ℚ := fun η_P =>
    (w_fn (η_P 0).1 (η_P 1).1 : ℚ) / w_den
  have hdt := sum_disj_triples_eq_chooseL rs.r rem hrem_nd g w_p
    (fun L₁ L₂ => (((matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
        (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) /
      ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ))
    (fun P => match P with | [u, v] => (w_fn u v : ℚ) / w_den | _ => 0)
    (fun L₁ L₂ _ => by
      dsimp only [g]
      have hterm : ∀ j : Fin rs.autSteps.length,
          quadBlockMat rs qb
            (codeOfEmb G (joinEmb (Φ' j) ((embOfChooseL rem hrem_nd L₁).trans (eqvRem' j).toEmbedding)))
            (codeOfEmb G (joinEmb (Φ' j) ((embOfChooseL rem hrem_nd L₂).trans (eqvRem' j).toEmbedding))) =
          (qbMatInt qb
            ((rs.autSteps[j.1]).2.1.getD (btVal (extStepAux Φ₀ [] L₁.1 rs.idxTree)) 0)
            ((rs.autSteps[j.1]).2.1.getD (btVal (extStepAux Φ₀ [] L₂.1 rs.idxTree)) 0) : ℚ) /
            ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) := fun j => by
        rw [← qbMatInt_cast rs qb _ _ hDv_pos hw_pos, (hcands_eq j L₁).1, (hcands_eq j L₂).1]
      simp_rw [hterm, ← Finset.sum_div]
      congr 1
      rw [fin_list_sum_gen rs.autSteps (fun st =>
        (qbMatInt qb (st.2.1.getD (btVal (extStepAux Φ₀ [] L₁.1 rs.idxTree)) 0)
          (st.2.1.getD (btVal (extStepAux Φ₀ [] L₂.1 rs.idxTree)) 0) : ℚ))]
      rw [list_sum_int_cast, ← matLookup_sound rs qb hrs hdim hqb hpfs (hlt_dim L₁.1 L₁.2) (hlt_dim L₂.1 L₂.2)])
    (fun P => by
      have hlenP : P.1.length = 2 := mem_chooseL_length P.2
      rcases hP_eq : P.1 with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> simp [hP_eq] at hlenP
      simp [w_p, embOfChooseL, embOfList_apply, hP_eq])
    (fun τ A B => by
      dsimp only [g]
      refine Finset.sum_congr rfl fun j _ => ?_
      change quadBlockMat rs qb (codeOfEmb G (joinEmb (Φ' j) ((τ.toEmbedding).trans (A.trans (eqvRem' j).toEmbedding)))) _ = _
      exact hM_swap1 (Φ' j) τ _ _)
    (fun τ A B => by
      dsimp only [g]
      refine Finset.sum_congr rfl fun j _ => ?_
      change quadBlockMat rs qb _ (codeOfEmb G (joinEmb (Φ' j) ((τ.toEmbedding).trans (B.trans (eqvRem' j).toEmbedding)))) = _
      exact hM_swap2 (Φ' j) τ _ _)
    (fun τ P => by
      dsimp only [w_p]
      have h01 : τ 0 = 0 ∧ τ 1 = 1 ∨ τ 0 = 1 ∧ τ 1 = 0 := by
        have hlt0 := (τ 0).isLt
        have hlt1 := (τ 1).isLt
        by_cases h0 : (τ 0).1 = 0 <;> by_cases h1 : (τ 1).1 = 0
        · exact absurd (τ.injective (a₁ := 0) (a₂ := 1) (Fin.ext (by omega))) (by decide)
        · exact Or.inl ⟨Fin.ext h0, Fin.ext (by omega)⟩
        · exact Or.inr ⟨Fin.ext (by omega), Fin.ext h1⟩
        · exact absurd (τ.injective (a₁ := 0) (a₂ := 1) (Fin.ext (by omega))) (by decide)
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h0, h1]
      · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h0, h1]
        rw [hw_symm (P 1).1 (P 1).2 (P 0).1 (P 0).2])
  change (∑ η : Fin (rs.r + rs.r + 2) ↪ {z : FVert N // z ∈ rem},
      g (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))
        (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)) * w_p (embTail2OfTriple rs.r η)) = _
  rw [hdt]
  have hinner_sum : (chooseL rs.r rem).map (fun L₁ =>
      ((chooseL rs.r rem).map (fun L₂ =>
        if Disjoint L₁.toFinset L₂.toFinset then
          ((((matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
              (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) /
            ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ)) *
          ((chooseL 2 rem).map (fun P =>
            if Disjoint P.toFinset (L₁.toFinset ∪ L₂.toFinset) then
              match P with | [u, v] => (w_fn u v : ℚ) / w_den | _ => 0
            else 0)).sum
        else 0)).sum) =
      (chooseL rs.r rem).map (fun L₁ =>
        ((chooseL rs.r rem).map (fun L₂ =>
          (if Disjoint L₁.toFinset L₂.toFinset then
            (((matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
                (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) *
            (w_cand (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁)
              (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂) : ℚ)
          else 0) / (((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) * w_den))).sum) := by
    refine List.map_congr_left fun L₁ hL₁ => congrArg List.sum (List.map_congr_left fun L₂ hL₂ => ?_)
    by_cases hd : Disjoint L₁.toFinset L₂.toFinset
    · simp only [hd, ↓reduceIte]
      have hP_eq : ((chooseL 2 rem).map (fun P =>
          if Disjoint P.toFinset (L₁.toFinset ∪ L₂.toFinset) then
            match P with | [u, v] => (w_fn u v : ℚ) / w_den | _ => 0
          else 0)).sum =
          (w_cand (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁)
            (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂) : ℚ) / w_den := by
        dsimp only [w_cand, fvPairMaskSum]
        rw [list_nat_sum_map_cast, ← list_map_div_sum]
        congr 1
        refine List.map_congr_left fun P hP => ?_
        have hiff := all_disj_vertMask_or_iff hrem_nd_idx hL₁ hL₂ hP
        by_cases hall : P.all (fun z => ((vertMask L₁ ||| vertMask L₂) &&& (1 <<< z.idx.1)) == 0) = true
        · have hdp' := hiff.mp hall
          simp only [hall, hdp', ↓reduceIte]
          rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> simp
        · have hdp' : ¬ Disjoint P.toFinset (L₁.toFinset ∪ L₂.toFinset) := fun h => hall (hiff.mpr h)
          simp only [hall, hdp', Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
      rw [hP_eq]; ring
    · simp [hd]
  rw [hinner_sum]
  have hpull_div : ((chooseL rs.r rem).map (fun L₁ =>
      ((chooseL rs.r rem).map (fun L₂ =>
        (if Disjoint L₁.toFinset L₂.toFinset then
          (((matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
              (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) *
          (w_cand (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁)
            (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂) : ℚ)
        else 0) / (((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) * w_den))).sum)).sum =
      ((chooseL rs.r rem).map (fun L₁ =>
        ((chooseL rs.r rem).map (fun L₂ =>
          if Disjoint L₁.toFinset L₂.toFinset then
            (((matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs
                (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) *
            (w_cand (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁)
              (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂) : ℚ)
          else 0)).sum)).sum / (((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) * w_den) := by
    rw [← list_map_div_sum]
    refine congrArg List.sum (List.map_congr_left fun L₁ _ => ?_)
    exact list_map_div_sum (chooseL rs.r rem) _ _
  rw [hpull_div, foldSymNat_sub_mul_cast rem hrem_nd_idx hr_pos
    (fun A => btVal (extStepAux Φ₀ [] A rs.idxTree))
    (fun c₁ c₂ => matLookup rs.d_log (prepQuadBlock qb) (prepRootSpec rs).autPfBTs c₁.1 c₂.1)
    w_cand cMult hmat_symm hwc_symm]
  dsimp only [cands, cMult]
  push_cast
  ring

open Classical in
private lemma evalPrepItem_sqEdge (rc : RawCert) (h2 : 2 ≤ rc.N) (h16 : rc.N ≤ 16)
    (hlo_pos : 0 < rc.rho_lo_den) (hhi_pos : 0 < rc.rho_hi_den)
    (c : ℕ) (htf : (codeGraph rc.N c).CliqueFree 3)
    (rs : RootSpec) (blocks : List SqEdgeEntry)
    (hit : certItemStaticOk rc.N (.sqEdge rs blocks) = true) (dflt : FVert rc.N) :
    let pc := prepCert rc
    let verts := fverts rc.N (mkCodeBT rc.N c)
    let nums := evalPrepItem pc verts (fvEdgeCount verts) dflt (prepItem (.sqEdge rs blocks))
    let dens := certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den (.sqEdge rs blocks)
    nums.length = dens.length ∧
    (List.zipWith (fun (z : ℤ) (d : ℕ) => (z : ℚ) / (d : ℚ)) nums dens).sum =
      evalCertItemQ rc (.sqEdge rs blocks) (codeGraph rc.N c) := by
  dsimp only
  simp only [certItemStaticOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hit
  rcases hit with ⟨⟨hkrN, hrs⟩, hblks⟩
  have hrs_raw := hrs
  simp only [rootSpecStaticOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrs_raw
  rcases hrs_raw with ⟨⟨⟨⟨⟨⟨⟨hr_pos, hcσ_lt⟩, heb⟩, _⟩, hmeta⟩, _⟩, _⟩, _⟩
  have hk16 : rs.k ≤ 16 := by omega
  obtain ⟨hσ_edges, hσ_degs, hσ_degs_sorted, hσ_sig6⟩ := checkCodeMeta_sound hk16 hmeta
  set verts := fverts rc.N (mkCodeBT rc.N c)
  set G := codeGraph rc.N c
  have hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup rc.N _
  have hverts_idx : ∀ i : Fin rc.N, i ∈ verts.map FVert.idx := fun i => by
    rw [fverts_idx_eq]; exact List.mem_finRange i
  have hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx) :=
    fverts_codeGraph_adj h16
  obtain ⟨e_aut, he_aut, hroot_props⟩ := quad_root_cands_props h16 rs hrs (by omega) htf
  dsimp only [prepCert, evalPrepItem, prepItem, certItemDens, evalCertItemQ]
  refine ⟨by simp, ?_⟩
  simp only [List.map_map, Function.comp_def]
  rw [list_zipWith_map_map]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  obtain ⟨hdim, hqb⟩ := hblks b hb
  simp only [beq_iff_eq] at hdim
  have hqb_raw := hqb
  simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hqb_raw
  have hDv_pos : 0 < b.qb.Dv := hqb_raw.1.1.1
  have hw_pos : 0 < b.qb.wDen := hqb_raw.1.1.2
  set L := rc.N - (rs.k + 2 * rs.r)
  have hL2 : 2 ≤ L := by omega
  have hdf2_pos : 0 < rc.N.descFactorial (rs.k + 2 * rs.r + 2) :=
    Nat.descFactorial_pos.mpr (by omega)
  have hdf0_pos : 0 < rc.N.descFactorial (rs.k + 2 * rs.r) :=
    Nat.descFactorial_pos.mpr (by omega)
  have hdesc_rel : rc.N.descFactorial (rs.k + 2 * rs.r + 2) =
      rc.N.descFactorial (rs.k + 2 * rs.r) * (L * (L - 1)) :=
    descFactorial_two_mul_step rc.N (rs.k + 2 * rs.r) hkrN
  set rootData := (chooseL rs.k verts).filterMap fun R =>
    (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).map fun Φ₀ =>
      let rem := remVerts Φ₀ verts
      (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem, remEdgesMask rem)
  set sums := evalSqEdgeSums (prepRootSpec rs) (prepQuadBlock b.qb) rootData
  set cMult := (prepRootSpec rs).autPfBTs.length * (prepQuadBlock b.qb).cRaw
  have hrootData_eq : rootData = ((chooseL rs.k verts).filterMap
      (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)).map
      (fun Φ₀ => (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts), remEdgesMask (remVerts Φ₀ verts))) :=
    list_filterMap_option_map (chooseL rs.k verts)
      (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)
      (fun Φ₀ => (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts), remEdgesMask (remVerts Φ₀ verts)))
  let F_M : List (FVert rc.N) → ℤ := fun Φ₀ =>
    let cands := evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)
    (foldSymNat false abDisjCand (fun c₁ c₂ =>
      matLookup rs.d_log (prepQuadBlock b.qb) (prepRootSpec rs).autPfBTs c₁.1 c₂.1) cands : ℤ) -
    ((cMult * foldSymNat false abDisjCand (fun _ _ => 1) cands : ℕ) : ℤ)
  let F_ME : List (FVert rc.N) → ℤ := fun Φ₀ =>
    let rem := remVerts Φ₀ verts
    let cands := evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem
    (foldSymNat false abDisjCand (fun c₁ c₂ =>
      matLookup rs.d_log (prepQuadBlock b.qb) (prepRootSpec rs).autPfBTs c₁.1 c₂.1 *
        countMaskDisj (c₁.2 ||| c₂.2) (remEdgesMask rem)) cands : ℤ) -
    ((cMult * foldSymNat false abDisjCand (fun c₁ c₂ =>
      countMaskDisj (c₁.2 ||| c₂.2) (remEdgesMask rem)) cands : ℕ) : ℤ)
  have hdM_eq : ((sums.1 : ℤ) - ((cMult * sums.2.1 : ℕ) : ℤ)) =
      (((chooseL rs.k verts).filterMap
        (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)).map F_M).sum := by
    dsimp only [sums]
    rw [evalSqEdgeSums_eq _ _ (by simp [prepRootSpec]), hrootData_eq]
    simp only [List.map_map, Function.comp_def]
    rw [list_mul_sum_nat, list_nat_sum_map_int_cast, list_nat_sum_map_int_cast, list_sub_sum_eq]
    rfl
  have hdME_eq : ((sums.2.2.1 : ℤ) - ((cMult * sums.2.2.2 : ℕ) : ℤ)) =
      (((chooseL rs.k verts).filterMap
        (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)).map F_ME).sum := by
    dsimp only [sums]
    rw [evalSqEdgeSums_eq _ _ (by simp [prepRootSpec]), hrootData_eq]
    simp only [List.map_map, Function.comp_def]
    rw [list_mul_sum_nat, list_nat_sum_map_int_cast, list_nat_sum_map_int_cast, list_sub_sum_eq]
    rfl
  have hper_root_M := sum_root_emb_eq_chooseL_auts G verts hverts_nd_idx hverts_idx hverts_adj
    (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6
    (fun _ _ _ _ => rfl) hσ_edges hσ_degs_sorted hσ_degs hσ_sig6
    (fun Φ => ∑ η : Fin (rs.r + rs.r) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
      quadBlockMat rs b.qb
        (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) η)))
        (codeOfEmb G (joinEmb Φ (embTailR rs.r η))))
    (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_M Φ₀ : ℚ))
    (fun R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso => by
      obtain ⟨_, hlt_dim, hcand_map, hcands_eq, hswap_idx⟩ :=
        hroot_props R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso
      have hqp := quad_pair_sum_for_root h16 rs b.qb hrs hdim hqb (by omega) htf e_aut he_aut
        R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso hcands_eq hlt_dim hswap_idx
      dsimp only at hqp
      rw [hqp]
      dsimp only [F_M, cMult]
      rw [hcand_map]
      simp only [Int.cast_sub, Int.cast_natCast])
  have hper_root_ME := sum_root_emb_eq_chooseL_auts G verts hverts_nd_idx hverts_idx hverts_adj
    (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6
    (fun _ _ _ _ => rfl) hσ_edges hσ_degs_sorted hσ_degs hσ_sig6
    (fun Φ => ∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
      quadBlockMat rs b.qb
        (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
        (codeOfEmb G (joinEmb Φ (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
      (if G.Adj ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1) then (1 : ℚ) else 0))
    (fun Φ₀ => ((2 * (rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_ME Φ₀ : ℚ))
    (fun R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso => by
      obtain ⟨_, hlt_dim, hcand_map, hcands_eq, hswap_idx⟩ :=
        hroot_props R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso
      have hrem_sub : ∀ x ∈ remVerts Φ₀ verts, x ∈ verts := fun x hx =>
        (remVerts_sublist Φ₀ verts).subset hx
      have hqt := quad_triple_sum_for_root_mat h16 rs b.qb hrs hdim hqb hkrN htf e_aut he_aut
        R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso hcands_eq hlt_dim hswap_idx
        (fun u v => if fvAdj u v then 1 else 0)
        (fun u hu v hv => by
          have hcomm : fvAdj v u = fvAdj u v := by
            rw [hverts_adj v (hrem_sub v hv) u (hrem_sub u hu),
                hverts_adj u (hrem_sub u hu) v (hrem_sub v hv)]
            exact decide_eq_decide.mpr ⟨fun h => h.symm, fun h => h.symm⟩
          simp only [hcomm])
        1 zero_lt_one (fun _ u v => if G.Adj u v then (1 : ℚ) else 0)
        (fun _ u v hu hv => by
          rw [hverts_adj u (hrem_sub u hu) v (hrem_sub v hv)]
          by_cases hadj : G.Adj u.idx v.idx <;> simp [hadj])
      dsimp only at hqt
      rw [hqt]
      dsimp only [F_ME, cMult]
      rw [hcand_map]
      dsimp only [verts]
      simp_rw [countMaskDisj_eq_fvPairMaskSum]
      simp only [mul_one, Nat.cast_mul, Int.cast_sub, Int.cast_natCast])
  have h_M_sum : (∑ Φ : Fin rs.k ↪ Fin rc.N, if G.comap Φ = codeGraph rs.k rs.cσ then
      ∑ η : Fin (rs.r + rs.r) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
        quadBlockMat rs b.qb
          (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) η)))
          (codeOfEmb G (joinEmb Φ (embTailR rs.r η)))
      else 0) =
      (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) *
        (((sums.1 : ℤ) - ((cMult * sums.2.1 : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [hper_root_M]
    trans ((chooseL rs.k verts).map (fun R =>
        (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).elim 0
          (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_M Φ₀ : ℚ)))).sum
    · exact congrArg List.sum (List.map_congr_left fun R _ => by
        cases findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R <;> rfl)
    · rw [← list_map_filterMap_elim_sum (chooseL rs.k verts)
        (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)
        (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_M Φ₀ : ℚ)),
        List.sum_map_mul_left, hdM_eq]
      congr 1
      clear hper_root_M hper_root_ME hdM_eq hdME_eq
      induction (chooseL rs.k verts).filterMap
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6) with
      | nil => simp
      | cons x xs ih => simp [ih]
  have h_ME_sum : (∑ Φ : Fin rs.k ↪ Fin rc.N, if G.comap Φ = codeGraph rs.k rs.cσ then
      ∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
        quadBlockMat rs b.qb
          (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
          (codeOfEmb G (joinEmb Φ (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
        (if G.Adj ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1) then (1 : ℚ) else 0)
      else 0) =
      ((2 * (rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) *
        (((sums.2.2.1 : ℤ) - ((cMult * sums.2.2.2 : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [hper_root_ME]
    trans ((chooseL rs.k verts).map (fun R =>
        (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).elim 0
          (fun Φ₀ => ((2 * (rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_ME Φ₀ : ℚ)))).sum
    · exact congrArg List.sum (List.map_congr_left fun R _ => by
        cases findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R <;> rfl)
    · rw [← list_map_filterMap_elim_sum (chooseL rs.k verts)
        (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)
        (fun Φ₀ => ((2 * (rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_ME Φ₀ : ℚ)),
        List.sum_map_mul_left, hdME_eq]
      congr 1
      clear hper_root_M hper_root_ME hdM_eq hdME_eq h_M_sum
      induction (chooseL rs.k verts).filterMap
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6) with
      | nil => simp
      | cons x xs ih => simp [ih]
  have h_eq_emb : evalSqEdgeMat rs.k rs.r (codeGraph rs.k rs.cσ) (quadBlockMat rs b.qb)
      (if b.isLo then (rc.rho_lo_num : ℚ) / rc.rho_lo_den else (rc.rho_hi_num : ℚ) / rc.rho_hi_den)
      (if b.isLo then 1 else -1) G =
      (if b.isLo then (1 : ℚ) else -1) *
        ((((2 * (rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) *
            (((sums.2.2.1 : ℤ) - ((cMult * sums.2.2.2 : ℕ) : ℤ) : ℤ) : ℚ)) /
            (rc.N.descFactorial (rs.k + rs.r + rs.r + 2) : ℚ) -
          (if b.isLo then (rc.rho_lo_num : ℚ) / rc.rho_lo_den else (rc.rho_hi_num : ℚ) / rc.rho_hi_den) *
            ((((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) *
              (((sums.1 : ℤ) - ((cMult * sums.2.1 : ℕ) : ℤ) : ℤ) : ℚ)) /
              (rc.N.descFactorial (rs.k + rs.r + rs.r) : ℚ)) := by
    unfold evalSqEdgeMat
    have h_sos := sos_embAvg_match (N := rc.N) (k := rs.k) (r := rs.r) (by omega) G (codeGraph rs.k rs.cσ)
      (quadBlockMat rs b.qb)
    unfold evalSosMat at h_sos
    rw [sq_triple_embAvg_match (N := rc.N) (k := rs.k) (r := rs.r) (by omega) G (codeGraph rs.k rs.cσ)
      (quadBlockMat rs b.qb) (fun _ u v => if G.Adj u v then (1 : ℚ) else 0), h_sos]
    rw [h_ME_sum, h_M_sum]
    ring
  have hlhs_rd : ((chooseL (prepRootSpec rs).k verts).filterMap fun R =>
      (findRootWitness (prepRootSpec rs).k (codeAdj (prepRootSpec rs).cσ) (prepRootSpec rs).σ_edges
        (prepRootSpec rs).σ_degs (prepRootSpec rs).σ_degs_sorted (prepRootSpec rs).σ_sig6 R).map fun Φ₀ =>
        (evalRootQuadCands (prepRootSpec rs).r (prepRootSpec rs).dim (prepRootSpec rs).idxTree Φ₀ (remVerts Φ₀ verts),
          remEdgesMask (remVerts Φ₀ verts))) = rootData := rfl
  have hL_def : rc.N - ((prepRootSpec rs).k + 2 * (prepRootSpec rs).r) = L := rfl
  have hr_def : (prepRootSpec rs).r = rs.r := rfl
  have hsums_def : evalSqEdgeSums (prepRootSpec rs) (prepQuadBlock b.qb) rootData = sums := rfl
  rw [hlhs_rd, hL_def, hr_def, hsums_def, h_eq_emb]
  have hdf2_eq : rc.N.descFactorial (rs.k + rs.r + rs.r + 2) =
      rc.N.descFactorial (rs.k + rs.r + rs.r) * (L * (L - 1)) := by
    rw [show rs.k + rs.r + rs.r + 2 = rs.k + 2 * rs.r + 2 by omega,
        show rs.k + rs.r + rs.r = rs.k + 2 * rs.r by omega]
    exact hdesc_rel
  have hdf0_q : (0 : ℚ) < (rc.N.descFactorial (rs.k + rs.r + rs.r) : ℚ) := by
    exact_mod_cast show 0 < rc.N.descFactorial (rs.k + rs.r + rs.r) by
      rw [show rs.k + rs.r + rs.r = rs.k + 2 * rs.r by omega]; exact hdf0_pos
  have hL_q : (0 : ℚ) < L := by exact_mod_cast show 0 < L by omega
  have hLm1_q : (0 : ℚ) < ((L - 1 : ℕ) : ℚ) := by exact_mod_cast show 0 < L - 1 by omega
  have hDv_q : (0 : ℚ) < b.qb.Dv := by exact_mod_cast hDv_pos
  have hw_q : (0 : ℚ) < b.qb.wDen := by exact_mod_cast hw_pos
  have hlo_q : (0 : ℚ) < rc.rho_lo_den := by exact_mod_cast hlo_pos
  have hhi_q : (0 : ℚ) < rc.rho_hi_den := by exact_mod_cast hhi_pos
  rw [hdf2_eq, show rs.k + 2 * rs.r + 2 = rs.k + rs.r + rs.r + 2 by omega, hdf2_eq]
  cases b.isLo
  · simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast
    field_simp
    ring
  · simp only [↓reduceIte]
    push_cast
    field_simp

open Classical in
private lemma quad_triple_sum_for_root_raw {N c : ℕ} (h16 : N ≤ 16) (rs : RootSpec) (qb : QuadBlock)
    (hrs : rootSpecStaticOk rs = true) (hdim : qb.dim = rs.dim)
    (hqb : quadBlockStaticOk rs qb = true)
    (_hfold : qb.foldAut = false)
    (hkrN : rs.k + 2 * rs.r + 2 ≤ N) (htf : (codeGraph N c).CliqueFree 3)
    (e_aut : Fin rs.autSteps.length ≃ (codeGraph rs.k rs.cσ ≃g codeGraph rs.k rs.cσ))
    (he_aut : ∀ j : Fin rs.autSteps.length,
      let (pv, pf, _) := rs.autSteps[j.1]
      let e := e_aut j
      pf.length = rs.dim ∧ (∀ x ∈ pf, x < rs.dim) ∧
      pv.length = rs.k ∧ (∀ i : Fin rs.k, pv.getD i.1 0 = (e i).1))
    (R : List (FVert N)) (hR : R ∈ chooseL rs.k (fverts N (mkCodeBT N c)))
    (Φ₀ : List (FVert N)) (hΦ_len : Φ₀.length = rs.k) (hΦ_perm : Φ₀.Perm R)
    (Φ : Fin rs.k ↪ Fin N) (hΦ_idx : ∀ i : Fin rs.k, Φ i = (Φ₀[i.1]'(by omega)).idx)
    (hΦ_iso : (codeGraph N c).comap Φ = codeGraph rs.k rs.cσ)
    (hcands_eq : ∀ (j : Fin rs.autSteps.length) (A : {A : List (FVert N) // A ∈ chooseL rs.r (remVerts Φ₀ (fverts N (mkCodeBT N c)))}),
      let verts := fverts N (mkCodeBT N c)
      let G := codeGraph N c
      let rem := remVerts Φ₀ verts
      let hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup N _
      let hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx := fun i => by rw [fverts_idx_eq]; exact List.mem_finRange i
      let hrem_nd : rem.Nodup := remVerts_nodup Φ₀ verts (List.Nodup.of_map FVert.idx hverts_nd_idx)
      let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
      let Φ' := (e_aut j).toEquiv.toEmbedding.trans Φ
      let eqvRem' : {z : FVert N // z ∈ rem} ≃ {x : Fin N // x ∉ Finset.univ.image Φ'} :=
        eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
          change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image ((e_aut j).toEquiv.toEmbedding.trans Φ)
          rw [perm_image_eq_finset Φ (e_aut j).toEquiv]))
      let η_A := (embOfChooseL rem hrem_nd A).trans eqvRem'.toEmbedding
      rs.idxTree.get (codeOfEmb G (joinEmb Φ' η_A) / 2 ^ (rs.k * (rs.k - 1) / 2)) =
        (rs.autSteps[j.1]).2.1.getD (btVal (extStepAux Φ₀ [] A.1 rs.idxTree)) 0 ∧
      rs.idxTree.get (codeOfEmb G (joinEmb Φ' η_A) / 2 ^ (rs.k * (rs.k - 1) / 2)) < rs.dim)
    (hlt_dim : ∀ A ∈ chooseL rs.r (remVerts Φ₀ (fverts N (mkCodeBT N c))),
      btVal (extStepAux Φ₀ [] A rs.idxTree) < rs.dim)
    (hswap_idx : ∀ (Φ' : Fin rs.k ↪ Fin N) (τ : Equiv.Perm (Fin rs.r))
       (η : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ'}),
      rs.idxTree.get (codeOfEmb (codeGraph N c) (joinEmb Φ' ((τ.toEmbedding).trans η)) / 2 ^ (rs.k * (rs.k - 1) / 2)) =
        rs.idxTree.get (codeOfEmb (codeGraph N c) (joinEmb Φ' η) / 2 ^ (rs.k * (rs.k - 1) / 2)))
    (dflt : FVert N) (Dq : ℕ) (hDq : 0 < Dq) (qTree : BTree ℕ) (hqb_q : checkQBounds rs.k Dq qTree = true)
    (j : Fin rs.autSteps.length) :
    let verts := fverts N (mkCodeBT N c)
    let G := codeGraph N c
    let rem := remVerts Φ₀ verts
    let cands := (chooseL rs.r rem).map (fun A => (btVal (extStepAux Φ₀ [] A rs.idxTree), vertMask A))
    let st := rs.autSteps[j.1]
    let pv := st.1
    let pfBT := btOfList rs.dim rs.d_log st.2.1
    let Φ_e := lookupVerts Φ₀ pv dflt
    let Φ' := (e_aut j).toEquiv.toEmbedding.trans Φ
    let cMult := (prepQuadBlock qb).cRaw
    let q_pat := qTreePatFn rs.k Dq qTree
    (∑ η : Fin (rs.r + rs.r) ↪ {x : Fin N // x ∉ Finset.univ.image Φ'},
      quadBlockMat rs qb
        (codeOfEmb G (joinEmb Φ' (embTake rs.r (rs.r + rs.r) (by omega) η)))
        (codeOfEmb G (joinEmb Φ' (embTailR rs.r η)))) =
      (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ)) *
        (((foldSymNat false abDisjCand (fun c₁ c₂ =>
            rawMatLookup (prepQuadBlock qb) (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT)) cands : ℤ) -
          ((cMult * foldSymNat false abDisjCand (fun _ _ => 1) cands : ℕ) : ℤ)) : ℚ) ∧
    (∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin N // x ∉ Finset.univ.image Φ'},
      quadBlockMat rs qb
        (codeOfEmb G (joinEmb Φ' (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
        (codeOfEmb G (joinEmb Φ' (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
        (if G.Adj ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1) then
          (1 + q_pat (patMask G Φ' ((embTail2OfTriple rs.r η 0).1)) *
               q_pat (patMask G Φ' ((embTail2OfTriple rs.r η 1).1))) / 2
         else 0)) =
      (((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) * ((Dq : ℚ) ^ 2))) *
        (((foldSymNat false abDisjCand (fun c₁ c₂ =>
            rawMatLookup (prepQuadBlock qb) (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT) *
              sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) (remCutEdgeVerts rem)) cands : ℤ) -
          ((cMult * foldSymNat false abDisjCand (fun c₁ c₂ =>
            sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) (remCutEdgeVerts rem)) cands : ℕ) : ℤ)) : ℚ) := by
  dsimp only
  set verts := fverts N (mkCodeBT N c)
  set G := codeGraph N c
  set rem := remVerts Φ₀ verts
  set cands := (chooseL rs.r rem).map (fun A => (btVal (extStepAux Φ₀ [] A rs.idxTree), vertMask A))
  set st := rs.autSteps[j.1]
  set pv := st.1
  set pfBT := btOfList rs.dim rs.d_log st.2.1
  set Φ_e := lookupVerts Φ₀ pv dflt
  set Φ' := (e_aut j).toEquiv.toEmbedding.trans Φ
  set cMult := (prepQuadBlock qb).cRaw
  set q_pat := qTreePatFn rs.k Dq qTree
  have hhrs := hrs
  simp only [rootSpecStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hhrs
  have hr_pos : 0 < rs.r := hhrs.1.1.1.1.1.1.1
  have hrs_pow : rs.dim ≤ 2 ^ rs.d_log := hhrs.1.1.1.1.2
  have hqb_raw := hqb
  simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hqb_raw
  have hDv_pos : 0 < qb.Dv := hqb_raw.1.1.1
  have hw_pos : 0 < qb.wDen := hqb_raw.1.1.2
  have hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup N _
  have hverts_nd : verts.Nodup := List.Nodup.of_map FVert.idx hverts_nd_idx
  have hverts_idx : ∀ i : Fin N, i ∈ verts.map FVert.idx := fun i => by
    rw [fverts_idx_eq]; exact List.mem_finRange i
  have hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx) :=
    fverts_codeGraph_adj h16
  have hrem_nd : rem.Nodup := remVerts_nodup Φ₀ verts hverts_nd
  have hrem_nd_idx : (rem.map FVert.idx).Nodup := remVerts_idx_nodup Φ₀ verts hverts_nd_idx
  have hrem_sub : ∀ x ∈ rem, x ∈ verts := fun x hx => (remVerts_sublist Φ₀ verts).subset hx
  have hΦ_sub_verts : ∀ x ∈ Φ₀, x ∈ verts := fun x hx =>
    mem_chooseL_subset hR (hΦ_perm.mem_iff.mp hx)
  let eqvRem := remEquiv verts Φ₀ hverts_nd_idx hverts_idx hΦ_len Φ hΦ_idx
  let eqvRem' : {z : FVert N // z ∈ rem} ≃ {x : Fin N // x ∉ Finset.univ.image Φ'} :=
    eqvRem.trans (Equiv.subtypeEquivRight (fun x => by
      change x ∉ Finset.univ.image Φ ↔ x ∉ Finset.univ.image Φ'
      rw [perm_image_eq_finset Φ (e_aut j).toEquiv]))
  have hj := he_aut j
  rcases hj with ⟨hpf_len, hpf_lt, hpv_len, hpv_eq⟩
  have hpv_len' : pv.length = rs.k := by simpa [pv, st] using hpv_len
  have hpf_len' : st.2.1.length = rs.dim := by simpa [st] using hpf_len
  have hpf_lt' : ∀ x ∈ st.2.1, x < rs.dim := by simpa [st] using hpf_lt
  have hpv_eq' : ∀ i : Fin rs.k, pv.getD i.1 0 = (e_aut j i).1 := by simpa [pv, st] using hpv_eq
  have hΦ_e_len : Φ_e.length = rs.k := by rw [lookupVerts_length, hpv_len']
  have hΦ_e_perm : Φ_e.Perm Φ₀ := lookupVerts_perm Φ₀ pv dflt (e_aut j).toEquiv hΦ_len hpv_len' hpv_eq'
  have hΦ_e_sub : ∀ x ∈ Φ_e, x ∈ verts := fun x hx =>
    hΦ_sub_verts x (hΦ_e_perm.mem_iff.mp hx)
  have hΦ_e_idx : ∀ i : Fin rs.k, Φ' i = (Φ_e[i.1]'(by omega)).idx := fun i => by
    rw [lookupVerts_getElem Φ₀ pv dflt (e_aut j).toEquiv hΦ_len hpv_len' hpv_eq' i]
    exact hΦ_idx (e_aut j i)
  have hbtGet_lt : ∀ {ia : ℕ}, ia < rs.dim →
      btGet rs.d_log ia pfBT = st.2.1.getD ia 0 ∧ btGet rs.d_log ia pfBT < qb.dim := fun hia => by
    have h1 := btGet_btOfList_lt st.2.1 hrs_pow hia hpf_len'
    refine ⟨h1, ?_⟩
    rw [h1, hdim, List.getD_eq_getElem _ _ (by rw [hpf_len']; exact hia)]
    exact hpf_lt' _ (List.getElem_mem _)
  have hraw_symm : ∀ L₁ ∈ chooseL rs.r rem, ∀ L₂ ∈ chooseL rs.r rem,
      rawMatLookup (prepQuadBlock qb) (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT)
          (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT) =
        rawMatLookup (prepQuadBlock qb) (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT)
          (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT) := by
    intro L₁ hL₁ L₂ hL₂
    obtain ⟨_, h1b⟩ := hbtGet_lt (hlt_dim L₁ hL₁)
    obtain ⟨_, h2b⟩ := hbtGet_lt (hlt_dim L₂ hL₂)
    have h12 := rawMatLookup_sound qb rs hqb h1b h2b
    have h21 := rawMatLookup_sound qb rs hqb h2b h1b
    have hs := qbMatInt_symm qb (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT)
      (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT)
    omega
  have hM_swap1 : ∀ (τ : Equiv.Perm (Fin rs.r))
      (η_A η_B : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ'}),
      quadBlockMat rs qb (codeOfEmb G (joinEmb Φ' ((τ.toEmbedding).trans η_A))) (codeOfEmb G (joinEmb Φ' η_B)) =
        quadBlockMat rs qb (codeOfEmb G (joinEmb Φ' η_A)) (codeOfEmb G (joinEmb Φ' η_B)) := by
    intro τ η_A η_B
    unfold quadBlockMat quadBlockVFun
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [hswap_idx Φ' τ η_A]
  have hM_swap2 : ∀ (τ : Equiv.Perm (Fin rs.r))
      (η_A η_B : Fin rs.r ↪ {x : Fin N // x ∉ Finset.univ.image Φ'}),
      quadBlockMat rs qb (codeOfEmb G (joinEmb Φ' η_A)) (codeOfEmb G (joinEmb Φ' ((τ.toEmbedding).trans η_B))) =
        quadBlockMat rs qb (codeOfEmb G (joinEmb Φ' η_A)) (codeOfEmb G (joinEmb Φ' η_B)) := by
    intro τ η_A η_B
    unfold quadBlockMat quadBlockVFun
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [hswap_idx Φ' τ η_B]
  have hcand_val : ∀ (L₁ L₂ : {A : List (FVert N) // A ∈ chooseL rs.r rem}),
      quadBlockMat rs qb
        (codeOfEmb G (joinEmb Φ' ((embOfChooseL rem hrem_nd L₁).trans eqvRem'.toEmbedding)))
        (codeOfEmb G (joinEmb Φ' ((embOfChooseL rem hrem_nd L₂).trans eqvRem'.toEmbedding))) =
      (((rawMatLookup (prepQuadBlock qb)
          (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁.1 rs.idxTree)) pfBT)
          (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂.1 rs.idxTree)) pfBT) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) /
        ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) := fun L₁ L₂ => by
    obtain ⟨hg1, hb1⟩ := hbtGet_lt (hlt_dim L₁.1 L₁.2)
    obtain ⟨hg2, hb2⟩ := hbtGet_lt (hlt_dim L₂.1 L₂.2)
    rw [← qbMatInt_cast rs qb _ _ hDv_pos hw_pos, (hcands_eq j L₁).1, (hcands_eq j L₂).1, ← hg1, ← hg2]
    congr 1
    exact congrArg (Int.cast : ℤ → ℚ) (rawMatLookup_sound qb rs hqb hb1 hb2).symm
  constructor
  · let eqvEmb2 : (Fin (rs.r + rs.r) ↪ {z : FVert N // z ∈ rem}) ≃
        (Fin (rs.r + rs.r) ↪ {x : Fin N // x ∉ Finset.univ.image Φ'}) :=
      { toFun := fun η => η.trans eqvRem'.toEmbedding
        invFun := fun η => η.trans eqvRem'.symm.toEmbedding
        left_inv := fun η => by apply Function.Embedding.ext; intro i; exact eqvRem'.left_inv (η i)
        right_inv := fun η => by apply Function.Embedding.ext; intro i; exact eqvRem'.right_inv (η i) }
    rw [← Fintype.sum_equiv eqvEmb2 _ _ (fun _ => rfl)]
    have hdp := sum_disj_pairs_eq_chooseL rs.r rem hrem_nd
      (fun η_A η_B => quadBlockMat rs qb
        (codeOfEmb G (joinEmb Φ' (η_A.trans eqvRem'.toEmbedding)))
        (codeOfEmb G (joinEmb Φ' (η_B.trans eqvRem'.toEmbedding))))
      (fun L₁ L₂ => (((rawMatLookup (prepQuadBlock qb)
          (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT)
          (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) /
        ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ))
      (fun L₁ L₂ _ => hcand_val L₁ L₂)
      (fun τ A B => by
        change quadBlockMat rs qb (codeOfEmb G (joinEmb Φ' ((τ.toEmbedding).trans (A.trans eqvRem'.toEmbedding)))) _ = _
        exact hM_swap1 τ _ _)
      (fun τ A B => by
        change quadBlockMat rs qb _ (codeOfEmb G (joinEmb Φ' ((τ.toEmbedding).trans (B.trans eqvRem'.toEmbedding)))) = _
        exact hM_swap2 τ _ _)
    change (∑ η : Fin (rs.r + rs.r) ↪ {z : FVert N // z ∈ rem},
        quadBlockMat rs qb
          (codeOfEmb G (joinEmb Φ' ((embTake rs.r (rs.r + rs.r) (by omega) η).trans eqvRem'.toEmbedding)))
          (codeOfEmb G (joinEmb Φ' ((embTailR rs.r η).trans eqvRem'.toEmbedding)))) = _
    rw [hdp]
    have hpull_div : ((chooseL rs.r rem).map (fun L₁ =>
        ((chooseL rs.r rem).map (fun L₂ =>
          if Disjoint L₁.toFinset L₂.toFinset then
            (((rawMatLookup (prepQuadBlock qb)
                (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT)
                (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) /
              ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ)
          else 0)).sum)).sum =
        ((chooseL rs.r rem).map (fun L₁ =>
          ((chooseL rs.r rem).map (fun L₂ =>
            if Disjoint L₁.toFinset L₂.toFinset then
              (((rawMatLookup (prepQuadBlock qb)
                  (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT)
                  (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT) : ℤ) - (cMult : ℤ) : ℤ) : ℚ)
            else 0)).sum)).sum / ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) := by
      rw [← list_map_div_sum]
      refine congrArg List.sum (List.map_congr_left fun L₁ _ => ?_)
      rw [← list_map_div_sum]
      refine congrArg List.sum (List.map_congr_left fun L₂ _ => ?_)
      split_ifs <;> simp
    rw [hpull_div, foldSymNat_sub_cast rem hrem_nd_idx hr_pos
      (fun A => btVal (extStepAux Φ₀ [] A rs.idxTree))
      (fun c₁ c₂ => rawMatLookup (prepQuadBlock qb) (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT))
      cMult hraw_symm]
    dsimp only [cands, cMult]
    push_cast
    ring
  · let eqvEmb3 : (Fin (rs.r + rs.r + 2) ↪ {z : FVert N // z ∈ rem}) ≃
        (Fin (rs.r + rs.r + 2) ↪ {x : Fin N // x ∉ Finset.univ.image Φ'}) :=
      { toFun := fun η => η.trans eqvRem'.toEmbedding
        invFun := fun η => η.trans eqvRem'.symm.toEmbedding
        left_inv := fun η => by apply Function.Embedding.ext; intro i; exact eqvRem'.left_inv (η i)
        right_inv := fun η => by apply Function.Embedding.ext; intro i; exact eqvRem'.right_inv (η i) }
    let w_cut : Fin N → Fin N → ℚ := fun x y =>
      if G.Adj x y then (1 + q_pat (patMask G Φ' x) * q_pat (patMask G Φ' y)) / 2 else 0
    have hw_symm : ∀ x y, w_cut y x = w_cut x y := fun x y => by
      dsimp only [w_cut]
      by_cases hxy : G.Adj x y
      · have hyx : G.Adj y x := hxy.symm
        simp only [hxy, hyx, ↓reduceIte]
        rw [mul_comm]
      · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
        simp only [hxy, hyx, ↓reduceIte]
    let w_cand : ℕ × ℕ → ℕ × ℕ → ℕ := fun c₁ c₂ =>
      sumCutMaskDisj qTree Dq Φ_e (c₁.2 ||| c₂.2) (remCutEdgeVerts rem)
    have hwc_symm : ∀ L₁ ∈ chooseL rs.r rem, ∀ L₂ ∈ chooseL rs.r rem,
        w_cand (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁)
            (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂) =
          w_cand (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂)
            (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁) := by
      intro L₁ _ L₂ _
      dsimp only [w_cand]
      simp only [Nat.or_comm (vertMask L₁) (vertMask L₂)]
    rw [← Fintype.sum_equiv eqvEmb3 _ _ (fun _ => rfl)]
    have hdt := sum_disj_triples_eq_chooseL rs.r rem hrem_nd
      (fun η_A η_B => quadBlockMat rs qb
        (codeOfEmb G (joinEmb Φ' (η_A.trans eqvRem'.toEmbedding)))
        (codeOfEmb G (joinEmb Φ' (η_B.trans eqvRem'.toEmbedding))))
      (fun η_P => w_cut (η_P 0).1.idx (η_P 1).1.idx)
      (fun L₁ L₂ => (((rawMatLookup (prepQuadBlock qb)
          (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT)
          (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) /
        ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ))
      (fun P => match P with | [u, v] => (fvCutWeight qTree Dq Φ_e u v : ℚ) / (2 * (Dq : ℚ) ^ 2) | _ => 0)
      (fun L₁ L₂ _ => hcand_val L₁ L₂)
      (fun P => by
        have hlenP : P.1.length = 2 := mem_chooseL_length P.2
        rcases hP_eq : P.1 with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> simp [hP_eq] at hlenP
        have hu_mem : u ∈ verts := hrem_sub u (mem_chooseL_subset P.2 (by simp [hP_eq]))
        have hv_mem : v ∈ verts := hrem_sub v (mem_chooseL_subset P.2 (by simp [hP_eq]))
        have hcast := fvCutWeight_eq_qTreePatFn G verts hverts_adj qTree Dq hDq hqb_q
          Φ_e hΦ_e_len hΦ_e_sub Φ' hΦ_e_idx hu_mem hv_mem
        simpa [w_cut, embOfChooseL, embOfList_apply, hP_eq, q_pat] using hcast.symm)
      (fun τ A B => by
        change quadBlockMat rs qb (codeOfEmb G (joinEmb Φ' ((τ.toEmbedding).trans (A.trans eqvRem'.toEmbedding)))) _ = _
        exact hM_swap1 τ _ _)
      (fun τ A B => by
        change quadBlockMat rs qb _ (codeOfEmb G (joinEmb Φ' ((τ.toEmbedding).trans (B.trans eqvRem'.toEmbedding)))) = _
        exact hM_swap2 τ _ _)
      (fun τ P => by
        have h01 : τ 0 = 0 ∧ τ 1 = 1 ∨ τ 0 = 1 ∧ τ 1 = 0 := by
          have hlt0 := (τ 0).isLt
          have hlt1 := (τ 1).isLt
          by_cases h0 : (τ 0).1 = 0 <;> by_cases h1 : (τ 1).1 = 0
          · exact absurd (τ.injective (a₁ := 0) (a₂ := 1) (Fin.ext (by omega))) (by decide)
          · exact Or.inl ⟨Fin.ext h0, Fin.ext (by omega)⟩
          · exact Or.inr ⟨Fin.ext (by omega), Fin.ext h1⟩
          · exact absurd (τ.injective (a₁ := 0) (a₂ := 1) (Fin.ext (by omega))) (by decide)
        rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h0, h1]
        · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h0, h1]
          exact hw_symm _ _)
    change (∑ η : Fin (rs.r + rs.r + 2) ↪ {z : FVert N // z ∈ rem},
        quadBlockMat rs qb
          (codeOfEmb G (joinEmb Φ' ((embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)).trans eqvRem'.toEmbedding)))
          (codeOfEmb G (joinEmb Φ' ((embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)).trans eqvRem'.toEmbedding))) *
        w_cut (embTail2OfTriple rs.r η 0).1.idx (embTail2OfTriple rs.r η 1).1.idx) = _
    rw [hdt]
    have hinner_sum : (chooseL rs.r rem).map (fun L₁ =>
        ((chooseL rs.r rem).map (fun L₂ =>
          if Disjoint L₁.toFinset L₂.toFinset then
            ((((rawMatLookup (prepQuadBlock qb)
                (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT)
                (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) /
              ((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ)) *
            ((chooseL 2 rem).map (fun P =>
              if Disjoint P.toFinset (L₁.toFinset ∪ L₂.toFinset) then
                match P with | [u, v] => (fvCutWeight qTree Dq Φ_e u v : ℚ) / (2 * (Dq : ℚ) ^ 2) | _ => 0
              else 0)).sum
          else 0)).sum) =
        (chooseL rs.r rem).map (fun L₁ =>
          ((chooseL rs.r rem).map (fun L₂ =>
            (if Disjoint L₁.toFinset L₂.toFinset then
              (((rawMatLookup (prepQuadBlock qb)
                  (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT)
                  (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) *
              (w_cand (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁)
                (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂) : ℚ)
            else 0) / (((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) * (2 * (Dq : ℚ) ^ 2)))).sum) := by
      refine List.map_congr_left fun L₁ hL₁ => congrArg List.sum (List.map_congr_left fun L₂ hL₂ => ?_)
      by_cases hd : Disjoint L₁.toFinset L₂.toFinset
      · simp only [hd, ↓reduceIte]
        have hP_eq : ((chooseL 2 rem).map (fun P =>
            if Disjoint P.toFinset (L₁.toFinset ∪ L₂.toFinset) then
              match P with | [u, v] => (fvCutWeight qTree Dq Φ_e u v : ℚ) / (2 * (Dq : ℚ) ^ 2) | _ => 0
            else 0)).sum =
            (w_cand (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁)
              (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂) : ℚ) / (2 * (Dq : ℚ) ^ 2) := by
          dsimp only [w_cand]
          rw [sumCutMaskDisj_eq_sum, list_nat_sum_map_cast, ← list_map_div_sum]
          congr 1
          refine List.map_congr_left fun P hP => ?_
          have hiff := all_disj_vertMask_or_iff hrem_nd_idx hL₁ hL₂ hP
          by_cases hall : P.all (fun z => ((vertMask L₁ ||| vertMask L₂) &&& (1 <<< z.idx.1)) == 0) = true
          · have hdp' := hiff.mp hall
            simp only [hall, hdp', ↓reduceIte]
            rcases P with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩ <;> simp
          · have hdp' : ¬ Disjoint P.toFinset (L₁.toFinset ∪ L₂.toFinset) := fun h => hall (hiff.mpr h)
            simp only [hall, hdp', Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
        rw [hP_eq]; ring
      · simp [hd]
    rw [hinner_sum]
    have hpull_div : ((chooseL rs.r rem).map (fun L₁ =>
        ((chooseL rs.r rem).map (fun L₂ =>
          (if Disjoint L₁.toFinset L₂.toFinset then
            (((rawMatLookup (prepQuadBlock qb)
                (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT)
                (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) *
            (w_cand (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁)
              (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂) : ℚ)
          else 0) / (((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) * (2 * (Dq : ℚ) ^ 2)))).sum)).sum =
        ((chooseL rs.r rem).map (fun L₁ =>
          ((chooseL rs.r rem).map (fun L₂ =>
            if Disjoint L₁.toFinset L₂.toFinset then
              (((rawMatLookup (prepQuadBlock qb)
                  (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₁ rs.idxTree)) pfBT)
                  (btGet rs.d_log (btVal (extStepAux Φ₀ [] L₂ rs.idxTree)) pfBT) : ℤ) - (cMult : ℤ) : ℤ) : ℚ) *
              (w_cand (btVal (extStepAux Φ₀ [] L₁ rs.idxTree), vertMask L₁)
                (btVal (extStepAux Φ₀ [] L₂ rs.idxTree), vertMask L₂) : ℚ)
            else 0)).sum)).sum / (((qb.Dv * qb.Dv * qb.wDen : ℕ) : ℚ) * (2 * (Dq : ℚ) ^ 2)) := by
      rw [← list_map_div_sum]
      refine congrArg List.sum (List.map_congr_left fun L₁ _ => ?_)
      exact list_map_div_sum (chooseL rs.r rem) _ _
    rw [hpull_div, foldSymNat_sub_mul_cast rem hrem_nd_idx hr_pos
      (fun A => btVal (extStepAux Φ₀ [] A rs.idxTree))
      (fun c₁ c₂ => rawMatLookup (prepQuadBlock qb) (btGet rs.d_log c₁.1 pfBT) (btGet rs.d_log c₂.1 pfBT))
      w_cand cMult hraw_symm hwc_symm]
    dsimp only [cands, cMult]
    have hDq_q : (0 : ℚ) < Dq := by exact_mod_cast hDq
    have hDv_q : (0 : ℚ) < qb.Dv := by exact_mod_cast hDv_pos
    have hw_q : (0 : ℚ) < qb.wDen := by exact_mod_cast hw_pos
    push_cast
    field_simp

open Classical in
private lemma evalPrepItem_sqCut (rc : RawCert) (h2 : 2 ≤ rc.N) (h16 : rc.N ≤ 16)
    (ht_pos : 0 < rc.t_den) (c : ℕ) (htf : (codeGraph rc.N c).CliqueFree 3)
    (rs : RootSpec) (blocks : List SqCutEntry)
    (hit : certItemStaticOk rc.N (.sqCut rs blocks) = true) (dflt : FVert rc.N) :
    let pc := prepCert rc
    let verts := fverts rc.N (mkCodeBT rc.N c)
    let nums := evalPrepItem pc verts (fvEdgeCount verts) dflt (prepItem (.sqCut rs blocks))
    let dens := certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den (.sqCut rs blocks)
    nums.length = dens.length ∧
    (List.zipWith (fun (z : ℤ) (d : ℕ) => (z : ℚ) / (d : ℚ)) nums dens).sum =
      evalCertItemQ rc (.sqCut rs blocks) (codeGraph rc.N c) := by
  dsimp only
  simp only [certItemStaticOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hit
  rcases hit with ⟨⟨hkrN, hrs⟩, hblks⟩
  have hrs_raw := hrs
  simp only [rootSpecStaticOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrs_raw
  rcases hrs_raw with ⟨⟨⟨⟨⟨⟨⟨hr_pos, hcσ_lt⟩, heb⟩, _⟩, hmeta⟩, _⟩, hautValid⟩, _⟩
  have hk16 : rs.k ≤ 16 := by omega
  obtain ⟨hσ_edges, hσ_degs, hσ_degs_sorted, hσ_sig6⟩ := checkCodeMeta_sound hk16 hmeta
  set verts := fverts rc.N (mkCodeBT rc.N c)
  set G := codeGraph rc.N c
  have hverts_nd_idx : (verts.map FVert.idx).Nodup := fverts_idx_nodup rc.N _
  have hverts_idx : ∀ i : Fin rc.N, i ∈ verts.map FVert.idx := fun i => by
    rw [fverts_idx_eq]; exact List.mem_finRange i
  have hverts_adj : ∀ u ∈ verts, ∀ v ∈ verts, fvAdj u v = decide (G.Adj u.idx v.idx) :=
    fverts_codeGraph_adj h16
  obtain ⟨e_aut, he_aut, hroot_props⟩ := quad_root_cands_props h16 rs hrs (by omega) htf
  dsimp only [prepCert, evalPrepItem, prepItem, certItemDens, evalCertItemQ]
  refine ⟨by simp, ?_⟩
  simp only [List.map_map, Function.comp_def]
  rw [list_zipWith_map_map]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  obtain ⟨⟨⟨⟨hdim, hDq⟩, hqb_q⟩, hqinv_or_fold⟩, hqb⟩ := hblks b hb
  simp only [beq_iff_eq] at hdim
  have hqb_raw := hqb
  simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hqb_raw
  have hDv_pos : 0 < b.qb.Dv := hqb_raw.1.1.1
  have hw_pos : 0 < b.qb.wDen := hqb_raw.1.1.2
  set L := rc.N - (rs.k + 2 * rs.r)
  have hL2 : 2 ≤ L := by omega
  have hdf2_pos : 0 < rc.N.descFactorial (rs.k + 2 * rs.r + 2) :=
    Nat.descFactorial_pos.mpr (by omega)
  have hdf0_pos : 0 < rc.N.descFactorial (rs.k + 2 * rs.r) :=
    Nat.descFactorial_pos.mpr (by omega)
  have hdesc_rel : rc.N.descFactorial (rs.k + 2 * rs.r + 2) =
      rc.N.descFactorial (rs.k + 2 * rs.r) * (L * (L - 1)) :=
    descFactorial_two_mul_step rc.N (rs.k + 2 * rs.r) hkrN
  set rootData := (chooseL rs.k verts).filterMap fun R =>
    (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).map fun Φ₀ =>
      let rem := remVerts Φ₀ verts
      (Φ₀, evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem, remCutEdgeVerts rem)
  have hrootData_eq : rootData = ((chooseL rs.k verts).filterMap
      (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)).map
      (fun Φ₀ => (Φ₀, evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts), remCutEdgeVerts (remVerts Φ₀ verts))) :=
    list_filterMap_option_map (chooseL rs.k verts)
      (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)
      (fun Φ₀ => (Φ₀, evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts), remCutEdgeVerts (remVerts Φ₀ verts)))
  have hdf2_eq : rc.N.descFactorial (rs.k + rs.r + rs.r + 2) =
      rc.N.descFactorial (rs.k + rs.r + rs.r) * (L * (L - 1)) := by
    rw [show rs.k + rs.r + rs.r + 2 = rs.k + 2 * rs.r + 2 by omega,
        show rs.k + rs.r + rs.r = rs.k + 2 * rs.r by omega]
    exact hdesc_rel
  have hdf0_q : (0 : ℚ) < (rc.N.descFactorial (rs.k + rs.r + rs.r) : ℚ) := by
    exact_mod_cast show 0 < rc.N.descFactorial (rs.k + rs.r + rs.r) by
      rw [show rs.k + rs.r + rs.r = rs.k + 2 * rs.r by omega]; exact hdf0_pos
  have hL_q : (0 : ℚ) < L := by exact_mod_cast show 0 < L by omega
  have hLm1_q : (0 : ℚ) < ((L - 1 : ℕ) : ℚ) := by exact_mod_cast show 0 < L - 1 by omega
  have hDv_q : (0 : ℚ) < b.qb.Dv := by exact_mod_cast hDv_pos
  have hw_q : (0 : ℚ) < b.qb.wDen := by exact_mod_cast hw_pos
  have hDq_q : (0 : ℚ) < b.Dq := by exact_mod_cast hDq
  have ht_q : (0 : ℚ) < rc.t_den := by exact_mod_cast ht_pos
  have hlhs_rd : ((chooseL (prepRootSpec rs).k verts).filterMap fun R =>
      (findRootWitness (prepRootSpec rs).k (codeAdj (prepRootSpec rs).cσ) (prepRootSpec rs).σ_edges
        (prepRootSpec rs).σ_degs (prepRootSpec rs).σ_degs_sorted (prepRootSpec rs).σ_sig6 R).map fun Φ₀ =>
        (Φ₀, evalRootQuadCands (prepRootSpec rs).r (prepRootSpec rs).dim (prepRootSpec rs).idxTree Φ₀ (remVerts Φ₀ verts),
          remCutEdgeVerts (remVerts Φ₀ verts))) = rootData := rfl
  have hL_def : rc.N - ((prepRootSpec rs).k + 2 * (prepRootSpec rs).r) = L := rfl
  have hr_def : (prepRootSpec rs).r = rs.r := rfl
  cases hqInv : b.qInv
  · have hfold : b.qb.foldAut = false := by
      simpa [hqInv] using hqinv_or_fold
    simp only [Bool.false_eq_true, ↓reduceIte]
    set sums := evalSqCutSums (prepRootSpec rs) false b.Dq b.qTree (prepQuadBlock b.qb) dflt rootData
    set cMult := (prepQuadBlock b.qb).cRaw
    let F_M : List (FVert rc.N) → ℤ := fun Φ₀ =>
      let cands := evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)
      ((prepRootSpec rs).autPairs.map (fun p =>
        foldSymNat false abDisjCand (fun c₁ c₂ =>
          rawMatLookup (prepQuadBlock b.qb) (btGet rs.d_log c₁.1 p.2) (btGet rs.d_log c₂.1 p.2)) cands)).sum -
      ((cMult * ((prepRootSpec rs).autPairs.map (fun _ =>
        foldSymNat false abDisjCand (fun _ _ => 1) cands)).sum : ℕ) : ℤ)
    let F_MW : List (FVert rc.N) → ℤ := fun Φ₀ =>
      let rem := remVerts Φ₀ verts
      let cands := evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem
      ((prepRootSpec rs).autPairs.map (fun p =>
        let Φ_e := lookupVerts Φ₀ p.1 dflt
        foldSymNat false abDisjCand (fun c₁ c₂ =>
          rawMatLookup (prepQuadBlock b.qb) (btGet rs.d_log c₁.1 p.2) (btGet rs.d_log c₂.1 p.2) *
            sumCutMaskDisj b.qTree b.Dq Φ_e (c₁.2 ||| c₂.2) (remCutEdgeVerts rem)) cands)).sum -
      ((cMult * ((prepRootSpec rs).autPairs.map (fun p =>
        let Φ_e := lookupVerts Φ₀ p.1 dflt
        foldSymNat false abDisjCand (fun c₁ c₂ =>
          sumCutMaskDisj b.qTree b.Dq Φ_e (c₁.2 ||| c₂.2) (remCutEdgeVerts rem)) cands)).sum : ℕ) : ℤ)
    have hdlog_def : (prepRootSpec rs).d_log = rs.d_log := rfl
    have hdM_eq : ((sums.1 : ℤ) - ((cMult * sums.2.1 : ℕ) : ℤ)) =
        (((chooseL rs.k verts).filterMap
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)).map F_M).sum := by
      dsimp only [sums]
      rw [evalSqCutSums_false_eq, hrootData_eq]
      simp only [List.map_map, Function.comp_def, hdlog_def]
      rw [list_mul_sum_nat, list_nat_sum_map_int_cast, list_nat_sum_map_int_cast, list_sub_sum_eq]
    have hdMW_eq : ((sums.2.2.1 : ℤ) - ((cMult * sums.2.2.2 : ℕ) : ℤ)) =
        (((chooseL rs.k verts).filterMap
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)).map F_MW).sum := by
      dsimp only [sums]
      rw [evalSqCutSums_false_eq, hrootData_eq]
      simp only [List.map_map, Function.comp_def, hdlog_def]
      rw [list_mul_sum_nat, list_nat_sum_map_int_cast, list_nat_sum_map_int_cast, list_sub_sum_eq]
    have hper_root_M := sum_root_emb_eq_chooseL_auts G verts hverts_nd_idx hverts_idx hverts_adj
      (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6
      (fun _ _ _ _ => rfl) hσ_edges hσ_degs_sorted hσ_degs hσ_sig6
      (fun Φ => ∑ η : Fin (rs.r + rs.r) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
        quadBlockMat rs b.qb
          (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) η)))
          (codeOfEmb G (joinEmb Φ (embTailR rs.r η))))
      (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_M Φ₀ : ℚ))
      (fun R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso => by
        obtain ⟨_, hlt_dim, hcand_map, hcands_eq, hswap_idx⟩ :=
          hroot_props R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso
        rw [linCut_aut_bij e_aut]
        have hj_eq : ∀ j : Fin rs.autSteps.length,
            (∑ η : Fin (rs.r + rs.r) ↪ {x : Fin rc.N // x ∉ Finset.univ.image ((e_aut j).toEquiv.toEmbedding.trans Φ)},
              quadBlockMat rs b.qb
                (codeOfEmb G (joinEmb ((e_aut j).toEquiv.toEmbedding.trans Φ) (embTake rs.r (rs.r + rs.r) (by omega) η)))
                (codeOfEmb G (joinEmb ((e_aut j).toEquiv.toEmbedding.trans Φ) (embTailR rs.r η)))) =
            (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) *
              (((foldSymNat false abDisjCand (fun c₁ c₂ =>
                  rawMatLookup (prepQuadBlock b.qb)
                    (btGet rs.d_log c₁.1 (btOfList rs.dim rs.d_log (rs.autSteps[j.1]).2.1))
                    (btGet rs.d_log c₂.1 (btOfList rs.dim rs.d_log (rs.autSteps[j.1]).2.1)))
                  (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)) : ℤ) -
                ((cMult * foldSymNat false abDisjCand (fun _ _ => 1)
                  (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)) : ℕ) : ℤ)) : ℚ) := fun j => by
          have hqr := (quad_triple_sum_for_root_raw h16 rs b.qb hrs hdim hqb hfold hkrN htf e_aut he_aut
            R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso hcands_eq hlt_dim hswap_idx dflt b.Dq hDq b.qTree hqb_q j).1
          rw [hcand_map]
          exact hqr
        simp_rw [hj_eq, ← Finset.mul_sum]
        congr 1
        dsimp only [F_M, prepRootSpec]
        push_cast
        simp only [List.map_map, Function.comp_def, Int.cast_natCast]
        rw [fin_list_sum_gen rs.autSteps (fun st =>
          ((foldSymNat false abDisjCand (fun c₁ c₂ =>
              rawMatLookup (prepQuadBlock b.qb)
                (btGet rs.d_log c₁.1 (btOfList rs.dim rs.d_log st.2.1))
                (btGet rs.d_log c₂.1 (btOfList rs.dim rs.d_log st.2.1)))
              (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)) : ℚ) -
            (cMult : ℚ) * (foldSymNat false abDisjCand (fun _ _ => 1)
              (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)) : ℚ)))]
        clear hj_eq hlt_dim hcands_eq hswap_idx hroot_props hdM_eq
        induction rs.autSteps with
        | nil => simp
        | cons st sts ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring)
    have hper_root_MW := sum_root_emb_eq_chooseL_auts G verts hverts_nd_idx hverts_idx hverts_adj
      (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6
      (fun _ _ _ _ => rfl) hσ_edges hσ_degs_sorted hσ_degs hσ_sig6
      (fun Φ => ∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
        quadBlockMat rs b.qb
          (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
          (codeOfEmb G (joinEmb Φ (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
        (if G.Adj ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1) then
          (1 + qTreePatFn rs.k b.Dq b.qTree (patMask G Φ ((embTail2OfTriple rs.r η 0).1)) *
               qTreePatFn rs.k b.Dq b.qTree (patMask G Φ ((embTail2OfTriple rs.r η 1).1))) / 2
         else 0))
      (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) * (F_MW Φ₀ : ℚ))
      (fun R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso => by
        obtain ⟨_, hlt_dim, hcand_map, hcands_eq, hswap_idx⟩ :=
          hroot_props R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso
        rw [linCut_aut_bij e_aut]
        have hj_eq : ∀ j : Fin rs.autSteps.length,
            (∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image ((e_aut j).toEquiv.toEmbedding.trans Φ)},
              quadBlockMat rs b.qb
                (codeOfEmb G (joinEmb ((e_aut j).toEquiv.toEmbedding.trans Φ)
                  (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
                (codeOfEmb G (joinEmb ((e_aut j).toEquiv.toEmbedding.trans Φ)
                  (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
              (if G.Adj ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1) then
                (1 + qTreePatFn rs.k b.Dq b.qTree (patMask G ((e_aut j).toEquiv.toEmbedding.trans Φ) ((embTail2OfTriple rs.r η 0).1)) *
                     qTreePatFn rs.k b.Dq b.qTree (patMask G ((e_aut j).toEquiv.toEmbedding.trans Φ) ((embTail2OfTriple rs.r η 1).1))) / 2
               else 0)) =
            (((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) *
              (((foldSymNat false abDisjCand (fun c₁ c₂ =>
                  rawMatLookup (prepQuadBlock b.qb)
                    (btGet rs.d_log c₁.1 (btOfList rs.dim rs.d_log (rs.autSteps[j.1]).2.1))
                    (btGet rs.d_log c₂.1 (btOfList rs.dim rs.d_log (rs.autSteps[j.1]).2.1)) *
                    sumCutMaskDisj b.qTree b.Dq (lookupVerts Φ₀ (rs.autSteps[j.1]).1 dflt) (c₁.2 ||| c₂.2)
                      (remCutEdgeVerts (remVerts Φ₀ verts)))
                  (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)) : ℤ) -
                ((cMult * foldSymNat false abDisjCand (fun c₁ c₂ =>
                    sumCutMaskDisj b.qTree b.Dq (lookupVerts Φ₀ (rs.autSteps[j.1]).1 dflt) (c₁.2 ||| c₂.2)
                      (remCutEdgeVerts (remVerts Φ₀ verts)))
                  (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)) : ℕ) : ℤ)) : ℚ) := fun j => by
          have hqr := (quad_triple_sum_for_root_raw h16 rs b.qb hrs hdim hqb hfold hkrN htf e_aut he_aut
            R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso hcands_eq hlt_dim hswap_idx dflt b.Dq hDq b.qTree hqb_q j).2
          rw [hcand_map]
          exact hqr
        simp_rw [hj_eq, ← Finset.mul_sum]
        congr 1
        dsimp only [F_MW, prepRootSpec]
        push_cast
        simp only [List.map_map, Function.comp_def, Int.cast_natCast]
        rw [fin_list_sum_gen rs.autSteps (fun st =>
          ((foldSymNat false abDisjCand (fun c₁ c₂ =>
              rawMatLookup (prepQuadBlock b.qb)
                (btGet rs.d_log c₁.1 (btOfList rs.dim rs.d_log st.2.1))
                (btGet rs.d_log c₂.1 (btOfList rs.dim rs.d_log st.2.1)) *
                sumCutMaskDisj b.qTree b.Dq (lookupVerts Φ₀ st.1 dflt) (c₁.2 ||| c₂.2)
                  (remCutEdgeVerts (remVerts Φ₀ verts)))
              (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)) : ℚ) -
            (cMult : ℚ) * (foldSymNat false abDisjCand (fun c₁ c₂ =>
                sumCutMaskDisj b.qTree b.Dq (lookupVerts Φ₀ st.1 dflt) (c₁.2 ||| c₂.2)
                  (remCutEdgeVerts (remVerts Φ₀ verts)))
              (evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)) : ℚ)))]
        clear hj_eq hlt_dim hcands_eq hswap_idx hroot_props hper_root_M hdM_eq hdMW_eq
        induction rs.autSteps with
        | nil => simp
        | cons st sts ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring)
    have h_M_sum : (∑ Φ : Fin rs.k ↪ Fin rc.N, if G.comap Φ = codeGraph rs.k rs.cσ then
        ∑ η : Fin (rs.r + rs.r) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
          quadBlockMat rs b.qb
            (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) η)))
            (codeOfEmb G (joinEmb Φ (embTailR rs.r η)))
        else 0) =
        (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) *
          (((sums.1 : ℤ) - ((cMult * sums.2.1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [hper_root_M]
      trans ((chooseL rs.k verts).map (fun R =>
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).elim 0
            (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_M Φ₀ : ℚ)))).sum
      · exact congrArg List.sum (List.map_congr_left fun R _ => by
          cases findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R <;> rfl)
      · rw [← list_map_filterMap_elim_sum (chooseL rs.k verts)
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)
          (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_M Φ₀ : ℚ)),
          List.sum_map_mul_left, hdM_eq]
        congr 1
        clear hper_root_M hper_root_MW hdM_eq hdMW_eq
        induction (chooseL rs.k verts).filterMap
            (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6) with
        | nil => simp
        | cons x xs ih => simp [ih]
    have h_MW_sum : (∑ Φ : Fin rs.k ↪ Fin rc.N, if G.comap Φ = codeGraph rs.k rs.cσ then
        ∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
          quadBlockMat rs b.qb
            (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
            (codeOfEmb G (joinEmb Φ (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
          (if G.Adj ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1) then
            (1 + qTreePatFn rs.k b.Dq b.qTree (patMask G Φ ((embTail2OfTriple rs.r η 0).1)) *
                 qTreePatFn rs.k b.Dq b.qTree (patMask G Φ ((embTail2OfTriple rs.r η 1).1))) / 2
           else 0)
        else 0) =
        (((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) *
          (((sums.2.2.1 : ℤ) - ((cMult * sums.2.2.2 : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [hper_root_MW]
      trans ((chooseL rs.k verts).map (fun R =>
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).elim 0
            (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) * (F_MW Φ₀ : ℚ)))).sum
      · exact congrArg List.sum (List.map_congr_left fun R _ => by
          cases findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R <;> rfl)
      · rw [← list_map_filterMap_elim_sum (chooseL rs.k verts)
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)
          (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) * (F_MW Φ₀ : ℚ)),
          List.sum_map_mul_left, hdMW_eq]
        congr 1
        clear hper_root_M hper_root_MW hdM_eq hdMW_eq h_M_sum
        induction (chooseL rs.k verts).filterMap
            (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6) with
        | nil => simp
        | cons x xs ih => simp [ih]
    have h_eq_emb : evalSqCutMat rs.k rs.r (codeGraph rs.k rs.cσ) (quadBlockMat rs b.qb)
        (qTreePatFn rs.k b.Dq b.qTree) ((rc.t_num : ℚ) / rc.t_den) G =
        ((((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) *
            (((sums.2.2.1 : ℤ) - ((cMult * sums.2.2.2 : ℕ) : ℤ) : ℤ) : ℚ)) /
            (rc.N.descFactorial (rs.k + rs.r + rs.r + 2) : ℚ) -
          ((rc.t_num : ℚ) / rc.t_den) *
            ((((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) *
              (((sums.1 : ℤ) - ((cMult * sums.2.1 : ℕ) : ℤ) : ℤ) : ℚ)) /
              (rc.N.descFactorial (rs.k + rs.r + rs.r) : ℚ) := by
      unfold evalSqCutMat
      have h_sos := sos_embAvg_match (N := rc.N) (k := rs.k) (r := rs.r) (by omega) G (codeGraph rs.k rs.cσ)
        (quadBlockMat rs b.qb)
      unfold evalSosMat at h_sos
      rw [sq_triple_embAvg_match (N := rc.N) (k := rs.k) (r := rs.r) (by omega) G (codeGraph rs.k rs.cσ)
        (quadBlockMat rs b.qb) (fun Φ u v => if G.Adj u v then
          (1 + qTreePatFn rs.k b.Dq b.qTree (patMask G Φ u) * qTreePatFn rs.k b.Dq b.qTree (patMask G Φ v)) / 2 else 0),
        h_sos]
      rw [h_MW_sum, h_M_sum]
      ring
    have hsums_def : evalSqCutSums (prepRootSpec rs) false b.Dq b.qTree (prepQuadBlock b.qb) dflt rootData = sums := rfl
    rw [hlhs_rd, hL_def, hr_def, hsums_def, h_eq_emb, hdf2_eq, show rs.k + 2 * rs.r + 2 = rs.k + rs.r + rs.r + 2 by omega, hdf2_eq]
    push_cast
    field_simp
  · have hqinv : checkQGenInv rs.k b.qTree (rs.gens.map Prod.fst) = true := by
      simpa [hqInv] using hqinv_or_fold
    simp only [↓reduceIte]
    set sums := evalSqCutSums (prepRootSpec rs) true b.Dq b.qTree (prepQuadBlock b.qb) dflt rootData
    set cMult := (prepRootSpec rs).autPfBTs.length * (prepQuadBlock b.qb).cRaw
    let F_M : List (FVert rc.N) → ℤ := fun Φ₀ =>
      let cands := evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ (remVerts Φ₀ verts)
      (foldSymNat false abDisjCand (fun c₁ c₂ =>
        matLookup rs.d_log (prepQuadBlock b.qb) (prepRootSpec rs).autPfBTs c₁.1 c₂.1) cands : ℤ) -
      ((cMult * foldSymNat false abDisjCand (fun _ _ => 1) cands : ℕ) : ℤ)
    let F_MW : List (FVert rc.N) → ℤ := fun Φ₀ =>
      let rem := remVerts Φ₀ verts
      let cands := evalRootQuadCands rs.r rs.dim rs.idxTree Φ₀ rem
      (foldSymNat false abDisjCand (fun c₁ c₂ =>
        matLookup rs.d_log (prepQuadBlock b.qb) (prepRootSpec rs).autPfBTs c₁.1 c₂.1 *
          sumCutMaskDisj b.qTree b.Dq Φ₀ (c₁.2 ||| c₂.2) (remCutEdgeVerts rem)) cands : ℤ) -
      ((cMult * foldSymNat false abDisjCand (fun c₁ c₂ =>
        sumCutMaskDisj b.qTree b.Dq Φ₀ (c₁.2 ||| c₂.2) (remCutEdgeVerts rem)) cands : ℕ) : ℤ)
    have hdM_eq : ((sums.1 : ℤ) - ((cMult * sums.2.1 : ℕ) : ℤ)) =
        (((chooseL rs.k verts).filterMap
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)).map F_M).sum := by
      dsimp only [sums]
      rw [evalSqCutSums_true_eq _ _ _ _ _ (by simp [prepRootSpec]), hrootData_eq]
      simp only [List.map_map, Function.comp_def]
      rw [list_mul_sum_nat, list_nat_sum_map_int_cast, list_nat_sum_map_int_cast, list_sub_sum_eq]
      rfl
    have hdMW_eq : ((sums.2.2.1 : ℤ) - ((cMult * sums.2.2.2 : ℕ) : ℤ)) =
        (((chooseL rs.k verts).filterMap
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)).map F_MW).sum := by
      dsimp only [sums]
      rw [evalSqCutSums_true_eq _ _ _ _ _ (by simp [prepRootSpec]), hrootData_eq]
      simp only [List.map_map, Function.comp_def]
      rw [list_mul_sum_nat, list_nat_sum_map_int_cast, list_nat_sum_map_int_cast, list_sub_sum_eq]
      rfl
    have hper_root_M := sum_root_emb_eq_chooseL_auts G verts hverts_nd_idx hverts_idx hverts_adj
      (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6
      (fun _ _ _ _ => rfl) hσ_edges hσ_degs_sorted hσ_degs hσ_sig6
      (fun Φ => ∑ η : Fin (rs.r + rs.r) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
        quadBlockMat rs b.qb
          (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) η)))
          (codeOfEmb G (joinEmb Φ (embTailR rs.r η))))
      (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_M Φ₀ : ℚ))
      (fun R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso => by
        obtain ⟨_, hlt_dim, hcand_map, hcands_eq, hswap_idx⟩ :=
          hroot_props R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso
        have hqp := quad_pair_sum_for_root h16 rs b.qb hrs hdim hqb (by omega) htf e_aut he_aut
          R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso hcands_eq hlt_dim hswap_idx
        dsimp only at hqp
        rw [hqp]
        dsimp only [F_M, cMult]
        rw [hcand_map]
        simp only [Int.cast_sub, Int.cast_natCast])
    have hper_root_MW := sum_root_emb_eq_chooseL_auts G verts hverts_nd_idx hverts_idx hverts_adj
      (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6
      (fun _ _ _ _ => rfl) hσ_edges hσ_degs_sorted hσ_degs hσ_sig6
      (fun Φ => ∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
        quadBlockMat rs b.qb
          (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
          (codeOfEmb G (joinEmb Φ (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
        (if G.Adj ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1) then
          (1 + qTreePatFn rs.k b.Dq b.qTree (patMask G Φ ((embTail2OfTriple rs.r η 0).1)) *
               qTreePatFn rs.k b.Dq b.qTree (patMask G Φ ((embTail2OfTriple rs.r η 1).1))) / 2
         else 0))
      (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) * (F_MW Φ₀ : ℚ))
      (fun R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso => by
        obtain ⟨_, hlt_dim, hcand_map, hcands_eq, hswap_idx⟩ :=
          hroot_props R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso
        have hrem_sub : ∀ x ∈ remVerts Φ₀ verts, x ∈ verts := fun x hx =>
          (remVerts_sublist Φ₀ verts).subset hx
        have hΦ_sub : ∀ x ∈ Φ₀, x ∈ verts := fun x hx =>
          mem_chooseL_subset hR (hΦ_perm.mem_iff.mp hx)
        have hqt := quad_triple_sum_for_root_mat h16 rs b.qb hrs hdim hqb hkrN htf e_aut he_aut
          R hR Φ₀ hΦ_len hΦ_perm Φ hΦ_idx hΦ_iso hcands_eq hlt_dim hswap_idx
          (fun u v => fvCutWeight b.qTree b.Dq Φ₀ u v)
          (fun u hu v hv => by
            unfold fvCutWeight
            dsimp only
            have hcomm : fvAdj v u = fvAdj u v := by
              rw [hverts_adj v (hrem_sub v hv) u (hrem_sub u hu),
                  hverts_adj u (hrem_sub u hu) v (hrem_sub v hv)]
              exact decide_eq_decide.mpr ⟨fun h => h.symm, fun h => h.symm⟩
            rw [hcomm, Nat.mul_comm (btVal (foldStep (fun r => fvAdj v r) Φ₀ b.qTree)),
                Nat.add_comm (btVal (foldStep (fun r => fvAdj v r) Φ₀ b.qTree))])
          (2 * (b.Dq : ℚ) ^ 2) (by positivity)
          (fun Φ' u v => if G.Adj u v then
            (1 + qTreePatFn rs.k b.Dq b.qTree (patMask G Φ' u) *
                 qTreePatFn rs.k b.Dq b.qTree (patMask G Φ' v)) / 2
            else 0)
          (fun j u v hu hv => by
            have hu_mem : u ∈ verts := hrem_sub u hu
            have hv_mem : v ∈ verts := hrem_sub v hv
            have hcast := fvCutWeight_eq_qTreePatFn G verts hverts_adj b.qTree b.Dq hDq hqb_q
              Φ₀ hΦ_len hΦ_sub Φ hΦ_idx hu_mem hv_mem
            have hinv_u : qTreePatFn rs.k b.Dq b.qTree (patMask G ((e_aut j).toEquiv.toEmbedding.trans Φ) u.idx) =
                qTreePatFn rs.k b.Dq b.qTree (patMask G Φ u.idx) := by
              unfold qTreePatFn
              rw [if_pos (patMask_lt_two_pow G _ _), if_pos (patMask_lt_two_pow G _ _),
                checkQGenInv_autSteps_sound (fun _ _ _ _ => rfl) hσ_degs hautValid hqinv G Φ u.idx (e_aut j)]
            have hinv_v : qTreePatFn rs.k b.Dq b.qTree (patMask G ((e_aut j).toEquiv.toEmbedding.trans Φ) v.idx) =
                qTreePatFn rs.k b.Dq b.qTree (patMask G Φ v.idx) := by
              unfold qTreePatFn
              rw [if_pos (patMask_lt_two_pow G _ _), if_pos (patMask_lt_two_pow G _ _),
                checkQGenInv_autSteps_sound (fun _ _ _ _ => rfl) hσ_degs hautValid hqinv G Φ v.idx (e_aut j)]
            rw [hinv_u, hinv_v, ← hcast])
        dsimp only at hqt
        rw [hqt]
        dsimp only [F_MW, cMult]
        rw [hcand_map]
        dsimp only [verts]
        simp_rw [sumCutMaskDisj_eq_fvPairMaskSum]
        simp only [Nat.cast_mul, Int.cast_sub, Int.cast_natCast]
        field_simp)
    have h_M_sum : (∑ Φ : Fin rs.k ↪ Fin rc.N, if G.comap Φ = codeGraph rs.k rs.cσ then
        ∑ η : Fin (rs.r + rs.r) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
          quadBlockMat rs b.qb
            (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) η)))
            (codeOfEmb G (joinEmb Φ (embTailR rs.r η)))
        else 0) =
        (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) *
          (((sums.1 : ℤ) - ((cMult * sums.2.1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [hper_root_M]
      trans ((chooseL rs.k verts).map (fun R =>
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).elim 0
            (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_M Φ₀ : ℚ)))).sum
      · exact congrArg List.sum (List.map_congr_left fun R _ => by
          cases findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R <;> rfl)
      · rw [← list_map_filterMap_elim_sum (chooseL rs.k verts)
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)
          (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) * (F_M Φ₀ : ℚ)),
          List.sum_map_mul_left, hdM_eq]
        congr 1
        clear hper_root_M hper_root_MW hdM_eq hdMW_eq
        induction (chooseL rs.k verts).filterMap
            (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6) with
        | nil => simp
        | cons x xs ih => simp [ih]
    have h_MW_sum : (∑ Φ : Fin rs.k ↪ Fin rc.N, if G.comap Φ = codeGraph rs.k rs.cσ then
        ∑ η : Fin (rs.r + rs.r + 2) ↪ {x : Fin rc.N // x ∉ Finset.univ.image Φ},
          quadBlockMat rs b.qb
            (codeOfEmb G (joinEmb Φ (embTake rs.r (rs.r + rs.r) (by omega) (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η))))
            (codeOfEmb G (joinEmb Φ (embTailR rs.r (embTake (rs.r + rs.r) (rs.r + rs.r + 2) (by omega) η)))) *
          (if G.Adj ((embTail2OfTriple rs.r η 0).1) ((embTail2OfTriple rs.r η 1).1) then
            (1 + qTreePatFn rs.k b.Dq b.qTree (patMask G Φ ((embTail2OfTriple rs.r η 0).1)) *
                 qTreePatFn rs.k b.Dq b.qTree (patMask G Φ ((embTail2OfTriple rs.r η 1).1))) / 2
           else 0)
        else 0) =
        (((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) *
          (((sums.2.2.1 : ℤ) - ((cMult * sums.2.2.2 : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [hper_root_MW]
      trans ((chooseL rs.k verts).map (fun R =>
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R).elim 0
            (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) * (F_MW Φ₀ : ℚ)))).sum
      · exact congrArg List.sum (List.map_congr_left fun R _ => by
          cases findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6 R <;> rfl)
      · rw [← list_map_filterMap_elim_sum (chooseL rs.k verts)
          (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6)
          (fun Φ₀ => (((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) * (F_MW Φ₀ : ℚ)),
          List.sum_map_mul_left, hdMW_eq]
        congr 1
        clear hper_root_M hper_root_MW hdM_eq hdMW_eq h_M_sum
        induction (chooseL rs.k verts).filterMap
            (findRootWitness rs.k (codeAdj rs.cσ) rs.σ_edges rs.σ_degs rs.σ_degs_sorted rs.σ_sig6) with
        | nil => simp
        | cons x xs ih => simp [ih]
    have h_eq_emb : evalSqCutMat rs.k rs.r (codeGraph rs.k rs.cσ) (quadBlockMat rs b.qb)
        (qTreePatFn rs.k b.Dq b.qTree) ((rc.t_num : ℚ) / rc.t_den) G =
        ((((rs.r.factorial ^ 2 : ℕ) : ℚ) / (((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ) * ((b.Dq : ℚ) ^ 2))) *
            (((sums.2.2.1 : ℤ) - ((cMult * sums.2.2.2 : ℕ) : ℤ) : ℤ) : ℚ)) /
            (rc.N.descFactorial (rs.k + rs.r + rs.r + 2) : ℚ) -
          ((rc.t_num : ℚ) / rc.t_den) *
            ((((rs.r.factorial ^ 2 : ℕ) : ℚ) / ((b.qb.Dv * b.qb.Dv * b.qb.wDen : ℕ) : ℚ)) *
              (((sums.1 : ℤ) - ((cMult * sums.2.1 : ℕ) : ℤ) : ℤ) : ℚ)) /
              (rc.N.descFactorial (rs.k + rs.r + rs.r) : ℚ) := by
      unfold evalSqCutMat
      have h_sos := sos_embAvg_match (N := rc.N) (k := rs.k) (r := rs.r) (by omega) G (codeGraph rs.k rs.cσ)
        (quadBlockMat rs b.qb)
      unfold evalSosMat at h_sos
      rw [sq_triple_embAvg_match (N := rc.N) (k := rs.k) (r := rs.r) (by omega) G (codeGraph rs.k rs.cσ)
        (quadBlockMat rs b.qb) (fun Φ u v => if G.Adj u v then
          (1 + qTreePatFn rs.k b.Dq b.qTree (patMask G Φ u) * qTreePatFn rs.k b.Dq b.qTree (patMask G Φ v)) / 2 else 0),
        h_sos]
      rw [h_MW_sum, h_M_sum]
      ring
    have hsums_def : evalSqCutSums (prepRootSpec rs) true b.Dq b.qTree (prepQuadBlock b.qb) dflt rootData = sums := rfl
    rw [hlhs_rd, hL_def, hr_def, hsums_def, h_eq_emb, hdf2_eq, show rs.k + 2 * rs.r + 2 = rs.k + rs.r + rs.r + 2 by omega, hdf2_eq]
    push_cast
    field_simp

open Classical in
private lemma evalPrepItem_eq_evalCertItemQ (rc : RawCert) (h2 : 2 ≤ rc.N) (h16 : rc.N ≤ 16)
    (hlo_pos : 0 < rc.rho_lo_den) (hhi_pos : 0 < rc.rho_hi_den) (ht_pos : 0 < rc.t_den)
    (c : ℕ) (htf : (codeGraph rc.N c).CliqueFree 3)
    (it : CertItem) (hit : certItemStaticOk rc.N it = true) (dflt : FVert rc.N) :
    let pc := prepCert rc
    let verts := fverts rc.N (mkCodeBT rc.N c)
    let nums := evalPrepItem pc verts (fvEdgeCount verts) dflt (prepItem it)
    let dens := certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den it
    nums.length = dens.length ∧
    (List.zipWith (fun (z : ℤ) (d : ℕ) => (z : ℚ) / (d : ℚ)) nums dens).sum =
      evalCertItemQ rc it (codeGraph rc.N c) := by
  cases it with
  | linEdgeZero isLo wNum wDen =>
    simp only [certItemStaticOk, decide_eq_true_eq] at hit
    exact evalPrepItem_linEdgeZero rc h2 h16 hlo_pos hhi_pos c isLo wNum wDen hit dflt
  | linEdgePair m dLo dHi tree =>
    simp only [certItemStaticOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
    exact evalPrepItem_linEdgePair rc h2 h16 hlo_pos hhi_pos c m dLo dHi hit.1.1 hit.1.2 hit.2 tree dflt
  | linCut g =>
    simp only [certItemStaticOk] at hit
    exact evalPrepItem_linCut rc h2 h16 ht_pos c g hit dflt
  | sos rs qb =>
    exact evalPrepItem_sos rc h2 h16 c htf rs qb hit dflt
  | sqEdge rs blocks =>
    exact evalPrepItem_sqEdge rc h2 h16 hlo_pos hhi_pos c htf rs blocks hit dflt
  | sqCut rs blocks =>
    exact evalPrepItem_sqCut rc h2 h16 ht_pos c htf rs blocks hit dflt

private lemma certItemDens_pos (rc : RawCert) (h2 : 2 ≤ rc.N)
    (hlo_pos : 0 < rc.rho_lo_den) (hhi_pos : 0 < rc.rho_hi_den) (ht_pos : 0 < rc.t_den)
    (it : CertItem) (hit : certItemStaticOk rc.N it = true) :
    ∀ d ∈ certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den it, 0 < d := by
  cases it with
  | linEdgeZero isLo wNum wDen =>
    simp only [certItemStaticOk, decide_eq_true_eq] at hit
    simp only [certItemDens, List.mem_singleton]
    rintro d rfl
    have hρ : 0 < (if isLo then rc.rho_lo_den else rc.rho_hi_den) := by
      cases isLo <;> simpa using ‹_›
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hit hρ) (by omega)) (by omega)
  | linEdgePair m dLo dHi tree =>
    simp only [certItemStaticOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
    simp only [certItemDens, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl)
    · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hit.1.2 hlo_pos) (by omega)) (by omega)
    · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hit.2 hhi_pos) (by omega)) (by omega)
  | linCut g =>
    simp only [certItemStaticOk, linCutStaticOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hit
    simp only [certItemDens, List.mem_flatMap, List.mem_map]
    rintro d ⟨sg, hsg, qi, hqi, rfl⟩
    have hqi_ok := (hit.2 sg hsg).2 qi hqi
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hqi_ok.1.1) hqi_ok.1.1) ht_pos) hqi_ok.1.2
  | sos rs qb =>
    simp only [certItemStaticOk, quadBlockStaticOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
    rcases hit with ⟨⟨⟨hkrN, _⟩, _⟩, ⟨⟨⟨hDv, hw⟩, _⟩, _⟩⟩
    simp only [certItemDens, List.mem_singleton]
    rintro d rfl
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.descFactorial_pos.mpr hkrN) hDv) hDv) hw
  | sqEdge rs blocks =>
    simp only [certItemStaticOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hit
    simp only [certItemDens, List.mem_map]
    rintro d ⟨b, hb, rfl⟩
    have hqb := (hit.2 b hb).2
    simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hqb
    have hρ : 0 < (if b.isLo then rc.rho_lo_den else rc.rho_hi_den) := by
      cases b.isLo <;> simpa using ‹_›
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.descFactorial_pos.mpr hit.1.1) hρ) hqb.1.1.1) hqb.1.1.1) hqb.1.1.2
  | sqCut rs blocks =>
    simp only [certItemStaticOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hit
    simp only [certItemDens, List.mem_map]
    rintro d ⟨b, hb, rfl⟩
    have hbk := hit.2 b hb
    simp only [quadBlockStaticOk, Bool.and_eq_true, decide_eq_true_eq] at hbk
    rcases hbk with ⟨⟨⟨⟨_, hDq⟩, _⟩, _⟩, ⟨⟨⟨hDv, hw⟩, _⟩, _⟩⟩
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.descFactorial_pos.mpr hit.1.1) hDq) hDq) ht_pos) hDv) hDv) hw

open Classical in
private lemma evalGraphInt_eq_evalCertQ (rc : RawCert) (hstatic : certStaticOk rc = true)
    (c : ℕ) (htf : (codeGraph rc.N c).CliqueFree 3) :
    ((evalGraphInt (prepCert rc) c : ℤ) : ℚ) / (certCommonDen rc : ℚ) =
      evalCertQ rc (codeGraph rc.N c) := by
  have hs := hstatic
  simp only [certStaticOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨h2, h16⟩, hlo_pos⟩, _⟩, hhi_pos⟩, _⟩, ht_pos⟩, _⟩, hitems⟩
  have hverts_len : (fverts rc.N (mkCodeBT rc.N c)).length = rc.N := fverts_length rc.N _
  unfold evalGraphInt
  dsimp only [prepCert]
  cases hverts : fverts rc.N (mkCodeBT rc.N c) with
  | nil => simp [hverts] at hverts_len; omega
  | cons dflt rest =>
    have hdens_pos : ∀ d ∈ rc.items.flatMap (certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den), 0 < d := by
      intro d hd
      rw [List.mem_flatMap] at hd
      rcases hd with ⟨it, hit_mem, hd_mem⟩
      exact certItemDens_pos rc h2 hlo_pos hhi_pos ht_pos it (hitems it hit_mem) d hd_mem
    have hD_pos : 0 < certCommonDen rc :=
      foldl_lcm_pos _ 1 zero_lt_one hdens_pos
    have hD_dvd : ∀ d ∈ rc.items.flatMap (certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den),
        d ∣ certCommonDen rc := fun d hd => foldl_lcm_dvd_mem _ 1 hd
    have hitem_eq : ∀ it ∈ rc.items,
        (evalPrepItem (prepCert rc) (dflt :: rest) (fvEdgeCount (dflt :: rest)) dflt (prepItem it)).length =
          (certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den it).length ∧
        (List.zipWith (fun (z : ℤ) (d : ℕ) => (z : ℚ) / (d : ℚ))
          (evalPrepItem (prepCert rc) (dflt :: rest) (fvEdgeCount (dflt :: rest)) dflt (prepItem it))
          (certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den it)).sum =
          evalCertItemQ rc it (codeGraph rc.N c) := fun it hit_mem => by
      have h := evalPrepItem_eq_evalCertItemQ rc h2 h16 hlo_pos hhi_pos ht_pos c htf it (hitems it hit_mem) dflt
      dsimp only at h
      rw [hverts] at h
      exact h
    have hlen_tot : (rc.items.flatMap (fun it =>
        evalPrepItem (prepCert rc) (dflt :: rest) (fvEdgeCount (dflt :: rest)) dflt (prepItem it))).length =
        (rc.items.flatMap (certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den)).length := by
      simp only [List.length_flatMap]
      congr 1
      exact List.map_congr_left fun it hit_mem => (hitem_eq it hit_mem).1
    have hzip := zipWith_mul_div_sum
      (rc.items.flatMap (fun it =>
        evalPrepItem (prepCert rc) (dflt :: rest) (fvEdgeCount (dflt :: rest)) dflt (prepItem it)))
      (rc.items.flatMap (certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den))
      (certCommonDen rc) hlen_tot hD_pos hdens_pos hD_dvd
    have hflat_eq : ((rc.items.map prepItem).flatMap (evalPrepItem (prepCert rc) (dflt :: rest) (fvEdgeCount (dflt :: rest)) dflt)) =
        rc.items.flatMap (fun it =>
          evalPrepItem (prepCert rc) (dflt :: rest) (fvEdgeCount (dflt :: rest)) dflt (prepItem it)) := by
      simp [List.flatMap_map]
    dsimp only [prepCert] at hitem_eq hflat_eq hzip
    have hD_fold : List.foldl Nat.lcm 1
        (List.flatMap (certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den) rc.items) =
        certCommonDen rc := rfl
    dsimp only
    rw [hD_fold] at hitem_eq hflat_eq hzip ⊢
    rw [hflat_eq, hzip, list_zipWith_flatMap_same rc.items _ _ _ (fun it hit_mem => (hitem_eq it hit_mem).1),
      list_sum_flatMap]
    unfold evalCertQ
    congr 1
    exact List.map_congr_left fun it hit_mem => (hitem_eq it hit_mem).2

private lemma certErrCoeff_nonneg (rc : RawCert) : 0 ≤ certErrCoeff rc := by
  unfold certErrCoeff
  have h0 : ∀ {α : Type} (l : List α) (f : α → ℚ), (∀ x ∈ l, 0 ≤ f x) → 0 ≤ (l.map f).sum := by
    intro α l f hf
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hf x List.mem_cons_self) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))
  refine h0 rc.items (certItemErrCoeff rc.N) fun it _ => ?_
  cases it with
  | linEdgeZero _ wNum wDen =>
    unfold certItemErrCoeff; positivity
  | linEdgePair _ dLo dHi tree =>
    unfold certItemErrCoeff; positivity
  | linCut g =>
    unfold certItemErrCoeff
    refine h0 g.subgroups _ fun sg _ => h0 sg.qItems _ fun qi _ => by positivity
  | sos rs qb =>
    unfold certItemErrCoeff; positivity
  | sqEdge rs blocks =>
    unfold certItemErrCoeff
    refine h0 blocks _ fun b _ => by positivity
  | sqCut rs blocks =>
    unfold certItemErrCoeff
    refine h0 blocks _ fun b _ => by positivity

private lemma computeRootPairsFromChoose_eq {N : ℕ} (verts : List (FVert N)) (rk : RootCacheKey) :
    computeRootPairsFromChoose verts (precomputeChooseK verts rk.k) rk =
      (chooseL rk.k verts).filterMap fun R =>
        (findRootWitness rk.k (codeAdj rk.cσ) rk.σ_edges rk.σ_degs rk.σ_degs_sorted rk.σ_sig6 R).map fun Φ₀ =>
          (Φ₀, remVerts Φ₀ verts) := by
  unfold computeRootPairsFromChoose precomputeChooseK
  rw [List.filterMap_map]
  refine congrArg (fun f => List.filterMap f (chooseL rk.k verts)) (funext fun R => ?_)
  dsimp only [Function.comp_def, findRootWitness]
  split_ifs <;> simp [Option.map]

private def CCacheOk {N : ℕ} (verts : List (FVert N))
    (cCache : List (ℕ × List (List (FVert N) × ℕ × List ℕ))) : Prop :=
  ∀ k v, assocFindNat k cCache = some v → v = precomputeChooseK verts k

private def RCacheOk {N : ℕ} (verts : List (FVert N))
    (rCache : List (RootCacheKey × List (List (FVert N) × List (FVert N)))) : Prop :=
  ∀ rk rps, assocFindRK rk rCache = some rps →
    rps = (chooseL rk.k verts).filterMap fun R =>
      (findRootWitness rk.k (codeAdj rk.cσ) rk.σ_edges rk.σ_degs rk.σ_degs_sorted rk.σ_sig6 R).map fun Φ₀ =>
        (Φ₀, remVerts Φ₀ verts)

private lemma getChooseK_spec {N : ℕ} (verts : List (FVert N)) (k : ℕ)
    (cCache : List (ℕ × List (List (FVert N) × ℕ × List ℕ)))
    (hc : CCacheOk verts cCache) :
    (getChooseK verts k cCache).1 = precomputeChooseK verts k ∧
    CCacheOk verts (getChooseK verts k cCache).2 := by
  unfold getChooseK
  cases hfind : assocFindNat k cCache with
  | some v => exact ⟨hc k v hfind, hc⟩
  | none =>
    refine ⟨rfl, fun k' v' h' => ?_⟩
    unfold assocFindNat at h'
    by_cases hk : (k' == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h'
      rw [beq_iff_eq.mp hk, ← h']
    · have hk_f : (k' == k) = false := Bool.eq_false_iff.mpr hk
      simp only [hk_f, Bool.false_eq_true, ↓reduceIte] at h'
      exact hc k' v' h'

private lemma getRootPairs_spec {N : ℕ} (verts : List (FVert N)) (rk : RootCacheKey)
    (cCache : List (ℕ × List (List (FVert N) × ℕ × List ℕ)))
    (rCache : List (RootCacheKey × List (List (FVert N) × List (FVert N))))
    (hc : CCacheOk verts cCache) (hr : RCacheOk verts rCache) :
    (getRootPairs verts rk cCache rCache).1 =
      ((chooseL rk.k verts).filterMap fun R =>
        (findRootWitness rk.k (codeAdj rk.cσ) rk.σ_edges rk.σ_degs rk.σ_degs_sorted rk.σ_sig6 R).map fun Φ₀ =>
          (Φ₀, remVerts Φ₀ verts)) ∧
    CCacheOk verts (getRootPairs verts rk cCache rCache).2.1 ∧
    RCacheOk verts (getRootPairs verts rk cCache rCache).2.2 := by
  unfold getRootPairs
  cases hfind : assocFindRK rk rCache with
  | some rps => exact ⟨hr rk rps hfind, hc, hr⟩
  | none =>
    obtain ⟨hck1, hck2⟩ := getChooseK_spec verts rk.k cCache hc
    have hres : computeRootPairsFromChoose verts (getChooseK verts rk.k cCache).1 rk =
        (chooseL rk.k verts).filterMap fun R =>
          (findRootWitness rk.k (codeAdj rk.cσ) rk.σ_edges rk.σ_degs rk.σ_degs_sorted rk.σ_sig6 R).map fun Φ₀ =>
            (Φ₀, remVerts Φ₀ verts) := by
      rw [hck1, computeRootPairsFromChoose_eq]
    refine ⟨hres, hck2, fun rk' rps' h' => ?_⟩
    unfold assocFindRK at h'
    by_cases hrk : (rk' == rk) = true
    · simp only [hrk, ↓reduceIte, Option.some.injEq] at h'
      rw [rootCacheKey_eq_of_beq hrk, ← h', hres]
    · have hrk_f : (rk' == rk) = false := Bool.eq_false_iff.mpr hrk
      simp only [hrk_f, Bool.false_eq_true, ↓reduceIte] at h'
      exact hr rk' rps' h'

private lemma list_map_filterMap_eq {α β γ : Type*} (xs : List α) (f : α → Option β) (g : β → γ) :
    (xs.filterMap f).map g = xs.filterMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    cases f x with
    | none => exact ih
    | some b => simp [ih]

private lemma option_map_map_eq {α β γ : Type*} (o : Option α) (f : α → β) (g : β → γ) :
    (o.map f).map g = o.map (fun x => g (f x)) := by
  cases o <;> rfl

private lemma evalPrepItemWithRoots_eq (pc : PrepCert) (verts : List (FVert pc.N)) (edges : ℕ) (dflt : FVert pc.N)
    (cCache : List (ℕ × List (List (FVert pc.N) × ℕ × List ℕ)))
    (rCache : List (RootCacheKey × List (List (FVert pc.N) × List (FVert pc.N))))
    (hc : CCacheOk verts cCache) (hr : RCacheOk verts rCache) (it : PrepItem) :
    (evalPrepItemWithRoots pc verts edges dflt cCache rCache it).1 = evalPrepItem pc verts edges dflt it ∧
    CCacheOk verts (evalPrepItemWithRoots pc verts edges dflt cCache rCache it).2.1 ∧
    RCacheOk verts (evalPrepItemWithRoots pc verts edges dflt cCache rCache it).2.2 := by
  cases it with
  | linEdgeZero isLo wNum wDen => exact ⟨rfl, hc, hr⟩
  | linEdgePair m dLo dHi tree => exact ⟨rfl, hc, hr⟩
  | linCut k r cσ σ_edges σ_degs σ_degs_sorted σ_sig6 autPvs subgroups =>
    obtain ⟨h1, h2, h3⟩ := getRootPairs_spec verts ⟨k, cσ, σ_edges, σ_degs, σ_degs_sorted, σ_sig6⟩ cCache rCache hc hr
    refine ⟨?_, h2, h3⟩
    dsimp only [evalPrepItemWithRoots, evalPrepItem]
    rw [h1]
  | sos rs qb =>
    obtain ⟨h1, h2, h3⟩ := getRootPairs_spec verts ⟨rs.k, rs.cσ, rs.σ_edges, rs.σ_degs, rs.σ_degs_sorted, rs.σ_sig6⟩ cCache rCache hc hr
    refine ⟨?_, h2, h3⟩
    dsimp only [evalPrepItemWithRoots, evalPrepItem]
    rw [h1, list_map_filterMap_eq]
    simp_rw [option_map_map_eq]
  | sqEdge rs blocks =>
    obtain ⟨h1, h2, h3⟩ := getRootPairs_spec verts ⟨rs.k, rs.cσ, rs.σ_edges, rs.σ_degs, rs.σ_degs_sorted, rs.σ_sig6⟩ cCache rCache hc hr
    refine ⟨?_, h2, h3⟩
    dsimp only [evalPrepItemWithRoots, evalPrepItem]
    rw [h1, list_map_filterMap_eq]
    simp_rw [option_map_map_eq]
  | sqCut rs blocks =>
    obtain ⟨h1, h2, h3⟩ := getRootPairs_spec verts ⟨rs.k, rs.cσ, rs.σ_edges, rs.σ_degs, rs.σ_degs_sorted, rs.σ_sig6⟩ cCache rCache hc hr
    refine ⟨?_, h2, h3⟩
    dsimp only [evalPrepItemWithRoots, evalPrepItem]
    rw [h1, list_map_filterMap_eq]
    simp_rw [option_map_map_eq]

private lemma evalPrepItemsCached_eq (pc : PrepCert) (verts : List (FVert pc.N)) (edges : ℕ) (dflt : FVert pc.N)
    (cCache : List (ℕ × List (List (FVert pc.N) × ℕ × List ℕ)))
    (rCache : List (RootCacheKey × List (List (FVert pc.N) × List (FVert pc.N))))
    (hc : CCacheOk verts cCache) (hr : RCacheOk verts rCache) (items : List PrepItem) :
    evalPrepItemsCached pc verts edges dflt cCache rCache items =
      items.flatMap (evalPrepItem pc verts edges dflt) := by
  induction items generalizing cCache rCache with
  | nil => rfl
  | cons it rest ih =>
    simp only [evalPrepItemsCached, List.flatMap_cons]
    have hs := evalPrepItemWithRoots_eq pc verts edges dflt cCache rCache hc hr it
    rw [hs.1, ih _ _ hs.2.1 hs.2.2]

private lemma evalGraphIntFast_eq (pc : PrepCert) (c : ℕ) :
    evalGraphIntFast pc c = evalGraphInt pc c := by
  unfold evalGraphIntFast evalGraphInt
  cases fverts pc.N (mkCodeBT pc.N c) with
  | nil => rfl
  | cons dflt rest =>
    dsimp only
    rw [evalPrepItemsCached_eq pc (dflt :: rest) _ dflt [] []
      (fun _ _ h => by simp [assocFindNat] at h)
      (fun _ _ h => by simp [assocFindRK] at h)]

open Classical in
theorem evalCert_contradiction (rc : RawCert) (margin minRem : ℕ) (codes : List ℕ)
    (hstatic : certStaticOk rc = true)
    (hmargin : certMarginOk rc margin minRem = true)
    (heval : evalCertCodes rc margin codes = true)
    (hcomplete : ∀ H : SimpleGraph (Fin rc.N), H.CliqueFree 3 →
      ∃ c ∈ codes, Nonempty (H ≃g codeGraph rc.N c))
    {V : Type*} [Fintype V] [DecidableEq V]
    (hVN : 3 * rc.N + 4 ≤ Fintype.card V - rc.N)
    (hminRem : minRem + rc.N ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hrho_lo : ((rc.rho_lo_num : ℚ) / rc.rho_lo_den) *
        ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) ≤
      2 * ((edgesOn G Finset.univ).card : ℚ))
    (hrho_hi : 2 * ((edgesOn G Finset.univ).card : ℚ) ≤
      ((rc.rho_hi_num : ℚ) / rc.rho_hi_den) *
        ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)))
    (ht : ((rc.t_num : ℚ) / rc.t_den) * ((Fintype.card V : ℚ) ^ 2) ≤
      2 * (minBipDelOn G Finset.univ : ℚ)) : False := by
  have hs := hstatic
  simp only [certStaticOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨h2, h16⟩, hlo_pos⟩, hlo_le⟩, hhi_pos⟩, hhi_le⟩, ht_pos⟩, ht_le⟩, hitems⟩
  have hlo0 : 0 ≤ (rc.rho_lo_num : ℚ) / rc.rho_lo_den := by positivity
  have hlo1 : (rc.rho_lo_num : ℚ) / rc.rho_lo_den ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hlo_pos)]; exact_mod_cast hlo_le
  have hhi0 : 0 ≤ (rc.rho_hi_num : ℚ) / rc.rho_hi_den := by positivity
  have hhi1 : (rc.rho_hi_num : ℚ) / rc.rho_hi_den ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hhi_pos)]; exact_mod_cast hhi_le
  have ht0 : 0 ≤ (rc.t_num : ℚ) / rc.t_den := by positivity
  have ht1 : (rc.t_num : ℚ) / rc.t_den ≤ 1 := by
    rw [div_le_one (by exact_mod_cast ht_pos)]; exact_mod_cast ht_le
  have hlb : -(certErrCoeff rc / ((Fintype.card V - rc.N : ℕ) : ℚ)) ≤ evalCertQ rc G := by
    unfold certErrCoeff evalCertQ
    rw [neg_list_sum_div]
    exact list_sum_le_sum rc.items _ _ fun it hit_mem =>
      evalCertItemQ_lower_bound rc it h2 hlo0 hlo1 hhi0 hhi1 ht0 ht1 (hitems it hit_mem)
        hVN G hrho_lo hrho_hi ht
  have hNV : rc.N ≤ Fintype.card V := by omega
  have hcomp : evalCertQ rc G = embAvg (Fin rc.N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      evalCertQ rc (G.comap φ)) := by
    unfold evalCertQ
    rw [embAvg_sum_list]
    exact congrArg List.sum (List.map_congr_left fun it hit_mem =>
      (evalCertItemQ_compose rc it h2 (hitems it hit_mem) hNV G).symm)
  have hdens_pos : ∀ d ∈ rc.items.flatMap (certItemDens rc.N rc.rho_lo_den rc.rho_hi_den rc.t_den), 0 < d := by
    intro d hd
    rw [List.mem_flatMap] at hd
    rcases hd with ⟨it, hit_mem, hd_mem⟩
    exact certItemDens_pos rc h2 hlo_pos hhi_pos ht_pos it (hitems it hit_mem) d hd_mem
  have hD_pos : 0 < certCommonDen rc := foldl_lcm_pos _ 1 zero_lt_one hdens_pos
  have hD_pos_q : (0 : ℚ) < certCommonDen rc := by exact_mod_cast hD_pos
  have heval_all : ∀ c ∈ codes, evalGraphInt (prepCert rc) c + (margin : ℤ) ≤ 0 := by
    unfold evalCertCodes at heval
    simp only [List.all_eq_true, decide_eq_true_eq, evalGraphIntFast_eq] at heval
    exact heval
  have hφ_ub : ∀ (φ : Fin rc.N ↪ V) (inst : DecidableRel (G.comap φ).Adj),
      @evalCertQ rc (Fin rc.N) _ _ (G.comap φ) inst ≤ -((margin : ℚ) / (certCommonDen rc : ℚ)) := by
    intro φ inst
    obtain ⟨c, hc_mem, ⟨e⟩⟩ := hcomplete (G.comap φ) (cliqueFree_comap hcf φ)
    have htf_c : (codeGraph rc.N c).CliqueFree 3 := by
      have hcomap_eq : (G.comap φ).comap e.symm.toEmbedding = codeGraph rc.N c := by
        ext a b
        change (G.comap φ).Adj (e.symm a) (e.symm b) ↔ (codeGraph rc.N c).Adj a b
        exact e.symm.map_rel_iff
      rw [← hcomap_eq]
      exact cliqueFree_comap (cliqueFree_comap hcf φ) e.symm.toEmbedding
    have hiso : @evalCertQ rc (Fin rc.N) _ _ (G.comap φ) inst = evalCertQ rc (codeGraph rc.N c) := by
      unfold evalCertQ
      exact congrArg List.sum (List.map_congr_left fun it _ =>
        (@evalCertItemQ_iso rc it (Fin rc.N) (Fin rc.N) _ _ _ _ (G.comap φ) (codeGraph rc.N c) inst _ e).symm)
    rw [hiso, ← evalGraphInt_eq_evalCertQ rc hstatic c htf_c]
    have hle_z := heval_all c hc_mem
    have hle_q : ((evalGraphInt (prepCert rc) c : ℤ) : ℚ) ≤ -(margin : ℚ) := by
      have : (evalGraphInt (prepCert rc) c : ℚ) + (margin : ℚ) ≤ 0 := by exact_mod_cast hle_z
      linarith
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hle_q hD_pos_q.le
  have hcard_emb_pos : (0 : ℚ) < (Fintype.card (Fin rc.N ↪ V) : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_pos.mpr hNV
  have hub : evalCertQ rc G ≤ -((margin : ℚ) / (certCommonDen rc : ℚ)) := by
    rw [hcomp]
    unfold embAvg
    rw [div_le_iff₀ hcard_emb_pos]
    calc (∑ φ : Fin rc.N ↪ V,
        letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
        evalCertQ rc (G.comap φ))
        ≤ ∑ _φ : Fin rc.N ↪ V, -((margin : ℚ) / (certCommonDen rc : ℚ)) :=
          Finset.sum_le_sum fun φ _ => hφ_ub φ _
      _ = -((margin : ℚ) / (certCommonDen rc : ℚ)) * (Fintype.card (Fin rc.N ↪ V) : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm_lt : certErrCoeff rc * (certCommonDen rc : ℚ) < (margin : ℚ) * (minRem : ℚ) := by
    unfold certMarginOk at hmargin
    exact of_decide_eq_true hmargin
  have hmul_pos : 0 < (margin : ℚ) * (minRem : ℚ) :=
    lt_of_le_of_lt (mul_nonneg (certErrCoeff_nonneg rc) hD_pos_q.le) hm_lt
  have hrem_pos : (0 : ℚ) < ((Fintype.card V - rc.N : ℕ) : ℚ) := by
    exact_mod_cast show 0 < Fintype.card V - rc.N by omega
  have hminRem_le : (minRem : ℚ) ≤ ((Fintype.card V - rc.N : ℕ) : ℚ) := by
    exact_mod_cast show minRem ≤ Fintype.card V - rc.N by omega
  have hmargin_nn : (0 : ℚ) ≤ (margin : ℚ) := Nat.cast_nonneg _
  have hcomb : (margin : ℚ) / (certCommonDen rc : ℚ) ≤
      certErrCoeff rc / ((Fintype.card V - rc.N : ℕ) : ℚ) := by linarith
  have hcross : (margin : ℚ) * ((Fintype.card V - rc.N : ℕ) : ℚ) ≤
      certErrCoeff rc * (certCommonDen rc : ℚ) :=
    (div_le_div_iff₀ hD_pos_q hrem_pos).mp hcomb
  have hmin_mul : (margin : ℚ) * (minRem : ℚ) ≤ (margin : ℚ) * ((Fintype.card V - rc.N : ℕ) : ℚ) :=
    mul_le_mul_of_nonneg_left hminRem_le hmargin_nn
  linarith

end UnifiedCertSoundness

end Erdos23


