import Submission.FastCert

/-!
# Carry-Free Packed-Hex Quadratic Blocks and Coset-Slice Automorphism Checking

This module implements:
1. Base-`2^W` bit-packed vector/matrix representation (`packOnes`, `packNats`, `unpackNats`),
2. Single-pass row-wise carry-free verification (`checkUpperPackedLoop`, `checkUpperPacked`),
3. Coset-slice column packing and generator-level signed-permutation verification
   (`checkAutSlicesStatic`, `checkGenColsLoop`), lifting matrix invariance to all `autSteps`.
-/

namespace Erdos23

section PackedHexArith

def packOnes (W : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => packOnes W n (1 + (acc <<< W))

def packNats (W : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + (packNats W xs <<< W)

def unpackNats (W : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, n => (n % (1 <<< W)) :: unpackNats W m (n >>> W)

lemma unpackNats_length (W m n : ℕ) : (unpackNats W m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [unpackNats, ih]

lemma unpackNats_lt (W m n : ℕ) : ∀ x ∈ unpackNats W m n, x < 2 ^ W := by
  induction m generalizing n with
  | zero => simp [unpackNats]
  | succ m ih =>
    intro x hx
    simp only [unpackNats, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.mod_lt _ (by positivity)
    · exact ih (n >>> W) x hx

lemma unpackNats_getD (W m n k : ℕ) (hk : k < m) :
    (unpackNats W m n).getD k 0 = (n >>> (k * W)) % (1 <<< W) := by
  induction m generalizing n k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp [unpackNats]
    | succ k =>
      have hk' : k < m := by omega
      simp only [unpackNats, List.getD_cons_succ]
      rw [ih (n >>> W) k hk']
      congr 1
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show W + k * W = (k + 1) * W by ring]

lemma unpackNats_getElem (W m n k : ℕ) (hk : k < m) :
    (unpackNats W m n)[k]'(by rw [unpackNats_length]; exact hk) = (n >>> (k * W)) % (1 <<< W) := by
  rw [← List.getD_eq_getElem _ 0 (by rw [unpackNats_length]; exact hk)]
  exact unpackNats_getD W m n k hk

lemma packNats_unpackNats (W m n : ℕ) (hn : n < 2 ^ (m * W)) :
    packNats W (unpackNats W m n) = n := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.zero_mul, pow_zero] at hn
    have : n = 0 := by omega
    subst this; rfl
  | succ m ih =>
    simp only [unpackNats, packNats, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]
    have hlt : n / 2 ^ W < 2 ^ (m * W) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [show (m + 1) * W = m * W + W by ring, pow_add] at hn
      exact hn
    rw [ih (n / 2 ^ W) hlt, mul_comm _ (2 ^ W), Nat.mod_add_div]

lemma packNats_append (W : ℕ) (xs ys : List ℕ) :
    packNats W (xs ++ ys) = packNats W xs + (packNats W ys <<< (xs.length * W)) := by
  induction xs with
  | nil => simp [packNats]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, packNats, ih, Nat.shiftLeft_eq]
    rw [show (xs.length + 1) * W = W + xs.length * W by ring, pow_add]
    ring

lemma packNats_inj {W : ℕ} (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < 2 ^ W) (hys : ∀ y ∈ ys, y < 2 ^ W)
    (heq : packNats W xs = packNats W ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [packNats, Nat.shiftLeft_eq] at heq
      have hx : x < 2 ^ W := hxs x List.mem_cons_self
      have hy : y < 2 ^ W := hys y List.mem_cons_self
      have hxy : x = y := by
        have hm := congrArg (· % 2 ^ W) heq
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hm
        exact hm
      subst hxy
      congr 1
      have hdiv := congrArg (· / 2 ^ W) heq
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hy, zero_add, zero_add] at hdiv
      exact ih ys hlen (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
        (fun b hb => hys b (List.mem_cons_of_mem _ hb)) hdiv

lemma packNats_add (W : ℕ) (xs ys : List ℕ) (hlen : xs.length = ys.length) :
    packNats W xs + packNats W ys = packNats W (List.zipWith (· + ·) xs ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [packNats]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [packNats, List.zipWith_cons_cons, Nat.shiftLeft_eq]
      rw [← ih ys hlen]
      ring

lemma packNats_mul_const (W c : ℕ) (xs : List ℕ) :
    c * packNats W xs = packNats W (xs.map (c * ·)) := by
  induction xs with
  | nil => simp [packNats]
  | cons x xs ih =>
    simp only [packNats, List.map_cons, Nat.shiftLeft_eq, mul_add, ← ih]
    ring

lemma packNats_lt {W : ℕ} (xs : List ℕ) (hxs : ∀ x ∈ xs, x < 2 ^ W) :
    packNats W xs < 2 ^ (xs.length * W) := by
  induction xs with
  | nil => simp [packNats]
  | cons x xs ih =>
    have hx : x < 2 ^ W := hxs x List.mem_cons_self
    have ih' := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    simp only [packNats, List.length_cons, Nat.shiftLeft_eq]
    rw [show (xs.length + 1) * W = W + xs.length * W by ring, pow_add]
    nlinarith [show (1 : ℕ) ≤ 2 ^ W from Nat.one_le_two_pow]

lemma packNats_div_pow {W : ℕ} (xs : List ℕ) (hxs : ∀ x ∈ xs, x < 2 ^ W) (k : ℕ) :
    packNats W xs >>> (k * W) = packNats W (xs.drop k) := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp [packNats]
    | cons x xs =>
      simp only [List.drop_succ_cons]
      have hx : x < 2 ^ W := hxs x List.mem_cons_self
      have hdiv : (packNats W (x :: xs)) / 2 ^ W = packNats W xs := by
        simp only [packNats, Nat.shiftLeft_eq]
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]
      rw [Nat.shiftRight_eq_div_pow, show (k + 1) * W = W + k * W by ring, pow_add,
        ← Nat.div_div_eq_div_mul, hdiv, ← Nat.shiftRight_eq_div_pow]
      exact ih xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

lemma packNats_mod_pow {W : ℕ} (xs : List ℕ) (hxs : ∀ x ∈ xs, x < 2 ^ W) (k : ℕ) :
    (packNats W xs >>> (k * W)) % (1 <<< W) = xs.getD k 0 := by
  rw [packNats_div_pow xs hxs k, Nat.shiftLeft_eq, one_mul]
  cases hdrop : xs.drop k with
  | nil =>
    have hle : xs.length ≤ k := List.drop_eq_nil_iff.mp hdrop
    rw [List.getD, List.getElem?_eq_none hle]
    rfl
  | cons y ys =>
    have hk : k < xs.length := by
      by_contra hge
      have h1 : y :: ys = [] := by rw [← hdrop]; exact List.drop_eq_nil_iff.mpr (by omega)
      cases h1
    have hy : y = xs[k] := by
      have h0 : (xs.drop k)[0]'(by rw [hdrop]; simp) = xs[k] := by simp
      simpa [hdrop] using h0
    have hy_lt : y < 2 ^ W := by rw [hy]; exact hxs _ (List.getElem_mem hk)
    simp only [packNats, Nat.shiftLeft_eq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt, hy,
      List.getD_eq_getElem _ _ hk]

lemma packOnes_eq (W m acc : ℕ) :
    packOnes W m acc = (acc <<< (m * W)) + packNats W (List.replicate m 1) := by
  induction m generalizing acc with
  | zero => simp [packOnes, packNats]
  | succ m ih =>
    simp only [packOnes]
    rw [ih (1 + (acc <<< W))]
    have hrep : (List.replicate m 1 ++ [1]).length = m + 1 := by simp
    have h1 : packNats W (List.replicate m 1 ++ [1]) =
        packNats W (List.replicate m 1) + (1 <<< (m * W)) := by
      rw [packNats_append]
      simp [packNats]
    have h2 : List.replicate (m + 1) 1 = List.replicate m 1 ++ [1] := by
      clear ih hrep h1
      induction m with
      | zero => rfl
      | succ m ihm =>
        change 1 :: List.replicate (m + 1) 1 = (1 :: List.replicate m 1) ++ [1]
        rw [ihm]; rfl
    rw [h2, h1]
    simp only [Nat.shiftLeft_eq]
    rw [show (m + 1) * W = W + m * W by ring, pow_add]
    ring

lemma packOnes_succ_zero (W m : ℕ) :
    packOnes W (m + 1) 0 = 1 + (packOnes W m 0 <<< W) := by
  rw [packOnes_eq, packOnes_eq]
  simp only [Nat.zero_shiftLeft, zero_add]
  change packNats W (1 :: List.replicate m 1) = 1 + (packNats W (List.replicate m 1) <<< W)
  rfl

lemma packOnes_lt (W m : ℕ) (hW : 0 < W) :
    packOnes W m 0 < 2 ^ (m * W) := by
  rw [packOnes_eq, Nat.zero_shiftLeft, zero_add]
  simpa using packNats_lt (List.replicate m 1) fun x hx => by
    rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
    exact Nat.one_lt_two_pow hW.ne'

lemma packOnes_testBit (W m k : ℕ) (hW : 0 < W) (hk : k < m) :
    (packOnes W m 0).testBit (k * W) = true := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [packOnes_succ_zero, Nat.shiftLeft_eq]
    cases k with
    | zero =>
      rw [Nat.zero_mul, Nat.testBit_zero]
      have hmod : (1 + packOnes W m 0 * 2 ^ W) % 2 = 1 := by
        obtain ⟨t, ht⟩ := dvd_pow_self 2 hW.ne'
        rw [ht, ← mul_assoc, mul_comm (packOnes W m 0) 2, mul_assoc]
        omega
      simp [hmod]
    | succ k =>
      have hk' : k < m := by omega
      have hdiv : (1 + packOnes W m 0 * 2 ^ W) / 2 ^ W = packOnes W m 0 := by
        rw [Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (Nat.one_lt_two_pow hW.ne'), zero_add]
      rw [Nat.testBit_eq_decide_div_mod_eq, show (k + 1) * W = W + k * W by ring,
        pow_add, ← Nat.div_div_eq_div_mul, hdiv, ← Nat.testBit_eq_decide_div_mod_eq]
      exact ih k hk'

lemma msbClear_chunk_lt {W m n : ℕ} (hW : 0 < W) (hn_lt : n < 1 <<< (m * W))
    (hmsb : (n &&& (packOnes W m 0 <<< (W - 1))) = 0) :
    ∀ k < m, (n >>> (k * W)) % (1 <<< W) < 1 <<< (W - 1) := by
  intro k hk
  set c := (n >>> (k * W)) % (1 <<< W)
  have hc_lt : c < 2 ^ W := by
    simp only [c, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_lt _ (by positivity)
  have hbit_ones : (packOnes W m 0 <<< (W - 1)).testBit (k * W + (W - 1)) = true := by
    rw [Nat.testBit_shiftLeft]
    simp only [show k * W + (W - 1) ≥ W - 1 by omega, decide_true, Bool.true_and,
      Nat.add_sub_cancel]
    exact packOnes_testBit W m k hW hk
  have hbit_n : n.testBit (k * W + (W - 1)) = false := by
    have h0 := congrArg (fun x => x.testBit (k * W + (W - 1))) hmsb
    rw [Nat.testBit_and, hbit_ones, Bool.and_true, Nat.zero_testBit] at h0
    exact h0
  have hbit_c : c.testBit (W - 1) = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hc_div : c / 2 ^ (W - 1) = (n / 2 ^ (k * W + (W - 1))) % 2 := by
      dsimp only [c]
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
      have hpow : 2 ^ W = 2 ^ (W - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hW]
      rw [hpow, Nat.mod_mul_right_div_self, pow_add, ← Nat.div_div_eq_div_mul]
    rw [hc_div, Nat.mod_mod]
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbit_n
    exact hbit_n
  have hc_div2 : c / 2 ^ (W - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', Nat.sub_add_cancel hW]
    exact hc_lt
  have hc_div0 : c / 2 ^ (W - 1) = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hbit_c
    generalize hq : c / 2 ^ (W - 1) = q at hbit_c hc_div2 ⊢
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · omega
    · exact absurd h1 hbit_c
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.lt_of_div_eq_zero (by positivity) hc_div0

end PackedHexArith

section PackedUpperMat

def sumZipCol (packW Bpack Bdv chunkW : ℕ) (foldAut : Bool) :
    List (ℕ × ℕ) → List ℕ → ℕ → ℕ → List ℕ → Option (ℕ × ℕ × List ℕ)
  | [], [], s, colAcc, acc => some (s, colAcc, acc.reverse)
  | (w, _) :: pvs, cur :: curs, s, colAcc, acc =>
    let ui := cur % Bpack
    if ui ≤ Bdv then
      let colAcc' := if foldAut then (colAcc <<< chunkW) + ui else 0
      sumZipCol packW Bpack Bdv chunkW foldAut pvs curs (s + (w * ui) * cur) colAcc' ((cur >>> packW) :: acc)
    else none
  | _, _, _, _, _ => none

def checkUpperPackedLoop (packW Bpack Dv twoCRaw chunkW : ℕ) (foldAut : Bool)
    (pvs : List (ℕ × ℕ)) : List ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], [], curPvs, _, pl, _, _ => curPvs.all (· == 0) && (pl == 0)
  | r :: rs, pCols, curPvs, pOnes, pl, Bpow, maskMSB =>
    if (r < Bpow) && ((r &&& maskMSB) == 0) then
      match sumZipCol packW Bpack (2 * Dv) chunkW foldAut pvs curPvs 0 0 [] with
      | none => false
      | some (sumTerm, colAcc, nxtPvs) =>
        let colOk :=
          if foldAut then
            match pCols with
            | pCol :: _ => colAcc == pCol
            | [] => false
          else true
        let pCols' := if foldAut then pCols.tail else []
        let li := pl % Bpack
        let lhs := r + (Dv * li) * pOnes + Dv * pl
        let rhs := twoCRaw * pOnes + sumTerm
        colOk && (lhs == rhs) &&
          checkUpperPackedLoop packW Bpack Dv twoCRaw chunkW foldAut pvs
            rs pCols' nxtPvs (pOnes >>> packW) (pl >>> packW) (Bpow >>> packW) (maskMSB >>> packW)
    else false
  | _, _, _, _, _, _, _ => false

def checkUpperPacked (dim Dv packW chunkW : ℕ) (foldAut : Bool)
    (pVecs : List (ℕ × ℕ)) (mPacked pCols : List ℕ) : Bool :=
  let sumW := (pVecs.map Prod.fst).sum
  let Bpack := 1 <<< packW
  (0 < packW) &&
  (2 * Dv < (1 <<< (packW - 1))) &&
  (6 * Dv * Dv * sumW < (1 <<< (packW - 1))) &&
  (mPacked.length == dim) &&
  (if foldAut then pCols.length == dim else true) &&
  (let pl := pVecs.foldl (fun acc (w, vp) => acc + w * vp) 0
   let pOnes := packOnes packW dim 0
   let Bpow := 1 <<< (dim * packW)
   let maskMSB := pOnes <<< (packW - 1)
   checkUpperPackedLoop packW Bpack Dv (2 * Dv * Dv * sumW) chunkW foldAut pVecs
     mPacked (if foldAut then pCols else []) (pVecs.map Prod.snd) pOnes pl Bpow maskMSB)

end PackedUpperMat

def unpackPVecs (dim packW : ℕ) (pVecs : List (ℕ × ℕ)) : List (ℕ × List ℕ) :=
  pVecs.map fun (w, vp) => (w, unpackNats packW dim vp)

lemma unpackNats_eq_map_range (W m n : ℕ) :
    unpackNats W m n = (List.range m).map (fun k => (n >>> (k * W)) % (1 <<< W)) := by
  refine List.ext_getElem (by simp [unpackNats_length]) fun k hk1 hk2 => ?_
  have hk : k < m := by simpa [unpackNats_length] using hk1
  simp only [List.getElem_map, List.getElem_range]
  exact unpackNats_getElem W m n k hk

lemma packNats_map_range_add (W m : ℕ) (f g : ℕ → ℕ) :
    packNats W ((List.range m).map f) + packNats W ((List.range m).map g) =
      packNats W ((List.range m).map (fun k => f k + g k)) := by
  rw [packNats_add W _ _ (by simp)]
  congr 1
  refine List.ext_getElem (by simp) fun k _ _ => by simp

lemma packNats_map_range_mul (W c m : ℕ) (f : ℕ → ℕ) :
    c * packNats W ((List.range m).map f) = packNats W ((List.range m).map (fun k => c * f k)) := by
  rw [packNats_mul_const, List.map_map]
  rfl

lemma packNats_replicate_zero (W m : ℕ) :
    packNats W (List.replicate m 0) = 0 := by
  induction m with
  | zero => simp [packNats]
  | succ m ih => simp [List.replicate_succ, packNats, ih]

lemma packNats_zipWith_sum {α : Type*} (W m : ℕ) (xs : List α) (curs : List ℕ)
    (hlen : curs.length = xs.length) (c : α → ℕ) (g : ℕ → ℕ → ℕ)
    (hcur : ∀ cur ∈ curs, cur = packNats W ((List.range m).map (g cur))) :
    (List.zipWith (fun x cur => c x * cur) xs curs).sum =
      packNats W ((List.range m).map (fun k => (List.zipWith (fun x cur => c x * g cur k) xs curs).sum)) := by
  induction xs generalizing curs with
  | nil =>
    cases curs with
    | nil =>
      simp only [List.zipWith_nil_left, List.sum_nil]
      have hz : (List.range m).map (fun _ => 0) = List.replicate m 0 := by
        refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp
      rw [hz, packNats_replicate_zero]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases curs with
    | nil => simp at hlen
    | cons cur curs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, List.sum_cons]
      have hcur_head := hcur cur List.mem_cons_self
      have hcur_tail := ih curs hlen fun y hy => hcur y (List.mem_cons_of_mem _ hy)
      conv_lhs =>
        arg 1; arg 2
        rw [hcur_head]
      rw [packNats_map_range_mul, hcur_tail, packNats_map_range_add]

lemma sumZipCol_spec (packW Bdv chunkW : ℕ) (foldAut : Bool)
    (pvs : List (ℕ × ℕ)) (curs : List ℕ) (s colAcc : ℕ) (acc : List ℕ)
    {s' colAcc' : ℕ} {nxt : List ℕ}
    (h : sumZipCol packW (1 <<< packW) Bdv chunkW foldAut pvs curs s colAcc acc = some (s', colAcc', nxt)) :
    curs.length = pvs.length ∧
    (∀ k (hk : k < curs.length), curs[k] % (1 <<< packW) ≤ Bdv) ∧
    s' = s + (List.zipWith (fun x cur => (x.1 * (cur % (1 <<< packW))) * cur) pvs curs).sum ∧
    (foldAut = true →
        colAcc' = packNats chunkW ((curs.map (· % (1 <<< packW))).reverse) + (colAcc <<< (curs.length * chunkW))) ∧
    nxt = acc.reverse ++ curs.map (· >>> packW) := by
  induction pvs generalizing curs s colAcc acc with
  | nil =>
    cases curs with
    | nil =>
      simp only [sumZipCol, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, fun k hk => by simp at hk, by simp, fun _ => ?_, by simp⟩
      simp [packNats]
    | cons _ _ => simp [sumZipCol] at h
  | cons pv pvs ih =>
    cases curs with
    | nil => simp [sumZipCol] at h
    | cons cur curs =>
      simp only [sumZipCol] at h
      by_cases hle : cur % (1 <<< packW) ≤ Bdv
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨hlen, hbd, hs', hcol, hnxt⟩ := ih curs _ _ _ h
        refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa using hle
          | succ k => simpa using hbd k (by simpa using hk)
        · rw [hs', List.zipWith_cons_cons, List.sum_cons]
          omega
        · intro hfa
          rw [hcol hfa]
          simp only [hfa, ↓reduceIte, List.map_cons, List.reverse_cons, packNats_append,
            List.length_cons, List.length_reverse, List.length_map, packNats,
            Nat.shiftLeft_eq, one_mul]
          ring
        · rw [hnxt]
          simp [List.reverse_cons, List.append_assoc]
      · simp only [hle, ↓reduceIte] at h
        cases h

private lemma list_sum_zipWith_nat_le {α : Type*} (xs : List (ℕ × α)) (ys : List ℕ) (B : ℕ)
    (hbd : ∀ y ∈ ys, y ≤ B) :
    (List.zipWith (fun x y => x.1 * y) xs ys).sum ≤ (xs.map Prod.fst).sum * B := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, add_mul]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (hbd y List.mem_cons_self))
        (ih ys fun z hz => hbd z (List.mem_cons_of_mem _ hz))

private lemma packNats_sumZipTerm (packW m : ℕ) (pvs0 : List (ℕ × ℕ)) (curPvs : List ℕ)
    (hlen : curPvs.length = pvs0.length)
    (hcur_pack : ∀ cur ∈ curPvs,
      cur = packNats packW ((List.range m).map (fun k => (cur >>> (k * packW)) % (1 <<< packW)))) :
    (List.zipWith (fun x cur => (x.1 * (cur % (1 <<< packW))) * cur) pvs0 curPvs).sum =
      packNats packW ((List.range m).map (fun k =>
        (List.zipWith (fun x cur =>
          (x.1 * (cur % (1 <<< packW))) * ((cur >>> (k * packW)) % (1 <<< packW))) pvs0 curPvs).sum)) := by
  induction pvs0 generalizing curPvs with
  | nil =>
    cases curPvs with
    | nil =>
      simp only [List.zipWith_nil_left, List.sum_nil]
      have hz0 : (List.range m).map (fun _ => 0) = List.replicate m 0 := by
        refine List.ext_getElem (by simp) fun k _ _ => by simp
      rw [hz0, packNats_replicate_zero]
    | cons _ _ => simp at hlen
  | cons x xs ihx =>
    cases curPvs with
    | nil => simp at hlen
    | cons cur curs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, List.sum_cons]
      have hc1 := hcur_pack cur List.mem_cons_self
      have hc2 := ihx curs hlen (fun y hy => hcur_pack y (List.mem_cons_of_mem _ hy))
      conv_lhs =>
        arg 1; arg 2
        rw [hc1]
      rw [packNats_map_range_mul, hc2, packNats_map_range_add]

private lemma zipWith_mul_map_fn {α : Type*} (xs : List (ℕ × α)) (ys : List ℕ) (f : ℕ → ℕ) :
    List.zipWith (fun x cur => x.1 * f cur) xs ys =
      List.zipWith (fun x y => x.1 * y) xs (ys.map f) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys with | nil => simp | cons y ys => simp [ih ys]

private lemma zipWith_mul_mul_map_fn {α : Type*} (xs : List (ℕ × α)) (ys : List ℕ) (f g : ℕ → ℕ) :
    List.zipWith (fun x cur => (x.1 * f cur) * g cur) xs ys =
      List.zipWith (fun x y => x.1 * y) xs (ys.map (fun cur => f cur * g cur)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      rw [ih ys, mul_assoc]

private lemma zipWith_split_packW (packW : ℕ) (xs : List (ℕ × ℕ)) (cs : List ℕ) :
    (List.zipWith (fun x cur => x.1 * cur) xs cs).sum =
      (List.zipWith (fun x cur => x.1 * (cur % (1 <<< packW))) xs cs).sum +
      ((List.zipWith (fun x cur => x.1 * (cur >>> packW)) xs cs).sum <<< packW) := by
  induction xs generalizing cs with
  | nil => simp
  | cons x xs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      have hc : c = c % (1 <<< packW) + (c >>> packW) * 2 ^ packW := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, mul_comm _ (2 ^ packW), Nat.mod_add_div]
      simp only [List.zipWith_cons_cons, List.sum_cons, ih cs, Nat.shiftLeft_eq, one_mul]
      conv_lhs =>
        arg 1; arg 2
        rw [hc]
      simp only [Nat.shiftLeft_eq, one_mul]
      ring

private lemma checkUpperPacked_chunk_bound {packW Dv S rchunk li csum ck : ℕ}
    (hpackW : 0 < packW)
    (hC : 6 * Dv * Dv * S < 2 ^ (packW - 1))
    (hrk : rchunk < 2 ^ (packW - 1))
    (hli : li ≤ S * (2 * Dv))
    (hck : ck ≤ S * (2 * Dv))
    (hterm : csum ≤ S * (4 * Dv * Dv)) :
    rchunk + Dv * li * 1 + Dv * ck < 2 ^ packW ∧
    2 * Dv * Dv * S * 1 + csum < 2 ^ packW := by
  have hpow_pack : 2 ^ packW = 2 ^ (packW - 1) + 2 ^ (packW - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hpackW]
  set A := Dv * Dv * S
  have h6A : 6 * A < 2 ^ (packW - 1) := by simpa [A, mul_assoc] using hC
  have h1A : Dv * li * 1 ≤ 2 * A := by
    have : Dv * li ≤ Dv * (S * (2 * Dv)) := Nat.mul_le_mul_left _ hli
    linarith [show Dv * (S * (2 * Dv)) = 2 * A by simp [A]; ring]
  have h2A : Dv * ck ≤ 2 * A := by
    have : Dv * ck ≤ Dv * (S * (2 * Dv)) := Nat.mul_le_mul_left _ hck
    linarith [show Dv * (S * (2 * Dv)) = 2 * A by simp [A]; ring]
  have h4A : csum ≤ 4 * A := by
    linarith [show S * (4 * Dv * Dv) = 4 * A by simp [A]; ring]
  have h2A_eq : 2 * Dv * Dv * S * 1 = 2 * A := by simp [A]; ring
  omega

private lemma zipWith_expand_sub (packW Dv b : ℕ) (pvs : List (ℕ × ℕ)) (curPvs : List ℕ)
    (hlen : curPvs.length = pvs.length) :
    ((Dv * Dv * (pvs.map Prod.fst).sum : ℕ) : ℤ) +
      (List.zipWith (fun x cur => (x.1 : ℤ) * ((cur % (1 <<< packW) : ℕ) : ℤ) *
        ((cur >>> (b * packW) % (1 <<< packW) : ℕ) : ℤ)) pvs curPvs).sum -
      (Dv : ℤ) * (List.zipWith (fun x cur => (x.1 : ℤ) * ((cur % (1 <<< packW) : ℕ) : ℤ)) pvs curPvs).sum -
      (Dv : ℤ) * (List.zipWith (fun x cur => (x.1 : ℤ) * ((cur >>> (b * packW) % (1 <<< packW) : ℕ) : ℤ)) pvs curPvs).sum =
    (List.zipWith (fun x cur => (x.1 : ℤ) *
      ((((cur % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)) *
       (((cur >>> (b * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)))) pvs curPvs).sum := by
  induction pvs generalizing curPvs with
  | nil => simp
  | cons x xs ihx =>
    cases curPvs with
    | nil => simp at hlen
    | cons cur curs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons]
      have h1 := ihx curs hlen
      push_cast at h1 ⊢
      linarith

private lemma zipWith_shift_packW (packW Dv a b : ℕ) (pvs : List (ℕ × ℕ)) (curPvs : List ℕ) :
    (List.zipWith (fun x cur => (x.1 : ℤ) *
      ((((cur >>> packW >>> (a * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)) *
       (((cur >>> packW >>> ((a + b) * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)))) pvs curPvs).sum =
    (List.zipWith (fun x cur => (x.1 : ℤ) *
      ((((cur >>> ((a + 1) * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)) *
       (((cur >>> ((a + 1 + b) * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)))) pvs curPvs).sum := by
  induction pvs generalizing curPvs with
  | nil => simp
  | cons x xs ihx =>
    cases curPvs with
    | nil => simp
    | cons cur curs =>
      simp only [List.zipWith_cons_cons, List.sum_cons, ihx curs]
      congr 1
      simp only [Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
        show (a + 1) * packW = packW + a * packW by ring,
        show (a + 1 + b) * packW = packW + (a + b) * packW by ring]

lemma checkUpperPackedLoop_sound {packW Dv chunkW : ℕ} (foldAut : Bool)
    (pvs : List (ℕ × ℕ)) (hpackW : 0 < packW)
    (h2Dv : 2 * Dv < 2 ^ (packW - 1))
    (hC : 6 * Dv * Dv * (pvs.map Prod.fst).sum < 2 ^ (packW - 1))
    (rs pCols curPvs : List ℕ) (pOnes pl Bpow maskMSB : ℕ)
    (hcur_len : curPvs.length = pvs.length)
    (hpOnes : pOnes = packOnes packW rs.length 0)
    (hBpow : Bpow = 1 <<< (rs.length * packW))
    (hmaskMSB : maskMSB = packOnes packW rs.length 0 <<< (packW - 1))
    (hpl : pl = (List.zipWith (fun x cur => x.1 * cur) pvs curPvs).sum)
    (hpCols_len : if foldAut then pCols.length = rs.length else pCols = [])
    (hloop : checkUpperPackedLoop packW (1 <<< packW) Dv (2 * Dv * Dv * (pvs.map Prod.fst).sum)
      chunkW foldAut pvs rs pCols curPvs pOnes pl Bpow maskMSB = true) :
    (∀ cur ∈ curPvs, cur < 2 ^ (rs.length * packW) ∧
      ∀ k < rs.length, (cur >>> (k * packW)) % (1 <<< packW) ≤ 2 * Dv) ∧
    (∀ a (ha : a < rs.length) b (hb : a + b < rs.length),
      (((rs[a] >>> (b * packW)) % (1 <<< packW) : ℕ) : ℤ) - ((Dv * Dv * (pvs.map Prod.fst).sum : ℕ) : ℤ) =
        (List.zipWith (fun x cur =>
          (x.1 : ℤ) * (((((cur >>> (a * packW)) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)) *
            ((((cur >>> ((a + b) * packW)) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)))) pvs curPvs).sum) ∧
    (foldAut = true → ∀ a (ha : a < rs.length),
      pCols.getD a 0 = packNats chunkW ((curPvs.map (fun cur => (cur >>> (a * packW)) % (1 <<< packW))).reverse)) := by
  induction rs generalizing pCols curPvs pOnes pl Bpow maskMSB with
  | nil =>
    cases pCols with
    | cons _ _ =>
      cases hfa : foldAut <;> simp [hfa] at hpCols_len
    | nil =>
      simp only [checkUpperPackedLoop, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hloop
      refine ⟨fun cur hcur => ⟨?_, fun k hk => by simp at hk⟩, fun a ha => by simp at ha, fun _ a ha => by simp at ha⟩
      simp [hloop.1 cur hcur]
  | cons r rs ih =>
    simp only [checkUpperPackedLoop] at hloop
    by_cases hr_cond : (decide (r < Bpow) && (r &&& maskMSB == 0)) = true
    · simp only [hr_cond, ↓reduceIte] at hloop
      have hr_cond' := hr_cond
      rw [Bool.and_eq_true] at hr_cond'
      rcases hr_cond' with ⟨hr_lt_B, hr_msb⟩
      simp only [decide_eq_true_eq, beq_iff_eq] at hr_lt_B hr_msb
      cases hsz : sumZipCol packW (1 <<< packW) (2 * Dv) chunkW foldAut pvs curPvs 0 0 [] with
      | none => simp [hsz] at hloop
      | some res =>
        rcases res with ⟨sumTerm, colAcc, nxtPvs⟩
        rw [hsz] at hloop
        simp only [Bool.and_eq_true, beq_iff_eq] at hloop
        rcases hloop with ⟨⟨hcolOk, heq_lr⟩, hrest⟩
        obtain ⟨hcur_len', hcur_bd0, hsumTerm, hcolAcc, hnxtPvs⟩ := sumZipCol_spec packW (2 * Dv) chunkW foldAut pvs curPvs 0 0 [] hsz
        rw [zero_add] at hsumTerm
        simp only [List.reverse_nil, List.nil_append, Nat.zero_shiftLeft, add_zero] at hcolAcc hnxtPvs
        have hpCols_tail : if foldAut then (if foldAut then pCols.tail else []).length = rs.length
            else (if foldAut then pCols.tail else []) = [] := by
          cases hfa : foldAut
          · simp
          · simp only [hfa, ↓reduceIte, List.length_cons] at hpCols_len ⊢
            cases pCols with
            | nil => simp at hpCols_len
            | cons _ _ => simp at hpCols_len ⊢; omega
        have hpOnes_shift : pOnes >>> packW = packOnes packW rs.length 0 := by
          rw [hpOnes, List.length_cons, packOnes_succ_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
            Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (Nat.one_lt_two_pow hpackW.ne'), zero_add]
        have hBpow_shift : Bpow >>> packW = 1 <<< (rs.length * packW) := by
          rw [hBpow, List.length_cons, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
            one_mul, one_mul, show (rs.length + 1) * packW = packW + rs.length * packW by ring,
            pow_add, mul_comm (2 ^ packW) _, Nat.mul_div_cancel _ (by positivity)]
        have hmask_shift : maskMSB >>> packW = packOnes packW rs.length 0 <<< (packW - 1) := by
          rw [hmaskMSB, List.length_cons, packOnes_succ_zero]
          simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
          have h1 : (1 + packOnes packW rs.length 0 * 2 ^ packW) * 2 ^ (packW - 1) =
              2 ^ (packW - 1) + (packOnes packW rs.length 0 * 2 ^ (packW - 1)) * 2 ^ packW := by ring
          rw [h1, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)), zero_add]
        -- Show `pl = (∑ w * (cur % B)) + ((∑ w * (cur >>> packW)) <<< packW)` with no carry!
        have hsumW_u0 : (List.zipWith (fun x cur => x.1 * (cur % (1 <<< packW))) pvs curPvs).sum < 2 ^ packW := by
          have hbd_u0 : ∀ u ∈ curPvs.map (· % (1 <<< packW)), u ≤ 2 * Dv := by
            intro u hu
            rw [List.mem_map] at hu
            rcases hu with ⟨cur, hcur, rfl⟩
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcur
            exact hcur_bd0 k hk
          have hle_sum := list_sum_zipWith_nat_le pvs (curPvs.map (· % (1 <<< packW))) (2 * Dv) hbd_u0
          rw [zipWith_mul_map_fn pvs curPvs (· % (1 <<< packW))]
          have h2pow : 2 ^ (packW - 1) < 2 ^ packW := Nat.pow_lt_pow_right (by omega) (by omega)
          have hmul_le : (pvs.map Prod.fst).sum * (2 * Dv) < 2 ^ (packW - 1) := by
            by_cases hDv0 : Dv = 0
            · subst hDv0; simp
            · have h1Dv : 1 ≤ Dv := by omega
              have h2d : 2 * Dv ≤ 6 * Dv * Dv := by nlinarith
              have hprod : (pvs.map Prod.fst).sum * (2 * Dv) ≤ 6 * Dv * Dv * (pvs.map Prod.fst).sum := by
                have hm := Nat.mul_le_mul_left (pvs.map Prod.fst).sum h2d
                linarith
              exact lt_of_le_of_lt hprod hC
          exact lt_of_le_of_lt (hle_sum.trans hmul_le.le) h2pow
        have hpl_split : pl =
            (List.zipWith (fun x cur => x.1 * (cur % (1 <<< packW))) pvs curPvs).sum +
            ((List.zipWith (fun x cur => x.1 * (cur >>> packW)) pvs curPvs).sum <<< packW) := by
          rw [hpl]
          exact zipWith_split_packW packW pvs curPvs
        have hpl_div : pl >>> packW = (List.zipWith (fun x cur => x.1 * cur) pvs nxtPvs).sum := by
          rw [hnxtPvs, ← zipWith_mul_map_fn pvs curPvs (· >>> packW), hpl_split]
          simp only [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]
          rw [Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt (by simpa [Nat.shiftLeft_eq] using hsumW_u0), zero_add]
        have hpl_mod : pl % (1 <<< packW) =
            (List.zipWith (fun x cur => x.1 * (cur % (1 <<< packW))) pvs curPvs).sum := by
          rw [hpl_split]
          simp only [Nat.shiftLeft_eq, one_mul]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by simpa [Nat.shiftLeft_eq] using hsumW_u0)]
        have hih := ih (if foldAut then pCols.tail else []) nxtPvs (pOnes >>> packW) (pl >>> packW)
          (Bpow >>> packW) (maskMSB >>> packW) (by rw [hnxtPvs, List.length_map, hcur_len])
          hpOnes_shift hBpow_shift hmask_shift hpl_div hpCols_tail hrest
        rcases hih with ⟨hih_cur, hih_mat, hih_pcol⟩
        have hcur_inv : ∀ cur ∈ curPvs, cur < 2 ^ ((rs.length + 1) * packW) ∧
            ∀ k < rs.length + 1, (cur >>> (k * packW)) % (1 <<< packW) ≤ 2 * Dv := by
          intro cur hcur
          have hnxt_cur : cur >>> packW ∈ nxtPvs := by
            rw [hnxtPvs, List.mem_map]; exact ⟨cur, hcur, rfl⟩
          obtain ⟨hnxt_lt, hnxt_bd⟩ := hih_cur _ hnxt_cur
          constructor
          · rw [Nat.shiftRight_eq_div_pow] at hnxt_lt
            rw [show (rs.length + 1) * packW = packW + rs.length * packW by ring, pow_add]
            calc cur = 2 ^ packW * (cur / 2 ^ packW) + cur % 2 ^ packW := (Nat.div_add_mod cur (2 ^ packW)).symm
              _ < 2 ^ packW * (cur / 2 ^ packW) + 2 ^ packW := Nat.add_lt_add_left (Nat.mod_lt _ (by positivity)) _
              _ = 2 ^ packW * (cur / 2 ^ packW + 1) := by ring
              _ ≤ 2 ^ packW * 2 ^ (rs.length * packW) := Nat.mul_le_mul_left _ hnxt_lt
          · intro k hk
            cases k with
            | zero =>
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcur
              simpa using hcur_bd0 idx hidx
            | succ k =>
              have hk' : k < rs.length := by omega
              have hb := hnxt_bd k hk'
              simp only [Nat.shiftRight_eq_div_pow] at hb ⊢
              rw [show (k + 1) * packW = packW + k * packW by ring, pow_add, ← Nat.div_div_eq_div_mul]
              exact hb
        refine ⟨hcur_inv, ?_, ?_⟩
        · intro a ha b hb
          cases a with
          | zero =>
            simp only [List.getElem_cons_zero, Nat.zero_mul, Nat.shiftRight_zero, zero_add]
            have hr_lt : r < 2 ^ ((rs.length + 1) * packW) := by
              rw [hBpow, List.length_cons, Nat.shiftLeft_eq, one_mul] at hr_lt_B; exact hr_lt_B
            have hr_chunk_lt : ∀ b < rs.length + 1,
                (r >>> (b * packW)) % (1 <<< packW) < 1 <<< (packW - 1) := by
              apply msbClear_chunk_lt hpackW
              · rw [hBpow, List.length_cons] at hr_lt_B; exact hr_lt_B
              · rw [hmaskMSB, List.length_cons] at hr_msb; exact hr_msb
            have hr_pack : r = packNats packW ((List.range (rs.length + 1)).map (fun k => (r >>> (k * packW)) % (1 <<< packW))) := by
              rw [← unpackNats_eq_map_range]
              exact (packNats_unpackNats packW (rs.length + 1) r hr_lt).symm
            have hpOnes_pack : pOnes = packNats packW ((List.range (rs.length + 1)).map (fun _ => 1)) := by
              rw [hpOnes, List.length_cons, packOnes_eq, Nat.zero_shiftLeft, zero_add]
              congr 1
              refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp
            have hcur_pack : ∀ cur ∈ curPvs,
                cur = packNats packW ((List.range (rs.length + 1)).map (fun k => (cur >>> (k * packW)) % (1 <<< packW))) := by
              intro cur hcur
              rw [← unpackNats_eq_map_range]
              exact (packNats_unpackNats packW (rs.length + 1) cur (hcur_inv cur hcur).1).symm
            have hpl_pack : pl = packNats packW ((List.range (rs.length + 1)).map (fun k =>
                (List.zipWith (fun x cur => x.1 * ((cur >>> (k * packW)) % (1 <<< packW))) pvs curPvs).sum)) := by
              rw [hpl]
              exact packNats_zipWith_sum packW (rs.length + 1) pvs curPvs hcur_len Prod.fst
                (fun cur k => (cur >>> (k * packW)) % (1 <<< packW)) hcur_pack
            have hsumTerm_pack : sumTerm = packNats packW ((List.range (rs.length + 1)).map (fun k =>
                (List.zipWith (fun x cur =>
                  (x.1 * (cur % (1 <<< packW))) * ((cur >>> (k * packW)) % (1 <<< packW))) pvs curPvs).sum)) := by
              rw [hsumTerm]
              exact packNats_sumZipTerm packW (rs.length + 1) pvs curPvs hcur_len hcur_pack
            have hlhs_pack : r + (Dv * (pl % (1 <<< packW))) * pOnes + Dv * pl =
                packNats packW ((List.range (rs.length + 1)).map (fun k =>
                  (r >>> (k * packW)) % (1 <<< packW) +
                  Dv * (pl % (1 <<< packW)) * 1 +
                  Dv * (List.zipWith (fun x cur => x.1 * ((cur >>> (k * packW)) % (1 <<< packW))) pvs curPvs).sum)) := by
              conv_lhs =>
                arg 1; arg 1
                rw [hr_pack]
              conv_lhs =>
                arg 1; arg 2; arg 2
                rw [hpOnes_pack]
              conv_lhs =>
                arg 2; arg 2
                rw [hpl_pack]
              rw [packNats_map_range_mul, packNats_map_range_mul, packNats_map_range_add, packNats_map_range_add]
            have hrhs_pack : 2 * Dv * Dv * (pvs.map Prod.fst).sum * pOnes + sumTerm =
                packNats packW ((List.range (rs.length + 1)).map (fun k =>
                  2 * Dv * Dv * (pvs.map Prod.fst).sum * 1 +
                  (List.zipWith (fun x cur =>
                    (x.1 * (cur % (1 <<< packW))) * ((cur >>> (k * packW)) % (1 <<< packW))) pvs curPvs).sum)) := by
              conv_lhs =>
                arg 1; arg 2
                rw [hpOnes_pack]
              conv_lhs =>
                arg 2
                rw [hsumTerm_pack]
              rw [packNats_map_range_mul, packNats_map_range_add]
            rw [hlhs_pack, hrhs_pack] at heq_lr
            clear hr_pack hpOnes_pack hcur_pack hpl_pack hsumTerm_pack hlhs_pack hrhs_pack
              hpCols_tail hpOnes_shift hBpow_shift hmask_shift hih_cur hih_mat hih_pcol hrest hcolOk
              hnxtPvs hsumTerm hcolAcc
            have hchunk_inj : ((List.range (rs.length + 1)).map (fun k =>
                  (r >>> (k * packW)) % (1 <<< packW) +
                  Dv * (pl % (1 <<< packW)) * 1 +
                  Dv * (List.zipWith (fun x cur => x.1 * ((cur >>> (k * packW)) % (1 <<< packW))) pvs curPvs).sum)) =
                ((List.range (rs.length + 1)).map (fun k =>
                  2 * Dv * Dv * (pvs.map Prod.fst).sum * 1 +
                  (List.zipWith (fun x cur =>
                    (x.1 * (cur % (1 <<< packW))) * ((cur >>> (k * packW)) % (1 <<< packW))) pvs curPvs).sum)) := by
              refine packNats_inj _ _ (by simp) ?_ ?_ heq_lr
              · intro z hz
                rw [List.mem_map] at hz
                rcases hz with ⟨k, hk, rfl⟩
                rw [List.mem_range] at hk
                have hrk : (r >>> (k * packW)) % (1 <<< packW) < 2 ^ (packW - 1) := by
                  simpa [Nat.shiftLeft_eq] using hr_chunk_lt k hk
                have hli_le : pl % (1 <<< packW) ≤ (pvs.map Prod.fst).sum * (2 * Dv) := by
                  rw [hpl_mod]
                  have hbd0 : ∀ u ∈ curPvs.map (· % (1 <<< packW)), u ≤ 2 * Dv := by
                    intro u hu; rw [List.mem_map] at hu; rcases hu with ⟨c, hc, rfl⟩
                    simpa using (hcur_inv c hc).2 0 (Nat.zero_lt_succ _)
                  have hle := list_sum_zipWith_nat_le pvs (curPvs.map (· % (1 <<< packW))) (2 * Dv) hbd0
                  rwa [zipWith_mul_map_fn pvs curPvs (· % (1 <<< packW))]
                have hck_le : (List.zipWith (fun x cur => x.1 * ((cur >>> (k * packW)) % (1 <<< packW))) pvs curPvs).sum ≤
                    (pvs.map Prod.fst).sum * (2 * Dv) := by
                  have hbdk : ∀ u ∈ curPvs.map (fun cur => (cur >>> (k * packW)) % (1 <<< packW)), u ≤ 2 * Dv := by
                    intro u hu; rw [List.mem_map] at hu; rcases hu with ⟨c, hc, rfl⟩
                    exact (hcur_inv c hc).2 k hk
                  have hle := list_sum_zipWith_nat_le pvs (curPvs.map (fun cur => (cur >>> (k * packW)) % (1 <<< packW))) (2 * Dv) hbdk
                  rwa [zipWith_mul_map_fn pvs curPvs (fun cur => (cur >>> (k * packW)) % (1 <<< packW))]
                exact (checkUpperPacked_chunk_bound hpackW hC hrk hli_le hck_le (Nat.zero_le _)).1
              · intro z hz
                rw [List.mem_map] at hz
                rcases hz with ⟨k, hk, rfl⟩
                rw [List.mem_range] at hk
                have hterm_le : (List.zipWith (fun x cur =>
                    (x.1 * (cur % (1 <<< packW))) * ((cur >>> (k * packW)) % (1 <<< packW))) pvs curPvs).sum ≤
                    (pvs.map Prod.fst).sum * (4 * Dv * Dv) := by
                  have hbd : ∀ u ∈ curPvs.map (fun cur => (cur % (1 <<< packW)) * ((cur >>> (k * packW)) % (1 <<< packW))),
                      u ≤ 4 * Dv * Dv := by
                    intro u hu; rw [List.mem_map] at hu; rcases hu with ⟨c, hc, rfl⟩
                    have h0 : c % (1 <<< packW) ≤ 2 * Dv := by simpa using (hcur_inv c hc).2 0 (Nat.zero_lt_succ _)
                    have hk' := (hcur_inv c hc).2 k hk
                    have hm := Nat.mul_le_mul h0 hk'
                    rw [show (2 * Dv) * (2 * Dv) = 4 * Dv * Dv by ring] at hm
                    exact hm
                  have hle := list_sum_zipWith_nat_le pvs (curPvs.map (fun cur => (cur % (1 <<< packW)) * ((cur >>> (k * packW)) % (1 <<< packW)))) (4 * Dv * Dv) hbd
                  rwa [zipWith_mul_mul_map_fn pvs curPvs (· % (1 <<< packW)) (fun cur => (cur >>> (k * packW)) % (1 <<< packW))]
                exact (checkUpperPacked_chunk_bound hpackW hC (Nat.two_pow_pos _) (Nat.zero_le _) (Nat.zero_le _) hterm_le).2
            have hb_lt : b < rs.length + 1 := by simpa using hb
            have hget := congrArg (fun l : List ℕ => l[b]?) hchunk_inj
            simp only [List.getElem?_map, List.getElem?_range, hb_lt,
              Option.map_some, Option.some.injEq, mul_one] at hget
            rw [hpl_mod] at hget
            have hz := congrArg (Nat.cast (R := ℤ)) hget
            have hzip_cast : ∀ (l1 : List (ℕ × ℕ)) (l2 : List ℕ) (f : ℕ × ℕ → ℕ → ℕ),
                (((List.zipWith f l1 l2).sum : ℕ) : ℤ) = (List.zipWith (fun x cur => (f x cur : ℤ)) l1 l2).sum := by
              intro l1 l2 f; induction l1 generalizing l2 with
              | nil => simp
              | cons a as iha => cases l2 with | nil => simp | cons c cs => simp [iha cs]
            push_cast [hzip_cast] at hz
            have hz_eq : (((r >>> (b * packW)) % (1 <<< packW) : ℕ) : ℤ) - ((Dv * Dv * (pvs.map Prod.fst).sum : ℕ) : ℤ) =
                ((Dv * Dv * (pvs.map Prod.fst).sum : ℕ) : ℤ) +
                (List.zipWith (fun x cur => (x.1 : ℤ) * ((cur % (1 <<< packW) : ℕ) : ℤ) * ((cur >>> (b * packW) % (1 <<< packW) : ℕ) : ℤ)) pvs curPvs).sum -
                (Dv : ℤ) * (List.zipWith (fun x cur => (x.1 : ℤ) * ((cur % (1 <<< packW) : ℕ) : ℤ)) pvs curPvs).sum -
                (Dv : ℤ) * (List.zipWith (fun x cur => (x.1 : ℤ) * ((cur >>> (b * packW) % (1 <<< packW) : ℕ) : ℤ)) pvs curPvs).sum := by
              push_cast at hz ⊢
              linarith
            rw [hz_eq]
            exact zipWith_expand_sub packW Dv b pvs curPvs hcur_len
          | succ a =>
            simp only [List.length_cons] at ha hb
            have ha' : a < rs.length := by omega
            have hb' : a + b < rs.length := by omega
            have hm := hih_mat a ha' b hb'
            simp only [List.getElem_cons_succ]
            rw [hm, hnxtPvs]
            have hzip_map : ∀ (xs : List (ℕ × ℕ)) (ys : List ℕ) (f : ℕ → (ℕ × ℕ) → ℕ → ℤ),
                List.zipWith (fun x y => f y x y) xs (ys.map (· >>> packW)) =
                  List.zipWith (fun x cur => f (cur >>> packW) x (cur >>> packW)) xs ys := by
              intro xs ys f
              induction xs generalizing ys with
              | nil => simp
              | cons x xs ihf => cases ys with | nil => simp | cons y ys => simp [ihf ys]
            have hzw_eq : (List.zipWith (fun x cur => (x.1 : ℤ) *
                  ((((cur >>> (a * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)) *
                   (((cur >>> ((a + b) * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ))))
                  pvs (curPvs.map (· >>> packW))).sum =
                (List.zipWith (fun x cur => (x.1 : ℤ) *
                  ((((cur >>> packW >>> (a * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)) *
                   (((cur >>> packW >>> ((a + b) * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ))))
                  pvs curPvs).sum :=
              congrArg List.sum (hzip_map pvs curPvs (fun y x _ => (x.1 : ℤ) *
                ((((y >>> (a * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)) *
                 (((y >>> ((a + b) * packW) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)))))
            rw [hzw_eq]
            exact zipWith_shift_packW packW Dv a b pvs curPvs
        · intro hfa a ha
          subst hfa
          simp only [↓reduceIte] at hcolOk hpCols_len hpCols_tail
          have hcolAcc' := hcolAcc rfl
          cases a with
          | zero =>
            cases pCols with
            | nil => simp at hpCols_len
            | cons pCol ps =>
              simp only [List.getD_cons_zero, Nat.zero_mul, Nat.shiftRight_zero]
              rw [← beq_iff_eq.mp hcolOk, hcolAcc']
          | succ a =>
            cases pCols with
            | nil => simp at hpCols_len
            | cons pCol ps =>
              simp only [List.getD_cons_succ, List.tail_cons] at hih_pcol ⊢
              have ha' : a < rs.length := by simpa using ha
              have hp := hih_pcol trivial a ha'
              simp only [↓reduceIte] at hp
              rw [hp, hnxtPvs, List.map_map]
              congr 2
              refine List.map_congr_left fun cur _ => ?_
              simp only [Function.comp_def, Nat.shiftRight_eq_div_pow,
                show (a + 1) * packW = packW + a * packW by ring, pow_add, ← Nat.div_div_eq_div_mul]
    · simp only [hr_cond, Bool.false_eq_true, ↓reduceIte] at hloop

private lemma unpackPVecs_zipWith_eq (dim packW Dv a b : ℕ) (ha : a < dim) (hb : b < dim)
    (ps : List (ℕ × ℕ)) :
    (List.zipWith (fun x cur => (x.1 : ℤ) * (((((cur >>> (a * packW)) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)) *
        ((((cur >>> (b * packW)) % (1 <<< packW) : ℕ) : ℤ) - (Dv : ℤ)))) ps (ps.map Prod.snd)).sum =
      ((unpackPVecs dim packW ps).map (fun x =>
        (x.1 : ℤ) * (((x.2.getD a 0 : ℕ) : ℤ) - (Dv : ℤ)) *
          (((x.2.getD b 0 : ℕ) : ℤ) - (Dv : ℤ)))).sum := by
  induction ps with
  | nil => simp [unpackPVecs]
  | cons pv pvs ihp =>
    dsimp only [unpackPVecs] at ihp ⊢
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
      unpackNats_getD _ _ _ _ ha, unpackNats_getD _ _ _ _ hb]
    rw [ihp]
    ring

lemma checkUpperPacked_sound {dim Dv packW chunkW : ℕ} {foldAut : Bool}
    {pVecs : List (ℕ × ℕ)} {mPacked pCols : List ℕ}
    (h : checkUpperPacked dim Dv packW chunkW foldAut pVecs mPacked pCols = true) :
    0 < packW ∧
    2 * Dv < 2 ^ (packW - 1) ∧
    6 * Dv * Dv * (pVecs.map Prod.fst).sum < 2 ^ (packW - 1) ∧
    mPacked.length = dim ∧
    (foldAut = true → pCols.length = dim) ∧
    (∀ x ∈ unpackPVecs dim packW pVecs, x.2.length = dim ∧ ∀ v ∈ x.2, v ≤ 2 * Dv) ∧
    (∀ a b, a < dim → a ≤ b → b < dim →
      (((mPacked[a]! >>> ((b - a) * packW)) % (1 <<< packW) : ℕ) : ℤ) -
        ((Dv * Dv * (pVecs.map Prod.fst).sum : ℕ) : ℤ) =
        ((unpackPVecs dim packW pVecs).map (fun x =>
          (x.1 : ℤ) * (((x.2.getD a 0 : ℕ) : ℤ) - (Dv : ℤ)) *
            (((x.2.getD b 0 : ℕ) : ℤ) - (Dv : ℤ)))).sum) ∧
    (foldAut = true → ∀ a < dim,
      pCols.getD a 0 = packNats chunkW (((unpackPVecs dim packW pVecs).map (fun x => x.2.getD a 0)).reverse)) := by
  unfold checkUpperPacked at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hpackW, h2Dv⟩, h6C⟩, hm_len⟩, hpCols_len⟩, hloop⟩
  have h2Dv' : 2 * Dv < 2 ^ (packW - 1) := by simpa [Nat.shiftLeft_eq] using h2Dv
  have h6C' : 6 * Dv * Dv * (pVecs.map Prod.fst).sum < 2 ^ (packW - 1) := by
    simpa [Nat.shiftLeft_eq] using h6C
  have hpl_eq : pVecs.foldl (fun acc (w, vp) => acc + w * vp) 0 =
      (List.zipWith (fun x cur => x.1 * cur) pVecs (pVecs.map Prod.snd)).sum := by
    have gen : ∀ (init : ℕ) (xs : List (ℕ × ℕ)),
        xs.foldl (fun acc (w, vp) => acc + w * vp) init =
          init + (List.zipWith (fun x cur => x.1 * cur) xs (xs.map Prod.snd)).sum := by
      intro init xs
      induction xs generalizing init with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldl_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
        omega
    simpa using gen 0 pVecs
  have hpCols_len' : if foldAut then (if foldAut then pCols else []).length = mPacked.length
      else (if foldAut then pCols else []) = [] := by
    cases hfa : foldAut
    · simp
    · simp only [hfa, ↓reduceIte, beq_iff_eq] at hpCols_len ⊢
      exact hpCols_len.trans hm_len.symm
  have hsound := checkUpperPackedLoop_sound foldAut pVecs hpackW h2Dv' h6C' mPacked
    (if foldAut then pCols else []) (pVecs.map Prod.snd) (packOnes packW dim 0)
    (pVecs.foldl (fun acc (w, vp) => acc + w * vp) 0) (1 <<< (dim * packW))
    (packOnes packW dim 0 <<< (packW - 1)) (by simp) (by rw [hm_len]) (by rw [hm_len]) (by rw [hm_len])
    hpl_eq hpCols_len' hloop
  rcases hsound with ⟨hcur_inv, hmat, hpcol⟩
  refine ⟨hpackW, h2Dv', h6C', hm_len, fun hfa => by simpa [hfa] using hpCols_len, ?_, ?_, ?_⟩
  · intro x hx
    simp only [unpackPVecs, List.mem_map] at hx
    rcases hx with ⟨⟨w, vp⟩, hvp, rfl⟩
    refine ⟨unpackNats_length packW dim vp, fun v hv => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hk' : k < dim := by simpa [unpackNats_length] using hk
    rw [unpackNats_getElem packW dim vp k hk']
    exact (hcur_inv vp (List.mem_map.mpr ⟨(w, vp), hvp, rfl⟩)).2 k (by omega)
  · intro a b ha hab hb
    have hget_m : mPacked[a]! = mPacked[a]'(by omega) := by
      simp [hm_len, ha]
    rw [hget_m]
    have hma := hmat a (by omega) (b - a) (by omega)
    rw [Nat.add_sub_cancel' hab] at hma
    rw [hma, unpackPVecs_zipWith_eq dim packW Dv a b ha hb pVecs]
  · intro hfa a ha
    have hp := hpcol hfa a (by omega)
    simp only [hfa, ↓reduceIte] at hp
    rw [hp]
    congr 2
    simp only [unpackPVecs, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    exact (unpackNats_getD packW dim x.2 a ha).symm

section PackedCosetSlices

def splitByLengths {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | m :: ms, xs => xs.take m :: splitByLengths ms (xs.drop m)

def noDupNat : List ℕ → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && noDupNat xs

def pow2GeAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, d => d
  | fuel + 1, n, d => if n ≤ (1 <<< d) then d else pow2GeAux fuel n (d + 1)

def flipConst (m Dv chunkW : ℕ) : ℕ :=
  (2 * Dv) * packOnes chunkW m 0

def sliceMasks (sliceSpec : List ℕ) (chunkW : ℕ) : List (ℕ × ℕ) :=
  sliceSpec.map (fun m => (m * chunkW, 1 <<< (m * chunkW)))

def unpackSlices : List (ℕ × ℕ) → ℕ → List ℕ
  | [], _ => []
  | (sw, Bsw) :: rest, n => (n % Bsw) :: unpackSlices rest (n >>> sw)

def checkSliceList (s_log : ℕ) (sTree : BTree ℕ) : List (ℕ × Bool × ℕ) → List ℕ → Bool
  | [], [] => true
  | (src, isFlip, fconst) :: gs, c :: cs =>
    let c' := btGet s_log src sTree
    let ok := if isFlip then c' + c == fconst else c' == c
    ok && checkSliceList s_log sTree gs cs
  | _, _ => false

def checkGenColsLoop (d_log s_log dim : ℕ) (pColBT : BTree ℕ) (sMasks : List (ℕ × ℕ))
    (gCfg : List (ℕ × Bool × ℕ)) : List ℕ → List ℕ → Bool
  | [], [] => true
  | pf_i :: pfs, pCol_i :: pCols =>
    (pf_i < dim) &&
    let pCol_j := btGet d_log pf_i pColBT
    let slices_i := unpackSlices sMasks pCol_i
    let slices_j := unpackSlices sMasks pCol_j
    let sTree := btOfList 0 s_log slices_j
    checkSliceList s_log sTree gCfg slices_i &&
    checkGenColsLoop d_log s_log dim pColBT sMasks gCfg pfs pCols
  | _, _ => false

def checkSliceMetaAux (S : ℕ) (sliceSpec : List ℕ) (sliceW : List (List ℕ)) :
    ℕ → List (ℕ × Bool) → Bool
  | _, [] => true
  | s, (src, _) :: rest =>
    (src < S) &&
    (sliceSpec.getD src 0 == sliceSpec.getD s 0) &&
    (sliceW.getD src [] == sliceW.getD s []) &&
    checkSliceMetaAux S sliceSpec sliceW (s + 1) rest

def checkGenSlicesPerm (dim d_log Dv chunkW s_log : ℕ) (pColBT : BTree ℕ)
    (pCols : List ℕ) (sMasks : List (ℕ × ℕ)) (sliceSpec : List ℕ)
    (sliceW : List (List ℕ)) (pf : List ℕ) (gSlice : List (ℕ × Bool)) : Bool :=
  (pf.length == dim) &&
  (gSlice.length == sliceSpec.length) &&
  noDupNat (gSlice.map Prod.fst) &&
  checkSliceMetaAux sliceSpec.length sliceSpec sliceW 0 gSlice &&
  (let gCfg := gSlice.map (fun (src, isFlip) => (src, isFlip, flipConst (sliceSpec.getD src 0) Dv chunkW))
   checkGenColsLoop d_log s_log dim pColBT sMasks gCfg pf pCols)

def checkAllGenSlices (dim d_log Dv chunkW s_log : ℕ) (pColBT : BTree ℕ)
    (pCols : List ℕ) (sMasks : List (ℕ × ℕ)) (sliceSpec : List ℕ)
    (sliceW : List (List ℕ)) : List (List ℕ × List ℕ) → List (List (ℕ × Bool)) → Bool
  | [], [] => true
  | (_, pf) :: gens, gSlice :: gSlices =>
    checkGenSlicesPerm dim d_log Dv chunkW s_log pColBT pCols sMasks sliceSpec sliceW pf gSlice &&
    checkAllGenSlices dim d_log Dv chunkW s_log pColBT pCols sMasks sliceSpec sliceW gens gSlices
  | _, _ => false

def checkAutSlicesStatic (dim d_log Dv chunkW : ℕ) (pVecs : List (ℕ × ℕ))
    (pCols sliceSpec : List ℕ) (gens : List (List ℕ × List ℕ))
    (genSlices : List (List (ℕ × Bool))) : Bool :=
  (0 < chunkW) &&
  (4 * Dv < (1 <<< chunkW)) &&
  (dim ≤ 1 <<< d_log) &&
  (pCols.length == dim) &&
  sliceSpec.all (0 < ·) &&
  (sliceSpec.sum == pVecs.length) &&
  (genSlices.length == gens.length) &&
  (let s_log := pow2GeAux sliceSpec.length sliceSpec.length 0
   (sliceSpec.length ≤ 1 <<< s_log) &&
   (let pColBT := btOfList 0 d_log pCols
    let sMasks := sliceMasks sliceSpec chunkW
    let sliceW := splitByLengths sliceSpec (pVecs.reverse.map Prod.fst)
    checkAllGenSlices dim d_log Dv chunkW s_log pColBT pCols sMasks sliceSpec sliceW gens genSlices))

lemma noDupNat_iff (xs : List ℕ) : noDupNat xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [noDupNat]
  | cons x xs ih =>
    simp only [noDupNat, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, ih, List.nodup_cons]

lemma splitByLengths_length {α : Type*} (ms : List ℕ) (xs : List α) :
    (splitByLengths ms xs).length = ms.length := by
  induction ms generalizing xs with
  | nil => simp [splitByLengths]
  | cons m ms ih => simp [splitByLengths, ih]

lemma splitByLengths_elem_length {α : Type*} (ms : List ℕ) (xs : List α)
    (hsum : ms.sum = xs.length) (s : ℕ) (hs : s < ms.length) :
    ((splitByLengths ms xs)[s]'(by rw [splitByLengths_length]; exact hs)).length = ms[s] := by
  induction ms generalizing xs s with
  | nil => simp at hs
  | cons m ms ih =>
    simp only [List.sum_cons, List.length_cons] at hsum hs
    cases s with
    | zero =>
      simp only [splitByLengths, List.getElem_cons_zero, List.length_take]
      omega
    | succ s =>
      simp only [splitByLengths, List.getElem_cons_succ]
      exact ih (xs.drop m) (by simp; omega) s (by omega)

lemma splitByLengths_flatten {α : Type*} (ms : List ℕ) (xs : List α) (hsum : ms.sum = xs.length) :
    (splitByLengths ms xs).flatten = xs := by
  induction ms generalizing xs with
  | nil =>
    simp only [List.sum_nil] at hsum
    have hx : xs = [] := List.length_eq_zero_iff.mp hsum.symm
    subst hx; rfl
  | cons m ms ih =>
    simp only [List.sum_cons] at hsum
    simp only [splitByLengths, List.flatten_cons]
    rw [ih (xs.drop m) (by simp; omega), List.take_append_drop]

lemma splitByLengths_map {α β : Type*} (f : α → β) (ms : List ℕ) (xs : List α) :
    splitByLengths ms (xs.map f) = (splitByLengths ms xs).map (List.map f) := by
  induction ms generalizing xs with
  | nil => simp [splitByLengths]
  | cons m ms ih =>
    simp only [splitByLengths, List.map_cons]
    rw [← List.map_take, ← List.map_drop, ih]

lemma unpackSlices_packNats (chunkW : ℕ) (ms : List ℕ) (xs : List ℕ)
    (hsum : ms.sum = xs.length) (hxs : ∀ x ∈ xs, x < 2 ^ chunkW) :
    unpackSlices (sliceMasks ms chunkW) (packNats chunkW xs) =
      (splitByLengths ms xs).map (packNats chunkW) := by
  induction ms generalizing xs with
  | nil =>
    simp only [List.sum_nil] at hsum
    have hx : xs = [] := List.length_eq_zero_iff.mp hsum.symm
    subst hx
    simp [sliceMasks, unpackSlices, splitByLengths]
  | cons m ms ih =>
    simp only [List.sum_cons] at hsum
    have hsplit : xs = xs.take m ++ xs.drop m := (List.take_append_drop m xs).symm
    have htake_len : (xs.take m).length = m := by simp; omega
    have htake_lt : ∀ x ∈ xs.take m, x < 2 ^ chunkW := fun x hx => hxs x (List.mem_of_mem_take hx)
    have hdrop_lt : ∀ x ∈ xs.drop m, x < 2 ^ chunkW := fun x hx => hxs x (List.mem_of_mem_drop hx)
    have hpack_lt : packNats chunkW (xs.take m) < 2 ^ (m * chunkW) := by
      simpa [htake_len] using packNats_lt (xs.take m) htake_lt
    have hpack_eq : packNats chunkW xs =
        packNats chunkW (xs.take m) + (packNats chunkW (xs.drop m) <<< (m * chunkW)) := by
      conv_lhs => rw [hsplit]
      rw [packNats_append, htake_len]
    rw [show sliceMasks (m :: ms) chunkW = (m * chunkW, 1 <<< (m * chunkW)) :: sliceMasks ms chunkW from rfl]
    simp only [unpackSlices, splitByLengths, List.map_cons]
    rw [hpack_eq]
    simp only [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpack_lt,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hpack_lt,
      Nat.zero_add, ih (xs.drop m) (by simp; omega) hdrop_lt]

lemma flipConst_eq_packNats (m Dv chunkW : ℕ) :
    flipConst m Dv chunkW = packNats chunkW (List.replicate m (2 * Dv)) := by
  rw [flipConst, packOnes_eq, Nat.zero_shiftLeft, zero_add, packNats_mul_const, List.map_replicate,
    mul_one]

private lemma checkSliceMetaAux_sound {S : ℕ} {sliceSpec : List ℕ} {sliceW : List (List ℕ)}
    {s0 : ℕ} {gs : List (ℕ × Bool)}
    (h : checkSliceMetaAux S sliceSpec sliceW s0 gs = true) :
    ∀ k (hk : k < gs.length),
      gs[k].1 < S ∧
      sliceSpec.getD gs[k].1 0 = sliceSpec.getD (s0 + k) 0 ∧
      sliceW.getD gs[k].1 [] = sliceW.getD (s0 + k) [] := by
  induction gs generalizing s0 with
  | nil => intro k hk; simp at hk
  | cons g gs ih =>
    intro k hk
    rcases g with ⟨src, isFlip⟩
    simp only [checkSliceMetaAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases k with
    | zero => exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    | succ k =>
      have hk' := ih h.2 k (by simpa using hk)
      rw [show s0 + (k + 1) = s0 + 1 + k by omega]
      exact hk'

private lemma checkSliceList_sound {s_log : ℕ} {sTree : BTree ℕ}
    {gCfg : List (ℕ × Bool × ℕ)} {cs : List ℕ}
    (h : checkSliceList s_log sTree gCfg cs = true) :
    cs.length = gCfg.length ∧
    ∀ s (hs : s < gCfg.length),
      let (src, isFlip, fconst) := gCfg[s]
      let c := cs.getD s 0
      let c' := btGet s_log src sTree
      if isFlip then c' + c = fconst else c' = c := by
  induction gCfg generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨rfl, fun s hs => by simp at hs⟩
    | cons _ _ => simp [checkSliceList] at h
  | cons g gs ih =>
    cases cs with
    | nil => simp [checkSliceList] at h
    | cons c cs =>
      rcases g with ⟨src, isFlip, fconst⟩
      simp only [checkSliceList, Bool.and_eq_true] at h
      obtain ⟨hlen, hrest⟩ := ih h.2
      refine ⟨by simp [hlen], fun s hs => ?_⟩
      cases s with
      | zero =>
        simp only [List.getElem_cons_zero, List.getD_cons_zero]
        cases hfl : isFlip <;> simp only [hfl, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h ⊢
        · exact h.1
        · exact h.1
      | succ s =>
        simpa using hrest s (by simpa using hs)

private lemma checkGenColsLoop_sound {d_log s_log dim : ℕ} {pColBT : BTree ℕ} {sMasks : List (ℕ × ℕ)}
    {gCfg : List (ℕ × Bool × ℕ)} {pf pCols : List ℕ}
    (h : checkGenColsLoop d_log s_log dim pColBT sMasks gCfg pf pCols = true) :
    pf.length = pCols.length ∧
    ∀ i (hi : i < pf.length),
      pf[i] < dim ∧
      let pCol_i := pCols.getD i 0
      let pCol_j := btGet d_log pf[i] pColBT
      let slices_i := unpackSlices sMasks pCol_i
      let slices_j := unpackSlices sMasks pCol_j
      let sTree := btOfList 0 s_log slices_j
      slices_i.length = gCfg.length ∧
      ∀ s (hs : s < gCfg.length),
        let (src, isFlip, fconst) := gCfg[s]
        let c := slices_i.getD s 0
        let c' := btGet s_log src sTree
        if isFlip then c' + c = fconst else c' = c := by
  induction pf generalizing pCols with
  | nil =>
    cases pCols with
    | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
    | cons _ _ => simp [checkGenColsLoop] at h
  | cons pf_i pfs ih =>
    cases pCols with
    | nil => simp [checkGenColsLoop] at h
    | cons pCol_i pCols =>
      simp only [checkGenColsLoop, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlen, hrest⟩ := ih h.2.2
      obtain ⟨hsl_len, hsl_ok⟩ := checkSliceList_sound h.2.1
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨h.1, hsl_len, hsl_ok⟩
      | succ i => simpa using hrest i (by simpa using hi)

def qbMatIntVecs (Dv : ℕ) (vecs : List (ℕ × List ℕ)) (ia ib : ℕ) : ℤ :=
  (vecs.map (fun x =>
    (x.1 : ℤ) * (((x.2.getD ia 0 : ℕ) : ℤ) - (Dv : ℤ)) *
      (((x.2.getD ib 0 : ℕ) : ℤ) - (Dv : ℤ)))).sum

lemma checkAutSlicesStatic_sound {dim d_log Dv packW chunkW : ℕ}
    {pVecs : List (ℕ × ℕ)} {pCols sliceSpec : List ℕ}
    {gens : List (List ℕ × List ℕ)} {genSlices : List (List (ℕ × Bool))}
    (hvecs_bd : ∀ x ∈ unpackPVecs dim packW pVecs, x.2.length = dim ∧ ∀ v ∈ x.2, v ≤ 2 * Dv)
    (hpCols_len : pCols.length = dim)
    (hpCols_eq : ∀ a < dim,
      pCols.getD a 0 = packNats chunkW (((unpackPVecs dim packW pVecs).map (fun x => x.2.getD a 0)).reverse))
    (h : checkAutSlicesStatic dim d_log Dv chunkW pVecs pCols sliceSpec gens genSlices = true) :
    ∀ g ∈ gens, g.2.length = dim ∧ (∀ x ∈ g.2, x < dim) ∧
      ∀ ia ib, ia < dim → ib < dim →
        qbMatIntVecs Dv (unpackPVecs dim packW pVecs) (g.2.getD ia 0) (g.2.getD ib 0) =
          qbMatIntVecs Dv (unpackPVecs dim packW pVecs) ia ib := by
  unfold checkAutSlicesStatic at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_, h4Dv⟩, hdim_pow⟩, _⟩, _⟩, hsum_spec⟩, hglen⟩, hs_log_pow, hall⟩
  have h4Dv' : 4 * Dv < 2 ^ chunkW := by simpa [Nat.shiftLeft_eq] using h4Dv
  have hdim_pow' : dim ≤ 2 ^ d_log := by simpa [Nat.shiftLeft_eq] using hdim_pow
  set s_log := pow2GeAux sliceSpec.length sliceSpec.length 0
  have hs_log_pow' : sliceSpec.length ≤ 2 ^ s_log := by simpa [Nat.shiftLeft_eq] using hs_log_pow
  set pColBT := btOfList 0 d_log pCols
  set sMasks := sliceMasks sliceSpec chunkW
  set sliceW := splitByLengths sliceSpec (pVecs.reverse.map Prod.fst)
  have hvecs_rev_len : (unpackPVecs dim packW pVecs).reverse.length = pVecs.length := by
    simp [unpackPVecs]
  have hcol_vec_lt : ∀ a < dim, ∀ v ∈ ((unpackPVecs dim packW pVecs).map (fun x => x.2.getD a 0)).reverse,
      v < 2 ^ chunkW := by
    intro a ha v hv
    rw [List.mem_reverse, List.mem_map] at hv
    rcases hv with ⟨x, hx, rfl⟩
    have hx_ok := hvecs_bd x hx
    have ha_lt : a < x.2.length := by omega
    rw [List.getD_eq_getElem _ _ ha_lt]
    have hv_le : x.2[a]'ha_lt ≤ 2 * Dv := hx_ok.2 _ (List.getElem_mem ha_lt)
    omega
  -- Prove for each `(g, gSlice)` in `(gens, genSlices)`
  suffices hgen : ∀ (gs : List (List ℕ × List ℕ)) (gsls : List (List (ℕ × Bool))),
      gs.length = gsls.length →
      checkAllGenSlices dim d_log Dv chunkW s_log pColBT pCols sMasks sliceSpec sliceW gs gsls = true →
      ∀ g ∈ gs, g.2.length = dim ∧ (∀ x ∈ g.2, x < dim) ∧
        ∀ ia ib, ia < dim → ib < dim →
          qbMatIntVecs Dv (unpackPVecs dim packW pVecs) (g.2.getD ia 0) (g.2.getD ib 0) =
            qbMatIntVecs Dv (unpackPVecs dim packW pVecs) ia ib from
    hgen gens genSlices hglen.symm hall
  intro gs gsls hlen hchk
  induction gs generalizing gsls with
  | nil => intro g hg; simp at hg
  | cons g0 gs ih =>
    cases gsls with
    | nil => simp at hlen
    | cons gsl0 gsls =>
      intro g hg
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [checkAllGenSlices, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hg with rfl | hg_tail
      · have hp := hchk.1
        unfold checkGenSlicesPerm at hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        rcases hp with ⟨⟨⟨⟨hpf_len, hgsl_len⟩, hnodup_s⟩, hmeta⟩, hloop⟩
        have hnodup : (gsl0.map Prod.fst).Nodup := (noDupNat_iff _).mp hnodup_s
        have hmeta_spec := checkSliceMetaAux_sound hmeta
        obtain ⟨_, hcols_ok⟩ := checkGenColsLoop_sound hloop
        have hpf_lt : ∀ x ∈ g.2, x < dim := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          exact (hcols_ok i hi).1
        refine ⟨hpf_len, hpf_lt, fun ia ib hia hib => ?_⟩
        -- Build bijection `σ : Equiv.Perm (Fin S)` from `gsl0.map Prod.fst`
        set S := sliceSpec.length
        have hs_fn : ∀ s : Fin S, (gsl0[s.1]'(by omega)).1 < S := fun s =>
          (hmeta_spec s.1 (by omega)).1
        let σ_fn : Fin S → Fin S := fun s => ⟨(gsl0[s.1]'(by omega)).1, hs_fn s⟩
        have hσ_inj : Function.Injective σ_fn := fun s₁ s₂ heq => by
          have hval : (gsl0[s₁.1]'(by omega)).1 = (gsl0[s₂.1]'(by omega)).1 := congrArg Fin.val heq
          have hm1 : (gsl0.map Prod.fst)[s₁.1]'(by simp; omega) = (gsl0[s₁.1]'(by omega)).1 := by simp
          have hm2 : (gsl0.map Prod.fst)[s₂.1]'(by simp; omega) = (gsl0[s₂.1]'(by omega)).1 := by simp
          exact Fin.ext (hnodup.getElem_inj_iff.mp (hm1.trans (hval.trans hm2.symm)))
        let σ : Equiv.Perm (Fin S) := Equiv.ofBijective σ_fn (Finite.injective_iff_bijective.mp hσ_inj)
        -- Split `V_rev := (unpackPVecs dim packW pVecs).reverse` into `S` blocks by `sliceSpec`
        set V_rev := (unpackPVecs dim packW pVecs).reverse
        set B := splitByLengths sliceSpec V_rev
        have hB_len : B.length = S := splitByLengths_length sliceSpec V_rev
        have hB_flat : B.flatten = V_rev := splitByLengths_flatten sliceSpec V_rev (by omega)
        have hqb_rev : ∀ i1 i2,
            qbMatIntVecs Dv (unpackPVecs dim packW pVecs) i1 i2 =
              ∑ s : Fin S, ((B[s.1]'(by omega)).map (fun x =>
                (x.1 : ℤ) * (((x.2.getD i1 0 : ℕ) : ℤ) - (Dv : ℤ)) *
                  (((x.2.getD i2 0 : ℕ) : ℤ) - (Dv : ℤ)))).sum := by
          intro i1 i2
          let f : ℕ × List ℕ → ℤ := fun x =>
            (x.1 : ℤ) * (((x.2.getD i1 0 : ℕ) : ℤ) - (Dv : ℤ)) * (((x.2.getD i2 0 : ℕ) : ℤ) - (Dv : ℤ))
          change ((unpackPVecs dim packW pVecs).map f).sum = _
          rw [← List.sum_reverse, ← List.map_reverse]
          change (V_rev.map f).sum = _
          rw [← hB_flat, List.map_flatten, List.sum_flatten, List.map_map]
          have hfin : ∀ (L : List (List (ℕ × List ℕ))) (g : List (ℕ × List ℕ) → ℤ),
              (L.map g).sum = ∑ k : Fin L.length, g L[k.1] := by
            intro L g'; induction L with | nil => simp | cons a as iha =>
              simp only [List.map_cons, List.sum_cons, iha, List.length_cons, Fin.sum_univ_succ]
              rfl
          rw [hfin]
          exact (Fintype.sum_equiv (finCongr hB_len) _ _ fun s => rfl)
        rw [hqb_rev (g.2.getD ia 0) (g.2.getD ib 0), hqb_rev ia ib]
        rw [← Fintype.sum_equiv σ
          (fun s : Fin S => ((B[(σ s).1]'(by omega)).map (fun x =>
            (x.1 : ℤ) * (((x.2.getD (g.2.getD ia 0) 0 : ℕ) : ℤ) - (Dv : ℤ)) *
              (((x.2.getD (g.2.getD ib 0) 0 : ℕ) : ℤ) - (Dv : ℤ)))).sum)
          (fun s' : Fin S => ((B[s'.1]'(by omega)).map (fun x =>
            (x.1 : ℤ) * (((x.2.getD (g.2.getD ia 0) 0 : ℕ) : ℤ) - (Dv : ℤ)) *
              (((x.2.getD (g.2.getD ib 0) 0 : ℕ) : ℤ) - (Dv : ℤ)))).sum)
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun s _ => ?_
        -- Helper: for any `i < dim`, relate column `g.2.getD i 0` of `B[σ s]` to column `i` of `B[s]`!
        have hcol_rel : ∀ i (hi : i < dim),
            let i' := g.2.getD i 0
            let xs_s : List ℕ := (B[s.1]'(by omega)).map (fun x => x.2.getD i 0)
            let ys_s : List ℕ := (B[(σ s).1]'(by omega)).map (fun x => x.2.getD i' 0)
            xs_s.length = sliceSpec[s.1]'(s.isLt) ∧
            ys_s.length = sliceSpec[s.1]'(s.isLt) ∧
            ∀ l (hl : l < sliceSpec[s.1]'(s.isLt)),
              if (gsl0[s.1]'(by omega)).2 then
                (((ys_s.getD l 0 : ℕ) : ℤ) - (Dv : ℤ)) = -((((xs_s.getD l 0 : ℕ) : ℤ) - (Dv : ℤ)))
              else
                ys_s.getD l 0 = xs_s.getD l 0 := by
          intro i hi
          set i' := g.2.getD i 0
          have hi_pf : i < g.2.length := by omega
          have hi'_eq : i' = g.2[i]'hi_pf := List.getD_eq_getElem g.2 0 hi_pf
          obtain ⟨hi'_lt, _, hslice_ok⟩ := hcols_ok i hi_pf
          rw [← hi'_eq] at hi'_lt hslice_ok
          have hpCol_i' : btGet d_log i' pColBT = pCols.getD i' 0 := by
            have hi'2 : i' < 2 ^ d_log := lt_of_lt_of_le hi'_lt hdim_pow'
            rw [btGet_eq_get d_log i' pColBT hi'2, btOfList_get 0 d_log pCols i' hi'2]
          -- Express `unpackSlices sMasks (pCols.getD idx 0)` via `B`!
          have hunpack_col : ∀ idx (hidx : idx < dim),
              unpackSlices sMasks (pCols.getD idx 0) =
                (B.map (fun blk => packNats chunkW (blk.map (fun x => x.2.getD idx 0)))) := by
            intro idx hidx
            rw [hpCols_eq idx hidx]
            have hcol_len : ((unpackPVecs dim packW pVecs).map (fun x => x.2.getD idx 0)).reverse.length = pVecs.length := by
              simp [unpackPVecs]
            rw [unpackSlices_packNats chunkW sliceSpec _ (hsum_spec.trans hcol_len.symm) (hcol_vec_lt idx hidx)]
            have hrev_map : ((unpackPVecs dim packW pVecs).map (fun x => x.2.getD idx 0)).reverse =
                V_rev.map (fun x => x.2.getD idx 0) := by
              simp [V_rev, List.map_reverse]
            rw [hrev_map, splitByLengths_map, List.map_map]
            rfl
          have hget_s := hslice_ok s.1 (by simp [hgsl_len, s.isLt])
          dsimp only at hget_s
          have hcfg_s : (gsl0.map (fun (src, isFlip) =>
              (src, isFlip, flipConst (sliceSpec.getD src 0) Dv chunkW)))[s.1]'(by simp; omega) =
              ((σ s).1, (gsl0[s.1]'(by omega)).2, flipConst (sliceSpec[s.1]'(s.isLt)) Dv chunkW) := by
            simp only [List.getElem_map]
            have hsp : sliceSpec.getD (gsl0[s.1]'(by omega)).1 0 = sliceSpec.getD s.1 0 := by
              simpa using (hmeta_spec s.1 (by omega)).2.1
            rw [hsp, List.getD_eq_getElem _ _ s.isLt]
            rfl
          rw [hcfg_s] at hget_s
          have hci_eq : (unpackSlices sMasks (pCols.getD i 0)).getD s.1 0 =
              packNats chunkW ((B[s.1]'(by omega)).map (fun x => x.2.getD i 0)) := by
            rw [hunpack_col i hi, List.getD_eq_getElem _ _ (by simp [hB_len])]
            simp
          have hcj_eq : btGet s_log (σ s).1 (btOfList 0 s_log (unpackSlices sMasks (btGet d_log i' pColBT))) =
              packNats chunkW ((B[(σ s).1]'(by omega)).map (fun x => x.2.getD i' 0)) := by
            rw [hpCol_i', hunpack_col i' hi'_lt]
            have hs2 : (σ s).1 < 2 ^ s_log := lt_of_lt_of_le (σ s).isLt hs_log_pow'
            rw [btGet_eq_get s_log (σ s).1 _ hs2, btOfList_get 0 s_log _ (σ s).1 hs2]
            rw [List.getD_eq_getElem _ _ (by simp [List.length_map, hB_len])]
            simp
          rw [hci_eq, hcj_eq] at hget_s
          have hxs_len : ((B[s.1]'(by omega)).map (fun x => x.2.getD i 0)).length = sliceSpec[s.1]'(s.isLt) := by
            rw [List.length_map, splitByLengths_elem_length sliceSpec V_rev (by omega) s.1 s.isLt]
          have hys_len : ((B[(σ s).1]'(by omega)).map (fun x => x.2.getD i' 0)).length = sliceSpec[s.1]'(s.isLt) := by
            rw [List.length_map, splitByLengths_elem_length sliceSpec V_rev (by omega) (σ s).1 (σ s).isLt]
            have hsp := (hmeta_spec s.1 (by omega)).2.1
            simp only [zero_add] at hsp
            change sliceSpec.getD (σ s).1 0 = sliceSpec.getD s.1 0 at hsp
            rw [List.getD_eq_getElem _ _ (σ s).isLt, List.getD_eq_getElem _ _ s.isLt] at hsp
            exact hsp
          have hxs_lt : ∀ v ∈ (B[s.1]'(by omega)).map (fun x => x.2.getD i 0), v < 2 ^ chunkW := by
            intro v hv
            rw [List.mem_map] at hv
            rcases hv with ⟨x, hx, rfl⟩
            have hx_rev : x ∈ V_rev := by rw [← hB_flat]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx⟩
            have hx_orig : x ∈ unpackPVecs dim packW pVecs := List.mem_reverse.mp hx_rev
            have ha_lt : i < x.2.length := by rw [(hvecs_bd x hx_orig).1]; exact hi
            rw [List.getD_eq_getElem _ _ ha_lt]
            have hv_le : x.2[i]'ha_lt ≤ 2 * Dv := (hvecs_bd x hx_orig).2 _ (List.getElem_mem ha_lt)
            omega
          have hys_lt : ∀ v ∈ (B[(σ s).1]'(by omega)).map (fun x => x.2.getD i' 0), v < 2 ^ chunkW := by
            intro v hv
            rw [List.mem_map] at hv
            rcases hv with ⟨x, hx, rfl⟩
            have hx_rev : x ∈ V_rev := by rw [← hB_flat]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx⟩
            have hx_orig : x ∈ unpackPVecs dim packW pVecs := List.mem_reverse.mp hx_rev
            have ha_lt : i' < x.2.length := by rw [(hvecs_bd x hx_orig).1]; exact hi'_lt
            rw [List.getD_eq_getElem _ _ ha_lt]
            have hv_le : x.2[i']'ha_lt ≤ 2 * Dv := (hvecs_bd x hx_orig).2 _ (List.getElem_mem ha_lt)
            omega
          refine ⟨hxs_len, hys_len, fun l hl => ?_⟩
          let xs_l : List ℕ := (B[s.1]'(by omega)).map (fun x => x.2.getD i 0)
          let ys_l : List ℕ := (B[(σ s).1]'(by omega)).map (fun x => x.2.getD i' 0)
          rw [List.getD_eq_getElem ys_l 0 (by rw [hys_len]; exact hl),
            List.getD_eq_getElem xs_l 0 (by rw [hxs_len]; exact hl)]
          cases hfl : (gsl0[s.1]'(by omega)).2 <;>
            simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hget_s ⊢
          · have heq_l := packNats_inj _ _ (by rw [hys_len, hxs_len]) hys_lt hxs_lt hget_s
            have hg := congrArg (fun ll : List ℕ => ll.getD l 0) heq_l
            rw [List.getD_eq_getElem ys_l 0 (by rw [hys_len]; exact hl),
              List.getD_eq_getElem xs_l 0 (by rw [hxs_len]; exact hl)] at hg
            exact hg
          · rw [flipConst_eq_packNats, packNats_add _ _ _ (by omega)] at hget_s
            have hzip_lt : ∀ z ∈ List.zipWith (· + ·)
                ((B[(σ s).1]'(by omega)).map (fun x => x.2.getD i' 0))
                ((B[s.1]'(by omega)).map (fun x => x.2.getD i 0)), z < 2 ^ chunkW := by
              intro z hz
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
              simp only [List.getElem_zipWith]
              have hy_mem : ((B[(σ s).1]'(by omega)).map (fun x => x.2.getD i' 0))[k]'(by
                simp only [List.length_zipWith] at hk; omega) ∈
                (B[(σ s).1]'(by omega)).map (fun x => x.2.getD i' 0) := List.getElem_mem _
              have hx_mem : ((B[s.1]'(by omega)).map (fun x => x.2.getD i 0))[k]'(by
                simp only [List.length_zipWith] at hk; omega) ∈
                (B[s.1]'(by omega)).map (fun x => x.2.getD i 0) := List.getElem_mem _
              have hy_2dv : ((B[(σ s).1]'(by omega)).map (fun x => x.2.getD i' 0))[k]'(by
                simp only [List.length_zipWith] at hk; omega) ≤ 2 * Dv := by
                rcases List.mem_map.mp hy_mem with ⟨x, hx, hxe⟩
                have hx_rev : x ∈ V_rev := by rw [← hB_flat]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx⟩
                have hx_orig : x ∈ unpackPVecs dim packW pVecs := List.mem_reverse.mp hx_rev
                have hlt : i' < x.2.length := by rw [(hvecs_bd x hx_orig).1]; exact hi'_lt
                rw [← hxe, List.getD_eq_getElem _ _ hlt]
                exact (hvecs_bd x hx_orig).2 _ (List.getElem_mem hlt)
              have hx_2dv : ((B[s.1]'(by omega)).map (fun x => x.2.getD i 0))[k]'(by
                simp only [List.length_zipWith] at hk; omega) ≤ 2 * Dv := by
                rcases List.mem_map.mp hx_mem with ⟨x, hx, hxe⟩
                have hx_rev : x ∈ V_rev := by rw [← hB_flat]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx⟩
                have hx_orig : x ∈ unpackPVecs dim packW pVecs := List.mem_reverse.mp hx_rev
                have hlt : i < x.2.length := by rw [(hvecs_bd x hx_orig).1]; exact hi
                rw [← hxe, List.getD_eq_getElem _ _ hlt]
                exact (hvecs_bd x hx_orig).2 _ (List.getElem_mem hlt)
              omega
            have hrep_lt : ∀ z ∈ List.replicate (sliceSpec[s.1]'(s.isLt)) (2 * Dv), z < 2 ^ chunkW := by
              intro z hz; obtain rfl := List.eq_of_mem_replicate hz; omega
            have heq_l := packNats_inj _ _
              (by rw [List.length_zipWith, hys_len, hxs_len, min_self, List.length_replicate])
              hzip_lt hrep_lt hget_s
            have hg := congrArg (fun ll : List ℕ => ll.getD l 0) heq_l
            rw [List.getD_eq_getElem _ _ (by rw [List.length_zipWith, hys_len, hxs_len, min_self]; exact hl),
              List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hl),
              List.getElem_zipWith, List.getElem_replicate] at hg
            change ys_l[l]'(by rw [hys_len]; exact hl) + xs_l[l]'(by rw [hxs_len]; exact hl) = 2 * Dv at hg
            omega
        -- Also show weights of `B[σ s]` and `B[s]` are identical!
        have hw_eq : (B[(σ s).1]'(by omega)).map Prod.fst = (B[s.1]'(by omega)).map Prod.fst := by
          have hw_def : sliceW = B.map (List.map Prod.fst) := by
            have hmp : pVecs.reverse.map Prod.fst = V_rev.map Prod.fst := by
              simp [V_rev, unpackPVecs, List.map_reverse, List.map_map, Function.comp_def]
            rw [show sliceW = splitByLengths sliceSpec (pVecs.reverse.map Prod.fst) from rfl, hmp,
              splitByLengths_map]
          have hw_meta : sliceW.getD (σ s).1 [] = sliceW.getD s.1 [] := by
            simpa [σ, σ_fn] using (hmeta_spec s.1 (by omega)).2.2
          have hsw_len : sliceW.length = S := by rw [hw_def, List.length_map, hB_len]
          rw [List.getD_eq_getElem _ _ (by rw [hsw_len]; exact (σ s).isLt),
            List.getD_eq_getElem _ _ (by rw [hsw_len]; exact s.isLt)] at hw_meta
          simpa [hw_def] using hw_meta
        -- Now match `B[σ s]` and `B[s]` elementwise by index `l < m_s`!
        obtain ⟨hxa_len, hya_len, ha_rel⟩ := hcol_rel ia hia
        obtain ⟨hxb_len, hyb_len, hb_rel⟩ := hcol_rel ib hib
        have hB_len1 : (B[(σ s).1]'(by omega)).length = sliceSpec[s.1]'(s.isLt) := by
          simpa using hya_len
        have hB_len2 : (B[s.1]'(by omega)).length = sliceSpec[s.1]'(s.isLt) := by
          simpa using hxa_len
        have hsum_fin : ∀ (L : List (ℕ × List ℕ)) (f : ℕ × List ℕ → ℤ) (m : ℕ) (hm : L.length = m),
            (L.map f).sum = ∑ l : Fin m, f (L[l.1]'(by omega)) := by
          intro L f m hm; subst hm
          clear hya_len hxa_len hyb_len hxb_len ha_rel hb_rel hw_eq hB_len1 hB_len2
          induction L with
          | nil => simp
          | cons z zs ihz =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
            rw [ihz]; rfl
        rw [hsum_fin _ _ _ hB_len1, hsum_fin _ _ _ hB_len2]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hwl : ((B[(σ s).1]'(by omega))[l.1]'(by omega)).1 =
            ((B[s.1]'(by omega))[l.1]'(by omega)).1 := by
          have hget := congrArg (fun ll : List ℕ => ll.getD l.1 0) hw_eq
          rw [List.getD_eq_getElem _ _ (by simp [hB_len1, l.isLt]),
            List.getD_eq_getElem _ _ (by simp [hB_len2, l.isLt])] at hget
          simpa using hget
        have hal := ha_rel l.1 l.isLt
        have hbl := hb_rel l.1 l.isLt
        let xs_a : List ℕ := (B[s.1]'(by omega)).map (fun x => x.2.getD ia 0)
        let ys_a : List ℕ := (B[(σ s).1]'(by omega)).map (fun x => x.2.getD (g.2.getD ia 0) 0)
        let xs_b : List ℕ := (B[s.1]'(by omega)).map (fun x => x.2.getD ib 0)
        let ys_b : List ℕ := (B[(σ s).1]'(by omega)).map (fun x => x.2.getD (g.2.getD ib 0) 0)
        rw [List.getD_eq_getElem ys_a 0 (by rw [hya_len]; exact l.isLt),
          List.getD_eq_getElem xs_a 0 (by rw [hxa_len]; exact l.isLt)] at hal
        rw [List.getD_eq_getElem ys_b 0 (by rw [hyb_len]; exact l.isLt),
          List.getD_eq_getElem xs_b 0 (by rw [hxb_len]; exact l.isLt)] at hbl
        simp only [ys_a, xs_a, ys_b, xs_b, List.getElem_map] at hal hbl
        rw [hwl]
        cases hfl : (gsl0[s.1]'(by omega)).2 <;>
          simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hal hbl
        · rw [hal, hbl]
        · rw [hal, hbl]; ring
      · exact ih gsls hlen hchk.2 g hg_tail

lemma lift_gens_inv_to_autSteps {k dim d_log : ℕ}
    {gens : List (List ℕ × List ℕ)}
    {autSteps : List (List ℕ × List ℕ × Option (ℕ × ℕ))}
    {f : ℕ → ℕ → ℤ}
    (hdim_pow : dim ≤ 2 ^ d_log)
    (hchk : checkAutStepsAux k dim d_log (gens.map Prod.fst)
      (gens.map (fun g => btOfList dim d_log g.2)) autSteps 0 autSteps = true)
    (hgens : ∀ g ∈ gens, g.2.length = dim ∧ (∀ x ∈ g.2, x < dim) ∧
      ∀ ia ib, ia < dim → ib < dim → f (g.2.getD ia 0) (g.2.getD ib 0) = f ia ib) :
    ∀ st ∈ autSteps, ∀ ia ib, ia < dim → ib < dim →
      f (st.2.1.getD ia 0) (st.2.1.getD ib 0) = f ia ib := by
  have hstep : ∀ idx (hidx : idx < autSteps.length),
      let pf := (autSteps[idx]).2.1
      pf.length = dim ∧ (∀ x ∈ pf, x < dim) ∧
      ∀ ia ib, ia < dim → ib < dim → f (pf.getD ia 0) (pf.getD ib 0) = f ia ib := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
      intro hidx
      have hrow := checkAutStepsAux_nth hchk idx hidx
      simp only [zero_add] at hrow
      rcases helem : autSteps[idx] with ⟨pv, pf, step⟩
      rw [helem] at hrow
      dsimp only at hrow
      rcases hrow with ⟨hpf_len, hpf_lt, hstep_eq⟩
      refine ⟨hpf_len, hpf_lt, ?_⟩
      cases step with
      | none =>
        rcases hstep_eq with ⟨_, _, rfl⟩
        intro ia ib hia hib
        rw [List.getD_eq_getElem _ _ (by simp [hia]),
          List.getD_eq_getElem _ _ (by simp [hib]), List.getElem_range, List.getElem_range]
      | some pg =>
        rcases pg with ⟨p_idx, g_idx⟩
        rcases hstep_eq with ⟨hp_lt, hg_lt, pv_p, pf_p, st_p, pv_g, pfTree_g, hp_eq, _, hgt_eq, _, hpf_map⟩
        have hlen_g : gens.length = (gens.map Prod.fst).length := by simp
        have hg_lt' : g_idx < gens.length := by omega
        have hp_lt' : p_idx < autSteps.length := by omega
        have ih_p := ih p_idx hp_lt hp_lt'
        have hp_at : autSteps[p_idx]'hp_lt' = (pv_p, pf_p, st_p) := by
          rw [List.getElem?_eq_getElem hp_lt'] at hp_eq
          exact Option.some.inj hp_eq
        rw [hp_at] at ih_p
        dsimp only at ih_p
        have hg_mem : gens[g_idx]'hg_lt' ∈ gens := List.getElem_mem _
        have hgen_ok := hgens _ hg_mem
        have htree_eq : pfTree_g = btOfList dim d_log (gens[g_idx]'hg_lt').2 := by
          rw [List.getElem?_eq_getElem (by simp [hg_lt']) ] at hgt_eq
          simpa using (Option.some.inj hgt_eq).symm
        intro ia ib hia hib
        have hia_p : ia < pf_p.length := by omega
        have hib_p : ib < pf_p.length := by omega
        set ia' := pf_p[ia]'hia_p
        set ib' := pf_p[ib]'hib_p
        have hia'_lt : ia' < dim := ih_p.2.1 ia' (List.getElem_mem _)
        have hib'_lt : ib' < dim := ih_p.2.1 ib' (List.getElem_mem _)
        have hia_get : pf.getD ia 0 = (gens[g_idx]'hg_lt').2.getD ia' 0 := by
          rw [List.getD_eq_getElem _ _ (by rw [hpf_map, List.length_map]; exact hia_p)]
          simp only [hpf_map, List.getElem_map, htree_eq]
          have hpow1 : ia' < 2 ^ d_log := lt_of_lt_of_le hia'_lt hdim_pow
          rw [btGet_eq_get d_log ia' _ hpow1, btOfList_get dim d_log _ ia' hpow1]
          rw [List.getD_eq_getElem _ _ (by rw [hgen_ok.1]; exact hia'_lt),
            List.getD_eq_getElem _ _ (by rw [hgen_ok.1]; exact hia'_lt)]
        have hib_get : pf.getD ib 0 = (gens[g_idx]'hg_lt').2.getD ib' 0 := by
          rw [List.getD_eq_getElem _ _ (by rw [hpf_map, List.length_map]; exact hib_p)]
          simp only [hpf_map, List.getElem_map, htree_eq]
          have hpow2 : ib' < 2 ^ d_log := lt_of_lt_of_le hib'_lt hdim_pow
          rw [btGet_eq_get d_log ib' _ hpow2, btOfList_get dim d_log _ ib' hpow2]
          rw [List.getD_eq_getElem _ _ (by rw [hgen_ok.1]; exact hib'_lt),
            List.getD_eq_getElem _ _ (by rw [hgen_ok.1]; exact hib'_lt)]
        rw [hia_get, hib_get, hgen_ok.2.2 ia' ib' hia'_lt hib'_lt]
        have hia_p' : pf_p.getD ia 0 = ia' := List.getD_eq_getElem _ _ hia_p
        have hib_p' : pf_p.getD ib 0 = ib' := List.getD_eq_getElem _ _ hib_p
        rw [← hia_p', ← hib_p']
        exact ih_p.2.2 ia ib hia hib
  intro st hst ia ib hia hib
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hst
  exact (hstep idx hidx).2.2 ia ib hia hib

end PackedCosetSlices


end Erdos23
