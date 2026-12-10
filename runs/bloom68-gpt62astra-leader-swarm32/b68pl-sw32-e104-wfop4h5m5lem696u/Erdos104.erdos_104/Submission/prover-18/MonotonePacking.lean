import Submission.GridIncidence

/-! # Disjoint dense blocks on a repeated roster for ordered incidence traces

In a three-role configuration, the left and right sites have distinct integer
ranks below `n`. For each middle site the true pairs of extreme ranks are a
union of boundedly many monotone traces. Consecutive rank windows in the two
outer roles then contain many disjoint dense blocks with one common right
window. No group configuration, progressions, or incidence theorem is used.
-/

open Finset

namespace Erdos104.MonotonePacking

/-- Pick many cells with pairwise disjoint active rosters. -/
theorem disjoint_pack {α β : Type*} (I : Finset α) (roster : α → Finset β) (s r : ℕ)
    [DecidableEq β] (hsize : ∀ i ∈ I, (roster i).card ≤ s)
    (hhit : ∀ b, (I.filter (fun i ↦ b ∈ roster i)).card ≤ r) :
    ∃ U ⊆ I, (∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (roster i) (roster j)) ∧
      I.card ≤ (s*r+1)*U.card := by
  classical
  revert hsize hhit
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro hsize hhit
    rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · exact ⟨∅,by simp,by simp,by simp⟩
    let bad := insert i ((roster i).biUnion fun b ↦ I.filter (fun j ↦ b ∈ roster j))
    have hbad : bad.card ≤ s*r+1 := by
      calc
        _ ≤ ((roster i).biUnion fun b ↦ I.filter (fun j ↦ b ∈ roster j)).card + 1 :=
          card_insert_le ..
        _ ≤ (∑ b ∈ roster i, (I.filter (fun j ↦ b ∈ roster j)).card) + 1 := by
          gcongr; exact card_biUnion_le
        _ ≤ (∑ _b ∈ roster i, r) + 1 := by gcongr with b _; exact hhit b
        _ ≤ _ := by simp; exact Nat.mul_le_mul_right _ (hsize _ hi)
    let V := I \ bad
    have hVI : V ⊆ I := sdiff_subset
    have hiV : i ∉ V := fun h ↦ (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have hV : V ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨hVI, fun eq ↦ hiV (eq ▸ hi)⟩
    obtain ⟨J,hJ,hdis,hcnt⟩ := ih V hV (fun j hj ↦ hsize _ (hVI hj)) (fun b ↦
      (card_le_card (filter_subset_filter _ hVI)).trans (hhit b))
    have hiJ : i ∉ J := fun hij ↦ hiV (hJ hij)
    have hdj (j : α) (hj : j ∈ J) : Disjoint (roster i) (roster j) := by
      apply Finset.disjoint_left.mpr; intro b hb hb'
      exact (mem_sdiff.mp (hJ hj)).2 (mem_insert_of_mem (mem_biUnion.mpr
        ⟨b,hb,mem_filter.mpr ⟨hVI (hJ hj),hb'⟩⟩))
    refine ⟨insert i J, insert_subset hi (hJ.trans hVI), ?_, ?_⟩
    · intro j hj j' hj' hne
      rcases mem_insert.mp hj with rfl | h₁ <;> rcases mem_insert.mp hj' with rfl | h₂
      · exact False.elim (hne rfl)
      · exact hdj _ h₂
      · exact (hdj _ h₁).symm
      · exact hdis _ h₁ _ h₂ hne
    · have hU : I ⊆ V ∪ bad := by
        intro j hj; by_cases hb : j ∈ bad
        · exact mem_union_right _ hb
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,hb⟩)
      rw [card_insert_of_notMem hiJ, Nat.mul_add, Nat.mul_one]
      exact (card_le_card hU).trans (card_union_le _ _ |>.trans (Nat.add_le_add hcnt hbad))

/-- A single monotone chain hits at most twice the number of bins on an axis. -/
lemma chain_card {S : Finset (ℕ×ℕ)} (q : ℕ) (hS : ∀ p ∈ S, p.1 < q ∧ p.2 < q)
    (hc : gridChain S) : S.card ≤ 2*q := by
  rw [← card_range (2*q)]
  rcases hc with hc | hc
  · apply card_le_card_of_injOn fun p : ℕ×ℕ ↦ p.1+p.2
    · intro p hp; obtain ⟨h1,h2⟩ := hS p hp; exact mem_range.mpr (by dsimp; omega)
    · intro p hp r hr h; dsimp only at h
      rcases hc _ hp _ hr with hh | hh <;> obtain ⟨_,_⟩ := hh <;> exact Prod.ext (by omega) (by omega)
  · apply card_le_card_of_injOn fun p : ℕ×ℕ ↦ p.1+(q-(p.2+1))
    · intro p hp; obtain ⟨h1,h2⟩ := hS p hp; exact mem_range.mpr (by dsimp; omega)
    · intro p hp r hr h; dsimp only at h
      obtain ⟨hp1,hp2⟩ := hS p hp; obtain ⟨hr1,hr2⟩ := hS r hr
      rcases hc _ hp _ hr with hh | hh <;> obtain ⟨_,_⟩ := hh <;> exact Prod.ext (by omega) (by omega)

def block (k : ℕ) (p : ℕ × ℕ) := (p.1/k,p.2/k)

lemma chain_image_block {S : Finset (ℕ×ℕ)} (k : ℕ) (h : gridChain S) :
    gridChain (S.image (block k)) := by
  rcases h with h | h
  · left; intro p hp r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp; obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    rcases h _ ha _ hb with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left; exact ⟨Nat.div_le_div_right h1,Nat.div_le_div_right h2⟩
    · right; exact ⟨Nat.div_le_div_right h1,Nat.div_le_div_right h2⟩
  · right; intro p hp r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp; obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    rcases h _ ha _ hb with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left; exact ⟨Nat.div_le_div_right h1,Nat.div_le_div_right h2⟩
    · right; exact ⟨Nat.div_le_div_right h1,Nat.div_le_div_right h2⟩

/-- Visit bound for a union of increasing/decreasing pieces in the `n×n` rank square. -/
theorem blocks_covered {S : Finset (ℕ×ℕ)} {n L : ℕ} (k : ℕ)
    (hS : ∀ p ∈ S, p.1 < n ∧ p.2 < n)
    (hp : ∃ pieces : Finset (Finset (ℕ×ℕ)), pieces.card ≤ L ∧ S ⊆ pieces.biUnion id ∧
      ∀ P ∈ pieces, P ⊆ S ∧ gridChain P) :
    (S.image (block k)).card ≤ 2*L*(n/k+1) := by
  classical
  obtain ⟨pieces,hL,hcover,hpc⟩ := hp
  have hq (i : ℕ) (hi : i < n) : i/k < n/k+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)
  calc
    _ ≤ (pieces.biUnion (fun P ↦ P.image (block k))).card := by
      apply card_le_card; intro p hp; obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨P,hP,hx'⟩ := mem_biUnion.mp (hcover hx)
      exact mem_biUnion.mpr ⟨P,hP,mem_image_of_mem _ hx'⟩
    _ ≤ ∑ P ∈ pieces, (P.image (block k)).card := card_biUnion_le
    _ ≤ ∑ _P ∈ pieces, 2*(n/k+1) := by
      apply sum_le_sum; intro P hP
      apply chain_card _ _ (chain_image_block k (hpc _ hP).2)
      intro u hu; obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact ⟨hq _ (hS _ ((hpc _ hP).1 hx)).1,hq _ (hS _ ((hpc _ hP).1 hx)).2⟩
    _ = pieces.card*(2*(n/k+1)) := by simp
    _ ≤ L*(2*(n/k+1)) := Nat.mul_le_mul_right _ hL
    _ = _ := by ring

/-- Numerical assembly for a rectangular catalogue of cells. `D` is the inverse
mark density, `d` the pair cap, `L` the number of pieces, `k` the block width.
The result finds a *fixed* column and many rows with disjoint middle rosters. -/
theorem pack_cells {β : Type*} [DecidableEq β] (I J : Finset ℕ)
    (Y : ℕ → ℕ → Finset β) (m : ℕ → ℕ → ℕ) (n D L d k q : ℕ)
    (hn : 0 < n) (_hk : 0 < k) (hq : q*k ≤ 2*n)
    (hi : I.card ≤ q) (hj : J.card ≤ q) (hj' : J.Nonempty)
    (hden : n^2 ≤ D * ∑ j ∈ J, ∑ i ∈ I, m i j)
    (hcap : ∀ j ∈ J, ∀ i ∈ I, m i j ≤ d*k^2)
    (hsum : ∑ j ∈ J, ∑ i ∈ I, (Y i j).card ≤ 2*L*q*n)
    (hcol : ∀ j ∈ J, ∀ y, (I.filter (fun i ↦ y ∈ Y i j)).card ≤ d*k) :
    ∃ j ∈ J, ∃ U ⊆ I,
      n ≤ 4*D*d*k*((16*D*d*(L+1)*k)*(d*k)+1)*U.card ∧
      (∀ i ∈ U, k^2 ≤ 16*D*m i j ∧ (Y i j).card ≤ 16*D*d*(L+1)*k) ∧
      (∀ i ∈ U, ∀ i' ∈ U, i ≠ i' → Disjoint (Y i j) (Y i' j)) := by
  classical
  let good i j := k^2 ≤ 16*D*m i j ∧ (Y i j).card ≤ 16*D*d*(L+1)*k
  let G j := I.filter (fun i ↦ good i j)
  let W := 16*D*(L+1)*(d*k^2)
  have he (j : ℕ) (hjJ : j ∈ J) (i : ℕ) (hiI : i ∈ I) :
      16*D*(L+1)*m i j ≤ (L+1)*k^2 + k*(Y i j).card + W*(if good i j then 1 else 0) := by
    by_cases hg : good i j
    · rw [if_pos hg,Nat.mul_one]; exact (Nat.mul_le_mul_left _ (hcap j hjJ i hiI)).trans (Nat.le_add_left ..)
    rw [if_neg hg, Nat.mul_zero, Nat.add_zero]
    by_cases hlow : k^2 ≤ 16*D*m i j
    · have hh : 16*D*d*(L+1)*k ≤ (Y i j).card := le_of_lt (lt_of_not_ge (fun h ↦ hg ⟨hlow,h⟩))
      calc
        _ ≤ 16*D*(L+1)*(d*k^2) := Nat.mul_le_mul_left _ (hcap _ hjJ _ hiI)
        _ = k*(16*D*d*(L+1)*k) := by ring
        _ ≤ k*(Y i j).card := Nat.mul_le_mul_left _ hh
        _ ≤ _ := Nat.le_add_left ..
    · calc
        _ = (L+1)*(16*D*m i j) := by ring
        _ ≤ (L+1)*k^2 := Nat.mul_le_mul_left _ (le_of_lt (lt_of_not_ge hlow))
        _ ≤ _ := Nat.le_add_right ..
  have hbudget : 16*D*(L+1)*(∑ j ∈ J, ∑ i ∈ I, m i j) ≤
      I.card*J.card*((L+1)*k^2) + k*(∑ j ∈ J, ∑ i ∈ I, (Y i j).card) + W*(∑ j ∈ J, (G j).card) := by
    calc
      _ = ∑ j ∈ J, ∑ i ∈ I, 16*D*(L+1)*m i j := by simp only [mul_sum]
      _ ≤ ∑ j ∈ J, ∑ i ∈ I, ((L+1)*k^2+k*(Y i j).card+W*(if good i j then 1 else 0)) :=
        sum_le_sum fun j hjJ ↦ sum_le_sum fun i hiI ↦ he _ hjJ _ hiI
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, G, sum_const, smul_eq_mul, card_filter]
        ring
  obtain ⟨j,hjJ,hjmax⟩ := J.exists_max_image (fun j ↦ (G j).card) hj'
  have hsG : ∑ z ∈ J, (G z).card ≤ q*(G j).card := by
    calc
      _ ≤ ∑ _z ∈ J, (G j).card := sum_le_sum hjmax
      _ ≤ _ := by simp; exact Nat.mul_le_mul_right _ hj
  have hpoor : I.card*J.card*((L+1)*k^2) ≤ (L+1)*(4*n^2) := by
    calc
      _ ≤ q*q*((L+1)*k^2) := by gcongr
      _ = (L+1)*(q*k)^2 := by ring
      _ ≤ (L+1)*(2*n)^2 := by gcongr
      _ = _ := by ring
  have hbig : k*(∑ z ∈ J, ∑ i ∈ I, (Y i z).card) ≤ (L+1)*(4*n^2) := by
    calc
      _ ≤ k*(2*L*q*n) := Nat.mul_le_mul_left _ hsum
      _ = 2*L*(q*k)*n := by ring
      _ ≤ 2*(L+1)*(2*n)*n := by gcongr; omega
      _ = _ := by ring
  have hgood : 8*(L+1)*n^2 ≤ W*(∑ z ∈ J, (G z).card) := by
    have hdn := Nat.mul_le_mul_left (16*(L+1)) hden
    nlinarith only [hbudget,hpoor,hbig,hdn]
  have hcount : n ≤ 4*D*d*k*(G j).card := by
    have htmp : (8*(L+1)*n)*n ≤ (8*(L+1)*n)*(4*D*d*k*(G j).card) := by
      calc
        _ = 8*(L+1)*n^2 := by ring
        _ ≤ W*_ := hgood
        _ ≤ W*(q*(G j).card) := Nat.mul_le_mul_left _ hsG
        _ = 16*D*(L+1)*d*k*(G j).card*(q*k) := by dsimp [W]; ring
        _ ≤ 16*D*(L+1)*d*k*(G j).card*(2*n) := Nat.mul_le_mul_left _ hq
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left htmp (by positivity)
  obtain ⟨U,hU,hdis,hcnt⟩ := disjoint_pack (G j) (fun i ↦ Y i j) _ _
    (fun i h ↦ ((mem_filter.mp h).2 : good i j).2) (fun y ↦
      (card_le_card (filter_subset_filter _ (filter_subset (s := I) _))).trans (hcol _ hjJ y))
  refine ⟨j,hjJ,U,hU.trans (filter_subset ..), ?_, fun i hi ↦ (mem_filter.mp (hU hi)).2,hdis⟩
  exact (hcount.trans (Nat.mul_le_mul_left _ hcnt)).trans_eq (Nat.mul_assoc ..).symm

/-- A consecutive block of rank values. -/
def window (k i : ℕ) : Finset ℕ := (range k).image (fun r ↦ i*k+r)
lemma window_card (k i : ℕ) : (window k i).card ≤ k := (card_image_le.trans (card_range k).le)
lemma mem_window {k i a : ℕ} (hk : 0 < k) (h : a/k=i) : a ∈ window k i := by
  subst i
  exact mem_image.mpr ⟨a%k,mem_range.mpr (Nat.mod_lt _ hk),by simpa [Nat.mul_comm] using Nat.div_add_mod a k⟩

def tile {E : Type*} (M : Finset E) (pos : E → ℕ×ℕ) (k i j : ℕ) :=
  M.filter (fun e ↦ block k (pos e) = (i,j))

def roster {E β : Type*} [DecidableEq β] (M : Finset E) (pos : E → ℕ×ℕ)
    (b : E → β) (k i j : ℕ) := (tile M pos k i j).image b

private lemma fibres {E α : Type*} [DecidableEq α] (M : Finset E) (f : E → α) (A : Finset α)
    (hA : ∀ e ∈ M, f e ∈ A) (d : ℕ) (hd : ∀ a ∈ A, (M.filter (fun e ↦ f e = a)).card ≤ d) :
    M.card ≤ A.card*d := by
  calc
    M.card = ∑ a ∈ A, (M.filter (fun e ↦ f e = a)).card := card_eq_sum_card_fiberwise hA
    _ ≤ ∑ _a ∈ A, d := sum_le_sum hd
    _ = _ := by simp

/-- Main finite repeated-block theorem. Ranks are less than `n`; each right rank
and middle label pair occurs on at most `d` true marks, as does each pair of
extreme ranks. A width `k` column supports at least `n / O_{D,d,L}(k³)`
disjoint dense rows, each with `Ω_D(k²)` true marks on `O_{D,d,L}(k)` labels.
All marks and rosters in the conclusion use the original labels. -/
theorem blocks {E β : Type*} [DecidableEq β] (M : Finset E) (B : Finset β)
    (pos : E → ℕ×ℕ) (b : E → β) {n D L d k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hden : n^2 ≤ D*M.card) (hB : B.card ≤ n) (hb : ∀ e ∈ M, b e ∈ B)
    (hr : ∀ e ∈ M, (pos e).1 < n ∧ (pos e).2 < n)
    (hxz : ∀ p : ℕ×ℕ, (M.filter (fun e ↦ pos e = p)).card ≤ d)
    (hyz : ∀ y : β, ∀ z, (M.filter (fun e ↦ b e = y ∧ (pos e).2 = z)).card ≤ d)
    (hc : ∀ y ∈ B, let S := (M.filter (fun e ↦ b e = y)).image pos;
      ∃ pieces : Finset (Finset (ℕ×ℕ)), pieces.card ≤ L ∧ S ⊆ pieces.biUnion id ∧
        ∀ P ∈ pieces, P ⊆ S ∧ gridChain P) :
    ∃ j < n/k+1, ∃ U ⊆ range (n/k+1),
      n ≤ 4*D*d*k*((16*D*d*(L+1)*k)*(d*k)+1)*U.card ∧
      (∀ i ∈ U, k^2 ≤ 16*D*(tile M pos k i j).card ∧
        (roster M pos b k i j).card ≤ 16*D*d*(L+1)*k) ∧
      (∀ i ∈ U, ∀ i' ∈ U, i ≠ i' → Disjoint (roster M pos b k i j) (roster M pos b k i' j)) := by
  classical
  let q := n/k+1
  let I := range q
  let cells := I ×ˢ I
  let m i j := (tile M pos k i j).card
  let Y := roster M pos b k
  let S y := (M.filter (fun e ↦ b e = y)).image pos
  have hqk : q*k ≤ 2*n := by
    dsimp [q]; rw [Nat.add_mul,Nat.one_mul]
    have := Nat.mul_div_le n k
    nlinarith only [this,hkn]
  have hh {x : ℕ} (hx : x < n) : x/k ∈ I := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx.le))
  have hcpos (e : E) (he : e ∈ M) : block k (pos e) ∈ cells :=
    mem_product.mpr ⟨hh (hr e he).1,hh (hr e he).2⟩
  have hm : ∑ j ∈ I, ∑ i ∈ I, m i j = M.card := by
    rw [sum_comm]
    simpa only [cells, sum_product, tile, m] using
      (card_eq_sum_card_fiberwise (s:=M) (t:=cells) (f:=fun e ↦ block k (pos e)) hcpos).symm
  have hcap (j i : ℕ) : m i j ≤ d*k^2 := by
    let A := window k i ×ˢ window k j
    calc
      _ ≤ A.card*d := fibres _ pos A (fun e he ↦ by
        have h := (mem_filter.mp he).2
        exact mem_product.mpr ⟨mem_window hk (congrArg Prod.fst h), mem_window hk (congrArg Prod.snd h)⟩)
        d (fun p _ ↦ (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (hxz p))
      _ ≤ (k*k)*d := by dsimp [A]; rw [card_product]; gcongr <;> apply window_card
      _ = _ := by ring
  have hyinc (i j : ℕ) : Y i j ⊆ B := by
    intro y hy; obtain ⟨e,he,rfl⟩ := mem_image.mp hy; exact hb _ (mem_filter.mp he).1
  have htest (y : β) : cells.filter (fun p ↦ y ∈ Y p.1 p.2) ⊆ (S y).image (block k) := by
    intro p hp; obtain ⟨e,he,he'⟩ := mem_image.mp (mem_filter.mp hp).2
    exact mem_image.mpr ⟨pos e,mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp he).1,he'⟩),
      (mem_filter.mp he).2⟩
  have hcost (y : β) (hy : y ∈ B) : (cells.filter (fun p ↦ y ∈ Y p.1 p.2)).card ≤ 2*L*q := by
    apply (card_le_card (htest y)).trans
    apply blocks_covered k _ (hc _ hy)
    intro p hp; obtain ⟨e,he,rfl⟩ := mem_image.mp hp; exact hr _ (mem_filter.mp he).1
  have hsY : ∑ j ∈ I, ∑ i ∈ I, (Y i j).card ≤ 2*L*q*n := by
    calc
      _ = ∑ p ∈ cells, (Y p.1 p.2).card := by rw [sum_comm]; simp [cells, sum_product]
      _ = ∑ p ∈ cells, ∑ y ∈ B, (if y ∈ Y p.1 p.2 then 1 else 0) := by
        apply sum_congr rfl; intro p _
        rw [← card_filter]; congr 1; ext y
        exact ⟨fun h ↦ mem_filter.mpr ⟨hyinc _ _ h,h⟩, fun h ↦ (mem_filter.mp h).2⟩
      _ = ∑ y ∈ B, ∑ p ∈ cells, (if y ∈ Y p.1 p.2 then 1 else 0) := sum_comm
      _ ≤ ∑ _y ∈ B, 2*L*q := by
        apply sum_le_sum; intro y hy; rw [← card_filter]; exact hcost y hy
      _ ≤ _ := by simp; simpa [mul_comm] using Nat.mul_le_mul_right (2*L*q) hB
  have hcol (j : ℕ) (y : β) : (I.filter (fun i ↦ y ∈ Y i j)).card ≤ d*k := by
    let V := M.filter (fun e ↦ b e = y ∧ (pos e).2/k=j)
    have hsub : I.filter (fun i ↦ y ∈ Y i j) ⊆ V.image (fun e ↦ (pos e).1/k) := by
      intro i hi; obtain ⟨e,he,heq⟩ := mem_image.mp (mem_filter.mp hi).2
      have hh := (mem_filter.mp he).2
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,heq,congrArg Prod.snd hh⟩,
        congrArg Prod.fst hh⟩
    calc
      _ ≤ V.card := (card_le_card hsub).trans card_image_le
      _ ≤ (window k j).card*d := fibres _ (fun e ↦ (pos e).2) _
        (fun e he ↦ mem_window hk (mem_filter.mp he).2.2) d (fun z _ ↦ (card_le_card (by
          intro e he; obtain ⟨h1,h2⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h1).2.1,h2⟩)).trans (hyz _ z))
      _ ≤ k*d := Nat.mul_le_mul_right _ (window_card ..)
      _ = _ := Nat.mul_comm ..
  obtain ⟨j,hj,U,hU,hcnt,hdense,hdis⟩ := pack_cells I I Y m n D L d k q (by omega) hk hqk
    (card_range q).le (card_range q).le ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ (hm ▸ hden)
    (fun j _ i _ ↦ hcap j i) hsY (fun j _ y ↦ hcol j y)
  exact ⟨j,mem_range.mp hj,U,hU,hcnt,hdense,hdis⟩

/-- Rank among distinct elements of a finite ordered set. -/
def rank {α : Type*} [LinearOrder α] (A : Finset α) (x : α) : ℕ := (A.filter (· < x)).card

lemma rank_lt_card {α : Type*} [LinearOrder α] {A : Finset α} {x : α} (hx : x ∈ A) :
    rank A x < A.card := card_lt_card (filter_ssubset.mpr ⟨x,hx,lt_irrefl _⟩)

lemma rank_strictMonoOn {α : Type*} [LinearOrder α] (A : Finset α) : StrictMonoOn (rank A) A := by
  intro x hx y _ hxy
  apply card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨x,mem_filter.mpr ⟨hx,hxy⟩,?_⟩
  · intro t ht; obtain ⟨ht,hlt⟩ := mem_filter.mp ht; exact mem_filter.mpr ⟨ht,hlt.trans hxy⟩
  · intro h; exact (lt_irrefl x) (mem_filter.mp h).2

/-- Coordinate ranks used in the actual tiles of `ordered_blocks`. -/
def rankPair {E α γ : Type*} [LinearOrder α] [LinearOrder γ]
    (A : Finset α) (C : Finset γ) (a : E → α) (c : E → γ) (e : E) : ℕ×ℕ :=
  (rank A (a e),rank C (c e))

/-- Ordered-map specialization. Each middle label has an increasing or a
decreasing (not necessarily strictly increasing/decreasing) trace, in the sense
of all its *observed* `(a,c)` pairs. Its orientation is allowed to depend on the
label. There is no algebraic degree assumption or distinct-slope assumption. -/
theorem ordered_blocks {E α β γ : Type*} [LinearOrder α] [DecidableEq β] [LinearOrder γ]
    (M : Finset E) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : E → α) (b : E → β) (c : E → γ) {n D d k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hden : n^2 ≤ D*M.card) (hA : A.card ≤ n) (hB : B.card ≤ n) (hC : C.card ≤ n)
    (hm : ∀ e ∈ M, a e ∈ A ∧ b e ∈ B ∧ c e ∈ C)
    (hac : ∀ i j, (M.filter (fun e ↦ a e=i ∧ c e=j)).card ≤ d)
    (hbc : ∀ y j, (M.filter (fun e ↦ b e=y ∧ c e=j)).card ≤ d)
    (hmono : ∀ y ∈ B,
      (∀ e ∈ M, ∀ e' ∈ M, b e=y → b e'=y → a e ≤ a e' → c e ≤ c e') ∨
      (∀ e ∈ M, ∀ e' ∈ M, b e=y → b e'=y → a e ≤ a e' → c e' ≤ c e)) :
    let pos := rankPair A C a c
    ∃ j < n/k+1, ∃ U ⊆ range (n/k+1),
      n ≤ 4*D*d*k*((32*D*d*k)*(d*k)+1)*U.card ∧
      (∀ i ∈ U, k^2 ≤ 16*D*(tile M pos k i j).card ∧ (roster M pos b k i j).card ≤ 32*D*d*k) ∧
      (∀ i ∈ U, ∀ i' ∈ U, i ≠ i' → Disjoint (roster M pos b k i j) (roster M pos b k i' j)) := by
  classical
  let p := rankPair A C a c
  have hr (e : E) (he : e ∈ M) : (p e).1 < n ∧ (p e).2 < n :=
    ⟨(rank_lt_card (hm e he).1).trans_le hA, (rank_lt_card (hm e he).2.2).trans_le hC⟩
  have h₁ (v : ℕ×ℕ) : (M.filter (fun e ↦ p e = v)).card ≤ d := by
    rcases (M.filter (fun e ↦ p e = v)).eq_empty_or_nonempty with he | ⟨e₀,he₀⟩
    · simp [he]
    ·
      obtain ⟨h₀,hv⟩ := mem_filter.mp he₀
      apply (card_le_card (t := M.filter (fun e ↦ a e = a e₀ ∧ c e = c e₀)) ?_).trans (hac ..)
      intro e he; obtain ⟨he,hp⟩ := mem_filter.mp he
      obtain ⟨ha,_,hc⟩ := hm e he
      exact mem_filter.mpr ⟨he,(rank_strictMonoOn A).injOn ha (hm _ h₀).1
        (congrArg Prod.fst (hp.trans hv.symm)), (rank_strictMonoOn C).injOn hc (hm _ h₀).2.2
        (congrArg Prod.snd (hp.trans hv.symm))⟩
  have h₂ (y : β) (j : ℕ) : (M.filter (fun e ↦ b e = y ∧ (p e).2 = j)).card ≤ d := by
    rcases (M.filter (fun e ↦ b e = y ∧ (p e).2 = j)).eq_empty_or_nonempty with he | ⟨t,ht⟩
    · simp [he]
    obtain ⟨h₀,_,hv⟩ := mem_filter.mp ht
    apply (card_le_card (t:=M.filter (fun e ↦ b e = y ∧ c e = c t)) ?_).trans (hbc ..)
    intro e he; obtain ⟨he,hb,hp⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,hb,(rank_strictMonoOn C).injOn (hm _ he).2.2 (hm _ h₀).2.2 (hp.trans hv.symm)⟩
  have hs (y : β) (hy : y ∈ B) : gridChain ((M.filter (fun e ↦ b e = y)).image p) := by
    have ha {i j : E} (hi : i ∈ M) (hj : j ∈ M) (h : a i ≤ a j) : (p i).1 ≤ (p j).1 :=
      (rank_strictMonoOn A).monotoneOn (hm _ hi).1 (hm _ hj).1 h
    have hc {i j : E} (hi : i ∈ M) (hj : j ∈ M) (h : c i ≤ c j) : (p i).2 ≤ (p j).2 :=
      (rank_strictMonoOn C).monotoneOn (hm _ hi).2.2 (hm _ hj).2.2 h
    rcases hmono y hy with hh | hh
    · left; intro u hu v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu; obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      obtain ⟨hi,hiy⟩ := mem_filter.mp hi; obtain ⟨hj,hjy⟩ := mem_filter.mp hj
      rcases le_total (a i) (a j) with h | h
      · left; exact ⟨ha hi hj h, hc hi hj (hh _ hi _ hj hiy hjy h)⟩
      · right; exact ⟨ha hj hi h, hc hj hi (hh _ hj _ hi hjy hiy h)⟩
    · right; intro u hu v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu; obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      obtain ⟨hi,hiy⟩ := mem_filter.mp hi; obtain ⟨hj,hjy⟩ := mem_filter.mp hj
      rcases le_total (a i) (a j) with h | h
      · left; exact ⟨ha hi hj h,hc hj hi (hh _ hi _ hj hiy hjy h)⟩
      · right; exact ⟨ha hj hi h,hc hi hj (hh _ hj _ hi hjy hiy h)⟩
  have res := blocks M B p b (L:=1) hk hkn hden hB (fun e he ↦ (hm e he).2.1) hr h₁ h₂ (by
    intro y hy
    refine ⟨{(M.filter (fun e ↦ b e = y)).image p},by simp,by simp,?_⟩
    intro u hu; rw [mem_singleton.mp hu]
    exact ⟨Finset.Subset.refl _,hs y hy⟩)
  have hcoef : 16*D*d*(1+1)*k = 32*D*d*k := by ring
  simpa only [hcoef,p] using res

/-- The additive tag application of `ordered_blocks` uses only translation
monotonicity. In particular the tag group may be ordered lexicographically. -/
theorem additive_blocks {E Γ β : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [DecidableEq β] (M : Finset E) (A : Finset Γ) (B : Finset β) (C : Finset Γ)
    (a : E → Γ) (b : E → β) (c : E → Γ) (y : β → Γ) {n D d k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hden : n^2 ≤ D*M.card) (hA : A.card ≤ n) (hB : B.card ≤ n) (hC : C.card ≤ n)
    (hm : ∀ e ∈ M, a e ∈ A ∧ b e ∈ B ∧ c e ∈ C)
    (hac : ∀ i j, (M.filter (fun e ↦ a e=i ∧ c e=j)).card ≤ d)
    (hbc : ∀ i j, (M.filter (fun e ↦ b e=i ∧ c e=j)).card ≤ d)
    (hadd : ∀ e ∈ M, a e+y (b e)=c e) :
    let pos := rankPair A C a c
    ∃ j < n/k+1, ∃ U ⊆ range (n/k+1),
      n ≤ 4*D*d*k*((32*D*d*k)*(d*k)+1)*U.card ∧
      (∀ i ∈ U, k^2 ≤ 16*D*(tile M pos k i j).card ∧ (roster M pos b k i j).card ≤ 32*D*d*k) ∧
      (∀ i ∈ U, ∀ i' ∈ U, i ≠ i' → Disjoint (roster M pos b k i j) (roster M pos b k i' j)) := by
  apply ordered_blocks M A B C a b c hk hkn hden hA hB hC hm hac hbc
  intro i _; left; intro e he e' he' hb hb' haa
  rw [← hadd _ he, ← hadd _ he', hb, hb']; exact add_le_add haa le_rfl

end Erdos104.MonotonePacking
