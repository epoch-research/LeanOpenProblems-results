import FormalConjecturesUtil

/-! # Finite hereditary cutting for separated planar line quartets

Many marked lines in two separated abscissa sectors admit rank grid patches
carrying many marks but involving few incident points. This does not require
a general cutting theorem for line arrangements. -/
namespace Erdos101.HereditaryCut
open Finset
abbrev P := ℝ × ℝ
abbrev L := ℝ × ℝ
abbrev XY := ℕ × ℕ
def val (e : L) (x : ℝ) : ℝ := e.1 * x + e.2
def On (p : P) (e : L) := p.2 = val e p.1
noncomputable def below (S : Finset P) (e : L) := S.filter (fun p => p.2 ≤ val e p.1)
noncomputable def rank (S : Finset P) (e : L) := (below S e).card
def hits (S : Finset P) (e : L) := ∃ p ∈ S, On p e

private lemma witness {S : Finset P} {e f : L} (hf : hits S f) (h : rank S f ≤ rank S e) :
    ∃ p ∈ S, val f p.1 ≤ val e p.1 := by
  classical
  by_contra! H
  apply h.not_gt
  apply card_lt_card
  have hs : below S e ⊆ below S f := fun p hp => by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,he.trans (H p hp).le⟩
  obtain ⟨q,hq,hfq⟩ := hf
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hs,?_⟩
  intro heq
  have hmem : q ∈ below S f := mem_filter.mpr ⟨hq,hfq.le⟩
  have hbad := (mem_filter.mp (heq ▸ hmem : q ∈ below S e)).2
  exact (H q hq).not_ge (hfq ▸ hbad)

private lemma slope_le {e f : L} {x y : ℝ} (hxy : x < y)
    (hx : val e x ≤ val f x) (hy : val f y ≤ val e y) : f.1 ≤ e.1 := by
  by_contra! H
  unfold val at *
  nlinarith [mul_pos (sub_pos.mpr H) (sub_pos.mpr hxy)]

/-- The argument of `RankOverlay29.eq_of_ranks`: two separated ranks recover
a marked line if both sectors are met. -/
theorem ranks_inj {A C : Finset P} (hsep : ∀ a ∈ A, ∀ c ∈ C, a.1 < c.1)
    {e f : L} (ha : hits A e) (hA : hits A f) (hc : hits C e) (hC : hits C f)
    (h1 : rank A e = rank A f) (h2 : rank C e = rank C f) : e = f := by
  obtain ⟨a,ha',h⟩ := witness ha h1.le
  obtain ⟨a',haf,h'⟩ := witness hA h1.ge
  obtain ⟨c,hc',j⟩ := witness hc h2.le
  obtain ⟨c',hcf,j'⟩ := witness hC h2.ge
  have hsl : e.1 = f.1 := le_antisymm (slope_le (hsep _ haf _ hc') h' j)
    (slope_le (hsep _ ha' _ hcf) h j')
  apply Prod.ext hsl
  unfold val at h h'
  rw [hsl] at h h'
  linarith

/-- Every individual comparison, after reflecting comparisons left of the
pivot, can only enter the filter as the slope through the pivot increases. -/
noncomputable def marked (S : Finset P) (p : P) (e : L) :=
  S.filter fun q => if q.1 < p.1 then val e q.1 < q.2 else q.2 ≤ val e q.1
noncomputable def clock (S : Finset P) (p : P) (e : L) := (marked S p e).card

private lemma pv {e f : L} {p : P} (he : On p e) (hf : On p f) (h : e.1 ≤ f.1) (x : ℝ) :
    (x < p.1 → val f x ≤ val e x) ∧ (p.1 ≤ x → val e x ≤ val f x) := by
  have eq : e.1 * p.1 + e.2 = f.1 * p.1 + f.2 := he.symm.trans hf
  unfold val
  constructor
  · intro hx; nlinarith only [eq, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.le)]
  · intro hx; nlinarith only [eq, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)]

private theorem phase_mono {S : Finset P} {e f : L} {p : P} (he : On p e) (hf : On p f)
    (h : e.1 ≤ f.1) : marked S p e ⊆ marked S p f := by
  classical
  intro q hq
  simp only [marked, mem_filter] at hq ⊢
  refine ⟨hq.1,?_⟩
  have ⟨ha,hb⟩ := pv he hf h q.1
  split_ifs at hq ⊢ with hc
  · exact lt_of_le_of_lt (ha hc) hq.2
  · exact hq.2.trans (hb (le_of_not_gt hc))

/-- Both signed changes of any partial rank are bounded by the number of
clock ticks. In particular, a clock bin of width `k` has rank diameter `<k`
in *any* number of subcatalogs. -/
theorem clock_budget {A S : Finset P} (hA : A ⊆ S) {e f : L} {p : P}
    (he : On p e) (hf : On p f) (h : e.1 ≤ f.1) :
    rank A e ≤ rank A f + (clock S p f - clock S p e) ∧
    rank A f ≤ rank A e + (clock S p f - clock S p e) := by
  classical
  have ea : below A e \ below A f ⊆ marked S p f \ marked S p e := by
    intro q hq
    simp only [mem_sdiff, below, mem_filter, marked] at hq ⊢
    obtain ⟨⟨hq,hb⟩,hn⟩ := hq
    have ht := lt_of_not_ge (fun hh => hn ⟨hq,hh⟩)
    have hx : q.1 < p.1 := by
      by_contra! hh; exact ht.not_ge (hb.trans ((pv he hf h _).2 hh))
    simp [hx, hA hq, ht, hb.not_gt]
  have fa : below A f \ below A e ⊆ marked S p f \ marked S p e := by
    intro q hq
    simp only [mem_sdiff, below, mem_filter, marked] at hq ⊢
    obtain ⟨⟨hq,hb⟩,hn⟩ := hq
    have ht := lt_of_not_ge (fun hh => hn ⟨hq,hh⟩)
    have hx : ¬ q.1 < p.1 := fun hh => ht.not_ge (hb.trans ((pv he hf h _).1 hh))
    simp [hx, hA hq, hb, ht.not_ge]
  have hc : (marked S p f \ marked S p e).card = clock S p f - clock S p e :=
    card_sdiff_of_subset (phase_mono he hf h)
  have he' := (card_le_card ea).trans hc.le
  have hf' := (card_le_card fa).trans hc.le
  have g := card_le_card_sdiff_add_card (s:=below A e) (t:=below A f)
  have g' := card_le_card_sdiff_add_card (s:=below A f) (t:=below A e)
  unfold rank; omega

noncomputable def tile (A C : Finset P) (k : ℕ) (e : L) : XY :=
  (rank A e / k, rank C e / k)

private theorem div_step (x k : ℕ) (hk : 0 < k) : x < (x/k + 1)*k :=
  (Nat.div_lt_iff_lt_mul hk).mp (by omega)

private theorem diff_lt {x y k : ℕ} (hk : 0 < k) (h : x/k = y/k) : x - y < k := by
  have hl := Nat.div_mul_le_self y k
  have hu := div_step x k hk
  rw [h, Nat.add_mul, one_mul] at hu
  omega

private theorem near_div {x y k : ℕ} (hk : 0 < k) (h : x < y+k) : x/k ≤ y/k+1 := by
  have hu := div_step y k hk
  have hb : x < (y/k+1+1)*k := by
    rw [Nat.add_mul (y/k+1) 1, one_mul]; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr hb)

private theorem near_ordered {A S : Finset P} (hA : A ⊆ S) {p : P} {e f : L}
    (he : On p e) (hf : On p f) (hel : e.1 ≤ f.1) {k : ℕ} (hk : 0 < k)
    (hc : clock S p e / k = clock S p f / k) :
    rank A e / k ≤ rank A f / k + 1 ∧ rank A f / k ≤ rank A e / k + 1 := by
  have ⟨h1,h2⟩ := clock_budget hA he hf hel
  have h3 := diff_lt hk hc.symm
  exact ⟨near_div hk (by omega), near_div hk (by omega)⟩

theorem rank_neighbors {A S : Finset P} (hA : A ⊆ S) {p : P} {e f : L}
    (he : On p e) (hf : On p f) {k : ℕ} (hk : 0 < k)
    (hc : clock S p e / k = clock S p f / k) :
    rank A e / k ≤ rank A f / k + 1 ∧ rank A f / k ≤ rank A e / k + 1 := by
  rcases le_total e.1 f.1 with h|h
  · exact near_ordered hA he hf h hk hc
  · exact (near_ordered hA hf he h hk hc.symm).symm

noncomputable def linesAt (M : Finset L) (p : P) := by
  classical exact M.filter (On p)

noncomputable def binTiles (S A C : Finset P) (M : Finset L) (p : P) (k b : ℕ) := by
  classical exact ((linesAt M p).filter (fun e => clock S p e / k = b)).image (tile A C k)

/-- All ranks within one clock bin fit in at most nine ambient grid cells. -/
theorem binTiles_le (S A C : Finset P) (hA : A ⊆ S) (hC : C ⊆ S) (M : Finset L)
    (p : P) (k : ℕ) (hk : 0 < k) (b : ℕ) : (binTiles S A C M p k b).card ≤ 9 := by
  classical
  let B := (linesAt M p).filter (fun e => clock S p e / k = b)
  change (B.image _).card ≤ 9
  by_cases hB : B.Nonempty
  · obtain ⟨e,he⟩ := hB
    have eprop (x : L) (hx : x ∈ B) : On p x ∧ clock S p x/k=b := by
      have hh := mem_filter.mp hx; exact ⟨(mem_filter.mp hh.1).2,hh.2⟩
    obtain ⟨hep,hec⟩ := eprop e he
    let side (r : ℕ) := Finset.Icc (r-1) (r+1)
    have hside (r : ℕ) : (side r).card ≤ 3 := by dsimp only [side]; rw [Nat.card_Icc]; omega
    have hsub : B.image (tile A C k) ⊆ side (rank A e/k) ×ˢ side (rank C e/k) := by
      apply image_subset_iff.mpr; intro x hx
      obtain ⟨hxp,hxc⟩ := eprop x hx
      have ⟨h1,h2⟩ := rank_neighbors hA hxp hep hk (hxc.trans hec.symm)
      have ⟨h3,h4⟩ := rank_neighbors hC hxp hep hk (hxc.trans hec.symm)
      apply mem_product.mpr
      exact ⟨mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr h2,h1⟩,mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr h4,h3⟩⟩
    calc
      _ ≤ _ := card_le_card hsub
      _ ≤ 9 := by rw [card_product]; exact Nat.mul_le_mul (hside _) (hside _)
  · simp [not_nonempty_iff_eq_empty.mp hB]

/-- One actual point is involved in only `O(1+n/k)` occupied tiles, even
when repeated rich crossings and arbitrary unequal interpoint gaps occur. -/
theorem point_tiles (S A C : Finset P) (hA : A ⊆ S) (hC : C ⊆ S) (M : Finset L)
    (p : P) (k : ℕ) (hk : 0 < k) : ((linesAt M p).image (tile A C k)).card ≤ 9*(S.card/k+1) := by
  classical
  let I := range (S.card/k+1)
  have hsub : (linesAt M p).image (tile A C k) ⊆ I.biUnion (binTiles S A C M p k) := by
    apply image_subset_iff.mpr; intro x hx
    have hcl : clock S p x ≤ S.card := card_filter_le ..
    refine mem_biUnion.mpr ⟨clock S p x / k,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hcl)),?_⟩
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩,rfl⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _b ∈ I, 9 := sum_le_sum (fun b _ => binTiles_le S A C hA hC M p k hk b)
    _ = _ := by simp [I, Nat.mul_comm]

noncomputable def patch (M : Finset L) (A C : Finset P) (k : ℕ) (z : XY) :=
  M.filter (fun e => tile A C k e = z)

noncomputable def sites (S A C : Finset P) (M : Finset L) (k : ℕ) (z : XY) := by
  classical exact S.filter (fun p => z ∈ (linesAt M p).image (tile A C k))

private lemma rank_le (A : Finset P) (e : L) : rank A e ≤ A.card := card_filter_le ..

/-- Families of marked lines in one tile have bounded size because their
two original ranks, not just their coarse ranks, determine each mark. -/
theorem patch_cap (A C : Finset P) (M : Finset L) (k : ℕ) (hk : 0 < k)
    (sep : ∀ a ∈ A, ∀ c ∈ C, a.1 < c.1)
    (meet : ∀ e ∈ M, hits A e ∧ hits C e) (z : XY) :
    (patch M A C k z).card ≤ k^2 := by
  classical
  let box := Ico (z.1*k) ((z.1+1)*k) ×ˢ Ico (z.2*k) ((z.2+1)*k)
  have hcap : (patch M A C k z).card ≤ box.card := by
    apply card_le_card_of_injOn (fun e => (rank A e, rank C e))
    · intro e he
      have hz := (mem_filter.mp he).2
      have h1 : rank A e / k = z.1 := congrArg Prod.fst hz
      have h2 : rank C e / k = z.2 := congrArg Prod.snd hz
      apply mem_product.mpr
      rw [← h1, ← h2]
      exact ⟨mem_Ico.mpr ⟨Nat.div_mul_le_self .., div_step _ _ hk⟩,
             mem_Ico.mpr ⟨Nat.div_mul_le_self .., div_step _ _ hk⟩⟩
    · intro e he f hf h
      have em := meet _ (mem_filter.mp he).1
      have fm := meet _ (mem_filter.mp hf).1
      exact ranks_inj sep em.1 fm.1 em.2 fm.2 (congrArg Prod.fst h) (congrArg Prod.snd h)
  calc
    _ ≤ _ := hcap
    _ = _ := by simp [box, Nat.card_Ico, Nat.add_mul, pow_two]


def grid (n k : ℕ) : Finset XY := range (n/k+1) ×ˢ range (n/k+1)

noncomputable def good (S A C : Finset P) (M : Finset L) (k H : ℕ) : Finset XY :=
  (grid S.card k).filter fun z => k^2 ≤ 16*H*(patch M A C k z).card ∧ (sites S A C M k z).card ≤ 128*H*k

theorem sites_sum (S A C : Finset P) (hA : A ⊆ S) (hC : C ⊆ S) (M : Finset L)
    (k : ℕ) (hk : 0 < k) (Ω : Finset XY) :
    ∑ z ∈ Ω, (sites S A C M k z).card ≤ S.card * (9*(S.card/k+1)) := by
  classical
  calc
    _ = ∑ z ∈ Ω, ∑ p ∈ S, if z ∈ (linesAt M p).image (tile A C k) then 1 else 0 := by
      simp only [sum_boole, Nat.cast_id]; rfl
    _ = ∑ p ∈ S, ∑ z ∈ Ω, if z ∈ (linesAt M p).image (tile A C k) then 1 else 0 := sum_comm
    _ ≤ ∑ _p ∈ S, 9*(S.card/k+1) := by
      apply sum_le_sum; intro p _
      rw [sum_boole, Nat.cast_id]
      exact (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans (point_tiles S A C hA hC M p k hk)
    _ = _ := by simp

/-- Quadratically many good cells at every prescribed scale `1 ≤ k ≤ n`.
Each such cell retains at least `k²/(16H)` selected true lines on at most
`128Hk` original sites. No stationarity or unproved cutting bound is used. -/
theorem many_patches (S A C : Finset P) (M : Finset L) (hA : A ⊆ S) (hC : C ⊆ S)
    (sep : ∀ a ∈ A, ∀ c ∈ C, a.1 < c.1) (meet : ∀ e ∈ M, hits A e ∧ hits C e)
    (k H : ℕ) (hk : 0 < k) (hkn : k ≤ S.card) (hm : S.card^2 ≤ H*M.card) :
    S.card^2 ≤ 2*H*k^2*(good S A C M k H).card := by
  classical
  let Ω := grid S.card k
  let m (z : XY) := (patch M A C k z).card
  let w (z : XY) := (sites S A C M k z).card
  let ok (z : XY) := k^2 ≤ 16*H*m z ∧ w z ≤ 128*H*k
  let n := S.card
  have hkB : (S.card/k+1)*k ≤ 2*S.card := by
    rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self S.card k; omega
  have hb : k^2 * Ω.card ≤ 4*n^2 := by
    have hh := Nat.mul_le_mul hkB hkB
    simpa only [Ω,grid,card_product,card_range] using (show k^2 * ((S.card/k+1)*(S.card/k+1)) ≤ 4*n^2 by nlinarith only [hh])
  have hstats : k*(∑ z ∈ Ω, w z) ≤ 18*n^2 := by
    have hs := Nat.mul_le_mul_left k (sites_sum S A C hA hC M k hk Ω)
    have hb' := Nat.mul_le_mul_left S.card hkB
    change k*(∑ z ∈ Ω, (sites S A C M k z).card) ≤ 18*S.card^2
    nlinarith only [hs, hb']
  have hmTot : M.card = ∑ z ∈ Ω, m z := by
    apply card_eq_sum_card_fiberwise (f:=tile A C k)
    intro e _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((rank_le A e).trans (card_le_card hA)))),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((rank_le C e).trans (card_le_card hC))))⟩
  have hLocal (z : XY) : 128*H*m z ≤ (if ok z then 128*H*k^2 else 0) + 8*k^2 + k*w z := by
    have cap : m z ≤ k^2 := patch_cap A C M k hk sep meet z
    split_ifs with hg
    · have hh := Nat.mul_le_mul_left (128*H) cap; omega
    · by_cases hc : k^2 ≤ 16*H*m z
      · have hw : 128*H*k < w z := lt_of_not_ge (fun hh => hg ⟨hc,hh⟩)
        nlinarith only [Nat.mul_le_mul_left (128*H) cap, Nat.mul_le_mul_left k hw.le]
      · have hh := lt_of_not_ge hc; nlinarith only [hh]
  have htotal := sum_le_sum (s:=Ω) (fun z _ => hLocal z)
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum] at htotal
  have hh : (∑ z ∈ Ω, if ok z then 128*H*k^2 else 0) = (Ω.filter ok).card * (128*H*k^2) := by
    rw [← sum_filter (s:=Ω) ok (fun _ => 128*H*k^2)]; simp
  rw [← hmTot, hh] at htotal
  change S.card^2 ≤ 2*H*k^2*(Ω.filter ok).card
  change k^2 * Ω.card ≤ 4*S.card^2 at hb
  change k*(∑ z ∈ Ω, w z) ≤ 18*S.card^2 at hstats
  nlinarith only [htotal, hb, hstats, hm]

/-- The bounded-template form: every original point of every selected line
of the patch is represented in its small site family. This works for any
original mark subset, so arbitrary event predicates pass to the template. -/
theorem exists_patch (S A C : Finset P) (M : Finset L) (hA : A ⊆ S) (hC : C ⊆ S)
    (sep : ∀ a ∈ A, ∀ c ∈ C, a.1 < c.1) (meet : ∀ e ∈ M, hits A e ∧ hits C e)
    (k H : ℕ) (hk : 0 < k) (hkn : k ≤ S.card) (hm : S.card^2 ≤ H*M.card) :
    ∃ T ⊆ M, ∃ U ⊆ S, k^2 ≤ 16*H*T.card ∧ U.card ≤ 128*H*k ∧
      ∀ e ∈ T, ∀ p ∈ S, On p e → p ∈ U := by
  classical
  have hh := many_patches S A C M hA hC sep meet k H hk hkn hm
  have hg : (good S A C M k H).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.mp h, card_empty, mul_zero] at hh
    have := lt_of_lt_of_le hk hkn; nlinarith
  obtain ⟨z,hz⟩ := hg
  obtain ⟨hd,hr⟩ := (mem_filter.mp hz).2
  refine ⟨patch M A C k z,filter_subset _ _,sites S A C M k z,filter_subset _ _,hd,hr,?_⟩
  intro e he p hp hop
  obtain ⟨hem,hez⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hp,mem_image.mpr ⟨e, mem_filter.mpr ⟨hem,hop⟩,hez⟩⟩

end Erdos101.HereditaryCut
