import Submission.N.Fields

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {w : Crop z} {h : Lab Y ι} {D f : Pay}
variable {l : Line z} {x r : ℝ} {Q : Film z κ} {g : Chart ι} {b d : ι → Pay}

theorem bill_sum {u : Vec ι} (ha : Accounts h Q l x r u) (v : Vec ι) :
    Z.Sum (Bill h Q v u l.role l.m l.b x r) 0 := by
  have hsum := G.sum_finset (fun j => (ha.2 j).mul (-v j)) Finset.univ
  simp only [mul_zero, Finset.sum_const_zero] at hsum
  apply hsum.cong
  intro t
  by_cases hr : l.role = t.role
  · simp [Z.cone, Bill, hr]
  by_cases ht : t.Active
  · simp only [Z.cone, if_neg hr, if_pos ht, Bill, if_pos (And.intro ht (Ne.symm hr)), Line.inter]
    rw [show v ⬝ᵥ h.val t = ∑ i, v i * h.val t i from rfl, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [Z.cone, Bill, ht, hr]

private lemma intercept_bound {m b M B : ℝ} (t : Line z)
    (hm : |M| ≤ |m|+1) (hb : |B| ≤ |b|+1) (hd : M-t.m ≠ 0)
    (ht : tent x r ((t.b-B)/(M-t.m)) ≠ 0) :
    |t.b| ≤ |b|+3+(|m|+a.K+1)*(|x|+|r|)-1 := by
  let X := (t.b-B)/(M-t.m)
  have hx : |X-x| ≤ r := le_of_not_gt fun he => ht (max_eq_left (sub_nonpos.mpr he.le))
  have hX : |X| ≤ |x|+|r| := by
    have hu := abs_add_le (X-x) x
    rw [sub_add_cancel] at hu
    linarith only [hu,hx,le_abs_self r]
  have hd' : |M-t.m| ≤ |m|+a.K+1 := by linarith only [abs_sub M t.m, hm, t.mag]
  calc
    |t.b| = |B+(M-t.m)*X| := by dsimp [X]; rw [mul_div_cancel₀ _ hd, add_sub_cancel]
    _ ≤ |B| + |(M-t.m)*X| := abs_add_le _ _
    _ ≤ (|b|+1)+(|m|+a.K+1)*(|x|+|r|) := by
      rw [abs_mul]
      exact add_le_add hb (mul_le_mul hd' hX (abs_nonneg _) ((abs_nonneg _).trans hd'))
    _ ≤ _ := by linarith

private lemma dot_limit {f g : ℕ → Vec ι} {u v : Vec ι}
    (hf : Tendsto f time0.U (𝓝 u)) (hg : Tendsto g time0.U (𝓝 v)) :
    Tendsto (fun n => f n ⬝ᵥ g n) time0.U (𝓝 (u ⬝ᵥ v)) :=
  ((continuous_fst.dotProduct continuous_snd).tendsto _).comp (hf.prodMk_nhds hg)

private lemma bill_limit (Q : Film z κ) (v : Vec ι) (j : R) (x r : ℝ)
    {t : ℕ → Line z} (ht : ∀ᶠ n in time0.U, (t n).Active ∧ (t n).role ≠ j)
    {m b p c : ℝ} {u y : Vec ι} {q : Vec κ} (hd : m-p ≠ 0)
    (hp : Tendsto (fun n => (t n).m) time0.U (𝓝 p))
    (hc : Tendsto (fun n => (t n).b) time0.U (𝓝 c))
    (hy : Tendsto (fun n => h.val (t n)) time0.U (𝓝 y))
    (hq : Tendsto (fun n => Q.val (t n)) time0.U (𝓝 q))
    {M B : ℕ → ℝ} {U : ℕ → Vec ι} (hm : Tendsto M time0.U (𝓝 m))
    (hb : Tendsto B time0.U (𝓝 b)) (hu : Tendsto U time0.U (𝓝 u)) :
    let X := (c-b)/(m-p)
    Tendsto (fun n => Bill h Q v (U n) j (M n) (B n) x r (t n)) time0.U
      (𝓝 (tent x r X * ((v ⬝ᵥ y) * (y ⬝ᵥ u - Q.ev q (X,p*X+c))))) := by
  have hx := (hc.sub hb).div (hm.sub hp) hd
  have ho := (Q.ct.tendsto _).comp (hq.prodMk_nhds (hx.prodMk_nhds ((hp.mul hx).add hc)))
  refine ((tent_cont time0 hx x r).mul ((dot_limit tendsto_const_nhds hy).mul
    ((dot_limit hy hu).sub ho))).congr' ?_
  filter_upwards [ht] with n hn
  rw [Bill, if_pos hn]
  rfl

theorem bill_uniform (hh : EquippedLab h C) (Q : Film z κ) (v : Vec ι) (j : R)
    (m b x r : ℝ) (u : Vec ι) (hs : ∀ t : Line z, t.role ≠ j → 1 ≤ a.K * |m-t.m|)
    {M B : ℕ → ℝ} {U : ℕ → Vec ι} (hm : Tendsto M time0.U (𝓝 m))
    (hb : Tendsto B time0.U (𝓝 b)) (hu : Tendsto U time0.U (𝓝 u)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in time0.U, ∀ t : Line z, |Bill h Q v (U n) j (M n) (B n) x r t -
      Bill h Q v u j m b x r t| ≤ ε * tent 0 (|b|+3+(|m|+a.K+1)*(|x|+|r|)) t.b := by
  let H := |b|+3+(|m|+a.K+1)*(|x|+|r|)
  by_contra hn
  have hf := Ultrafilter.eventually_not.mpr hn
  simp only [not_forall, not_le] at hf
  obtain ⟨_,t₀,_⟩ := hf.exists
  have : Nonempty (Line z) := ⟨t₀⟩
  obtain ⟨t,ht⟩ := Time.choose (t := time0) hf
  have ha : ∀ᶠ n in time0.U, ((t n).Active ∧ (t n).role ≠ j) ∧
      (tent x r (((t n).b-B n)/(M n-(t n).m)) ≠ 0 ∨ tent x r (((t n).b-b)/(m-(t n).m)) ≠ 0) := by
    filter_upwards [ht] with n hi
    have hpos := (mul_nonneg he.le (show 0 ≤ tent 0 H (t n).b from le_max_left _ _)).trans_lt hi
    by_cases hl : (t n).Active ∧ (t n).role ≠ j
    · refine ⟨hl,?_⟩
      by_contra! hz
      simp [Bill, hl, hz.1, hz.2] at hpos
    · simp [Bill, hl] at hpos
  have hp := Bd.tend (t := time0) (f := fun n => (t n).m)
    ⟨a.K, Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact (t n).mag⟩
  have hd : m - limU time0 (fun n => (t n).m) ≠ 0 := by
    have hgap := ge_of_tendsto ((tendsto_const_nhds.sub hp).abs.const_mul a.K)
      (ha.mono fun n h => hs (t n) h.1.2)
    intro heq
    norm_num [heq] at hgap
  have hbd : ∀ᶠ n in time0.U, |(t n).b| ≤ H-1 := by
    filter_upwards [ha, (hm.sub hp).eventually_ne hd,
      hm.abs.eventually (gt_mem_nhds (lt_add_one |m|)),
      hb.abs.eventually (gt_mem_nhds (lt_add_one |b|))] with n hn hd' hm' hb'
    rcases hn.2 with h₁ | h₂
    · exact intercept_bound (t n) hm'.le hb'.le hd' h₁
    · have hne : m-(t n).m ≠ 0 := by
        intro hzero
        have := hs (t n) hn.1.2
        norm_num [hzero] at this
      exact intercept_bound (t n) (lt_add_one _).le (lt_add_one _).le hne h₂
  have hc := Bd.tend (t := time0) (f := fun n => (t n).b) ⟨H-1, by simpa using hbd⟩
  obtain ⟨A,_,hy⟩ := h.region (z := z) hh
  obtain ⟨D,_,hq⟩ := Q.bd
  have hy' := Bd.tend (t := time0) (f := fun n => h.val (t n))
    ⟨A, Eventually.of_forall fun n => hy (t n)⟩
  have hq' := Bd.tend (t := time0) (f := fun n => Q.val (t n))
    ⟨D, Eventually.of_forall fun n => hq (t n)⟩
  have h₁ := bill_limit Q v j x r (ha.mono fun _ h => h.1) hd hp hc hy' hq' hm hb hu
  have h₂ := bill_limit Q v j x r (ha.mono fun _ h => h.1) hd hp hc hy' hq'
    tendsto_const_nhds (tendsto_const_nhds (x := b)) (tendsto_const_nhds (x := u))
  have hle := (h₁.sub h₂).abs
  rw [sub_self, abs_zero] at hle
  obtain ⟨n,hfail,hbound,hsmall⟩ := (ht.and (hbd.and (hle.eventually (gt_mem_nhds he)))).exists
  have hw : 1 ≤ tent 0 H (t n).b := by
    refine le_max_of_le_right ?_
    rw [sub_zero]; linarith only [hbound]
  exact (not_lt_of_ge ((le_mul_of_one_le_right he.le hw).trans hfail.le)) hsmall

end Erdos104.N
