import Submission.ShellDef

/-!
# The gain in a terminal prime block

After pulling back the intermediate factor `d`, a successful triple from
`LocalGain` contributes a uniform amount to the bank at the original leaf.
The other triples contribute nonnegatively.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

/-- The indicator counted by `LocalGain`. -/
private def pocketHit (x A : ℝ) (a : ℤ) (r s p : ℕ) : ℝ :=
  let y := x / ((r*s*p:ℕ):ℝ)
  if col x a (r*s*p) p ≤ y / (log y / 2 + A*log (log x)) then 1 else 0

/-- Use `h` as a common lower bound on `log y`, where `y` is the actual leaf
length. Thus the thresholds for the gap and for `Bank.odd` are uniform. -/
private lemma pocket_leaf (hg : LeafGap) (K : ℝ) :
    ∀ᶠ h : ℝ in atTop, ∀ {X R S W P A : ℝ} {a : ℤ} {d r s p : ℕ} {G : Fund},
      p.Prime → Bank X a K G →
      Leaf X R S W P a d r s p (X / ((r*s*(d*p):ℕ):ℝ))
        (pulled X a d / ((r*s*p:ℕ):ℝ)) →
      h ≤ log W / 2 → h/2 ≤ A * log (log (pulled X a d)) →
      h/4 * (W/P) / (log W)^2 * pocketHit (pulled X a d) A (shift a d) r s p ≤
        G false (r*s*(d*p)) p := by
  obtain ⟨T, hg⟩ := eventually_atTop.1 (tendsto_exp_atTop.eventually hg)
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop K, eventually_ge_atTop T]
    with h h100 hK hT
  intro X R S W P A a d r s p G hp hG hf hw hj
  let y := X / ((r*s*(d*p):ℕ):ℝ)
  let y' := pulled X a d / ((r*s*p:ℕ):ℝ)
  let j := A * log (log (pulled X a d))
  have hy : 0 < y := hf.hy
  have hly : h ≤ log y := hw.trans hf.hl
  have hgap := hg (log y) (hT.trans hly)
  rw [exp_log hy] at hgap
  dsimp only [pocketHit]
  split
  · rename_i hcol
    rw [mul_one]
    have hpos : 0 < h := by linarith only [h100]
    have hlpos : 0 < log y := hpos.trans_le hly
    calc
      _ = h/2 * (W/(2*P)) / (log W)^2 := by ring
      _ ≤ h/2 * y / (log y)^2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hf.hylo (by positivity))
          (by positivity) (pow_le_pow_left₀ hlpos.le hf.hu 2)
      _ ≤ ref y false p - y' / (log y'/2 + j) :=
        hgap p hp.two_le hf.hp1 hf.hp2 h j y' h100 hly hj hf.hyy hf.hyy'
      _ ≤ ref y false p - col X a (r*s*(d*p)) p := by
        rw [hf.factor]
        exact sub_le_sub_left hcol _
      _ ≤ _ := hG.odd _ _ hf.node (hK.trans hly)
  · rw [mul_zero]
    exact hG.nonneg ..

/-- Sum the per-triple gains and group by the last prime to recover the rectangle. -/
private lemma pocket_sum {R S P C : ℝ} {d : ℕ} {G : Fund} (I : ℕ → ℕ → ℕ → ℝ)
    (hC : 0 ≤ C)
    (hcount : ((block R).card:ℝ) * (block S).card * (block P).card / 100 ≤
      ∑ r ∈ block R, ∑ s ∈ block S, ∑ p ∈ block P, I r s p)
    (hg : ∀ r ∈ block R, ∀ s ∈ block S, ∀ p ∈ block P,
      C * I r s p ≤ G false (r*s*(d*p)) p) :
    C * (((block R).card:ℝ) * (block S).card * (block P).card / 100) ≤
      ∑ p ∈ block P, rectangle G R S false (d*p) p := by
  refine (mul_le_mul_of_nonneg_left hcount hC).trans ?_
  simp only [mul_sum]
  calc
    _ ≤ ∑ r ∈ block R, ∑ s ∈ block S, ∑ p ∈ block P, G false (r*s*(d*p)) p :=
      sum_le_sum fun r hr ↦ sum_le_sum fun s hs ↦ sum_le_sum (hg r hr s hs)
    _ = ∑ r ∈ block R, ∑ p ∈ block P, ∑ s ∈ block S, G false (r*s*(d*p)) p :=
      sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ p ∈ block P, ∑ r ∈ block R, ∑ s ∈ block S, G false (r*s*(d*p)) p := sum_comm
    _ = _ := sum_congr rfl fun p hp ↦ (rect_child (mem_pr.mp hp).1 G R S false).symm

/-- A positive proportion of the pulled-back triples earn the uniform leaf gain. -/
theorem pocket (hl : LocalGain) (hp : Pullback) (hf : LeafGeometry) (hg : LeafGap) : Pocket := by
  intro A D K hA hD _
  have hA0 : 0 < A := by linarith only [hA]
  have ht : Tendsto (fun X : ℝ ↦ log (log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [hl A (8*D) hA (by linarith only [hD]), eventually_ge_atTop A] with B hB hAB
  obtain ⟨M, hM⟩ := eventually_atTop.1 hB
  filter_upwards [hp D B M hD (hA.trans hAB), ht.eventually (eventually_ge_atTop 0),
      (ht.const_mul_atTop hA0).eventually (pocket_leaf hg K)] with X hpull he hleaf
  intro R S W P d z hb hlo hhi a G hG
  let x := pulled X a d
  obtain ⟨hxl, hxu⟩ := pulled_bounds X a hb.hd
  obtain ⟨hm, hs, he', hrl, hru, hpl, hpu⟩ := hpull R S W P x d z hb hlo hhi hxl hxu
  have hcount := hM x hm R S P hb.layout.hs hb.layout.hr hb.pbig
    (hb.psmall.trans_le hb.zle) hs hrl hru hpl hpu (shift a d)
  have hw : A * log (log X) ≤ log W / 2 := by
    linarith only [hlo, mul_le_mul_of_nonneg_right hAB he]
  have hj : A * log (log X) / 2 ≤ A * log (log x) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left he' hA0.le
  let C := A * log (log X) / 4 * (W/P) / (log W)^2
  have hC : 0 ≤ C := by
    have hW := hb.hw
    have hP := hb.hp
    unfold C
    positivity
  calc
    _ = C * (((block R).card:ℝ) * (block S).card * (block P).card / 100) := by
      unfold C
      ring
    _ ≤ _ := pocket_sum (pocketHit x A (shift a d)) hC hcount fun r hr s hs p hp ↦
      hleaf (mem_pr.mp hp).1 hG (hf X R S W P a d z hb r hr s hs p hp) hw hj

end E970.Tree
