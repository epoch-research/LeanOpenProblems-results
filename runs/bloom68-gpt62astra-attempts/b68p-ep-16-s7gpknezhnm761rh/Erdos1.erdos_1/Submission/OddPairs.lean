import Mathlib

/-! The strict odd-block lemma over ℚ. Write the block in cyclic order as
`a, v₁, w₁, …, vₖ, wₖ` with rational special coordinate `a` and integral pairs.
`Edges a ps` tests the inequalities starting at integral coordinates; `close`
tests the inequality starting at `a`. No uniform slack is assumed. -/

namespace DSS.OddPairs

abbrev Pairs := List (ℤ × ℤ)

def hd (a : ℚ) : Pairs → ℚ
  | [] => a
  | (v, _) :: _ => v

def tot : Pairs → ℤ
  | [] => 0
  | (v,w) :: ps => v+w+tot ps

def Zero : Pairs → Prop
  | [] => True
  | (v,w) :: ps => v = 0 ∧ w = 0 ∧ Zero ps

def Edges (a : ℚ) : Pairs → Prop
  | [] => True
  | (v,w) :: ps => |(v:ℚ) + (w:ℚ)/2| < 1 ∧ |(w:ℚ) + hd a ps/2| < 1 ∧ Edges a ps

private theorem pred_bound {x y M : ℚ} (h : |x+y/2| < 1) (hM : 2 ≤ M) (hy : |y| ≤ M) :
    |x| < M := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  apply abs_lt.mpr; constructor <;> linarith

private theorem head_bound {a M : ℚ} (hM : 2 ≤ M) (ha : |a| ≤ M) (ps : Pairs)
    (he : Edges a ps) : |hd a ps| ≤ M := by
  induction ps with
  | nil => exact ha
  | cons p ps ih =>
    obtain ⟨v,w⟩ := p
    obtain ⟨hv,hw,ht⟩ := he
    exact (pred_bound hv hM (pred_bound hw hM (ih ht)).le).le

private theorem pair_cases {y : ℚ} {v w : ℤ} (hy : 0 ≤ y) (hy' : y < 2)
    (hw : |(w:ℚ)+y/2| < 1) (hv : |(v:ℚ)+(w:ℚ)/2| < 1) :
    (v=0 ∧ w=0) ∨ (0 < y ∧ w = -1 ∧ (v=0 ∨ v=1)) := by
  obtain ⟨hw₁,hw₂⟩ := abs_lt.mp hw
  obtain ⟨hv₁,hv₂⟩ := abs_lt.mp hv
  have hwl : (-2:ℤ) < w := by exact_mod_cast (show (-2:ℚ) < w by linarith)
  have hwh : w < (1:ℤ) := by exact_mod_cast (show (w:ℚ) < 1 by linarith)
  have hwc : w=0 ∨ w = -1 := by omega
  rcases hwc with rfl | rfl
  · norm_num at hv₁ hv₂
    have hl : (-1:ℤ) < v := by exact_mod_cast hv₁
    have hh : v < (1:ℤ) := by exact_mod_cast hv₂
    exact Or.inl ⟨by omega,rfl⟩
  · norm_num at hw₁ hv₁ hv₂
    have hl : (-1:ℤ) < v := by exact_mod_cast (show (-1:ℚ) < v by linarith)
    have hh : v < (2:ℤ) := by exact_mod_cast (show (v:ℚ) < 2 by linarith)
    exact Or.inr ⟨by linarith,rfl,by omega⟩

private theorem classify {a : ℚ} (ha : 0 ≤ a) (ha' : a < 2) (ps : Pairs)
    (he : Edges a ps) :
    0 ≤ hd a ps ∧ hd a ps < 2 ∧ (tot ps = -1 ∨ tot ps = 0) ∧
    (0 < hd a ps → tot ps = 0) ∧ (a = 0 → hd a ps = 0 ∧ Zero ps) := by
  induction ps with
  | nil => simp [hd, tot, Zero, ha, ha']
  | cons p ps ih =>
    obtain ⟨v,w⟩ := p
    obtain ⟨hv,hw,ht⟩ := he
    obtain ⟨hh,hh',hs,hpos,hzero⟩ := ih ht
    rcases pair_cases hh hh' hw hv with ⟨rfl,rfl⟩ | ⟨h,rfl,hv'⟩
    · simpa [hd, tot, Zero, hs] using (fun h => (hzero h).2 : a=0 → Zero ps)
    · have hs' := hpos h
      have hn : a ≠ 0 := fun h' => (ne_of_gt h) (hzero h').1
      rcases hv' with rfl | rfl <;> norm_num [hd, tot, Zero, hs', hn]

private theorem tot_zero {ps : Pairs} (h : Zero ps) : tot ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨v,w⟩ := p
    obtain ⟨rfl,rfl,ht⟩ := h
    simp [tot, ih ht]

private theorem block_nonneg {a : ℚ} (ha : 0 ≤ a) (ps : Pairs)
    (he : Edges a ps) (close : |a+hd a ps/2| < 1) :
    |a+tot ps| < 1 ∧ (a+tot ps = 0 → a = 0 ∧ Zero ps) := by
  have hlt : |a| < 2 := by
    by_contra! h
    exact (lt_irrefl |a|) (pred_bound close h (head_bound h le_rfl ps he))
  rw [abs_of_nonneg ha] at hlt
  obtain ⟨hh,_,hs,_,hz⟩ := classify ha hlt ps he
  have hb := (abs_lt.mp close).2
  have ha' : a < 1 := by linarith
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    have h0 := (hz rfl).2
    simp [tot_zero h0,h0]
  · rcases hs with hs | hs <;> rw [hs] <;> norm_num <;>
      constructor <;> first | (apply abs_lt.mpr; constructor <;> linarith) | (intro hf; exfalso; linarith)

def negPs : Pairs → Pairs
  | [] => []
  | (v,w) :: ps => (-v,-w) :: negPs ps

private theorem neg_hd (a : ℚ) (ps : Pairs) : hd (-a) (negPs ps) = -hd a ps := by
  cases ps with
  | nil => rfl
  | cons p ps => rcases p with ⟨v,w⟩; simp [hd,negPs]

private theorem neg_tot (ps : Pairs) : tot (negPs ps) = -tot ps := by
  induction ps with
  | nil => simp [negPs,tot]
  | cons p ps ih => rcases p with ⟨v,w⟩; simp [negPs,tot,ih]; ring

private theorem neg_zero (ps : Pairs) : Zero (negPs ps) ↔ Zero ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨v,w⟩; simp [Zero,negPs,ih]

private theorem neg_edge (x y : ℚ) : |-x + -y/2| = |x+y/2| := by
  rw [neg_div, ← neg_add, abs_neg]

private theorem neg_edges (a : ℚ) (ps : Pairs) : Edges (-a) (negPs ps) ↔ Edges a ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨v,w⟩; simp [Edges,negPs,neg_hd,neg_edge,ih]

/-- Small outputs imply a small input sum, with trivial fiber over sum zero. -/
theorem odd_block (a : ℚ) (ps : Pairs) (he : Edges a ps) (close : |a+hd a ps/2| < 1) :
    |a+tot ps| < 1 ∧ (a+tot ps = 0 → a = 0 ∧ Zero ps) := by
  rcases le_total 0 a with h | h
  · exact block_nonneg h ps he close
  · have hc : |(-a)+hd (-a) (negPs ps)/2| < 1 := by rwa [neg_hd,neg_edge]
    have h' := block_nonneg (neg_nonneg.mpr h) (negPs ps) ((neg_edges a ps).mpr he) hc
    simpa only [neg_tot, Int.cast_neg, ← neg_add, abs_neg, neg_eq_zero,neg_zero] using h'

/-- Read the entries before the last coordinate in consecutive integral pairs.
The inequalities needed here are exactly those that do not wrap around the cycle. -/
private theorem collect (k : ℕ) (u : Fin (2*k+1) → ℚ)
    (hint : ∀ i : Fin (2*k), ∃ z : ℤ, u i.castSucc = z)
    (he : ∀ i : Fin (2*k), |u i.castSucc + u i.succ / 2| < 1) :
    ∃ ps : Pairs, hd (u (Fin.last _)) ps = u 0 ∧ Edges (u (Fin.last _)) ps ∧
      (∑ i, u i) = u (Fin.last _) + tot ps ∧
      (u (Fin.last _) = 0 → Zero ps → u = 0) := by
  induction k with
  | zero =>
    refine ⟨[], rfl, trivial, ?_, ?_⟩
    · simp [tot]
    · intro h _
      funext i
      exact (congrArg u (@Subsingleton.elim (Fin 1) _ i (Fin.last 0))).trans h
  | succ k ih =>
    let t : Fin (2*k+1) → ℚ := fun i ↦ u i.succ.succ
    obtain ⟨ps, hh, het, hs, hz⟩ := ih t (fun i ↦ hint i.succ.succ) (fun i ↦ he i.succ.succ)
    obtain ⟨v,hv⟩ := hint 0
    obtain ⟨w,hw⟩ := hint (0 : Fin (2*k+1)).succ
    change u 0 = (v:ℚ) at hv
    change u (0 : Fin (2*k+2)).succ = (w:ℚ) at hw
    refine ⟨(v,w) :: ps, hv.symm, ⟨?_, ?_, het⟩, ?_, ?_⟩
    · rw [← hv, ← hw]
      exact he 0
    · change |(w:ℚ) + hd (t (Fin.last _)) ps / 2| < 1
      rw [hh, ← hw]
      exact he (0 : Fin (2*k+1)).succ
    · change (∑ i : Fin ((2*k+1)+1+1), u i) = _
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hv, hw]
      change (v:ℚ) + ((w:ℚ) + ∑ i, t i) = _
      have htlast : t (Fin.last _) = u (Fin.last (2*(k+1))) := rfl
      rw [hs, htlast]
      simp only [tot, Int.cast_add]
      ring
    · intro ha hpair
      obtain ⟨rfl,rfl,ht⟩ := hpair
      have ht' := hz ha ht
      funext i
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
      · simpa using hv
      · simpa using hw
      · exact congrFun ht' l

/-- Strict odd-block test on `Fin`, with the last coordinate as pivot. -/
theorem fin_block (k : ℕ) (u : Fin (2*k+1) → ℚ)
    (hint : ∀ i : Fin (2*k), ∃ z : ℤ, u i.castSucc = z)
    (he : ∀ i : Fin (2*k), |u i.castSucc + u i.succ / 2| < 1)
    (close : |u (Fin.last _) + u 0 / 2| < 1) :
    |∑ i, u i| < 1 ∧ ((∑ i, u i) = 0 → u = 0) := by
  obtain ⟨ps, hh, het, hs, hz⟩ := collect k u hint he
  obtain ⟨hsmall, hzero⟩ := odd_block _ ps het (hh ▸ close)
  rw [hs]
  exact ⟨hsmall, fun h ↦ hz (hzero h).1 (hzero h).2⟩

end DSS.OddPairs
