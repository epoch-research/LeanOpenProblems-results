import Submission.ChainCounts
import Submission.Erdos571CleanLower

/-!
# The arithmetic guarded word

For `2P < B` choose `k=(B-1)/P` and `m=(B-1)%P+1`. This agrees with the
usual division except at an integer reciprocal, where it chooses `k₀-1`.
`prefix i` counts guards plus ordinary ends in `[0,i)`. At a positive
index it is `floor(i P/m)+1`, i.e. the ceiling at internal indices of a
primitive word, with the required extra unit at the final endpoint. Weak
eligibility and the *exact*, not just proportional, counts do not need
coprimality. For primitive inputs the proper standalone tests are strict.
-/
namespace E571.Chain.Arithmetic
open Finset SimpleGraph

def prefixCount (P m i : ℕ) := if i = 0 then 0 else i*P/m+1

def armCount (P m i : ℕ) := prefixCount P m (i+1) - (prefixCount P m i + 1)

def offset (P m i : ℕ) := if i = 0 then 0 else m - (i*P % m)

@[simp] theorem prefix_zero (P m : ℕ) : prefixCount P m 0 = 0 := rfl
@[simp] theorem offset_zero (P m : ℕ) : offset P m 0 = 0 := rfl
@[simp] theorem prefix_end {m : ℕ} (hm : 0 < m) (P : ℕ) : prefixCount P m m = P+1 := by
  simp [prefixCount,hm.ne']
@[simp] theorem offset_end {m : ℕ} (hm : 0 < m) (P : ℕ) : offset P m m = m := by simp [offset,hm.ne']

theorem prefix_succ {m P : ℕ} (hm : 0 < m) (hmp : m ≤ P) (i : ℕ) :
    prefixCount P m (i+1) = prefixCount P m i + 1 + armCount P m i := by
  have h : prefixCount P m i + 1 ≤ prefixCount P m (i+1) := by
    cases i with
    | zero => simp [prefixCount]
    | succ i =>
      simp only [prefixCount,Nat.succ_ne_zero,if_false,Nat.add_le_add_iff_right]
      apply (Nat.le_div_iff_mul_le hm).mpr
      have h₁ := Nat.div_mul_le_self ((i+1)*P) m
      calc
        _ = ((i+1)*P/m)*m + m := Nat.succ_mul ..
        _ ≤ (i+1)*P + P := Nat.add_le_add h₁ hmp
        _ = _ := (Nat.succ_mul ..).symm
  unfold armCount; omega

theorem interval_prefix {m P l h : ℕ} (hm : 0 < m) (hmp : m ≤ P) (hl : l ≤ h) :
    prefixCount P m h = prefixCount P m l + (h-l) + armSum (armCount P m) l h := by
  induction h,hl using Nat.le_induction with
  | base => simp [armSum]
  | succ h hl ih =>
    rw [prefix_succ hm hmp h,ih]; simp only [armSum,sum_Ico_succ_top hl]; omega

theorem long_prefix {m P l h : ℕ} (hm : 0 < m) (hmp : m ≤ P) (hl : l < h) :
    prefixCount P m h = prefixCount P m l + longs (armCount P m) l h + 1 := by
  have := interval_prefix hm hmp hl.le
  unfold longs; omega

theorem scaled_prefix {m : ℕ} (hm : 0 < m) (P i : ℕ) :
    m * prefixCount P m i = P*i + offset P m i := by
  by_cases h : i = 0
  · simp [h]
  have he := Nat.div_add_mod (i*P) m
  have hr := Nat.mod_lt (i*P) hm
  simp only [prefixCount,offset,if_neg h,Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_comm P i]; omega

theorem offset_le (P m i : ℕ) : offset P m i ≤ m := by unfold offset; split <;> omega

theorem offset_pos {m i : ℕ} (hm : 0 < m) (P : ℕ) (hi : 0 < i) : 0 < offset P m i := by
  simp only [offset,if_neg hi.ne']; have := Nat.mod_lt (i*P) hm; omega

theorem offset_lt {P m i : ℕ} (hc : Nat.Coprime m P) (hi : 0 < i) (him : i < m) : offset P m i < m := by
  have hn : i*P % m ≠ 0 := by
    intro he
    have hd : m ∣ P*i := Nat.mul_comm i P ▸ Nat.dvd_of_mod_eq_zero he
    exact him.not_ge (Nat.le_of_dvd hi (hc.dvd_of_dvd_mul_left hd))
  simp only [offset,if_neg hi.ne']; omega

/-- Cross-multiplied identity (3), without truncated subtraction. -/
theorem interval_identity {m P l h : ℕ} (hm : 0 < m) (hmp : m ≤ P) (hl : l < h) (k : ℕ) :
    P * edges k (armCount P m) l h + offset P m h =
      (m+k*P) * longs (armCount P m) l h + m + offset P m l := by
  have h₁ := congrArg (m * ·) (long_prefix hm hmp hl)
  simp only [Nat.mul_add,scaled_prefix hm,Nat.mul_one] at h₁
  have h₂ : P*(h-l) + P*l = P*h := by rw [← Nat.mul_add]; congr 1; omega
  unfold edges; nlinarith only [h₁,h₂]

def word (P m k : ℕ) (hm : 0 < m) (hk : 2 ≤ k) : Word := ⟨k,0,m,armCount P m,hk,hm⟩

theorem eligible {P m k : ℕ} (hm : 0 < m) (hmp : m ≤ P) (hk : 2 ≤ k) :
    (word P m k hm hk).Eligible P (m+k*P) := by
  refine ⟨by omega,by dsimp [word]; omega,?_⟩
  intro l h ok
  have identity := interval_identity hm hmp ok.2.1 k
  have := offset_le P m h
  change (m+k*P) * longs (armCount P m) l h ≤ P * edges k (armCount P m) l h
  omega

theorem proper_strict {P m k l h : ℕ} (hm : 0 < m) (hmp : m ≤ P) (hc : Nat.Coprime m P)
    (hl : l < h) (hh : h ≤ m) (proper : l ≠ 0 ∨ h ≠ m) :
    (m+k*P) * longs (armCount P m) l h < P * edges k (armCount P m) l h := by
  have := interval_identity hm hmp hl k
  rcases proper with he|he
  · have := offset_pos hm P (Nat.pos_of_ne_zero he); have := offset_le P m h; omega
  · have := offset_lt hc (by omega : 0 < h) (by omega : h < m); omega

/-- The opposite (cut) inequality on every saturated interval. -/
theorem saturated_cut {P m k l h : ℕ} (hm : 0 < m) (hmp : m ≤ P) (hk : 2 ≤ k)
    (ok : (word P m k hm hk).Valid l h) :
    let W := word P m k hm hk
    P*((h-l) + k*(longs W.arms l h + W.width l h)) ≤ (m+k*P)*(longs W.arms l h + W.width l h) := by
  have idn := interval_identity hm hmp ok.2.1 k
  unfold edges at idn
  have ha := offset_le P m l
  have hb := ok.2.2
  change h ≤ m at hb
  change P*((h-l)+k*(longs (armCount P m) l h +
    ((if 0 < l then 1 else 0)+(if h < m then 1 else 0)))) ≤ _
  change _ ≤ (m+k*P)*(longs (armCount P m) l h +
    ((if 0 < l then 1 else 0)+(if h < m then 1 else 0)))
  by_cases h₁ : 0 < l <;> by_cases h₂ : h < m <;> simp only [h₁,h₂,ite_true,ite_false] <;>
    (try have hz : l = 0 := by omega) <;> (try have he : h = m := by omega) <;>
    (try subst l) <;> (try subst h) <;> (try simp only [offset_end hm,offset_zero,Nat.add_zero,Nat.zero_add,Nat.sub_zero] at *) <;> nlinarith

theorem exact_longs {P m : ℕ} (hm : 0 < m) (hmp : m ≤ P) : longs (armCount P m) 0 m = P := by
  have h := long_prefix hm hmp hm
  simpa [prefix_end hm] using h.symm

theorem exact_edges {P m k : ℕ} (hm : 0 < m) (hmp : m ≤ P) : edges k (armCount P m) 0 m = m+k*P := by
  simp [edges,exact_longs hm hmp]

/-- The same labelled graph for the lower and (prospectively) for the sparse
upper. Includes unreduced pairs and integer reciprocals `B/P ≥ 3`. -/
theorem sparse_word (P B : ℕ) (hp : 0 < P) (hs : 2*P < B) :
    ∃ W : Word, W.start = 0 ∧ W.Eligible P B ∧ W.longCount = P ∧ W.measure = B := by
  let k := (B-1)/P
  let m := (B-1)%P + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmp : m ≤ P := Nat.mod_lt _ hp
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have he : m + k*P = B := by
    have hh := Nat.mod_add_div (B-1) P
    dsimp [k,m]; rw [Nat.mul_comm _ P]; omega
  exact ⟨word P m k hm hk,rfl,he ▸ eligible hm hmp hk,exact_longs hm hmp, (exact_edges hm hmp).trans he⟩

open scoped Classical in
/-- Interface to the unconditional existing clean lower; the only density
identity it needs is on the *actual* template. -/
theorem lower_of_counts {W : Word} {P B : ℕ} (hp : 0 < P) (hPB : P < B)
    (hp' : W.longCount = P) (hb' : W.measure = B) :
    ∃ t₀, ∀ t ≥ t₀, (fun n : ℕ => (n:ℝ)^(1+(P:ℝ)/B)) =O[Filter.atTop]
      (fun n => (extremalNumber n (W.power t) : ℝ)) := by
  apply Erdos571Clean.cleanPower_omega W.graph W.roots W.connected W.bipartite W.independent
    W.roots_nonempty W.roots_proper hp hPB
  rw [W.free_count,W.edge_count,hp',hb',mul_comm]

end E571.Chain.Arithmetic
