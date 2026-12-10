import Submission.Compiler713.PinnedPaths
import Submission.Compiler713.BareLift

/-! # A bounded corner diagonal forces open terminal pairs in density

Every ordered terminal pair is counted at most once, even if it admits many
oriented squares. No bound on its own codegree is assumed. Cut off at degree
`d` of the *first chosen corner*. Small degrees cost `n*d²`; at larger degrees,
any charged bad path leaves at most `K` choices of the other terminal. This is
a finite statement in every ordinary host, also for an arbitrary port set `X`.
-/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Pinned

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Some distinct, ordered corners of this terminal pair have codegree ≤ `K`. -/
def LowCorner (K : ℕ) (h p : V) : Prop :=
  ∃ c : V × V, PinnedSquare G h p c.1 c.2 ∧ co G c ≤ K

/-- Ordered terminal pairs into `X` with a bounded corner diagonal. -/
noncomputable def lowPairs (K : ℕ) (X : Finset V) : Finset (V × V) :=
  univ.filter fun z => z.2 ∈ X ∧ LowCorner G K z.1 z.2

/-- Open terminal pairs into `X` (the orientation is hub first). -/
noncomputable def openPairs (u B : ℕ) (X : Finset V) : Finset (V × V) :=
  univ.filter fun z => z.2 ∈ X ∧ OpenPair G u B z.1 z.2

/-- Those bounded-corner terminal pairs with *no* open kernel in any orientation. -/
noncomputable def lowNonopenPairs (u B K : ℕ) (X : Finset V) : Finset (V × V) :=
  (lowPairs G K X).filter fun z => ¬OpenPair G u B z.1 z.2

@[simp] theorem mem_lowPairs {K : ℕ} {X : Finset V} {z : V × V} :
    z ∈ lowPairs G K X ↔ z.2 ∈ X ∧ LowCorner G K z.1 z.2 := by simp [lowPairs]

omit [DecidableRel G.Adj] in
@[simp] theorem mem_openPairs {u B : ℕ} {X : Finset V} {z : V × V} :
    z ∈ openPairs G u B X ↔ z.2 ∈ X ∧ OpenPair G u B z.1 z.2 := by simp [openPairs]

@[simp] theorem mem_lowNonopenPairs {u B K : ℕ} {X : Finset V} {z : V × V} :
    z ∈ lowNonopenPairs G u B K X ↔
    (z.2 ∈ X ∧ LowCorner G K z.1 z.2) ∧ ¬OpenPair G u B z.1 z.2 := by
  simp [lowNonopenPairs]

/-- Double-count the charges from a family of distinct prescribed nonopen
squares. Fixing the charged path fixes `h,r,s`; the possible `p` lie in
`common G r s`, even if no bound at all holds on `co G (h,p)`. -/
theorem nonopen_charge {α : Type*} (Y : Finset α) (h p r s : α → V)
    {u B k K m : ℕ} (hk : u+B+4 ≤ k)
    (sq : ∀ i ∈ Y, PinnedSquare G (h i) (p i) (r i) (s i))
    (hn : ∀ i ∈ Y, ¬OpenKernel G u B (h i) (p i) (r i) (s i))
    (low : ∀ i ∈ Y, co G (r i,s i) ≤ K)
    (room : ∀ i ∈ Y, m ≤ G.degree (r i) - (B+4))
    (key : ∀ i ∈ Y, ∀ j ∈ Y, h i=h j → p i=p j → r i=r j → s i=s j → i=j) :
    Y.card * m ≤ Pbad G k * K := by
  classical
  let link (i : α) (z : Quad V) := z.r = r i ∧ z.h = h i ∧ z.s = s i
  apply card_mul_le_card_mul link (t:=badPaths G k)
  · intro i hi
    apply ((room i hi).trans (le_badHelpers_of_not_open G (sq i hi) hk (hn i hi))).trans
    apply card_le_card_of_injOn (fun w => (⟨w,r i,h i,s i⟩ : Quad V))
    · intro w hw
      exact (mem_bipartiteAbove link).mpr ⟨(mem_badPaths G).mpr ((mem_badHelpers G).mp hw), rfl, rfl, rfl⟩
    · exact fun _ _ _ _ he => congrArg Quad.w he
  · intro z _
    let U := Y.bipartiteBelow link z
    change U.card ≤ K
    rcases U.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    have hit {i} (hi : i ∈ U) : i ∈ Y ∧ (z.r=r i ∧ z.h=h i ∧ z.s=s i) := (mem_bipartiteBelow link).mp hi
    have cap : (common G z.r z.s).card ≤ K := by
      rw [(hit hi).2.1,(hit hi).2.2.2]
      exact low i (hit hi).1
    apply le_trans _ cap
    apply card_le_card_of_injOn p
    · intro j hj
      rw [(hit hj).2.1,(hit hj).2.2.2]
      have q := sq j (hit hj).1
      exact (mem_common G).mpr ⟨q.pr.symm,q.ps.symm⟩
    · intro i hi j hj he
      obtain ⟨hi',hir,hih,his⟩ := hit hi
      obtain ⟨hj',hjr,hjh,hjs⟩ := hit hj
      exact key i hi' j hj' (hih.symm.trans hjh) he (hir.symm.trans hjr) (his.symm.trans hjs)

/-- Finite, integral bounded-corner-to-open estimate. The division is natural
(floor). `d` is the degree cutoff and `K` only cuts off the *corner* codegree. -/
theorem low_nonopen_le (u B k K d : ℕ) (X : Finset V) (hk : u+B+4 ≤ k) (hd : B+4 ≤ d) :
    (lowNonopenPairs G u B K X).card ≤
      Fintype.card V * d^2 + K * Pbad G k / (d+1-(B+4)) := by
  classical
  let A := lowNonopenPairs G u B K X
  have ex z (hz : z ∈ A) : LowCorner G K z.1 z.2 := ((mem_lowNonopenPairs G).mp hz).1.2
  let c (z : V × V) := if hz : z ∈ A then Classical.choose (ex z hz) else z
  have corners z (hz : z ∈ A) : PinnedSquare G z.1 z.2 (c z).1 (c z).2 ∧ co G (c z) ≤ K := by
    simpa only [c,dif_pos hz] using Classical.choose_spec (ex z hz)
  let L := A.filter fun z => G.degree (c z).1 ≤ d
  let H := A.filter fun z => d < G.degree (c z).1
  have cov : A ⊆ L ∪ H := by
    intro z hz
    simp only [L,H,mem_union,mem_filter,hz,true_and]
    omega
  have sm : L.card ≤ Fintype.card V * d^2 := by
    calc
      L.card ≤ ∑ _r : V, d^2 := by
        apply count_by (fun z => (c z).1) id (fun r => G.neighborFinset r ×ˢ G.neighborFinset r)
          (fun _ => d^2) (fun _ _ => mem_univ _)
        · intro z hz
          have q := (corners z (mem_filter.mp hz).1).1
          exact mem_product.mpr ⟨(G.mem_neighborFinset _ _).mpr q.hr.symm,
            (G.mem_neighborFinset _ _).mpr q.pr.symm⟩
        · exact fun _ _ _ _ _ h => h
        · intro z hz
          simp only [card_product,card_neighborFinset_eq_degree, pow_two]
          exact Nat.mul_le_mul (mem_filter.mp hz).2 (mem_filter.mp hz).2
      _ = _ := by simp
  have lg : H.card ≤ K * Pbad G k / (d+1-(B+4)) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d+1-(B+4))).mpr
    rw [mul_comm K]
    apply nonopen_charge G H Prod.fst Prod.snd (fun z => (c z).1) (fun z => (c z).2) hk
    · exact fun z hz => (corners z (mem_filter.mp hz).1).1
    · intro z hz hopen
      exact ((mem_lowNonopenPairs G).mp (mem_filter.mp hz).1).2 ⟨_,_,hopen⟩
    · exact fun z hz => (corners z (mem_filter.mp hz).1).2
    · intro z hz
      exact Nat.sub_le_sub_right (mem_filter.mp hz).2 _
    · exact fun _ _ _ _ hh hp _ _ => Prod.ext hh hp
  exact (card_le_card cov).trans ((card_union_le L H).trans (Nat.add_le_add sm lg))

/-- Consequently, a lower bound for the density of bounded-corner pairs into
`X` gives a lower bound for actual open pairs into `X`, up to the displayed
finite error. Both terms use only degree and ordered **off-diagonal** counts. -/
theorem lowPairs_le_open_add (u B k K d R Δ : ℕ) (X : Finset V)
    (hk : u+B+4 ≤ k) (hd : B+4 ≤ d) (hΔ : ∀ v, G.degree v ≤ Δ) :
    (lowPairs G K X).card ≤ (openPairs G u B X).card +
      (Fintype.card V * d^2 +
        K * (4*k*R*(Fintype.card V)^2 + 2*Δ*tail G R) / (d+1-(B+4))) := by
  classical
  have sub : lowPairs G K X ⊆ openPairs G u B X ∪ lowNonopenPairs G u B K X := by
    intro z hz
    by_cases ho : OpenPair G u B z.1 z.2
    · exact mem_union_left _ ((mem_openPairs G).mpr ⟨((mem_lowPairs G).mp hz).1,ho⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,ho⟩)
  apply (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left _ _))
  exact (low_nonopen_le G u B k K d X hk hd).trans (Nat.add_le_add_left
    (Nat.div_le_div_right (Nat.mul_le_mul_left K (Pbad_le G k R Δ hΔ))) _)

/-- The same bound at a real cutoff `a * √n`, with no rounding slack. Below
that cutoff there is no loss in using `⌊a * √n⌋`; above it the first possible
degree is its successor. -/
theorem low_nonopen_le_sqrt (u B k K : ℕ) (X : Finset V) (a : ℝ)
    (hk : u+B+4 ≤ k) (hcut : (B:ℝ)+4 < a*Real.sqrt (Fintype.card V)) :
    ((lowNonopenPairs G u B K X).card : ℝ) ≤ a^2*(Fintype.card V : ℝ)^2 +
      (K:ℝ) / (a*Real.sqrt (Fintype.card V) - ((B:ℝ)+4)) * Pbad G k := by
  let n : ℝ := Fintype.card V
  let t := a * Real.sqrt n
  let d : ℕ := ⌊t⌋₊
  have ht : (B:ℝ)+4 < t := hcut
  have ht₀ : 0 ≤ t := by
    have : 0 ≤ (B:ℝ) := by positivity
    linarith
  have hd : B+4 ≤ d := Nat.le_floor (by push_cast; linarith)
  have hlo : (d:ℝ) ≤ t := Nat.floor_le ht₀
  have hhi : t < (d:ℝ)+1 := Nat.lt_floor_add_one t
  have hbound := low_nonopen_le G u B k K d X hk hd
  calc
    ((lowNonopenPairs G u B K X).card : ℝ) ≤
        ((Fintype.card V * d^2 + K * Pbad G k / (d+1-(B+4)) : ℕ) : ℝ) := by exact_mod_cast hbound
    _ = n*(d:ℝ)^2 + ((K * Pbad G k / (d+1-(B+4)) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ n*t^2 + ((K:ℝ) * Pbad G k) / (t-((B:ℝ)+4)) := by
      apply add_le_add
      · have hn : 0 ≤ n := Nat.cast_nonneg _
        gcongr
      · calc
          _ ≤ ((K * Pbad G k : ℕ):ℝ) / ((d+1-(B+4) : ℕ):ℝ) := Nat.cast_div_le
          _ ≤ _ := by
            rw [Nat.cast_sub (by omega : B+4 ≤ d+1)]
            push_cast
            exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ = _ := by
      dsimp only [t,n]
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      ring

end Compiler713.Pinned

namespace Compiler713.Bare
open Pinned

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxRecDepth 16000 in
/-- The actual full-graph forbidden-set budget for `Bare.S`. -/
theorem pin_budget_eq : K₀ = 2723 := by decide

/-- Literal `Bare.S` buses, with all `K₀` labels allowed in the forbidden set. -/
theorem low_corner_nonopen (K d : ℕ) (X : Finset V) (hd : 2727 ≤ d) :
    (lowNonopenPairs G 57 K₀ K X).card ≤ Fintype.card V * d^2 + K * Pbad G 2784 / (d+1-2727) := by
  rw [pin_budget_eq]
  exact low_nonopen_le G 57 2723 2784 K d X (by decide) hd

/-- The real bounded-corner/nonopen estimate for the actual singleton budget. -/
theorem low_corner_nonopen_real (K : ℕ) (X : Finset V) (a : ℝ)
    (hd : (2727:ℝ) < a*Real.sqrt (Fintype.card V)) :
    ((lowNonopenPairs G 57 K₀ K X).card : ℝ) ≤ a^2*(Fintype.card V : ℝ)^2 +
      K / (a*Real.sqrt (Fintype.card V) - 2727) * Pbad G 2784 := by
  rw [pin_budget_eq]
  have hc := low_nonopen_le_sqrt G 57 2723 2784 K X a (by decide) (by norm_num; exact hd)
  norm_num at hc
  exact hc

/-- Also usable with the enlarged forbidden budget `5000` for the dense-open
compiler: a lower bound for `lowPairs` transfers to *actual* open pairs. -/
theorem low_corner_open_density (K d R Δ : ℕ) (X : Finset V) (hd : 5004 ≤ d)
    (hΔ : ∀ v, G.degree v ≤ Δ) :
    (lowPairs G K X).card ≤ (openPairs G 57 5000 X).card +
      (Fintype.card V * d^2 +
        K * (4*5061*R*(Fintype.card V)^2 + 2*Δ*tail G R) / (d+1-5004)) :=
  lowPairs_le_open_add G 57 5000 5061 K d R Δ X (by decide) hd hΔ

end Compiler713.Bare
