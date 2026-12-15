import Submission.Free
import Submission.Band
import Submission.MovePartition
import Submission.MoveRules

/-! # Constraints on the ranks at a generic edge of an extremal sequence -/

noncomputable section
namespace Erdos1083
open Filter

open scoped Classical in
/-- The two rank tests for an edge, relative to labels coded by `x` and `y` respectively. -/
structure Pressure {K : Type} [Field K] (F : Subfield K) (x y : Finset K) (a b : ℕ) : Prop where
  joint : ∀ t : Finset K, (∀ z ∈ t, z ∈ acl (adj F (x ∪ y))) →
    ∀ {i j d : ℕ}, 0 < d → rk F t = i + j + d →
      rk (adj F x) t ≤ i → rk (adj F y) t ≤ j → i + d ≤ b*d → j + d ≤ a*d → False
  mix : ∀ s t : Finset K, (∀ z ∈ s, z ∈ acl (adj F x)) → (∀ z ∈ t, z ∈ acl (adj F y)) →
    ∀ {p i q j : ℕ}, 0 < p → 0 < q → rk F s = p + i → rk F t = q + j →
      rk (adj F y) s ≤ i → rk (adj F x) t ≤ j →
      i*j ≤ (a-1)*p*j + (b-1)*q*i → False

variable {K : Type} [Field K] {F : Subfield K} {x y : Finset K} {a b : ℕ}

theorem Pressure.swap (h : Pressure F x y a b) : Pressure F y x b a := by
  classical
  constructor
  · intro t ht i j d hd h₁ h₂ h₃ h₄ h₅
    exact h.joint t (by rwa [Finset.union_comm]) hd (by rwa [add_comm j i]) h₃ h₂ h₅ h₄
  · intro t s ht hs q j p i hq hp ht' hs' h₁ h₂ h₃
    exact h.mix s t hs ht hp hq hs' ht' h₂ h₁ (by rwa [mul_comm i j, add_comm])

theorem Pressure.small_left (h : Pressure F x y a b) (hb : 1 ≤ b)
    (hr : rk F x ≤ a) (hn : ¬Free F x y) : False := by
  classical
  have lt : rk (adj F y) x < rk F x := by
    refine (rk_anti (le_adj F y) x).lt_of_ne fun e => hn (free_iff.mpr e).symm
  let i := rk (adj F y) x
  let d := rk F x - i
  have hd : 0 < d := Nat.sub_pos_of_lt lt
  have hdx : rk F x = 0 + i + d := by unfold d i; omega
  apply h.joint x (fun z hz => le_acl _ (mem_adj (Finset.mem_union_left _ hz))) hd hdx
  · exact le_of_eq (rk_zero.mpr (fun z hz => le_acl _ (mem_adj hz)))
  · exact le_rfl
  · simp [Nat.le_mul_of_pos_left d hb]
  · exact (show i + d ≤ a by omega).trans (Nat.le_mul_of_pos_right a hd)

variable {E X Y J T : Type} [Fintype J] [Fintype T] {U : Ultrafilter ℕ}
  {s : ℕ → Finset E} {V : Ultrafilter (ℕ × E)} {α : E → X} {β : E → Y}
  {g : ℕ → X → J → ℝ} {h : ℕ → Y → T → ℝ}

/-- A coordinated pair of endpoint parametrizations. -/
def pairFun (α : E → X) (β : E → Y) (g : ℕ → X → J → ℝ) (h : ℕ → Y → T → ℝ)
    (p : ℕ × E) := Sum.elim (g p.1 (α p.2)) (h p.1 (β p.2))

def lab (V : Ultrafilter (ℕ × E)) (α : E → X) (g : ℕ → X → J → ℝ) : Finset (Star V) :=
  vals (vec V (fun p => g p.1 (α p.2)))

theorem vals_pairFun : vals (vec V (pairFun α β g h)) = lab V α g ∪ lab V β h := by
  have eq : vec V (pairFun α β g h) = Sum.elim (vec V (fun p => g p.1 (α p.2)))
      (vec V (fun p => h p.1 (β p.2))) := by funext j; cases j <;> rfl
  rw [eq, vals_sum]; rfl

theorem GenericEdge.move (gen : GenericEdge U s (pairFun α β g h) V)
    (t : Finset (Star V)) (halg : ∀ z ∈ t, z ∈ acl (adj (base V) (lab V α g ∪ lab V β h)))
    {i j : ℕ} (hi : rk (adj (base V) (lab V α g)) t ≤ i)
    (hj : rk (adj (base V) (lab V β h)) t ≤ j) : Move α β U s V (rk (base V) t) i j := by
  obtain ⟨u,hu,hu',-⟩ := rk_basis (base V) t
  have lift (z : Star V) : ∃ f, star V f = z := by
    induction z using Germ.inductionOn with | _ f => exact ⟨f,rfl⟩
  choose f hf using fun k => lift (u k)
  let r (p : ℕ × E) (k : Fin (rk (base V) t)) := f k p
  have hr : vec V r = u := funext hf
  have hZ := gen.avoid r (by rw [hr, vals_pairFun]; exact fun k => halg _ (hu k)) (hr.symm ▸ hu')
  have sub : vals (vec V r) ⊆ t := by
    rw [hr]; intro z hz; obtain ⟨k,rfl⟩ := (mem_vals _ _).mp hz; exact hu k
  simpa only [Fintype.card_fin] using move_of_data hZ
    (sheet_of_alg V α g r ((rk_mono sub).trans hi))
    (sheet_of_alg V β h r ((rk_mono sub).trans hj))

private theorem rank_own {v : Finset K} (hh : ∀ z ∈ v, z ∈ acl (adj F x)) :
    rk (adj F x) v ≤ 0 := (rk_zero.mpr hh).le

theorem GenericEdge.pressure (gen : GenericEdge U s (pairFun α β g h) V)
    {L : ℕ → ℝ} {ε : ℝ} (ex : Extremal α β U s L a b ε) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Pressure (base V) (lab V α g) (lab V β h) a b := by
  constructor
  · intro t ht i j d hd hw hi hj hi' hj'
    exact ex.ban gen.toWide (gen.move t ht hi hj) hd hw hi' hj'
  · intro y z hy hz p i q j hp hq hr hs hi hj hmix
    have m := gen.move y (fun u hu => acl_mono (adj_mono le_rfl Finset.subset_union_left) (hy u hu))
      (rank_own hy) hi
    have n := gen.move z (fun u hu => acl_mono (adj_mono le_rfl Finset.subset_union_right) (hz u hu))
      hj (rank_own hz)
    rw [hr] at m; rw [hs] at n
    exact ex.ban_mix gen.toWide ha hb m n hp hq hmix

end Erdos1083
