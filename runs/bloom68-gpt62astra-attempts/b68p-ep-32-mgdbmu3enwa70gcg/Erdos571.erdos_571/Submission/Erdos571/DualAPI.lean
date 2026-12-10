import Submission.Erdos571.Tile
import Submission.Erdos571.ThetaMoment

/-! Common interface for the direct-pole construction. `s` always counts
internal slots per replaced edge; the central length is `s+1`. -/
namespace E571Work.Dual
open SimpleGraph Finset Function
noncomputable section
open scoped Classical

structure Frame (U E : Type) where
  side : U → Bool
  src : E → U
  dst : E → U
  src_side : ∀ e, side (src e) = false
  dst_side : ∀ e, side (dst e) = true

structure Host (V M : Type) where
  G : SimpleGraph V
  side : V → Bool
  proper : ∀ {x y}, G.Adj x y → side x ≠ side y
  marks : V → V → Finset M
  symm : ∀ x y, marks x y = marks y x

variable {U E V M : Type}

def Bounded [Fintype V] (H : Host V M) (b B : ℕ) : Prop :=
  (∀ x y, H.G.Adj x y → (H.marks x y).card ≤ b) ∧
  ∀ x c, (univ.filter (fun y ↦ H.G.Adj x y ∧ c ∈ H.marks x y)).card ≤ B

def Fit (F : Frame U E) (H : Host V M) : Prop :=
  ∃ f : U → V, Injective f ∧ (∀ u, H.side (f u) = F.side u) ∧
    (∀ e, H.G.Adj (f (F.src e)) (f (F.dst e))) ∧
    Pairwise (fun i j ↦ Disjoint (H.marks (f (F.src i)) (f (F.dst i)))
      (H.marks (f (F.src j)) (f (F.dst j))))

def Robust (F : Frame U E) (δ : ℝ) : Prop := ∀ b B : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ {V M : Type} [Fintype V] [Fintype M] (H : Host V M), Bounded H b B →
    C * (Fintype.card V : ℝ)^(1+δ) < Nat.card H.G.edgeSet → Fit F H

abbrev DV (U E : Type) (s : ℕ) := (U ⊕ Bool) ⊕ E × Fin s
abbrev DE (U E : Type) (s : ℕ) := U ⊕ E × Fin (s+1)

/-- Positions in a directed route starting at a false-side vertex. -/
def atPos (F : Frame U E) (s : ℕ) (e : E) (i : Fin (s+2)) : DV U E s :=
  if h : i.val = 0 then .inl (.inl (F.src e)) else if hh : i.val = s+1 then .inl (.inl (F.dst e))
  else .inr (e, ⟨i.val-1, by omega⟩)

def sideD (F : Frame U E) (s : ℕ) : DV U E s → Bool
  | .inl (.inl u) => F.side u && decide (s%2=0)
  | .inl (.inr b) => !(b && decide (s%2=0))
  | .inr (_,i) => decide (i.val%2=0)

def endsD (F : Frame U E) (s : ℕ) : DE U E s → DV U E s × DV U E s
  | .inl u => (.inl (.inr (F.side u)), .inl (.inl u))
  | .inr (e,i) => (atPos F s e i.castSucc, atPos F s e i.succ)

lemma side_atPos (F : Frame U E) (s : ℕ) (e : E) (i : Fin (s+2)) :
    sideD F s (atPos F s e i) = decide (i.val%2=1) := by
  unfold atPos; split_ifs with h h
  · simp [sideD,F.src_side,h]
  · simp only [sideD,F.dst_side,Bool.true_and,h,decide_eq_decide]; omega
  · simp only [sideD,decide_eq_decide]; omega

lemma proper_endsD (F : Frame U E) (s : ℕ) (j : DE U E s) :
    sideD F s (endsD F s j).1 ≠ sideD F s (endsD F s j).2 := by
  rcases j with u|⟨e,i⟩
  · simp [endsD,sideD]; cases F.side u <;> simp
  · simp [endsD,side_atPos]; omega

def dual (F : Frame U E) (s : ℕ) : Frame (DV U E s) (DE U E s) where
  side := sideD F s
  src j := if sideD F s (endsD F s j).1 then (endsD F s j).2 else (endsD F s j).1
  dst j := if sideD F s (endsD F s j).1 then (endsD F s j).1 else (endsD F s j).2
  src_side j := by have h := proper_endsD F s j; cases h₁ : sideD F s (endsD F s j).1 <;> simp_all
  dst_side j := by have h := proper_endsD F s j; cases h₁ : sideD F s (endsD F s j).1 <;> simp_all

/-- To realize a dual one may use its natural, not colour-sorted, edge directions. -/
lemma fit_dual (F : Frame U E) (s : ℕ) (H : Host V M) (f : DV U E s → V)
    (hi : Injective f) (hc : ∀ u, H.side (f u) = sideD F s u)
    (ha : ∀ j, H.G.Adj (f (endsD F s j).1) (f (endsD F s j).2))
    (hd : Pairwise (fun i j : DE U E s ↦ Disjoint
      (H.marks (f (endsD F s i).1) (f (endsD F s i).2))
      (H.marks (f (endsD F s j).1) (f (endsD F s j).2)))) : Fit (dual F s) H := by
  refine ⟨f,hi,hc,fun e ↦ ?_,fun i j hij ↦ ?_⟩
  · simp only [dual]; split <;> first | exact ha e | exact (ha e).symm
  · have h (e : DE U E s) : H.marks (f ((dual F s).src e)) (f ((dual F s).dst e)) =
        H.marks (f (endsD F s e).1) (f (endsD F s e).2) := by
      simp only [dual]; split <;> first | rfl | apply H.symm
    dsimp only; rw [h,h]; exact hd hij

abbrev nV (V : Type) [Fintype V] : ℝ := Fintype.card V

def Regular [Fintype V] (H : Host V M) (d K : ℝ) : Prop := ∀ v : V,
  d ≤ H.G.degree v ∧ (H.G.degree v : ℝ) ≤ K*d

def adjM [Fintype V] (H : Host V M) : Matrix V V ℝ := H.G.adjMatrix ℝ

def W [Fintype V] (H : Host V M) (k : ℕ) : ℝ := ((adjM H)^(2*k)).trace

end
end E571Work.Dual
