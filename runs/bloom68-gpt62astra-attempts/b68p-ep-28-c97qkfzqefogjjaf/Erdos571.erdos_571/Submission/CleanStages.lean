import Submission.CleanHeavy

namespace E571.Cleaning
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- Integer-scaled loss at the one length `L` that will eventually be counted. -/
theorem scaled_loss {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    {P : Family W} (hP : Closed G P) {r L A D : ℕ} (hr : r ≤ L) (hd : 0 < D)
    (hD : ∀ w, G.degree w ≤ D) (s : Finset (Vec W r)) (hs : A*s.card ≤ Fintype.card W * D^r) :
    A*(P L).card ≤ A*(avoid P s L).card + (L+1)*(Fintype.card W * D^L) := by
  let Q := avoid P s
  have h := avoid_loss hP hd hD hr s
  have hpow : D^(L-r)*D^r = D^L := by rw [← pow_add, Nat.sub_add_cancel hr]
  have cost : A*(P L \ Q L).card ≤ (L+1)*(Fintype.card W * D^L) := calc
    _ ≤ A*((L+1)*(D^(L-r)*s.card)) := Nat.mul_le_mul_left A h
    _ = ((L+1)*D^(L-r))*(A*s.card) := by ac_rfl
    _ ≤ ((L+1)*D^(L-r))*(Fintype.card W*D^r) := Nat.mul_le_mul_left _ hs
    _ = (L+1)*(Fintype.card W*(D^(L-r)*D^r)) := by ac_rfl
    _ = _ := by rw [hpow]
  have full : (P L).card ≤ (P L \ Q L).card + (Q L).card := card_le_card_sdiff_add_card
  have scaled := Nat.mul_le_mul_left A full
  rw [Nat.mul_add] at scaled
  change A*(P L).card ≤ A*(Q L).card + _
  omega

/-- After stage `t`, fibers of length at most `t+1` are bounded. `A` is
chosen globally before the stages (it is the inverse loss ratio). -/
def Stage (S : Shape) (k A L t F D₀ : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ),
    0 < D → D₀ ≤ D → (∀ w, G.degree w ≤ D) → ¬ S.Anchored k G →
    ∃ P : Family W, Closed G P ∧ Bounded P (t+1) F ∧
      A*(paths G L).card ≤ A*(P L).card + t*(L+1)*(Fintype.card W * D^L)

theorem stages (S : Shape) (k : ℕ) (h : RichForces S k) (A L : ℕ) (hL : k+1 ≤ L)
    (t : ℕ) (ht : t ≤ k) : ∃ F D₀, Stage S k A L t F D₀ := by
  induction t with
  | zero =>
    refine ⟨1,0,?_⟩
    intro W _ G _ D _ _ _ _
    exact ⟨paths G,all_closed,bounded_one _,by simp⟩
  | succ t ih =>
    obtain ⟨F,D₁,hprev⟩ := ih (by omega)
    let r := t+2
    have hr : 2 ≤ r := by dsimp [r]; omega
    have hrk : r ≤ k+1 := by dsimp [r]; omega
    obtain ⟨M,D₂,hforce⟩ := h r hr hrk (A*F)
    let T := threshold r M F
    refine ⟨max F T,max D₁ D₂,?_⟩
    intro W inst G dec D hd hD₀ hD hfree
    obtain ⟨P,hP,hb,hcount⟩ := hprev W G D hd ((le_max_left ..).trans hD₀) hD hfree
    have hb' : Bounded P (r-1) F := hb
    let s := heavy P r T
    have hs : A*s.card ≤ Fintype.card W * D^r := by
      apply rich_paths_few hr hd hD hP hb' s (M := M)
      · intro p hp
        exact ⟨(mem_heavy.mp hp).1,rich_of_heavy hP hb' hp⟩
      · intro v Y hY
        exact (lt_of_not_ge (fun hge => hfree (hforce W G D ((le_max_right ..).trans hD₀) hD v Y hY hge))).le
    refine ⟨avoid P s,hP.avoid s,bounded_avoid_heavy hb,?_⟩
    have loss := scaled_loss hP (hrk.trans hL) hd hD s hs
    calc
      _ ≤ A*(P L).card + t*(L+1)*(Fintype.card W * D^L) := hcount
      _ ≤ (A*(avoid P s L).card + (L+1)*(Fintype.card W * D^L)) + t*(L+1)*(Fintype.card W * D^L) :=
        Nat.add_le_add_right loss _
      _ = _ := by ring

end
end E571.Cleaning
