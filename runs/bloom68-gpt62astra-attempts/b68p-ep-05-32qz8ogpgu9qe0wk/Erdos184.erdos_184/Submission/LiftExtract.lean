import Submission.LiftWindow
import Submission.LiftCircuit

/-! Turn the equal-hub interval in one quotient tour into a paid subfamily.
No spokes from the rest of the tour are committed. -/
namespace EG184.Lifting
open Finset

variable {P Q : Segs} {labels : Family} {lab ok : ℕ → Block} {t : ℕ}

/-- Local extraction from a closed quotient trail. The size guarantee forces
all of `T.used` to be taken if the whole trail is short. -/
theorem extract (D : ClassData P labels lab ok t) (hQ : Q ⊆ P) (T : Trail lab Q)
    (closed : T.node T.n = T.node 0) :
    ∃ S ⊆ T.used, 0 < S.card ∧ min t T.n ≤ S.card ∧ Bill S ok 1 := by
  classical
  let prev (j : ℕ) := if j = 0 then T.n-1 else j-1
  let A (j : ℕ) := ok (T.arc (prev j)).dst ∩ ok (T.arc j).src
  have hpos := T.pos
  have hprev {j : ℕ} (hj : j < T.n) : prev j < T.n := by dsimp [prev]; split <;> omega
  have turn (j : ℕ) (hj : j < T.n) : t+2 ≤ (A j).card := by
    have hp := hprev hj
    apply D.supply _ (in_ends (hQ (T.mem _ hp)) (T.arc _).dst_mem) _ (in_ends (hQ (T.mem _ hj)) (T.arc _).src_mem)
    · intro eq
      have he := D.same_seg (hQ (T.mem _ hp)) (hQ (T.mem _ hj)) (on_segment (T.arc _).dst_mem)
        (eq ▸ on_segment (T.arc _).src_mem)
      have hij := T.inj _ hp _ hj he
      rw [hij] at eq; exact (T.arc j).ends_ne eq.symm
    · rw [(T.step _ hp).2,(T.step _ hj).1]
      by_cases hz : j = 0
      · subst j; simpa [prev,show T.n-1+1 = T.n by omega] using closed
      · rw [show prev j+1 = j by simp [prev,hz]; omega]
  obtain ⟨h,a,d,hc,hm,hd,han,hmin,hcycle,hubs⟩ := hub_window A T.n t T.pos turn
  let f (i : ℕ) := T.arc (a+i)
  let g (i : ℕ) := h (a+i)
  have hinj : ∀ i, i < d → ∀ j, j < d → (f i).seg = (f j).seg → i = j := by
    intro i hi j hj eq; have := T.inj _ (by omega) _ (by omega) eq; omega
  have hports (i : ℕ) (hi : i < d) : g i ∈ ok (f i).src ∧ g (i+1) ∈ ok (f i).dst := by
    have hh : a+i < T.n := by omega
    refine ⟨(mem_inter.mp (hm _ hh)).2,?_⟩
    by_cases hnext : a+i+1 < T.n
    · have hp : prev (a+i+1) = a+i := by simp [prev]
      have hh := (mem_inter.mp (hm (a+i+1) hnext)).1
      change h (a+i+1) ∈ ok (T.arc (prev (a+i+1))).dst at hh
      rw [hp] at hh; simpa only [g,f,Nat.add_assoc] using hh
    · have he : a+(i+1) = T.n := by omega
      have hp : prev 0 = a+i := by simp [prev]; omega
      change h (a+(i+1)) ∈ ok (T.arc (a+i)).dst
      rw [he,hc,← hp]; exact (mem_inter.mp (hm 0 hpos)).1
  have hsize := card_ids hinj
  refine ⟨ids f d,?_,by rwa [hsize],by rwa [hsize], pay_loop D f g d hd (by simpa [g] using hcycle)
    (fun i hi => hQ (T.mem (a+i) (by omega))) hinj hubs hports⟩
  intro p hp; obtain ⟨i,hi,rfl⟩ := mem_ids.mp hp
  exact mem_ids.mpr ⟨a+i,by omega,rfl⟩

end EG184.Lifting
