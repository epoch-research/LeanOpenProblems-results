import Submission.U.Base

noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

theorem fixed_theta (ht : 0 < τ) (hs : Sane h z) : ∃ θ : ℝ, 0 < θ ∧
    ∀ l : Line z, central l → θ ≤ l.θ 0 1 := by
  obtain ⟨D,hD,hmajor⟩ := B.major a ht (a.K+1) (by linarith [a.hk])
  obtain ⟨p,hm,hp⟩ := B.moments (z := z) hs.eq (fun _ => 1) continuous_const
  refine ⟨p/D, div_pos (B.mass_pos hs.eq hm) hD, ?_⟩
  intro l hl
  rw [div_le_iff₀ hD, mul_comm]
  apply le_of_tendsto hp
  filter_upwards [hmajor hs.eq.equip hl.active (bd_disk hl.disk l.mag)] with i hi
  rw [div_le_iff₀ (by unfold k; positivity : 0 < (k i:ℝ))]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (centers z i))) hi

-- Charge each rejected edge to one exceptional vertex. Its first coordinate
-- recovers the chosen role, so the two arms together still cost at most |E|.
private lemma rejected_le (w : View a) (b : V) (x r : ℝ) (E : Finset V) {S : System}
    (hs : S ⊆ B.star w b x r) (hb : ∀ e ∈ S, ∃ j, j ≠ b.1 ∧ v e j ∈ E) :
    S.card ≤ E.card := by
  choose! j hj using hb
  refine Finset.card_le_card_of_injOn (fun e => v e (j e)) (fun e he => (hj e he).2) ?_
  intro e he f hf h
  have hrole : j e = j f := congrArg Prod.fst h
  change v e (j e) = v f (j f) at h
  rw [← hrole] at h
  exact B.arm_inj w b x r (hj e he).1.symm (hs he) (hs hf) h

theorem exclude {l : Line z} (he : Equipped Y C) (ht : 0 < τ) (hl : l.Active)
    (x : ℝ) {r : ℝ} (hr : 0 < r) (E : ℕ → Finset V)
    (hc : ∀ᶠ i in z.U, 16*((E i).card:ℝ) ≤ τ * l.θ 0 1 * r * (k i:ℝ)) :
    ∃ t : Trio z, Along t l ∧ |t.pt.1-x| ≤ r ∧
      ∀ j, j ≠ l.role → ∀ᶠ n in z.U, (t.lines j).seq n ∉ E n := by
  let bad (i : ℕ) (e : Edge) := ∃ j, j ≠ l.role ∧ v e j ∈ E i
  let S (i : ℕ) := (B.star (z.atI i) (l.seq i) x r).filter fun e => ¬ bad i e
  have hs : ∀ᶠ i in z.U, S i ⊆ B.star (z.atI i) (l.seq i) x r :=
    Eventually.of_forall fun _ => Finset.filter_subset _ _
  have hθ := (H.flat he z l hl).1
  have hb : ∀ᶠ i in z.U, τ * l.θ 0 1 * r / 8 * (k i:ℝ) ≤ (S i).card := by
    filter_upwards [B.reach ht he hl x hr, hc, l.fixed] with i hi hE hf
    have hbad : (((B.star (z.atI i) (l.seq i) x r).filter (bad i)).card:ℝ) ≤ (E i).card := by
      apply Nat.cast_le.mpr
      refine rejected_le _ _ x r _ (Finset.filter_subset _ _) ?_
      intro e hmem
      rw [hf]
      exact (Finset.mem_filter.mp hmem).2
    rw [← Finset.card_filter_add_card_filter_not (s := B.star (z.atI i) (l.seq i) x r)
      (bad i), Nat.cast_add _ (S i).card] at hi
    unfold S
    linarith only [hi, hE, hbad, Nat.cast_nonneg (α := ℝ) (E i).card]
  obtain ⟨t,ha,hm,hx⟩ := B.choose_trio hs (by positivity) hb
  refine ⟨t,ha,hx,?_⟩
  intro j hj
  filter_upwards [hm,t.matchV] with i hi hv
  rw [← hv j]
  exact fun hmem => (Finset.mem_filter.mp hi).2 ⟨j,hj,hmem⟩

end Erdos104.U
