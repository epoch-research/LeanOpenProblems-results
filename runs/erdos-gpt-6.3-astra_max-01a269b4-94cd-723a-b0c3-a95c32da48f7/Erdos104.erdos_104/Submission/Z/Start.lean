import Submission.Z.Base

noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {τ : ℝ}

theorem Book.lim (B : Book a) : Limited B.s := by
  obtain ⟨C,hC,h⟩ := B.count
  refine ⟨C^2, sq_pos_of_pos (zero_lt_one.trans_le hC), ?_⟩
  filter_upwards [h] with i hi
  let L := (B.p i).n.L
  change ((W.pairs L).card : ℝ) ≤ C^2 * B.size i ^ 2
  calc
    _ ≤ ((L ×ˢ L).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ = (L.card : ℝ)^2 := by rw [Finset.card_product, Nat.cast_mul, pow_two]
    _ ≤ (C * B.size i)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi _
    _ = _ := mul_pow _ _ _

lemma verts_card (E : System) : (verts E).card ≤ 3 * N E := by
  calc
    _ ≤ ∑ i : R, (E.image (fun e => v e i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : R, N E := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : ((E.image fun e => idx e i).image (Prod.mk i)).card ≤
          (E.image fun e => idx e i).card := Finset.card_image_le
      rw [Finset.image_image] at h
      refine h.trans ?_
      simp only [idx]
      split_ifs
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    _ = _ := by simp [R]

/-- Before pruning, take the full edge set on each ordered net. -/
private lemma fullBook (h : Staged a) : ∃ B : Book a,
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in B.s.U, δ * (B.s i).m ≤ (B.E i).card := by
  obtain ⟨δ,hδ,h⟩ := h
  have hk : 0 < a.K := zero_lt_one.trans_le a.hk
  have sample (i : ℕ) : ∃ p : Page a, p.b.ε ≤ 1 / ((i:ℝ)+1) ∧
      i+1 ≤ N p.b.E ∧ δ * (N p.b.E : ℝ)^2 ≤ p.E.card := by
    obtain ⟨b,he,hn,hd⟩ := h (4*a.K*((i:ℝ)+1))⁻¹ (by positivity) (i+1)
    have hscale : 4*b.ε*a.K ≤ 1 / ((i:ℝ)+1) := by
      rw [← one_div, le_div_iff₀ (by positivity)] at he
      rw [le_div_iff₀ (by positivity)]
      linarith only [he]
    have hs : 4*b.ε*a.K ≤ 1 := hscale.trans (by
      rw [div_le_iff₀ (by positivity), one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _))
    have ht : b.ε ≤ 1 / ((i:ℝ)+1) := le_trans (by
      linarith only [b.hε, mul_le_mul_of_nonneg_left a.hk b.hε.le]) hscale
    obtain ⟨n,hl,hm,hp,hc⟩ := W.lay b hs
    obtain ⟨rows⟩ := T.order n.P (fun p => (n.x p).1)
    exact ⟨⟨b,hs,n,b.E,rows,Finset.Subset.refl _,hm,hp,le_of_eq hl,hc⟩,ht,hn,hd⟩
  choose p he hn hd using sample
  have more (i : ℕ) : (i : ℝ) < (N (p i).b.E : ℝ) := Nat.cast_lt.mpr (hn i)
  let B : Book a := {
    t := time0
    p := p
    size := fun i => N (p i).b.E
    pos := fun i => (Nat.cast_nonneg i).trans_lt (more i)
    big := tendsto_atTop_mono (fun i => (more i).le)
      (tendsto_natCast_atTop_atTop.mono_left time0.top)
    tiny := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left time0.top)
      (fun i => (p i).b.hε.le) he
    count := by
      refine ⟨3,by norm_num,Eventually.of_forall fun i => ?_⟩
      exact_mod_cast (Finset.card_le_card (p i).line).trans (verts_card (p i).b.E)
  }
  exact ⟨B,δ,hδ,Eventually.of_forall hd⟩

theorem start (h : Staged a) : ∃ τ : ℝ, 0 < τ ∧ Nonempty (Pulse a τ) := by
  obtain ⟨B,hB⟩ := fullBook h
  obtain ⟨τ,hτ,A,F,hF,hlive⟩ := T.prune (n := fun i => (B.p i).n) (E := B.E)
    B.lim (fun i => (B.p i).marks) (fun _ => rfl) hB
  -- Keep the same ordered rows, so the stream in hlive is unchanged.
  let p (i : ℕ) : Page a := {
    B.p i with
    E := F i
    sub := (hF i).trans (B.p i).sub
    marks := (B.p i).marks.sub (hF i)
    hit := fun e he => (B.p i).hit e (hF i he)
  }
  let B' : Book a := { B with p := p }
  exact ⟨τ,hτ,⟨⟨B',A,hlive⟩⟩⟩

lemma Pulse.base (X : Pulse a τ) : Target X X.E := by
  obtain ⟨δ,hδ,h⟩ := X.live.freq
  exact ⟨δ,hδ,h.mono fun _ hi => ⟨Finset.Subset.refl _,hi⟩⟩

end Erdos104.Z
