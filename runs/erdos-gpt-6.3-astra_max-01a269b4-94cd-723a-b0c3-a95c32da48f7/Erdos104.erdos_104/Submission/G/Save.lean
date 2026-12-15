import Submission.G.Probe
import Submission.G.Billing
import Submission.G.Average
import Submission.G.Watch

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

abbrev Grant (s : Stream) (p q : Pay) :=
  Watch s q ∧ Bounded s p ∧ Cheap s (p-q) ∧ Cheap s (-(p-q))

abbrev toll (w : Crop z) (r : R) (c : ℝ) (g : Pay) : Pay := fun i p =>
  if p.1.1 = r then 0 else min 0 (w.pulse.z i p * (inner z g i p - c))

private lemma grant (hh : EquippedLab h C) (w : Crop z) (r : R) (b : Bin ι) :
    ∃ g c, Predict Y.s C (h.ask r (bump b)) g ∧ Null w.pulse.s (toll w r c g) ∧
      ∀ x, h.Supp z r x → 0 < bump b x → 0 < c := by
  obtain ⟨g,hg⟩ := hh.bins r b
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, (∀ x, h.Supp z r x → 0 < bump b x → 0 < c) ∧
      ∀ l : Line z, l.Active → |l.b| ≤ giant a * (a.K+3) → l.role ≠ r → c ≤ mean l g := by
    by_cases hq : ∃ x, h.Supp z r x ∧ 0 < bump b x
    · obtain ⟨x,hx,hq⟩ := hq
      obtain ⟨d,hd,h₁⟩ := positive hh hx (bump_cont b) (fun _ => le_max_left _ _) hq (giant a*(a.K+3))
      exact ⟨_,fun _ _ _ => hd, fun l hl hb hr => h₁ l hl hb hr _ (read_ask hh (bump_cont b) hg l)⟩
    · obtain ⟨D,_,hD⟩ := hg.pred
      refine ⟨-D,fun x hx hv => False.elim (hq ⟨x,hx,hv⟩),fun l _ _ _ => ?_⟩
      apply ge_of_tendsto (l.home_probe.near hg.pred hg.steady)
      filter_upwards [Y.t.inherit.eventually hD,l.home_probe.mem] with i hi hj
      exact (abs_le.mp (hi _ (mem_row.mp hj).1)).1
  refine ⟨g,c,hg,?_,hc⟩
  let f : Pay := fun i p => if p.1.1 = r then 0 else min 0 (inner z g i p - c)
  have ht : toll w r c g = fun i p => w.pulse.z i p * f i p := by
    funext i p
    simp only [toll,f,Pulse.z,flag]
    split_ifs <;> simp
  rw [ht]; apply rare
  · obtain ⟨B,hB,hb⟩ := restrict_bound w hg.pred
    refine ⟨B + |c|,by positivity,hb.mono fun i hi p hp => ?_⟩
    have h0 : |(0:ℝ)| ≤ B+|c| := by rw [abs_zero];positivity
    dsimp only [f]; split; exact h0
    exact abs_min_le_max_abs_abs.trans (max_le h0 ((abs_sub _ _).trans (add_le_add (hi p hp) le_rfl)))
  intro ε he hm
  obtain ⟨l,hl,hb,p,hp,hs⟩ := (dense_pair hm).witness
  have hi : ∀ᶠ i in z.U, (p i).1.1 = l.role := by
    filter_upwards [hp.mem,l.fixed] with i hi hj
    rw [(mem_row.mp hi).2,hj]
  have hn : l.role ≠ r := by
    rintro rfl
    obtain ⟨i,hi',hs'⟩ := (hi.and hs).exists
    have : ε ≤ |(0:ℝ)| := by simpa only [f,if_pos hi'] using (Finset.mem_filter.mp hs').2
    rw [abs_zero] at this; exact he.not_ge this
  have ht : mean l g ≤ c - ε := by
    apply le_of_tendsto (hp.near hg.pred hg.steady)
    filter_upwards [hi,hs] with i hi' hs'
    obtain ⟨ha,hε⟩ := Finset.mem_filter.mp hs'
    have hin := (Finset.mem_inter.mp ha).2
    simp only [f,if_neg (hi'.trans_ne hn),P.inner, flag, if_pos hin,one_mul] at hε
    rcases le_total 0 (g (parent i) (p i) - c) with h|h
    · rw [min_eq_left h, abs_zero] at hε; linarith
    · rw [min_eq_right h, abs_of_nonpos h] at hε; linarith
  linarith [hc' l hl hb hn]

lemma pass_val (hh : EquippedLab h C) (w : Crop z) {p : ℕ → Pair} {l : Line z} (hp : Probe l p)
    (hy : ∀ᶠ i in z.U, p i ∈ w.pulse.A i) :
    Tendsto (fun i => (h.pass hh w).vec i (p i)) z.U (𝓝 (h.val l)) := by
  refine (observe hh hp).congr' ?_
  filter_upwards [hy] with i hi
  funext j
  simp [Lab.vec,Lab.pass,P.inner,flag,(Finset.mem_inter.mp hi).2]

private lemma saved (hh : EquippedLab h C) (w : Crop z) {D : Pay}
    (hp : EquippedLab (h.pass hh w) D)
    (hg : ∀ r b, ∃ g c, Predict w.pulse.s D ((h.pass hh w).ask r (bump b)) (inner z g) ∧
      Tiny w.pulse.s D (toll w r c g) ∧ ∀ x, h.Supp z r x → 0 < bump b x → 0 < c) :
    Saved h hh w D := by
  intro F' z' r x hx
  obtain ⟨j,hj⟩ := exists_ne r
  obtain ⟨_,_,ha⟩ := diverse z'
  obtain ⟨l,hl,hr,_⟩ := ((ha j 1 one_pos).1).witness
  have hn := hr.trans_ne hj
  refine ⟨2*a.K+|l.b|,fun ε he => ?_⟩
  obtain ⟨b,hb,hb'⟩ := bin (x := x) he
  obtain ⟨g,c,pg,hg',hc⟩ := hg r b
  have hm : c ≤ mean l (inner z g) := by
    have hzero := tiny_at (z := z') (p := l.home) hg'
      (l.home_probe.mem.mono fun _ hi => (mem_row.mp hi).1) l.home_probe.loc
    refine sub_nonneg.mp (le_of_tendsto_of_tendsto hzero
      ((l.home_probe.near pg.pred pg.steady).sub_const c) ?_)
    filter_upwards [hl,l.fixed] with i hi h1
    simp [toll,Pulse.z, flag, hi,Line.home,View.home,h1.trans_ne hn] at *
  have hrate := read_ask hp (bump_cont b) pg l 0 1 one_pos
  apply (hrate.thick (mul_pos (H.flat hp.equip z' l hl).1 ((hc _ hx hb).trans_le hm))).mono
  intro t ht
  change 0 < Z.cone _ _ _ _ _ at ht
  unfold Z.cone Lab.test at ht
  split at ht; exact False.elim (lt_irrefl _ ht)
  split at ht
  case isFalse => simp at ht
  next h1 =>
    refine ⟨h1.1,h1.2,?_,hb' _ (right_ne_zero_of_mul ht.ne')⟩
    have hx : |l.inter t| ≤ 1 := by
      by_contra! h
      exact left_ne_zero_of_mul ht.ne' (by simp [tent,max_eq_left (sub_nonpos.mpr h.le)])
    have hne := hn.trans_eq h1.2.symm
    rw [← sub_add_cancel t.b l.b, ← H.AlignAux.cross hne]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (by linarith [abs_sub l.m t.m,l.mag,t.mag])

theorem save (hh : EquippedLab h C) (w : Crop z)
    {I J K Q R' : Type} [Countable I] [Countable J] [Countable K] [Countable Q] [Countable R']
    {f : I → Pay} {p q : J → Pay} {r : K → Pay} {v : Q → Fee} {m : R' → Pay}
    (hf : ∀ i, Bounded w.pulse.s (f i)) (hp : ∀ j, Grant w.pulse.s (p j) (q j))
    (hr : ∀ j, Null w.pulse.s (r j)) (hv : ∀ j, Low w.pulse (v j))
    (hm : ∀ j, Watch w.pulse.s (m j)) :
    ∃ D : Pay, EquippedLab (h.pass hh w) D ∧ Saved h hh w D ∧
      (∀ i, ∃ u, Predict w.pulse.s D (f i) u) ∧ (∀ j, Predict w.pulse.s D (p j) (q j)) ∧
      (∀ j, Tiny w.pulse.s D (r j)) ∧ (∀ j, Fine w.pulse D (v j)) ∧
      (∀ j, See w.pulse.s D (m j)) := by
  choose g c pg hg hc using grant hh w
  let V := R × Bin ι
  let P : J ⊕ V → Pay := Sum.elim p (fun t => inner z (h.ask t.1 (bump t.2)))
  let Q' : J ⊕ V → Pay := Sum.elim q (fun t => inner z (g t.1 t.2))
  let R'' : K ⊕ V → Pay := Sum.elim r (fun t => toll w t.1 (c t.1 t.2) (g t.1 t.2))
  have h1 : ∀ j, Grant w.pulse.s (P j) (Q' j) := by
    rintro (j|⟨b,v⟩)
    · exact hp j
    · exact carry w (pg b v)
  have h2 : ∀ j, Null w.pulse.s (R'' j) := by
    rintro (j|⟨b,v⟩)
    · exact hr j
    · exact hg b v
  obtain ⟨D, he, a₁,a₂,a₃,a₄,a₅⟩ := bill (h.pass hh w) hf h1 h2 hv hm
  refine ⟨D,he,saved hh w he ?_,a₁,fun j => a₂ (.inl j), fun j => a₃ (.inl j),a₄,a₅⟩
  intro r b
  exact ⟨_,_,by rw [←inner_ask]; exact a₂ (.inr (r,b)),a₃ (.inr (r,b)),hc r b⟩

end Erdos104.G
