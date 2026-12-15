import Submission.G.Maps
noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {f : Pay} {g : Chart ι} {d : ι → Pay}

lemma partner_bound (Y : Pulse a τ) {f g : Pay} (hf : Bounded Y.s f) (hg : Bounded Y.s g) :
    Bounded Y.s (partner Y f g) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A*B,mul_pos hA hB,?_⟩
  filter_upwards [ha,hb] with i hi hj p hp
  have hs : p.swap ∈ (Y.s i).P := by
    obtain ⟨hl,hm,hne⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨hm,hl,hne.symm⟩
  unfold partner Pulse.z flag
  split
  · rw [one_mul,abs_mul]
    exact mul_le_mul (hi _ hs) (hj _ hs) (abs_nonneg _) hA.le
  · rw [zero_mul,abs_zero]; exact (mul_pos hA hB).le

private lemma inner_partner (w : Crop z) (f g : Pay) :
    inner z (partner Y f g) = partner w.pulse (inner z f) (inner z g) := by
  funext i p
  rcases p with ⟨l,m⟩
  have hs : (m,l) ∈ core (z.atI i) ↔ (l,m) ∈ core (z.atI i) := ⟨core_swap,core_swap⟩
  by_cases hp : (l,m) ∈ core (z.atI i) <;>
    simp [partner,P.inner,Pulse.z,Crop.pulse,keep,flag,hs,hp]

private lemma ask_bump_bounded (h : Lab Y ι) (j : R) (b : Bin ι) :
    Bounded Y.s (h.ask j (bump b)) := by
  let B := max 0 (b.2 : ℝ)
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨B + 1, by positivity, Eventually.of_forall fun i p _ => ?_⟩
  have hb : |bump b (h.vec i p.swap)| ≤ B + 1 := by
    unfold bump
    rw [abs_of_nonneg (le_max_left _ _)]
    exact (max_le_max le_rfl (sub_le_self _ dist_nonneg)).trans (le_add_of_nonneg_right zero_le_one)
  unfold Lab.ask Pulse.z flag
  split_ifs <;> simp only [one_mul, zero_mul, abs_zero] <;> first | exact hb | positivity

theorem register (hh : EquippedLab h C) (hg : Known h C g) (w : Crop z) {f : Pay}
    (hf : Scalar w.pulse f) (d : ι → Pay)
    (hd : ∀ j, Grant w.pulse.s (partner w.pulse ((h.pass hh w).h j) f) (d j))
    {J : Type} [Countable J] {m : J → Pay} (hm : ∀ j, Watch w.pulse.s (m j))
    {toll : Pay} (he : Null w.pulse.s toll) :
    ∃ D : Pay, Ahead (h.pass hh w) f D (route z g) d ∧ Saved h hh w D ∧ Tiny w.pulse.s D toll ∧
      ∀ j, See w.pulse.s D (m j) := by
  obtain ⟨e,en,es,_⟩ := (h.pass hh w).extra hf
  let obs (t : R × Bin (Option ι)) := e.ask t.1 (bump t.2)
  let p : ι ⊕ (ι × ι) → Pay := Sum.elim
    (fun j => partner w.pulse ((h.pass hh w).h j) f)
    (fun t => partner w.pulse ((h.pass hh w).h t.1) ((h.pass hh w).h t.2))
  let q : ι ⊕ (ι × ι) → Pay := Sum.elim d (fun t => route z g t.1 t.2)
  have grants : ∀ t, Grant w.pulse.s (p t) (q t) := by
    rintro (j | ⟨j,k⟩)
    · exact hd j
    · have hc := carry w (hg j k)
      rw [inner_partner w] at hc
      exact hc
  let monitors : Option J → Pay := fun j => j.elim f m
  have watches : ∀ j, Watch w.pulse.s (monitors j) := by
    rintro (_ | j)
    · exact ⟨hf.bound,hf.slow⟩
    · exact hm j
  obtain ⟨D,heq,hs,bins,pred,tiny,fine,see⟩ := save hh w (f := obs) (r := fun _ : Unit => toll)
    (v := fun _ : Unit => err w.pulse f) (fun t => ask_bump_bounded e t.1 t.2)
    grants (fun _ => he) (fun _ => hf.fits) watches
  refine ⟨D,⟨heq,⟨e,en,es,?_⟩,fun j k => pred (.inr (j,k)),fun j => pred (.inl j)⟩,
    hs,tiny (),fun j => see (some j)⟩
  refine ⟨heq.bank,heq.equip,?_,fun r b => bins (r,b)⟩
  rintro (_ | j)
  · rw [en]; exact ⟨(see none).calm,fine ()⟩
  · rw [es]; exact heq.paid j

end Erdos104.G
