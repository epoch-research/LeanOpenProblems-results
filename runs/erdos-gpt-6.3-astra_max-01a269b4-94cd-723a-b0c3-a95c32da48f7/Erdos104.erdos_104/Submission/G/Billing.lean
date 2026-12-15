import Submission.G.Base

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι]

theorem bill (h : Lab Y ι) {I J K Q R' : Type} [Countable I] [Countable J] [Countable K]
    [Countable Q] [Countable R'] {f : I → Pay} {p q : J → Pay} {r : K → Pay} {v : Q → Fee} {m : R' → Pay}
    (hf : ∀ i, Bounded Y.s (f i)) (hp : ∀ j, Watch Y.s (q j) ∧ Bounded Y.s (p j) ∧
      Cheap Y.s (p j - q j) ∧ Cheap Y.s (-(p j - q j)))
    (hr : ∀ j, Null Y.s (r j)) (hv : ∀ j, Low Y (v j)) (hm : ∀ j, Watch Y.s (m j)) :
    ∃ C : Pay, EquippedLab h C ∧ (∀ i, ∃ u, Predict Y.s C (f i) u) ∧
      (∀ j, Predict Y.s C (p j) (q j)) ∧ (∀ j, Tiny Y.s C (r j)) ∧
      (∀ j, Fine Y C (v j)) ∧ (∀ j, See Y.s C (m j)) := by
  let costs : J ⊕ J → Pay := Sum.elim (fun j => p j - q j) (fun j => -(p j - q j))
  have hc : ∀ j, Cheap Y.s (costs j) := by
    rintro (j | j)
    · exact (hp j).2.2.1
    · exact (hp j).2.2.2
  let diff (g : Pay) : Pay := fun i x => g i ((Y.s i).step x) - g i x
  let small : K ⊕ J ⊕ R' → Pay := Sum.elim r (Sum.elim (diff ∘ q) (diff ∘ m))
  have hs : ∀ j, Null Y.s (small j) := by
    rintro (j | (j | j))
    · exact hr j
    · exact (hp j).1.slow
    · exact (hm j).slow
  obtain ⟨C, he, pred, cap, tiny, fine⟩ := h.charge (r := small) hf hc hs hv
  refine ⟨C, he, pred, ?_, fun j => tiny (.inl j), fine, ?_⟩
  · exact fun j => ⟨(hp j).2.1, (hp j).1.bound, tiny (.inr (.inl j)), cap (.inl j), cap (.inr j)⟩
  · exact fun j => ⟨(hm j).bound, tiny (.inr (.inr j))⟩

theorem tiny_at {f : Pay} (ht : Tiny Y.s C f) {p : ℕ → Pair}
    (hp : ∀ᶠ i in z.U, p i ∈ (z.atI i).P) (hb : Bd z.time (fun i => (z.atI i).x (p i))) :
    Tendsto (fun i => f (parent i) (p i)) z.U (𝓝 0) := by
  obtain ⟨H,hH⟩ := hb
  obtain ⟨B,hB,hpatch⟩ := z.patch H
  have hBp : 0 < B := zero_lt_one.trans_le hB
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  have fine := Y.t.before (P := fun j n => ∀ x ∈ (Y.s n).P,
      |f n x| ≤ δ / (B * (j:ℝ)^2) * C n x) (by
    intro j hj
    have : 0 < j := by omega
    exact ht _ (by positivity))
  filter_upwards [hp,hH,hpatch,z.charge,fine] with i hm hl hcost hc herr
  have hmem : p i ∈ (z.atI i).patch H := View.mem_patch.mpr ⟨hm,hl⟩
  have hbd : C (parent i) (p i) ≤ B * (k i:ℝ)^2 :=
    (Finset.single_le_sum (f := C (parent i))
      (fun x h => zero_le_one.trans (hc x (View.mem_patch.mp h).1)) hmem).trans hcost
  have hk : 0 < k i := by unfold k; omega
  have hd : 0 < B * (k i:ℝ)^2 := by positivity
  rw [Real.dist_eq,sub_zero]
  exact ((herr _ hm).trans ((mul_le_mul_of_nonneg_left hbd (div_pos hδ hd).le).trans
    (div_mul_cancel₀ δ hd.ne').le)).trans_lt (half_lt_self hε)

theorem advance {g : Pay} (hg : See Y.s C g) (l : Line z) {c : ℝ}
    (ht : Tiny Y.s C (minus Y (fun i p => g i p - c))) (hl : l.Active) : c ≤ mean l g := by
  have hzero := tiny_at (z := z) (p := l.home) ht
    (l.home_probe.mem.mono fun _ hi => (mem_row.mp hi).1) l.home_probe.loc
  refine sub_nonneg.mp (le_of_tendsto_of_tendsto hzero
    ((l.home_probe.near hg.bound hg.calm).sub_const c) ?_)
  filter_upwards [hl] with i hi
  simp [minus, Pulse.z, flag, hi]

end Erdos104.G
