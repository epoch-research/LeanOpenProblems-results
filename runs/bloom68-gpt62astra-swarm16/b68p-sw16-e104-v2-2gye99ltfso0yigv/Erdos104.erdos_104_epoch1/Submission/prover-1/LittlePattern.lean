import Submission.HeightMix9
import Submission.LittleGerm
import Submission.LittleLabels

/-! Finite-height capture. -/
set_option linter.style.openClassical false

noncomputable section
open Finset Filter
open scoped Classical
namespace Erdos104.LittleDrawing
open LittleTiles HeightMix
variable {E V R : Type*} [Ring R] {T : Finset E} {P : Finset V} {w : E → Fin 3 → V}

abbrev LittleTemplate (r L : ℕ) := Pattern (Fin (r^2)) (Fin 3) (Fin (L*r))

def Realizes {I W : Type*} (t : Pattern I (Fin 3) W) (x : W → Plane R) : Prop :=
  ∃ d : Drawing R (participants t.stars t.slot) t.stars t.slot, d.site = x

theorem realizes_lift {ι I W : Type*} (u : Ultrafilter ι) {t : Pattern I (Fin 3) W}
    (x : ι → W → Plane R) (h : ∀ᶠ i in u, Realizes t (x i)) :
    Realizes t (fun a => liftPlane u (fun i => x i a)) := by
  let ctr (i : ι) := if h : Realizes t (x i) then h.choose.center else fun _ => (0,0)
  have data : ∀ᶠ i in u, ∃ D : Drawing R (participants t.stars t.slot) t.stars t.slot,
      D.site = x i ∧ D.center = ctr i := h.mono fun i hi =>
    ⟨hi.choose,hi.choose_spec,by simp only [ctr,dif_pos hi]⟩
  obtain ⟨_,D0,-⟩ := data.exists
  let D : Drawing (SliceField u R) (participants t.stars t.slot) t.stars t.slot := {
    site := fun a => liftPlane u (fun i => x i a)
    center := fun e => liftPlane u (fun i => ctr i e)
    sites_inj := liftPlane_injOn u x (data.mono fun _ ⟨d,hp,_⟩ => hp ▸ d.sites_inj)
    centers_inj := liftPlane_injOn u ctr (data.mono fun _ ⟨d,_,hc⟩ => hc ▸ d.centers_inj)
    slots_inj := D0.slots_inj
    slots_mem := D0.slots_mem
    unit := by
      intro e he j
      obtain ⟨i,⟨d,hp,hc⟩,eq⟩ := (data.and (unit_test u (fun i => ctr i e) (fun i => x i (t.slot e j)))).exists
      exact eq.mp (by rw [← hc,← hp]; exact d.unit e he j) }
  exact ⟨D,rfl⟩

theorem sample_of_packet {r L D H cut B : ℕ} (d : Drawing R P T w) (p : Packet T w r L D)
    (hr : 0 < r) (hB : D*B < r^2) (ht : R → ℕ)
    (marked : ∀ e ∈ T, Marked ht H cut (fun j => d.site (w e j))) :
    ∃ (x : Fin (L*r) → Plane R) (t : LittleTemplate r L),
      (Realizes t x ∧ B < t.stars.card) ∧ t.AllMarked ht H cut x := by
  obtain ⟨M,S,ev,vtx,slot,hM,_,bM,bS,hs⟩ := p.labels hr
  let t : LittleTemplate r L := ⟨M,slot⟩
  have hP {v} (hv : v ∈ S) : vtx v ∈ P := by
    obtain ⟨e,he,j,hw⟩ := mem_participants.mp (bS.mapsTo hv)
    exact hw ▸ d.slots_mem e (p.sub he) j
  have hT {e} (he : e ∈ M) : ev e ∈ T := p.sub (bM.mapsTo he)
  have hsub : participants M slot ⊆ S := by
    intro v hv; obtain ⟨e,he,j,rfl⟩ := mem_participants.mp hv; exact (hs e he j).1
  let x := d.site ∘ vtx
  let drawn : Drawing R (participants M slot) M slot := {
      site := x, center := d.center ∘ ev
      sites_inj := (d.sites_inj.comp bS.injOn (fun _ hv => hP hv)).mono hsub
      centers_inj := d.centers_inj.comp bM.injOn (fun _ he => hT he)
      slots_inj := fun e he j k heq => d.slots_inj (ev e) (hT he) (by
        rw [← (hs e he j).2, ← (hs e he k).2, heq])
      slots_mem := fun e he j => mem_participants.mpr ⟨e,he,j,rfl⟩
      unit := fun e he j => by
        change sqDist (d.center (ev e)) (d.site (vtx (slot e j))) = 1
        rw [(hs e he j).2]; exact d.unit _ (hT he) j }
  refine ⟨x,t,⟨⟨drawn,rfl⟩,?_⟩,?_⟩
  · change B < M.card; rw [hM]; exact Nat.lt_of_mul_lt_mul_left (hB.trans_le p.mass)
  · intro e he
    change Marked ht H cut (fun j => d.site (vtx (slot e j)))
    simp only [fun j => (hs e he j).2]; exact marked _ (hT he)

theorem sample_via_germ {ι : Type*} (u : Ultrafilter ι) (d : Drawing R P T w)
    (φ : R →+* SliceField u ℝ) (hφ : Function.Injective φ) {K n r H cut B : ℕ}
    (hK : 1 ≤ K) (hn : P.card ≤ n) (hd : n^2 ≤ K*T.card) (hr : 0 < r) (hrn : r ≤ n)
    (hB : massFactor K*B < r^2) (ht : R → ℕ)
    (marked : ∀ e ∈ T, Marked ht H cut (fun j => d.site (w e j))) :
    ∃ (x : Fin (siteFactor K*r) → Plane R) (t : LittleTemplate r (siteFactor K)),
      (Realizes t x ∧ B < t.stars.card) ∧ t.AllMarked ht H cut x := by
  obtain ⟨p⟩ := localize_via_germ u d φ hφ hK hn hd hr hrn
  exact sample_of_packet d p hr hB ht marked

end Erdos104.LittleDrawing
