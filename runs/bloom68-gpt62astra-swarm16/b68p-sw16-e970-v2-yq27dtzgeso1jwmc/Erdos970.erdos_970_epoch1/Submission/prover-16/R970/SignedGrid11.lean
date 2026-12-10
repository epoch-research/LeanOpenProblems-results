import Submission.R970.GridInputs11
import Submission.R970.EndpointModes11
import Submission.R970.MesoGeomDense14
import Submission.R970.SignedRectangle4
import Submission.R970.SignedDigit14

/-! # Simultaneous signed Fourier tests on each selected prime-list grid

All core factors, nonzero signed modes and both endpoints share a single
exceptional set and the same selected rational source on the original prefix.
The label in the physical dictionary is the *raw signed integer*, constantly;
the prefix residue for economy is its canonical representative. -/
namespace Erdos970.SignedGrid11
open Real Finset Filter RadialFreeze4 Grid4 EndpointModes11 MesoGeom14 MesoGeom14.Dense EndpointInverse4
open scoped Classical
noncomputable section

private theorem mem_off {S : Finset ℕ} {P : ℕ} {src : Option ℚ} {z : ℤ} (hp : P ∈ S)
    (ho : ∀ B ∈ src, ¬ SignedPacket10.rawFits B P z) : P ∈ Off.offSet S (fun _ ↦ z) src := by
  cases src with
  | none => exact hp
  | some B => exact mem_filter.mpr ⟨hp,ho B rfl⟩

/-- Literal signed-packet specialization of the global selected off-column
estimate. Only the selection/inclusion on this one tag is needed; no other
label, principal representative, or Fourier inequality is supplied by a caller. -/
theorem eventually_clean (s J K : ℕ) (A Cg : ℝ) (hs : scaleAxes K ≤ s) (hA : 0 ≤ A)
    (hg : 2*A+2*K < Cg) :
    ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} {Q Z : ℝ} {S row : Finset ℕ} {G : Finset (List ℕ)},
      0 < Q → Q ≤ (log H)^(2*A) → Inputs s H m Cg Q Z S row G →
      ∀ (z : ℤ) (src : Option ℚ) (globalD : Finset ℚ),
        (∀ B ∈ src, SignedPacket10.rawEco H m ((z : ZMod m).val : ℤ) B) →
        (∀ B ∈ globalD, SignedPacket10.rawEco H m ((z : ZMod m).val : ℤ) B → src = some B) →
        Pair14.dictionary ((H:ℝ)^3) row (fun _ ↦ z) (GeomBudget14.beta ((((log H)^K)⁻¹)^3/1000)) ⊆ globalD →
        SignedPacket10.Clean H J K m Q Z S G z := by
  let C := geomExp A J K
  have hs' : scaleAxes ⌈(K:ℝ)⌉₊ ≤ s := by simpa only [Nat.ceil_natCast] using hs
  have sched := eventually_profile_box.{0} s A (K:ℝ) Cg (2*A*J+K) C hs' hA (Nat.cast_nonneg K) hg zero_lt_one
  filter_upwards [sched, (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with H run hL hH
  intro m Q Z S row G hQ hq I z src globalD eco sel inc
  let L := log H
  change 1 ≤ L at hL
  have hL0 := zero_lt_one.trans_le hL
  have hpH : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  let ι := Modes (SignedPacket10.core Q) J K Q L
  let D := I.profile.toPrimeBox
  have split (i : ι) (p : ↥S) : (m*i.h).Coprime p.val ∧ ∀ x r, ((m*i.h)*p.val).Coprime (D.radius x r) :=
    leaf_splits I.grid (I.squarefree _ p.property) (I.coprime _ i.spec.2.1 i.spec.2.2.1 _ p.property)
  let F : Columns D S ι := {
    prime := I.prime, v := fun i ↦ m*i.h, nz := fun i ↦ ⟨(Nat.mul_pos I.pos i.hpos).ne'⟩,
    rv := fun i ↦ (z : ZMod (m*i.h)), k := fun i ↦ i.k, t := fun i ↦ (i.t H : ℕ),
    hv := fun i p ↦ (split i p).1, hg := fun i p ↦ (split i p).2 }
  let label (q : ℕ) : ZMod q := (z : ZMod q)
  have hM : (Fintype.card ι:ℝ) ≤ 4*L^(2*A*J+K) :=
    (Nat.cast_le.mpr (mode_budget _ J K hQ.le hL0 hq)).trans (Nat.floor_le (by positivity))
  have hk (i : ι) : F.k i ≠ 0 ∧ |(F.k i:ℝ)| ≤ L^(K:ℝ) :=
    ⟨i.spec.2.2.2.1, by simpa only [rpow_natCast] using mode_freq_le i hL0.le⟩
  have ht (i : ι) : F.t i ∈ Set.Icc 0 (H:ℝ) := by
    change ((i.t H:ℕ):ℝ) ∈ Set.Icc 0 (H:ℝ)
    rcases i.t_cases H with ht | ht <;> simp [ht]
  have hmv (i : ι) : m ∣ F.v i := dvd_mul_right ..
  have orig (p : ↥S) : ∃ x : D.Vertex, ∃ r : D.R, (H:ℝ) / (m*p.val*D.radius x r:ℕ) ≤ 2*L^(2*A) := by
    let x : D.Vertex := fun a ↦ Classical.choice (D.axis_ne a).to_subtype
    let r : D.R := Classical.choice D.row_ne.to_subtype
    refine ⟨x,r,le_trans ?_ (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ)≤2))⟩
    simpa only [PrimeBox.prod_encode] using I.budget _ p.property _ (I.grid.encode_mem x r)
  have hcon (i : ι) : ((F.rv i).val:ℤ) ≡ ((z:ZMod m).val:ℤ) [ZMOD (m:ℤ)] :=
    SignedDigit14.intModEq_of_dvd z (Nat.mul_pos I.pos i.hpos) (dvd_mul_right ..)
  have hJ (i : ι) : (F.v i:ℝ)*Z/H ≤ (log H)^C := by
    have hh := prefix_budget i I.prefix_le hpH hQ.le hL hq
    exact hh.1.trans hh.2
  have cover : Pair14.dictionary ((H:ℝ)^3) D.R (fun _ ↦ z) (GeomBudget14.beta ((1/L^(K:ℝ))^3/1000)) ⊆ globalD := by
    change Pair14.dictionary _ I.profile.toPrimeBox.R _ _ ⊆ _
    simpa only [I.row_eq, rpow_natCast, one_div] using inc
  have family : F.OnPrefix label H Z (1/L^(K:ℝ)) C 1 := run I.ylo I.yhi I.zlo I.zhi I.mesh I.profile I.terms F label hM hk ht
    (leaves_of_prefix F hpH.le I.pos hmv orig)
  obtain ⟨E,_,hE,_,small⟩ := family (fun _ ↦ z) ((z:ZMod m).val:ℤ) globalD src I.pos hmv hcon hJ
    (fun _ _ ↦ rfl) sel cover
  refine ⟨src,E,eco,hE,?_⟩
  intro P hP off noE
  let p : ↥S := ⟨P,hP⟩
  apply (modes_iff (F:=SignedPacket10.core Q) (Q:=Q) (J:=J) (K:=K) hL0.le H
    (fun h k t ↦ ‖SignedPacket10.mean G m P h z k t‖ ≤ 1/L^K)).mp
  intro i
  have hsmall := small p (mem_off hP off) noE i
  have inst : NeZero (m*i.h) := F.nz i
  have inst' : NeZero p.val := ⟨(I.prime _ p.property).ne_zero⟩
  have eqn : F.phys label i p = SignedPacket10.mean G m P i.h z i.k (i.t H : ℕ) :=
    physicalMean_eq_signedListMean I.grid (F.hv i p) (F.hg i p) z i.k ((i.t H : ℕ):ℝ)
  rw [eqn] at hsmall
  simpa only [rpow_natCast] using hsmall.le

end
end Erdos970.SignedGrid11
