import Submission.E101.Extract.IntervalCut
import Submission.E101.Geometry.Closest
import Submission.E101.Geometry.GapPorts
import Submission.E101.Geometry.CuspPorts
import Submission.E101.Geometry.Port

/-! A common four-port chart on a positive share of any dense diagram.
Look at the closest pair on each row. Pin a level between its two readings,
then pin a magnitude between its farthest inner and nearest outer reading.
Only the branch with a wide annulus needs the two-bank ordered-cut bound. -/
namespace E101
open Finset
open scoped Classical
noncomputable section

namespace Pencil

private theorem incut {W R : Type*} [Fintype W] [Nonempty W] (A : Finset R) (l h : R → W) (v : W → ℝ)
    (ord : ∀ r ∈ A, v (l r) ≤ v (h r)) (inj : Function.Injective fun r => (l r,h r))
    {a : ℝ} (ha : 0 < a) (hd : a*(Fintype.card W : ℝ)^2 ≤ A.card) :
    ∃ p : ℝ, ∃ B ⊆ A, (a^2/2) * (Fintype.card W : ℝ)^2 ≤ B.card ∧
      ∀ r ∈ B, p ∈ Set.Icc (v (l r)) (v (h r)) := by
  obtain ⟨p,hp⟩ := exists_interval_cut A l h v ord inj.injOn
  let B := A.filter fun r => p ∈ Set.Icc (v (l r)) (v (h r))
  have hn : (0:ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have e : (A.card:ℝ)^2 ≤ 2 * (Fintype.card W : ℝ)^2 * B.card := by exact_mod_cast hp
  have e' := (pow_le_pow_left₀ (mul_nonneg ha.le (sq_nonneg _)) hd 2).trans e
  refine ⟨p,B,filter_subset ..,?_,fun _ hr => (mem_filter.mp hr).2⟩
  apply le_of_mul_le_mul_left (a := 2 * (Fintype.card W : ℝ)^2) _ (by positivity)
  nlinarith only [e']

private def scales (M T : ℝ) : Fin 3 → ℝ := ![M, M*T, M/T]

private theorem threeScales {l h M T : ℝ} (ht : 1 ≤ T) (hl : 0 < l) (h₁ : l ≤ M) (h₂ : M ≤ h)
    (far : l*T^4 ≤ h) : ∃ i : Fin 3, l ≤ scales M T i / T ∧ T*scales M T i ≤ h := by
  have hT := zero_lt_one.trans_le ht
  have T3 : T^3 ≤ T^4 := pow_le_pow_right₀ ht (by decide)
  by_cases c₁ : l*T ≤ M
  · by_cases c₂ : T*M ≤ h
    · exact ⟨0,(le_div_iff₀ hT).mpr c₁,c₂⟩
    · refine ⟨2,?_,?_⟩
      · change l ≤ M / T / T
        rw [le_div_iff₀ hT, le_div_iff₀ hT]
        apply le_of_mul_le_mul_right (a := T) _ hT
        calc _ = l*T^3 := by ring
             _ ≤ h := (mul_le_mul_of_nonneg_left T3 hl.le).trans far
             _ ≤ M*T := by linarith only [lt_of_not_ge c₂]
      · change T*(M/T) ≤ h
        rw [mul_comm T, div_mul_cancel₀ _ hT.ne']; exact h₂
  · refine ⟨1,?_,?_⟩
    · change l ≤ M*T/T
      simpa [hT.ne'] using h₁
    · change T*(M*T) ≤ h
      calc _ ≤ T*((l*T)*T) := by gcongr; exact (lt_of_not_ge c₁).le
           _ = l*T^3 := by ring
           _ ≤ h := (mul_le_mul_of_nonneg_left T3 hl.le).trans far

end Pencil

namespace FourDiagram
universe u v

/-- Only the chart and the order of the named slots are changed, not the
number of wires. The new four separated intervals are common to *all* the
selected rows; their gap and the retained density depend only on `δ`. -/
theorem exists_port_chart {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ > 0, ∃ γ > 0, ∃ N : ℕ, ∀ {W : Type u} {R : Type v} [Fintype W] (D : FourDiagram W R)
      (A : Finset R), N ≤ Fintype.card W → δ * (Fintype.card W : ℝ)^2 ≤ A.card →
      ∃ (E : FourDiagram W R) (B : Finset R), B ⊆ A ∧ γ*(Fintype.card W : ℝ)^2 ≤ B.card ∧
        Nonempty (Ports E B κ) ∧ ∃ (p : ℝ) (M : ℝ) (hm : 0 < M) (β : ℝ)
        (hn : ∀ w, (Gauge.reciprocal β).den ((D.normalizeSpeed p hm).vel w) ≠ 0)
        (π : R → Equiv.Perm (Fin 4)), E = ((D.normalizeSpeed p hm).gauge (Gauge.reciprocal β) hn).permute π := by
  let a := δ^2/2
  let b := a/2
  let c := b^2/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := half_pos ha
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨T,hT,N,cut⟩ := exists_cusp_cutoffs.{u,v} (show 0 < c/3 by positivity)
  have t1 : 1 ≤ T := by linarith
  have t0 := zero_lt_one.trans_le t1
  let d := T^4
  have hd : 1 ≤ d := one_le_pow₀ t1
  refine ⟨GapPorts.kappa d, GapPorts.kappa_pos hd, c/(GapPorts.rowLoss d),
    div_pos hc (Nat.cast_pos.mpr (GapPorts.rowLoss_pos d)), N+1, ?_⟩
  intro W R _ D A hn hmass
  have hn₀ : 0 < Fintype.card W := by omega
  let : Nonempty W := Fintype.card_pos_iff.mp hn₀
  let n : ℝ := Fintype.card W
  have hn' : 0 < n := Nat.cast_pos.mpr hn₀
  let f := D.closestPerm
  obtain ⟨p,S,sub,many,inside⟩ := Pencil.incut A (D.rootLeft f) (D.rootRight f) D.vel
    (fun r _ => (D.closestPerm_spec r).ordered.le) (D.rootPair_inj f) hδ hmass
  let L := D.lowReading f p
  let H := D.highReading f p
  have bounds r (hr : r ∈ S) := D.readingBounds f p (D.closestPerm_spec r) (inside r hr)
  let good := S.filter fun r => H r ≤ d*L r
  let wide := S.filter fun r => ¬ H r ≤ d*L r
  have chooseLevel (s : Finset R) (hs : s ⊆ S) (rich : b*n^2 ≤ s.card) :
      ∃ M > 0, ∃ U ⊆ s, c*n^2 ≤ U.card ∧ ∀ r ∈ U, L r ≤ M ∧ M ≤ H r := by
    obtain ⟨M,U,sub',mass,ok⟩ := Pencil.incut s (D.lowWire f p) (D.highWire f p) (D.magnitude p)
      (fun r hr => (bounds r (hs hr)).low_le_high) (D.readingPair_inj f p) hb rich
    have hm : 0 < (U.card:ℝ) := (mul_pos hc (sq_pos_of_pos hn')).trans_le mass
    obtain ⟨r,hr⟩ := card_pos.mp (Nat.cast_pos.mp hm)
    exact ⟨M,(bounds r (hs (sub' hr))).low_pos.trans_le (ok r hr).1,U,sub',mass,ok⟩
  have gmany : b*n^2 ≤ good.card := by
    by_contra! eh
    have total : good.card + wide.card = S.card := card_filter_add_card_filter_not ..
    have total' : (good.card:ℝ)+wide.card = S.card := by exact_mod_cast total
    change a*n^2 ≤ S.card at many
    have wmany : b*n^2 ≤ wide.card := by dsimp only [b] at *; linarith
    obtain ⟨M,hM,U,subU,mass,ok⟩ := chooseLevel wide (filter_subset ..) wmany
    have all r (hr : r ∈ U) := Pencil.threeScales t1 (bounds r (mem_filter.mp (subU hr)).1).low_pos
      (ok r hr).1 (ok r hr).2 (show L r*T^4 ≤ H r by
        rw [mul_comm]; exact (lt_of_not_ge (mem_filter.mp (subU hr)).2).le)
    let key r : Fin 3 := if hr : r ∈ U then (all r hr).choose else 0
    obtain ⟨i,cnt⟩ := GapPorts.exists_large_fiber U key
    let V := U.filter fun r => key r = i
    have cnt' : (U.card:ℝ) ≤ 3 * V.card := by exact_mod_cast cnt
    have hscl : 0 < Pencil.scales M T i := by fin_cases i <;> dsimp [Pencil.scales] <;> positivity
    have works r (hr : r ∈ V) := (all r (mem_filter.mp hr).1).choose_spec
    have hit r (hr : r ∈ V) : L r ≤ Pencil.scales M T i / T ∧ T*Pencil.scales M T i ≤ H r := by
      have idx := (mem_filter.mp hr).2
      rw [←idx, show key r = (all r (mem_filter.mp hr).1).choose by simp [key,(mem_filter.mp hr).1]]
      exact works r hr
    have roles := D.normalize_cuspRoles f p V hscl t0 (fun r hr => (hit r hr).1) (fun r hr => (hit r hr).2)
    apply cut (D.normalizeSpeed p hscl) (by omega) V _ roles
    apply (le_div_iff₀ (sq_pos_of_pos hn')).2
    linarith only [mass,cnt']
  obtain ⟨M,hM,U,subU,mass,ok⟩ := chooseLevel good (filter_subset ..) gmany
  have gc r (hr : r ∈ U) := mem_filter.mp (subU hr)
  have sp := D.normalize_comparable f p U hM hd (fun r hr => (bounds r (gc r hr).1).low_le_gap)
    (fun r hr => (gc r hr).2) (fun r hr => ⟨(ok r hr).1, (ok r hr).2.trans (gc r hr).2⟩)
  have hU := card_pos.mp (Nat.cast_pos.mp ((mul_pos hc (sq_pos_of_pos hn')).trans_le mass))
  let D₁ := D.normalizeSpeed p hM
  obtain ⟨β,hpole,B,q,π,subB,_,mc,hint,hgaps,hits⟩ := D₁.exists_gap_ports U hU hd sp.1 sp.2
  refine ⟨(D₁.gauge (Gauge.reciprocal β) hpole).permute π, B,
    subB.trans (subU.trans ((filter_subset ..).trans sub)), ?_,
    ⟨⟨GapPorts.binLo ∘ q, GapPorts.binHi ∘ q, hint, hgaps, hits⟩⟩, ⟨p,M,hM,β,hpole,π,rfl⟩⟩
  calc c / GapPorts.rowLoss d * n^2 = (c*n^2)/ GapPorts.rowLoss d := by ring
       _ ≤ _ := (div_le_div_of_nonneg_right mass (Nat.cast_nonneg _)).trans mc

end FourDiagram
end
end E101
