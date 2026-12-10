import Submission.Proof66.Work66.Periodic
import Submission.Proof66.Work66.Prefix
import Submission.Proof66.Work66.Local

/-! Partition a modular pair into its archive tag and final carry for the prefix DP. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Layout

/-- Arbitrary tag-indexed predicates on the two sets of active slots. Extra single-slot
conditions, on top of the actual masks, can be inserted in these predicates. -/
def markedOK (L : Layout) (i τ x : ℕ) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ s ∈ L.active i, P τ s (L.dig s x)

def markedPairs (L : Layout) (i l n : ℕ) (P Q : ℕ → ℕ → ℕ → Prop) : Finset (ℕ × ℕ) := by
  classical
  let m := L.M (max i l)
  exact ((range m) ×ˢ (range m)).filter fun z ↦ L.markedOK i (L.tag i z.1) z.1 P ∧
    L.markedOK l (L.tag l z.2) z.2 Q ∧ z.1 + z.2 ≡ n [MOD m]

def onActive (L : Layout) (i τ : ℕ) (P : ℕ → ℕ → ℕ → Prop) (s z : ℕ) : Prop :=
  s ∈ L.active i → P τ s z

private lemma prefix_active_iff (L : Layout) {b i u : ℕ} (hb : b ≤ L.bot i) (hu : i ≤ u)
    (A : ℕ → Prop) (P : ℕ → ℕ → ℕ → Prop) (τ x : ℕ) :
    Radix.prePred L b u A (L.onActive i τ P) x ↔ A (x%L.M b) ∧ L.markedOK i τ x P := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h s hs
    rcases mem_Ico.mp hs with ⟨hs1, hs2⟩
    exact h s (mem_Ico.mpr ⟨hb.trans hs1, hs2.trans_le hu⟩) hs
  · intro h s _ hs; exact h s hs

private lemma prefix_M_dvd (L : Layout) {b u : ℕ} (h : b ≤ u) : L.M b ∣ L.M u := by
  induction u, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ u _ ih =>
    have h' : L.M (u+1)=L.M u*(L.slot u).size := prod_range_succ _ _
    rw [h']; exact dvd_mul_of_dvd_left ih _

private theorem matetags {x y n m J : ℕ} (hJ : 0 < J) (hJM : J ∣ m)
    (hxy : x+y ≡ n [MOD m]) {j : Fin J} (hx : x % J = j.val) :
    y % J = periodicMate J n j.val := by
  apply periodicMate_unique hJ (Nat.mod_lt _ hJ)
  calc
    j.val + y%J ≡ x+y [MOD J] := (hx ▸ Nat.mod_modEq x J).add (Nat.mod_modEq _ _)
    _ ≡ n [MOD J] := hxy.of_dvd hJM

set_option maxHeartbeats 1600000 in
/-- Modular pairs, partitioned by the first tag modulo `J` and the outgoing carry. -/
theorem markedPairs_partition_keep (L : Layout) (i l n J : ℕ) (hJ : 0 < J)
    (hi : L.J i ∣ J) (hl : L.J l ∣ J) (hMb : J ∣ L.M (min (L.bot i) (L.bot l)))
    (P Q : ℕ → ℕ → ℕ → Prop) (E : Finset (Fin J)) :
    ((L.markedPairs i l n P Q).filter (fun z ↦ (⟨z.1%J, Nat.mod_lt _ hJ⟩ : Fin J) ∈ E)).card =
    ∑ j ∈ E, ∑ d : Fin 2,
      Radix.preCount L (min (L.bot i) (L.bot l)) (max i l)
        (fun r ↦ r % J = j.val) (fun _ ↦ True)
        (L.onActive i (j.val % L.J i) P) (L.onActive l (periodicMate J n j.val % L.J l) Q) n 0 d := by
  classical
  let b := min (L.bot i) (L.bot l)
  let u := max i l
  let m := L.M u
  let Bp := L.markedPairs i l n P Q
  let Z := Bp.filter (fun z ↦ (⟨z.1%J, Nat.mod_lt _ hJ⟩ : Fin J) ∈ E)
  have hbi : b ≤ L.bot i := min_le_left _ _
  have hbl : b ≤ L.bot l := min_le_right _ _
  have hiu : i ≤ u := le_max_left _ _
  have hlu : l ≤ u := le_max_right _ _
  have hm : 0 < m := L.M_pos _
  have hJM := hMb.trans (prefix_M_dvd L (hbi.trans ((L.bot_le _).trans hiu)))
  have hmem (z : ℕ × ℕ) : z ∈ Bp ↔ z.1 < m ∧ z.2 < m ∧ L.markedOK i (L.tag i z.1) z.1 P ∧
      L.markedOK l (L.tag l z.2) z.2 Q ∧ z.1+z.2 ≡ n [MOD m] := by
    simp only [Bp, markedPairs, mem_product, mem_filter, mem_range, and_assoc, m, u]
  let idx (z : Z) : E × Fin 2 :=
    (⟨⟨z.val.1 % J, Nat.mod_lt _ hJ⟩, (mem_filter.mp z.prop).2⟩,
     ⟨(z.val.1 + z.val.2)/m, Nat.div_lt_of_lt_mul (by have h := (hmem _).mp (mem_filter.mp z.prop).1; omega)⟩)
  let fiber (p : E × Fin 2) := {z : Z // idx z = p}
  have heq := Fintype.card_congr (Equiv.sigmaFiberEquiv idx).symm
  rw [Fintype.card_sigma, Fintype.card_coe] at heq
  change Z.card = ∑ p, Fintype.card (fiber p) at heq
  rw [← sum_attach E]
  rw [heq, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro d _
  let τ := j.val.val % L.J i
  let σ := periodicMate J n j.val.val % L.J l
  let A : ℕ → Prop := fun r ↦ r%J = j.val.val
  let B : ℕ → Prop := fun _ ↦ True
  let T := {z : Fin m × Fin m // Radix.prePred L b u A (L.onActive i τ P) z.1.val ∧
    Radix.prePred L b u B (L.onActive l σ Q) z.2.val ∧ z.1.val+z.2.val+(0:Fin 2).val=n%m + m*d.val}
  change Fintype.card (fiber (j,d)) = Fintype.card T
  have tags (x y : ℕ) (hj : x%J = j.val.val) (hxy : x+y ≡ n [MOD m]) : L.tag i x = τ ∧ L.tag l y = σ := by
    constructor
    · exact (Nat.mod_mod_of_dvd x hi).symm.trans (congrArg (· % L.J i) hj)
    · exact (Nat.mod_mod_of_dvd y hl).symm.trans (congrArg (· % L.J l) (matetags hJ hJM hxy hj))
  refine Fintype.card_congr ⟨?_, ?_, ?_, ?_⟩
  · intro z
    let x := z.val.val.1
    let y := z.val.val.2
    have hz := (hmem _).mp (mem_filter.mp z.val.prop).1
    have hxy := hz.2.2.2.2
    have hj : x%J = j.val.val := congrArg (fun p : E × Fin 2 ↦ p.1.val.val) z.prop
    have hd : (x+y)/m = d.val := congrArg (fun p : E × Fin 2 ↦ p.2.val) z.prop
    have htags := tags x y hj hxy
    refine ⟨(⟨x,hz.1⟩,⟨y,hz.2.1⟩), (prefix_active_iff _ hbi hiu ..).mpr ⟨?_, ?_⟩,
      (prefix_active_iff _ hbl hlu ..).mpr ⟨trivial, ?_⟩, ?_⟩
    · exact (Nat.mod_mod_of_dvd x hMb).trans hj
    · exact htags.1 ▸ hz.2.2.1
    · exact htags.2 ▸ hz.2.2.2.1
    · change x+y+0 = n%m + m*d.val
      rw [add_zero, ← hd, ← hxy]
      exact (Nat.mod_add_div _ _).symm
  · intro z
    let x := z.val.1.val
    let y := z.val.2.val
    have hp := (prefix_active_iff _ hbi hiu ..).mp z.prop.1
    have hq := (prefix_active_iff _ hbl hlu ..).mp z.prop.2.1
    have hj : x%J = j.val.val := (Nat.mod_mod_of_dvd x hMb).symm.trans hp.1
    have hsum : x+y = n%m + m*d.val := by simpa using z.prop.2.2
    have hxy : x+y ≡ n [MOD m] := by simp [Nat.ModEq, hsum, Nat.add_mul_mod_self_left]
    have htags := tags x y hj hxy
    have hjf : (⟨x%J,Nat.mod_lt _ hJ⟩ : Fin J) = j.val := Fin.ext hj
    refine ⟨⟨(x,y),mem_filter.mpr ⟨(hmem _).mpr ⟨z.val.1.isLt, z.val.2.isLt, ?_, ?_, hxy⟩,
      hjf.symm ▸ j.prop⟩⟩, ?_⟩
    · exact htags.1.symm ▸ hp.2
    · exact htags.2.symm ▸ hq.2
    · apply Prod.ext
      · exact Subtype.ext hjf
      · apply Fin.ext
        change (x+y)/m = d.val
        rw [hsum, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), zero_add]
  · intro z; rfl
  · intro z; rfl

theorem periodicMate_add_sub {J : ℕ} (j : Fin J) (n : ℕ) :
    periodicMate J n j.val = (n+J-j.val) % J := by
  have hJ := (Nat.zero_le j.val).trans_lt j.isLt
  symm
  apply periodicMate_unique hJ (Nat.mod_lt _ hJ)
  calc
    j.val + (n+J-j.val)%J ≡ j.val + (n+J-j.val) [MOD J] := (Nat.mod_modEq _ _).add_left _
    _ = n+J := by have := j.isLt; omega
    _ ≡ n [MOD J] := Nat.add_mod_right _ _

end E66.Layout
