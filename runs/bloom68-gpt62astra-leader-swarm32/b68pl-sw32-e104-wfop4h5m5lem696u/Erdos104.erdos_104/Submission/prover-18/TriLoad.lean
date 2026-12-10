import Submission.TwoHigh
import Submission.GaugeTransport

/-! # Two bilinear support extractions on the same original triples -/

namespace Erdos104.TriLoad
open Finset GaugeLayer TwoHigh
universe u v w
variable {F I E : Type*} [Field F] (D : Diagram F I E)

abbrev tagged (c : Fin 4 → F) (i : I) := PairedFront.quad c (D.z i) (D.w i) = 0

def small (γ : I → Fˣ) (h : F → ℤ) (H : ℤ) (m : ℕ) (e : E) (a b : Fin 3) : Prop :=
  (m:ℤ)*h (raw D e a b / ((γ (D.site e a) : F)/(γ (D.site e b) : F))) ≤ H

lemma small_mono {h : F → ℤ} (rh : HeightCut.Rules h) {H : ℤ} {m n : ℕ} {γ : I → Fˣ}
    {e : E} {a b : Fin 3} (hm : m ≤ n) (hs : small D γ h H n e a b) : small D γ h H m e a b :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m:ℤ) ≤ n) (rh.nonneg _)).trans hs

abbrev edge (a b : Fin 3) (e : E) := (D.site e a, D.site e b)

/-- Project a subfamily to its distinct ordered endpoint pairs, paying only the
original diagram's multiplicity bound. -/
theorem project [Fintype E] [DecidableEq I] {K : ℕ} (cap : D.PairCap K)
    {a b : Fin 3} (hab : a≠b) (J : Finset E) : J.card ≤ K*(J.image (edge D a b)).card := by
  classical
  apply J.card_le_mul_card_image K
  rintro ⟨i,j⟩ -
  calc
    _ ≤ (univ.filter fun e ↦ D.site e a=i ∧ D.site e b=j).card := by
      apply card_le_card
      intro e he
      exact mem_filter.mpr ⟨mem_univ _,Prod.mk_inj.mp (mem_filter.mp he).2⟩
    _ = ∑ e, (if D.site e a=i ∧ D.site e b=j then 1 else 0 : ℕ) := by
      simpa only [Nat.cast_id] using (Finset.sum_boole (R:=ℕ) (fun e ↦ D.site e a=i ∧ D.site e b=j) univ).symm
    _ = ∑ e, χ (D.site e a=i ∧ D.site e b=j) := by
      apply sum_congr rfl; intro e _
      by_cases h : D.site e a=i ∧ D.site e b=j <;> simp [h,χ]
    _ ≤ K := cap a b hab i j

variable [Fintype I] [Fintype E]

/-- Take one actual representative per shadow edge to furnish the gauge row; restore
all original marks over the hit edges in the conclusion. -/
theorem trim {K d m R : ℕ} {γ : I → Fˣ} {h : F → ℤ} {H : ℤ}
    (extract : ∀r : GaugeRow D.z D.w h (d*(K+1)) m R H, ∃ c : Fin 4 → F, c≠0 ∧
      Fintype.card I^2 ≤ m*(PairedFront.hits r.pairs D.z D.w c).card)
    (cap : D.PairCap K) (J : Finset E) (hd : Fintype.card I^2 ≤ d*J.card)
    (a b : Fin 3) (hab : a≠b) (hg : ∀e∈J, High D h H R e a b)
    (hl : ∀e∈J, small D γ h H m e a b) : ∃ c : Fin 4 → F, c≠0 ∧ ∃ B ⊆ J,
       Fintype.card I^2 ≤ m*B.card ∧ ∀e∈B, tagged D c (D.site e a) ∧ tagged D c (D.site e b) := by
  classical
  let P := J.image (edge D a b)
  have hp (t : P) : ∃ e∈J, edge D a b e = t.val := mem_image.mp t.prop
  choose rep hrep hpair using hp
  have ha (t : P) : D.site (rep t) a = t.val.1 := congrArg Prod.fst (hpair t)
  have hb (t : P) : D.site (rep t) b = t.val.2 := congrArg Prod.snd (hpair t)
  let ratio (t : P) := Units.mk0 (raw D (rep t) a b) (raw_ne D _ _ _)
  let r : GaugeRow D.z D.w h (d*(K+1)) m R H := {
    pairs := P
    dense := by
      calc Fintype.card I^2 ≤ d * J.card := hd
           _ ≤ d * (K * P.card) := Nat.mul_le_mul_left _ (project D cap hab J)
           _ ≤ (d*(K+1))*P.card := by rw [←Nat.mul_assoc]; gcongr; omega
    gamma := γ
    ratio := ratio
    law := by
      intro p
      have ht := chord_raw D (rep p) a b
      change D.chord p.val.1 p.val.2 = 2-raw D (rep p) a b-(raw D (rep p) a b)⁻¹
      rw [←ha p,←hb p]; exact ht
    low := by
      intro p; have ht := hl (rep p) (hrep p)
      unfold small at ht
      change (m:ℤ)*h (raw D (rep p) a b / ((γ p.val.1 : F)/(γ p.val.2 : F))) ≤ H
      simpa only [ha p,hb p] using ht
    high := by
      intro p; have ht := hg (rep p) (hrep p)
      change H < (R:ℤ)*h (D.chord p.val.1 p.val.2)
      rw [←ha p,←hb p]; exact ht }
  obtain ⟨c,hc,hd'⟩ := extract r
  let Q := PairedFront.hits P D.z D.w c
  let B := J.filter (fun e ↦ edge D a b e ∈ Q)
  have hs : Q ⊆ B.image (edge D a b) := by
    intro p he
    obtain ⟨e,he',ht⟩ := mem_image.mp (mem_filter.mp he).1
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he',ht ▸ he⟩,ht⟩
  refine ⟨c,hc,B,filter_subset _ _,hd'.trans (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_image_le)),?_⟩
  intro e he
  exact (mem_filter.mp (mem_filter.mp he).2).2

/-- Result at the *same marks* in the original diagram, before any coordinate
specialization. Slot `a` is on both carriers. -/
structure Result (m : ℕ) (J : Finset E) where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  ab : a≠b
  ac : a≠c
  bc : b≠c
  marks : Finset E
  sub : marks ⊆ J
  many : Fintype.card I^2 ≤ m*marks.card
  L : Fin 4 → F
  Lne : L≠0
  V : Fin 4 → F
  Vne : V≠0
  first : ∀e∈marks, tagged D L (D.site e a) ∧ tagged D L (D.site e b)
  second : ∀e∈marks, tagged D V (D.site e a) ∧ tagged D V (D.site e c)

/-- The accuracy is chosen *before* the finite row. The second application is to the
smaller family that survived the first one. -/
theorem double (d K R : ℕ) (hd : 0 < d) : ∃ M : ℕ, 0 < M ∧
    ∀ {F : Type u} {I : Type v} {E : Type w} [Field F] [CharZero F] [Fintype I] [Fintype E]
      (D : Diagram F I E) (J : Finset E) (γ : I → Fˣ) (h : F → ℤ) (H : ℤ),
      HeightCut.Rules h → D.PairCap K → Fintype.card I^2 ≤ d*J.card → M ≤ Fintype.card I →
      (∀ e∈J, ∃ a b, a≠b ∧ High D h H R e a b) →
      (∀ e∈J, ∀ a b, a≠b → small D γ h H M e a b) → Nonempty (Result D M J) := by
  classical
  obtain ⟨m1,hm1,prod1⟩ := GaugeTerminal.produce_any.{u,v} ((d*27)*(K+1)) (4*R) (by positivity)
  obtain ⟨m2,hm2,prod2⟩ := GaugeTerminal.produce_any.{u,v} (m1*(K+1)) (4*R) (by positivity)
  let M := max m1 m2
  have hm1' : m1 ≤ M := le_max_left _ _
  have hm2' : m2 ≤ M := le_max_right _ _
  refine ⟨M,hm1.trans_le hm1',?_⟩
  intro F I E _ _ _ _ D J γ h H rh cap dense hn high low
  have npos : 0 < Fintype.card I := (hm1.trans_le hm1').trans_le hn
  have jpos := Nat.pos_of_mul_pos_left ((pow_pos npos 2).trans_le dense)
  obtain ⟨a,b,c,B,hBj,hab,hac,hbc,hB,hhi⟩ := fix_roles D rh J (card_pos.mp jpos) high
  have denB : Fintype.card I^2 ≤ (d*27)*B.card := by simpa [Nat.mul_assoc] using dense.trans (Nat.mul_le_mul_left d hB)
  obtain ⟨L,hL,B₁,hB₁,den₁,tag₁⟩ := trim D (γ:=γ) (h:=h) (H:=H) (m:=m1) (R:=4*R)
    (fun r ↦ prod1 r rh D.z_inj D.w_inj (hm1'.trans hn)) cap B denB a b hab
    (fun e he ↦ (hhi e he).1) (fun e he ↦ small_mono D rh hm1' (low e (hBj he) a b hab))
  obtain ⟨V,hV,B₂,hB₂,den₂,tag₂⟩ := trim D (γ:=γ) (h:=h) (H:=H) (m:=m2) (R:=4*R)
    (fun r ↦ prod2 r rh D.z_inj D.w_inj (hm2'.trans hn)) cap B₁ den₁ a c hac
    (fun e he ↦ (hhi e (hB₁ he)).2) (fun e he ↦ small_mono D rh hm2' (low e (hBj (hB₁ he)) a c hac))
  exact ⟨⟨a,b,c,hab,hac,hbc,B₂,hB₂.trans (hB₁.trans hBj),den₂.trans (Nat.mul_le_mul_right _ hm2'),
    L,hL,V,hV,fun e he ↦ tag₁ e (hB₂ he),tag₂⟩⟩

end Erdos104.TriLoad
