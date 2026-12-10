import Submission.LineWord20
import Submission.HeavyVisit20
import Submission.VerticalGrid20

/-! # Few off-pencil word incidences on a line

Any 65 distinct hits of a word pin one of at most eight shared irreducible
factors. Each such factor allows at most 16 first and at most 16 last hubs.
-/

noncomputable section
namespace Erdos104.LineInc20
open LineWord20 Finset Filter MvPolynomial

abbrev Word := ℂ × ℂ
abbrev Regular (w : Word) := w.1.im ≠ 0 ∧ w.2.im ≠ 0 ∧ w.1.re ≠ w.2.re

private lemma card_words_divisor (W : Finset Word) {g : Plane} (hg : Irreducible g)
    (hreg : ∀ w ∈ W, Regular w) (hdvd : ∀ w ∈ W, g ∣ H w.1 w.2) : W.card ≤ 256 := by
  have h₁ : (W.image Prod.fst).card ≤ 16 := by
    apply card_firsts_le_sixteen _ g hg.not_isUnit
    intro c hc
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    exact ⟨(hreg w hw).1,w.2,(hreg w hw).2.1,(hreg w hw).2.2,hdvd w hw⟩
  have h₂ : (W.image Prod.snd).card ≤ 16 := by
    let e := renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
    apply card_firsts_le_sixteen _ (e g) (fun h => hg.not_isUnit (by simpa using h.map e.symm.toRingEquiv.toRingHom))
    intro d hd
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    refine ⟨(hreg w hw).2.1,w.1,(hreg w hw).1,(hreg w hw).2.2.symm,?_⟩
    rw [← swap_H]
    exact map_dvd e.toRingEquiv.toRingHom (hdvd w hw)
  calc W.card ≤ ((W.image Prod.fst) ×ˢ (W.image Prod.snd)).card :=
         Finset.card_le_card (fun w hw => mem_product.mpr ⟨mem_image_of_mem _ hw,mem_image_of_mem _ hw⟩)
       _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul h₁ h₂

private lemma irr_pos {i : Plane} (hi : Irreducible i) : 0 < i.totalDegree := by
  by_contra! h
  have h' := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : i.coeff 0 ≠ 0 := by intro e; rw [e,map_zero] at h'; exact hi.ne_zero h'
  exact hi.not_isUnit (h' ▸ (isUnit_iff_ne_zero.mpr hc).map C)

private lemma divFamily_card (W : Finset Word) {f : Plane} (hf : f ≠ 0)
    (hreg : ∀ w ∈ W, Regular w)
    (hshare : ∀ w ∈ W, ∃ g : Plane, Irreducible g ∧ g ∣ f ∧ g ∣ H w.1 w.2) :
    W.card ≤ 256*f.totalDegree := by
  classical
  induction f using WfDvdMonoid.induction_on_irreducible generalizing W with
  | zero => exact (hf rfl).elim
  | unit u hu =>
    have hz : W = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => by
      obtain ⟨g,hg,hgu,_⟩ := hshare _ hw
      exact hg.not_isUnit (isUnit_of_dvd_unit hgu hu)
    simp [hz]
  | mul a i ha hi ih =>
    let T := W.filter fun w => i ∣ H w.1 w.2
    let S := W.filter fun w => ¬ i ∣ H w.1 w.2
    have hT := card_words_divisor T hi (fun w hw => hreg w (mem_filter.mp hw).1)
      (fun _ hw => (mem_filter.mp hw).2)
    have hS := ih S ha (fun w hw => hreg w (mem_filter.mp hw).1) (by
      intro w hw
      obtain ⟨g,hg,hgi,hgH⟩ := hshare w (mem_filter.mp hw).1
      rcases hg.prime.dvd_or_dvd hgi with hh | hh
      · exact ((mem_filter.mp hw).2 ((hg.associated_of_dvd hi hh).dvd'.trans hgH)).elim
      · exact ⟨g,hg,hh,hgH⟩)
    have he := irr_pos hi
    calc W.card = T.card + S.card := (W.card_filter_add_card_filter_not _).symm
         _ ≤ _ := by rw [totalDegree_mul_of_isDomain hi.ne_zero ha]; omega

/-- Absolute bound on all regular words through more than 64 given distinct
complex points, with no position hypothesis on those points. -/
theorem many_hits_bound (W : Finset Word) (T : Finset (Fin 2 → ℂ)) (hT : 64 < T.card)
    (hreg : ∀ w ∈ W, Regular w) (hh : ∀ w ∈ W, ∀ p ∈ T, eval p (H w.1 w.2) = 0) :
    W.card ≤ 2048 := by
  obtain h | ⟨w0,hw0⟩ := W.eq_empty_or_nonempty
  · simp [h]
  have hn (w) (hw : w ∈ W) := H_ne_zero (hreg _ hw).1 (hreg _ hw).2.1
  have hshare (w) (hw : w ∈ W) :
      ∃ g, Irreducible g ∧ g ∣ H w0.1 w0.2 ∧ g ∣ H w.1 w.2 := by
    by_contra! hbad
    have hr := WfDvdMonoid.isRelPrime_of_no_irreducible_factors (not_and_of_not_left _ (hn _ hw0)) hbad
    have hd := BezoutPlane.card_le_totalDegree_mul T (hn _ hw0) (hn _ hw) hr
      (fun p hp => ⟨hh _ hw0 _ hp,hh _ hw _ hp⟩)
    exact hT.not_ge (hd.trans (Nat.mul_le_mul (totalDegree_H_le ..) (totalDegree_H_le ..)))
  exact (divFamily_card W (hn _ hw0) hreg hshare).trans (Nat.mul_le_mul_left _ (totalDegree_H_le ..))


def offWords (C₀ : Finset ℂ) : Finset Word :=
  (C₀ ×ˢ C₀).filter fun p => p.1.re ≠ p.2.re

def coords {m : ℕ} (B : Fin m ↪o ℝ) (z : Fin m × Fin m) : Fin 2 → ℂ :=
  ![(B z.1 : ℂ), (B z.2 : ℂ)]

lemma coords_inj {m : ℕ} (B : Fin m ↪o ℝ) : Function.Injective (coords B) := by
  intro p q hp
  apply Prod.ext <;> apply B.injective <;> apply Complex.ofReal_injective
  · exact congrFun hp 0
  · exact congrFun hp 1

def queries {m : ℕ} (B : Fin m ↪o ℝ) (w : Word) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun z => eval (coords B z) (H w.1 w.2) = 0

lemma qmem {m : ℕ} {B : Fin m ↪o ℝ} {w : Word} {z} :
    z ∈ queries B w ↔ eval (coords B z) (H w.1 w.2) = 0 := by simp [queries]

/-- Off-pencil footprints: an actual shared `a` is unnecessary here, so even
all algebraic query hits of the word eliminant may be used. -/
theorem off_sum_bound {m n k : ℕ} (B : Fin m ↪o ℝ) {ws : Finset Word}
    (hk : 0 < k) (hm : m ≤ n) (hreg : ∀ w ∈ ws, Regular w) :
    ∑ w ∈ ws, (queries B w).card ≤ 1*(80*(n/k+1)*ws.card*65 + 2048*2^(k^2)*k^2*(n/k+1)^2) := by
  classical
  let E := (ws ×ˢ (Finset.univ : Finset (Fin m × Fin m))).filter fun e => e.2 ∈ queries B e.1
  let I : HeavyVisit20.Hits (Word × (Fin m × Fin m)) Word (Fin m × Fin m) := ⟨E,Prod.fst,Prod.snd⟩
  let box := RankCurve20.rankBox (n:=m) (m:=m) k k
  have hword : I.words ⊆ ws := by
    intro w hw
    simp only [HeavyVisit20.Hits.words,I,mem_image] at hw
    obtain ⟨a,ha,rfl⟩ := hw
    exact (mem_product.mp (mem_filter.mp ha).1).1
  have htrace (w : Word) : I.trace w ⊆ queries B w := by
    intro z hz
    obtain ⟨⟨u,y⟩,hm,rfl,rfl⟩ := I.mem_trace.mp hz
    exact (mem_filter.mp hm).2
  have hbox : (I.boxes box).card ≤ (n/k+1)^2 := by
    let T := range (n/k+1)
    have hb (p : Fin m × Fin m) : box p ∈ T ×ˢ T := by
      apply mem_product.mpr
      exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (p.1.isLt.le.trans hm))),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (p.2.isLt.le.trans hm)))⟩
    simpa [T,sq] using Finset.card_le_card (show I.boxes box ⊆ T ×ˢ T from by
      intro z hz
      simp only [HeavyVisit20.Hits.boxes,mem_image] at hz
      obtain ⟨p,_,rfl⟩ := hz
      exact hb p)
  have hbds : I.Bounds box 1 65 2048 (k^2) (80*(n/k+1)) := by
    constructor
    · intro w z
      apply card_le_one.mpr
      intro x hx y hy
      simp only [mem_filter,I] at hx hy
      exact Prod.ext (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm)
    · intro s _
      let j := VerticalLine20.rankSlot (m:=m) (n:=m) hk
      have hloc {x : Fin m × Fin m} (hx : x ∈ I.localQueries box s) : box x = s := by
        simp only [HeavyVisit20.Hits.localQueries,mem_filter] at hx
        exact hx.2
      have hinj : Set.InjOn j (I.localQueries box s) := fun x hx y hy hxy =>
        VerticalLine20.eq_of_rankBox_slot hk _ _ ((hloc hx).trans (hloc hy).symm) hxy
      calc (I.localQueries box s).card = ((I.localQueries box s).image j).card := (card_image_of_injOn hinj).symm
           _ ≤ _ := by simpa [sq] using ((I.localQueries box s).image j).card_le_univ
    · intro w hw
      obtain ⟨h1,h2,_⟩ := hreg w (hword hw)
      have hd := totalDegree_H_le w.1 w.2
      have hv := RankCurve20.occupied_card_le_complex B B hk hk (H_ne_zero h1 h2) (I.trace w)
        (fun _ hz => qmem.mp (htrace _ hz))
      have hm' := Nat.div_le_div_right (c:=k) hm
      have h := hv.trans <| (Nat.mul_le_mul hd (show (H w.1 w.2).totalDegree + 2 + 2*(m/k + m/k) ≤
        10+4*(n/k) by omega)).trans (show 8*(10+4*(n/k)) ≤ 80*(n/k+1) by omega)
      convert! h using 3
    · intro s _ T _ hT
      apply many_hits_bound (I.commonWords T) (T.image (coords B))
      · rw [card_image_of_injective _ (coords_inj _),hT]; decide
      · intro w hw; exact hreg _ (hword (I.mem_commonWords.mp hw).1)
      · intro w hw y hy
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
        exact qmem.mp (htrace _ ((I.mem_commonWords.mp hw).2 hp))
  have he : E.card = ∑ w ∈ ws, (queries B w).card := by
    simp [E,card_filter,sum_product,-sum_boole]
  rw [← he]
  exact (HeavyVisit20.Hits.card_le_grid hbds hbox).trans (by gcongr)

/-- Uniform cubic saving in the total number of different-abscissa word hits. -/
theorem off_sum_eventually (K : ℕ) (hK : 0 < K) : ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}
    (B : Fin m ↪o ℝ) (C₀ : Finset ℂ), m ≤ n → C₀.card ≤ n → (∀ c ∈ C₀, c.im ≠ 0) →
    K * ∑ w ∈ offWords C₀, (queries B w).card ≤ n^3 := by
  obtain ⟨k,hk,hn⟩ := HeavyVisit20.exists_width_budget 1 65 80 K hK
  apply (hn 2048).mono; intro n hn m B C₀ hm hC hreg
  rw [Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le hK).mp
  have hr : ∀ w ∈ offWords C₀, Regular w := by
    intro w hw; obtain ⟨hh,hne⟩ := mem_filter.mp hw; obtain ⟨h₁,h₂⟩ := mem_product.mp hh
    exact ⟨hreg _ h₁,hreg _ h₂,hne⟩
  have hW : (offWords C₀).card ≤ n^2 := by
    calc _ ≤ (C₀ ×ˢ C₀).card := card_filter_le ..
         _ ≤ _ := by simp only [card_product,sq]; exact Nat.mul_le_mul hC hC
  exact (off_sum_bound B hk hm hr).trans ((show _ ≤ _ by gcongr).trans hn)

end Erdos104.LineInc20
