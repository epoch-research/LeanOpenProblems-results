import Submission.EqualSpokes
import Submission.GaugeDiagram

/-! Finite actual-mark formulations of locked-median and additive-tag alternatives.
All three role maps keep the same original diagram labels. -/

open Finset Erdos104.GaugeLayer
namespace Erdos104.SortedCore
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
variable {F I E Γ : Type*} [Field F] (D : Diagram F I E)
abbrev role (j : Fin 3) (e : E) : I := D.site e j

def width (S : Finset E) : ℕ := TagLock.width S (role D 0) (role D 1) (role D 2)

def Tags (G : Type*) [AddCommGroup G] (M : Finset E) : Prop :=
  ∃ X Y Z : I → G, Set.InjOn X (M.image (role D 0)) ∧ Set.InjOn Y (M.image (role D 1)) ∧
    Set.InjOn Z (M.image (role D 2)) ∧ ∀ e ∈ M, X (role D 0 e)+Y (role D 1 e)+Z (role D 2 e)=0

variable [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
def Fixed (M : Finset E) : Prop := ∃ r : Γ, ∀e ∈ M, v (D.u e 1) = r

def Alternative (S : Finset E) (n k m h : ℕ) : Prop := ∃ M ⊆ S,
  (h^2 < (6*k*m)^2*M.card ∧ (width D M)^2 ≤ (6*k*m)^2*M.card ∧ Fixed D v M) ∨
  (n^2 ≤ (m*(2*(h+1)^3))*M.card ∧ Tags D (Additive Γˣ) M)

lemma stronger {S U : Finset E} {n k m m' h : ℕ} (hS : S ⊆ U) (hmm : m ≤ m')
    (H : Alternative D v S n k m h) : Alternative D v U n k m' h := by
  obtain ⟨M,hM,H|H⟩ := H
  · refine ⟨M,hM.trans hS,Or.inl ⟨H.1.trans_le ?_,H.2.1.trans ?_,H.2.2⟩⟩ <;> gcongr
  · exact ⟨M,hM.trans hS,Or.inr ⟨H.1.trans (by gcongr),H.2⟩⟩

variable [Fintype I] [Fintype E]

lemma pairCap {k : ℕ} (hk : D.PairCap k) (M : Finset E) (a b : Fin 3) (hab : a ≠ b) :
    TriangleGauge.cap M (fun e => (role D a e,role D b e)) k := by
  apply TriangleGauge.cap.mono (E := univ) _ (subset_univ _)
  rintro ⟨i,j⟩
  rw [card_filter]
  apply le_of_eq_of_le _ (hk a b hab i j)
  apply sum_congr rfl; intro e _
  by_cases h : D.site e a = i ∧ D.site e b = j <;> simp [role, GaugeLayer.χ, Prod.mk.injEq, h]

lemma cap_width {k : ℕ} (hk : D.PairCap k) (M : Finset E) : M.card ≤ k*(width D M)^2 := by
  have hp := pairCap D hk M 0 1 (by decide)
  let a := role D 0; let b := role D 1
  have H := card_le_mul_card_image (f := fun e => (a e,b e)) M k fun t _ => hp t
  have hIm : M.image (fun e => (a e,b e)) ⊆ (M.image a) ×ˢ (M.image b) :=
    image_subset_iff.mpr fun e he => mem_product.mpr ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩
  have hb : (M.image b).card ≤ width D M := (le_max_left _ _).trans (le_max_right _ _)
  have ha : (M.image a).card ≤ width D M := le_max_left _ _
  have hprod := card_le_card hIm
  rw [card_product] at hprod
  rw [pow_two]
  exact H.trans (Nat.mul_le_mul_left _ (hprod.trans (Nat.mul_le_mul ha hb)))

omit [Fintype E] [Fintype I] in
def eqData (M : Finset E)
    (hlt : ∀e∈M, v (D.u e 0) < v (D.u e 1)) (heq : ∀e∈M, v (D.u e 1) = v (D.u e 2)) :
    EqualSpokes.Data v E I I I where
  E := M; a := role D 0; b := role D 1; c := role D 2
  za := D.z; zb := D.z; zc := D.z; wb := D.w; wc := D.w; X := D.Z; Y := D.W
  hitB e _ := D.inc e 1
  hitC e _ := D.inc e 2
  diff e _ h := (by decide : (1:Fin 3) ≠ 2) (D.site_inj e (D.z_inj h))
  small := hlt; equal := heq

theorem equal [Nonempty I] {n k J : ℕ} (hk : 0<k) (hn : Fintype.card I ≤ n)
    (cap : D.PairCap k) (M : Finset E) (hd : n^2 ≤ J*M.card)
    (hlt : ∀e∈M, v (D.u e 0)<v (D.u e 1)) (heq : ∀e∈M, v (D.u e 1)=v (D.u e 2)) (h : ℕ) :
    Alternative D v M n k (EqualSpokes.cost k J) h :=
  (eqData D v M hlt heq).main hk hn hn hn hd (pairCap D cap M 0 1 (by decide))
    (pairCap D cap M 1 2 (by decide)) (pairCap D cap M 2 0 (by decide)) h

/-- The larger half of a sorted family can be assigned one strong type, without changing
any role-label type or moving a mark. The loss is exactly a factor of two in inverse density. -/
theorem split [Nonempty I] {n k J m h : ℕ} (hk : 0<k) (hn : Fintype.card I ≤ n)
    (cap : D.PairCap k) (S : Finset E) (hd : n^2 ≤ J*S.card)
    (hs : ∀e∈S, D.Sorted v e 0 1 2)
    (strict : ∀M ⊆ S, n^2 ≤ (2*J)*M.card →
      (∀e∈M, v (D.u e 0)<v (D.u e 1)) → (∀e∈M, v (D.u e 1)<v (D.u e 2)) →
      Alternative D v M n k m h) :
    Alternative D v S n k (max m (EqualSpokes.cost k (2*J))) h := by
  let P (e : E) := v (D.u e 1)<v (D.u e 2)
  let L := S.filter P
  let R := S.filter fun e => ¬P e
  have hsum : L.card+R.card=S.card := card_filter_add_card_filter_not P
  have hsmall (M : Finset E) (hM : M ⊆ S) : ∀e∈M, v (D.u e 0)<v (D.u e 1) :=
    fun e he => (hs e (hM he)).2.2.2.1
  have hL : L ⊆ S := filter_subset ..
  have hR : R ⊆ S := filter_subset ..
  rcases le_total R.card L.card with H|H
  · apply stronger D v hL (le_max_left ..)
    apply strict L hL _ (hsmall L hL) (fun _ he => (mem_filter.mp he).2)
    calc n^2 ≤ J*S.card := hd
         _ ≤ J*(2*L.card) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring
  · apply stronger D v hR (le_max_right ..)
    apply equal D v hk hn cap R _ (hsmall R hR) _ h
    · calc n^2 ≤ J*S.card := hd
           _ ≤ J*(2*R.card) := Nat.mul_le_mul_left _ (by omega)
           _ = _ := by ring
    · intro e he
      exact le_antisymm (hs e (hR he)).2.2.2.2 (le_of_not_gt (mem_filter.mp he).2)

/-- Number of sites large enough to force a genuinely large used-width fixed family from
`h² < (6km)² |M|`, the hereditary pair cap, and contradiction at width `< N`. -/
def cutoff (k m N : ℕ) := (6*k*m)^2*k*N^2

def fixQuota (s T : ℕ) : Prop := ∀M : Finset E, T ≤ width D M → Fixed D v M → s*M.card ≤ (width D M)^2

def addQuota (G : Type*) [AddCommGroup G] (s n : ℕ) : Prop :=
  ∀M : Finset E, Tags D G M → s*M.card ≤ n^2

lemma eliminate {n k m N : ℕ} (hn : 0<n) (cap : D.PairCap k)
    (fixed : fixQuota D v ((6*k*m)^2+1) N)
    (tagged : addQuota D (Additive Γˣ) (m*(2*(cutoff k m N+1)^3)+1) n) {S : Finset E} :
    ¬ Alternative D v S n k m (cutoff k m N) := by
  rintro ⟨M,_,⟨hh,hw,hR⟩|⟨hd,htag⟩⟩
  · have hN : N ≤ width D M := by
      by_contra! hwN
      have H := cap_width D cap M
      have HH : (6*k*m)^2*M.card ≤ cutoff k m N := by
        calc _ ≤ (6*k*m)^2*(k*(width D M)^2) := Nat.mul_le_mul_left _ H
             _ ≤ (6*k*m)^2*(k*N^2) := by gcongr
             _ = _ := by unfold cutoff; ring
      exact (hh.trans_le HH).not_ge (Nat.le_self_pow two_ne_zero _)
    have HM : 0 < M.card := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hh)
    have H := (fixed M hN hR).trans hw
    rw [Nat.add_mul, Nat.one_mul] at H; omega
  · have HM : 0 < M.card := Nat.pos_of_mul_pos_left ((pow_pos hn 2).trans_le hd)
    have H := (tagged M htag).trans hd
    rw [Nat.add_mul, Nat.one_mul] at H; omega

/-- The pointwise quantitative handoff. Only actual masks of the proper parent are tested. -/
lemma bound {n k m d N : ℕ} (hn : 0<n) (cap : D.PairCap k)
    (fixed : fixQuota D v ((6*k*m)^2+1) N)
    (tagged : addQuota D (Additive Γˣ) (m*(2*(cutoff k m N+1)^3)+1) n)
    (dichotomy : n^2 ≤ d*Fintype.card E → Alternative D v univ n k m (cutoff k m N)) :
    d*Fintype.card E ≤ n^2 := by
  by_contra! H
  exact (eliminate D v hn cap fixed tagged) (dichotomy H.le)

/-- Density/size functions used by the uniform argument. Only the strict-case extraction
constants and the two geometric thresholds enter. They do not depend on any of the fields,
valuations, snapshots, or labels of an instance. -/
def joint (k d ms : ℕ) := max ms (EqualSpokes.cost k (2*d))

def fixedPrecision (k m : ℕ) := (6*k*m)^2+1

def addPrecision (k m N : ℕ) := m*(2*(cutoff k m N+1)^3)+1

def start (k m N U W : ℕ) := cutoff k m N + U + W + 1

/-- The full parent inequality, with explicit field-independent threshold, from a
three-strict extraction rule and the two quotas. Zero sites do not require a nonempty type
instance, as `start` is always positive. -/
theorem sorted {d k ms N U W : ℕ} (hk : 0<k) (cap : D.PairCap k)
    (hs : ∀e, D.Sorted v e 0 1 2)
    (hn : start k (joint k d ms) N U W ≤ Fintype.card I)
    (fix : fixQuota D v (fixedPrecision k (joint k d ms)) N)
    (tag : U ≤ Fintype.card I → addQuota D (Additive Γˣ) (addPrecision k (joint k d ms) N) (Fintype.card I))
    (strict : W ≤ Fintype.card I → ∀h < Fintype.card I, ∀M : Finset E,
      (Fintype.card I)^2 ≤ (2*d)*M.card →
      (∀e∈M, v (D.u e 0)<v (D.u e 1)) → (∀e∈M, v (D.u e 1)<v (D.u e 2)) →
      Alternative D v M (Fintype.card I) k ms h) :
    d*Fintype.card E ≤ (Fintype.card I)^2 := by
  let h := cutoff k (joint k d ms) N
  change h+U+W+1 ≤ Fintype.card I at hn
  have hpos : 0<Fintype.card I := by omega
  letI : Nonempty I := Fintype.card_pos_iff.mp hpos
  apply bound D v hpos cap fix (tag (by omega))
  intro hd
  exact split D v hk (le_refl _) cap univ (by simpa using hd) (fun e _ => hs e)
    (fun M _ => strict (by omega) h (by omega) M)

end
end Erdos104.SortedCore
