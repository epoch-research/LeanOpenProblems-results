import Submission.ThickDictionary
import Submission.ThreePort
import Submission.GeomPort
import Submission.ClineSelect
open Filter Polynomial Erdos104.UnaryCurve Erdos104.StableFactors Erdos104.StableCline
open Erdos104.ContactCount Erdos104.DictReceiver Erdos104.PhysicalTags Erdos104.ThickDictionary
open Erdos104.ClineFold Erdos104.ThreePort
open scoped ComplexConjugate
namespace Erdos104.ChartAssemble
noncomputable section
abbrev P := RealSplit.Poly
def Light (f : Fin 3 → P) : Prop := ∀ (Q : Finset ℂ) (p : Q → Fin 3 → ℂ) (A : Finset Q) (n : ℕ),
    (∀i,(Finset.univ.image (p · i)).card ≤ n) → (∀e, Function.Injective (p e)) →
    (∀e i, ‖p e i-e.val‖ = 1) → (∀e∈A, ∀i, OnCurve (f i) (p e i) (conj (p e i))) → A.card ≤ n+1
def Available (f : Fin 3 → P) (t : ℝ) : Prop := Light f ∨
    ∀ y : Tag f (generic 0) (generic 1), ∀ H : MvPolynomial (Fin 3) ℂ,
      MvPolynomial.aeval (GeomPort.read t y.val) H = 0 → ∃ j, GeomPort.Arc j H
private theorem high {D : ℕ} {f : Fin 3 → P} (hf : ∀i, Thick D (f i)) (g : GeomPort.HighLaw)
    {j : Fin 3} (hj : 2 ≤ (f j).natDegree) : ∀ᶠ t in cofinite, Available f t := by
  obtain ⟨i,hi,ht⟩ := g f (fun i ↦ (hf i).irr) (fun i ↦ (hf i).positive) (fun i ↦ (hf i).size)
    (fun i j ↦ (assoc_iff (hf i) (hf j)).mp) j hj
  filter_upwards [ht] with t ht
  right; intro y H h
  obtain ⟨d,_,hd,free⟩ := exists_offset_outside_three_of_splits (hf i).irr hi (hf i).bidegrees rfl generic_pair (IsAlgClosed.splits _) y.val
  exact ⟨i,ht y.1 y.2.1 y.2.2 d hd (fun i ↦ (free i).symm) H h⟩
private theorem cline {f : Fin 3 → P} (g : Fin 3 → Cline) (good : ∀i, Good (g i))
    (ha : ∀i,Associated (f i) (splitPoly (g i))) (law : GeomPort.ClineLaw) : ∀ᶠ t in cofinite, Available f t := by
  classical
  rcases select_exterior g good with ⟨i,sg,hsg,hsep⟩ | hall | ⟨i,j,_,gap,_⟩
  · filter_upwards [eventually_scalarGood g] with t ht
    right; intro y H he
    have hs l : ScalarGood (GeomPort.α t) (GeomPort.β t) (g l) := by simpa only [GeomPort.α,GeomPort.β,mul_comm (t:ℂ) Complex.I] using ht l
    exact ⟨i,law g good i sg hsg hsep t hs y.1 y.2.1 (fun j ↦ (y.2.2 j).1) (fun j ↦ (onCurve_iff_contact (ha j) _ _ _ (y.2.2 j).1).mp (y.2.2 j).2) H he⟩
  · apply Filter.Eventually.of_forall
    intro t; left; intro Q p A n _ hd hu hc
    have l : ∀ e ∈ A, PhysicalTripleCenter g e.val := fun e he ↦ ⟨p e,hd e,fun j ↦ (onCurve_iff_on (good j) (ha j) _).mp (hc e he j),hu e⟩
    have ss := identical_centers_subsingleton (good 0) hall
    exact (Finset.card_le_one.mpr (fun a ha b hb ↦ Subtype.ext (ss (l _ ha) (l _ hb)))).trans (by omega)
  · apply Filter.Eventually.of_forall
    intro t; left; intro Q p A n cap _ hu hc
    have onl : ∀e∈A,∀k, On (g k) (p e k) := fun e he k ↦ (onCurve_iff_on (good k) (ha k) _).mp (hc e he k)
    have inj : Set.InjOn (p · i) A := by
      intro a ha b hb eq
      apply Subtype.ext
      apply gap.centers_subsingleton (p a i)
      · exact ⟨onl a ha i,hu a i,p a j,onl a ha j,hu a j⟩
      · change p a i = p b i at eq; rw [eq]; exact ⟨onl b hb i,hu b i,p b j,onl b hb j,hu b j⟩
    exact (Finset.card_le_card_of_injOn (p · i) (fun e _ ↦ Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩) inj).trans ((cap i).trans (by omega))
theorem tests (H : GeomPort.HighLaw) (L : GeomPort.ClineLaw) {D : ℕ} (f : Fin 3 → P) (hf : ∀i, Thick D (f i)) :
    ∀ᶠ t in cofinite, Available f t := by
  by_cases h : ∃ j,2 ≤ (f j).natDegree
  · obtain ⟨j,h⟩ := h; exact high hf H h
  · choose g hg ha using fun i ↦ (hf i).alternative.resolve_left (fun hh ↦ h ⟨i,hh⟩)
    exact cline g hg ha L
theorem chart (highLaw : GeomPort.HighLaw) (clineLaw : GeomPort.ClineLaw) (D : ℕ) :
    ChartLaw D (12*D^3) (12*D^3+6*D^4+D^3*(2*D)^3) := by
  classical
  intro Q p F n cap dif bars ff hz
  rcases of_centers p F dif (fun e j ↦ (dist_comm ..).trans ((dist_eq_norm ..).trans (bars e j))) cap
    (fun i ↦ (ff i).1) (fun i ↦ (ff i).2) hz (tests highLaw clineLaw) with small | ⟨I⟩
  · exact .inl (by nlinarith only [small,Nat.zero_le (D^6*n),Nat.zero_le (D^4*n),Nat.zero_le (D^6),Nat.zero_le (D^3)])
  · obtain ⟨I⟩ := I
    have hm : Q.card ≤ 12*D^3*n + 6*D^4 + (D^3*(2*D)^3)*I.A.card := by simpa using I.mass
    rcases I.tests with small | arcs
    · left
      have hh := small Q p I.A n cap dif bars I.supported
      have hineq := Nat.mul_le_mul_left (D^3*(2*D)^3) hh
      nlinarith only [hm,hineq,Nat.zero_le (D^4*n),Nat.zero_le (D^3)]
    · obtain ⟨j,K,field,alg,closed,s,he,trans,move,rest⟩ := arcs I.y I.eqn.H I.eqn.vanish
      have fold := front_fold j I.eqn.irreducible (fun i ↦ (I.eqn.pos_degree i).ne') s he trans move rest
      have hinj i : Set.InjOn (fun z : ℂ ↦ z.re + I.t*z.im) (I.A.image (p · i)) := I.inj.mono fun z hz ↦ by
        obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩⟩
      let Z := Slice.of_front I.A I.sub _ hinj I.eqn.totalDegree_le I.vanish j fold
      refine .inr ⟨Z,?_⟩
      change _ ≤ _*(n+1+I.A.card)
      nlinarith only [hm,Nat.zero_le (D^4*I.A.card),Nat.zero_le (D^3*I.A.card),Nat.zero_le (D^4*n),Nat.zero_le (D^6*n),Nat.zero_le (D^3),Nat.zero_le (D^6)]
end
end Erdos104.ChartAssemble
