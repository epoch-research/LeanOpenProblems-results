import FormalConjecturesUtil

/-! # An affine polarity over a finite field of characteristic two

The missing points and lines at infinity are unnecessary. The last argument changes the affine chart
at the line in the proposed configuration (which need not be the usual line at infinity).
-/
namespace Erdos713.Polar
open SimpleGraph Finset Fintype

variable {K : Type*} [Field K]
abbrev P (K : Type*) := K × K

def valAt (a p : P K) : K := p.2+a.2-p.1*a.1

def Flag (p a : P K) : Prop := valAt a p = 0

theorem flag_iff {p a : P K} : Flag p a ↔ p.2+a.2=p.1*a.1 := sub_eq_zero

theorem flag_comm {p a : P K} : Flag p a ↔ Flag a p := by
  simp only [flag_iff, add_comm p.2, mul_comm p.1]

def graph (K : Type*) [Field K] : SimpleGraph (P K) where
  Adj p a := p ≠ a ∧ Flag p a
  symm := ⟨fun _ _ h => ⟨h.1.symm, flag_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem flag_ext {p a b : P K} (ha : Flag p a) (hb : Flag p b) (h : a.1 = b.1) : a=b := by
  apply Prod.ext h
  rw [flag_iff, h] at ha
  exact add_left_cancel (ha.trans (flag_iff.mp hb).symm)

theorem base_x_ne {p a b : P K} (hp : a ≠ b) (ha : Flag a p) (hb : Flag b p) : a.1 ≠ b.1 :=
  fun h => hp (flag_ext (flag_comm.mp ha) (flag_comm.mp hb) h)

theorem unique_common {p q a b : P K} (hpq : p ≠ q)
    (hpa : Flag p a) (hpb : Flag p b) (hqa : Flag q a) (hqb : Flag q b) : a=b := by
  have h : (p.1 - q.1) * (a.1-b.1)=0 := by
    linear_combination - (flag_iff.mp hpa) + (flag_iff.mp hpb) + (flag_iff.mp hqa) - (flag_iff.mp hqb)
  exact flag_ext hpa hpb (sub_eq_zero.mp <| (mul_eq_zero.mp h).resolve_left
    (sub_ne_zero.mpr (base_x_ne hpq hpa hqa)))

theorem c4free {a b y z : P K} (hab : a≠b) (hay : (graph K).Adj a y)
    (hby : (graph K).Adj b y) (haz : (graph K).Adj a z) (hbz : (graph K).Adj b z) : y=z :=
  unique_common hab hay.2 haz.2 hby.2 hbz.2

open scoped Classical in
lemma degree_lower [Fintype K] (x : P K) : Fintype.card K - 1 ≤ (graph K).degree x := by
  let X := (Finset.univ : Finset K).erase x.1
  have hc : X.card = Fintype.card K - 1 := by simp [X]
  rw [← hc, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn (fun u ↦ (u, x.1*u-x.2))
  · intro u hu
    change (_,_) ∈ (graph K).neighborFinset x
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨fun h ↦ (Finset.ne_of_mem_erase hu) (congrArg Prod.fst h).symm, ?_⟩
    rw [flag_iff]; dsimp; ring
  · intro u hu v hv h
    exact congrArg Prod.fst h

/-- Coordinates in the pencil centered at `v`, taking `L` for the line at infinity. -/
def pencil (L v p : P K) : K := (p.1-v.1)/valAt L p

lemma not_flag_of_other_crossing {p v L a : P K} (hpv : p≠v) (haL : a≠L)
    (hvL : Flag v L) (hva : Flag v a) (hpa : Flag p a) : ¬Flag p L :=
  fun hpL ↦ haL (unique_common hpv hpa hpL hva hvL)

lemma pencil_eq {p v L a : P K} (hpv : p≠v) (haL : a≠L)
    (hvL : Flag v L) (hva : Flag v a) (hpa : Flag p a) : pencil L v p = (a.1-L.1)⁻¹ := by
  have hp : valAt L p ≠ 0 := not_flag_of_other_crossing hpv haL hvL hva hpa
  have hs : a.1-L.1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ haL (flag_ext hva hvL h))
  unfold pencil
  field_simp
  dsimp [valAt]
  linear_combination - (flag_iff.mp hpa) + (flag_iff.mp hva) - (flag_iff.mp hvL)

lemma pencil_linear {L v h d : P K} (hvh : v.1 ≠ h.1) :
    ∃ u : K, ∀ p : P K, pencil L d p = u * pencil L v p + (1-u)*pencil L h p := by
  refine ⟨(d.1-h.1)/(v.1-h.1), fun p => ?_⟩
  unfold pencil
  by_cases hp : valAt L p = 0
  · simp [hp]
  field_simp [sub_ne_zero.mpr hvh, hp]; ring

/-- A set of four crossings, with directions `V`, `H`, `D` on `L`, cannot have one equal
crossed `D`-symbol and two distinct diagonal `D`-symbols. Coordinates are homogeneous with
respect to the *chosen* infinity line `L`. -/
lemma rect_D [CharP K 2] {L V H D r R c C o a b : P K} {w x y z : P K}
    (hVH : V ≠ H) (hVL : Flag V L) (hHL : Flag H L) (hDL : Flag D L)
    (hV₁ : Flag V r) (hV₂ : Flag V R) (hH₁ : Flag H c) (hH₂ : Flag H C)
    (hDo : Flag D o) (hDa : Flag D a) (hDb : Flag D b)
    (hw : Flag w r ∧ Flag w c ∧ Flag w a) (hx : Flag x r ∧ Flag x C ∧ Flag x o)
    (hy : Flag y R ∧ Flag y c ∧ Flag y o) (hz : Flag z R ∧ Flag z C ∧ Flag z b)
    (hv₁ : w ≠ V ∧ x ≠ V ∧ y ≠ V ∧ z ≠ V)
    (hv₂ : w ≠ H ∧ x ≠ H ∧ y ≠ H ∧ z ≠ H)
    (hv₃ : w ≠ D ∧ x ≠ D ∧ y ≠ D ∧ z ≠ D)
    (ha : r ≠ L ∧ R ≠ L ∧ c ≠ L ∧ C ≠ L ∧ o ≠ L ∧ a ≠ L ∧ b ≠ L) : a=b := by
  obtain ⟨u, h⟩ := pencil_linear (L:=L) (d:=D) (base_x_ne hVH hVL hHL)
  have hVR1 := (pencil_eq hv₁.1 ha.1 hVL hV₁ hw.1).trans (pencil_eq hv₁.2.1 ha.1 hVL hV₁ hx.1).symm
  have hVR2 := (pencil_eq hv₁.2.2.1 ha.2.1 hVL hV₂ hy.1).trans (pencil_eq hv₁.2.2.2 ha.2.1 hVL hV₂ hz.1).symm
  have hHC1 := (pencil_eq hv₂.1 ha.2.2.1 hHL hH₁ hw.2.1).trans (pencil_eq hv₂.2.2.1 ha.2.2.1 hHL hH₁ hy.2.1).symm
  have hHC2 := (pencil_eq hv₂.2.1 ha.2.2.2.1 hHL hH₂ hx.2.1).trans (pencil_eq hv₂.2.2.2 ha.2.2.2.1 hHL hH₂ hz.2.1).symm
  have hO := (pencil_eq hv₃.2.1 ha.2.2.2.2.1 hDL hDo hx.2.2).trans (pencil_eq hv₃.2.2.1 ha.2.2.2.2.1 hDL hDo hy.2.2).symm
  have hs : pencil L D w + pencil L D z = pencil L D x + pencil L D y := by
    rw [h w,h z,h x,h y,hVR1,hVR2,hHC1,hHC2]; ring
  rw [hO,CharTwo.add_self_eq_zero] at hs
  have hq := CharTwo.add_eq_zero.mp hs
  rw [pencil_eq hv₃.1 ha.2.2.2.2.2.1 hDL hDa hw.2.2,
    pencil_eq hv₃.2.2.2 ha.2.2.2.2.2.2 hDL hDb hz.2.2] at hq
  exact flag_ext hDa hDb <| sub_left_inj.mp (inv_inj.mp hq)
end Erdos713.Polar
