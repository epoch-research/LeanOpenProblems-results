import Submission.DesignCalibrate
import Submission.TagHeavy

/-! # Finite colored parabola families from a signed progression and a sparse hash -/
namespace Erdos66.Design
open Finset Filter
open PrimeCell

/-- The concrete datum at a full tag, in curvature/low shift/high shift order. -/
def dat (T J p L : ℕ) (r : Fin (T*J*J)) : Data p Unit where
  a := LabelSetup.a T p (r.val%T)
  dx := ((r.val/T%J)*(p/L) : ℕ)
  dy := ((r.val/(T*J))*(p/L) : ℕ)
  hue := ()
  px := 0
  py := 0

abbrev value (T J : ℕ) (r : Fin (T*J*J)) : ℕ := Labels.val (T+1) (r.val%T)

/-- Unmarked flatness estimate for this graph layout after comparing
ordinary carries with field roots. `E` bounds the signed discrepancy per
ordinary curvature sum. -/
def Flat {T L p : ℕ} [Fact p.Prime] (E : ℝ) : Prop :=
  let t := T*L^2*L^2
  let D := dat T (L^2) p L
  ∀ (h : Fin t) (n : ℕ) (i : Fin 2), n<p^2 →
      |(∑ a : Fin t, ∑ o, (allPairs (D a) (D (h-a)) n i o).card : ℕ) - (t:ℝ)|
          ≤ (640/(L:ℝ)+32*E/T)*t

/-- The radius-collision property needed from the field-color hash. -/
def Separates {I : Type*} {p K : ℕ} [Fact p.Prime] (v : I → ℕ) (H : ZMod p → Fin K) (B : ℕ) : Prop :=
  letI := Classical.propDecidable
  ∀ (P : Finset I) (j : I→I) (s u w : ZMod p), s≠0 →
    (∀ i ∈ P, (v i : ZMod p)+v (j i)=s) → Set.InjOn (fun i ↦ (v i : ZMod p)) P →
      (P.filter (fun i ↦ RootTag.Collision H (v i) (v (j i)) u w)).card ≤ B

/-- Flat and rare row estimates combine, with the exact entropy charge for
the chosen finite palette. -/
theorem good_of_fields {R L p K : ℕ} [Fact p.Prime] {ε C : ℝ} (hR : 0<R) (hL : 0<L)
    (w : LabelSetup.Word (R^4)) (hw : LabelSetup.AtPrime (R^4) p w.σ)
    (hflat : Flat (T:=R^4) (L:=L) (p:=p) (6*(R:ℝ)^3))
    (H : ZMod p → Fin K) (hK : 0<K) (hlog : Real.log ((16*K:ℕ):ℝ) ≤ C/(R:ℝ)^6 * Real.log p)
    (hH : Separates (value (R^4) (L^2)) H (2*(2*R^3-1)))
    (h₁ : 640/(L:ℝ)+32*(6*(R:ℝ)^3)/(R:ℝ)^4 ≤ ε)
    (h₂ : 512*(4*(R:ℝ)^3) ≤ ε*(R:ℝ)^4)
    (h₃ : ((R:ℝ)^4*(L:ℝ)^2*(L:ℝ)^2) * (C/(R:ℝ)^6) ≤ ε) :
    ∃ D : Erdos66.Layer.Family, D.p=p ∧ D.t=R^4*L^2*L^2 ∧ D.Good ε ε ∧
      (D.t:ℝ)*(1+Real.log D.K) ≤ ε*Real.log p := by
  classical
  let T := R^4
  let J := L^2
  let t := T*J*J
  let B := 2*(2*R^3-1)
  let D := dat T J p L
  have hT : 0<T := pow_pos hR _
  have hJ : 0<J := pow_pos hL _
  have ht : 0<t := Nat.mul_pos (Nat.mul_pos hT hJ) hJ
  have hk (r : Fin t) : r.val%T<T+1 := (Nat.mod_lt _ hT).trans (Nat.lt_succ_self _)
  have hcurv (r : Fin t) : (D r).a = LabelSetup.a T p (r.val%T) := rfl
  have hconv (r : Fin t) : (D r).a = (value T J r : ZMod p) := rfl
  have hshift (i j : Fin t) (h : i.val/T=j.val/T) : (D i).dx=(D j).dx ∧ (D i).dy=(D j).dy := by
    dsimp only [D,dat]; rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,h]; exact ⟨rfl,rfl⟩
  have hrare (h : Fin t) (n : ℕ) (c : Fin 2) :
      ∑ i : Fin t, ∑ e, heavy H (D i) (D (h-i)) n c e ≤ 512*(J*J)*B := by
    apply TagHeavy.heavy_seq_le hT (Nat.mul_assoc T J J) hw.odd D H (LabelSetup.a T p)
      (fun k hk ↦ hw.ne_zero k (by omega)) (fun k hk k' hk' ↦ hw.add_ne_zero k (by omega) k' (by omega))
      LabelSetup.a_sum_eq hcurv hshift B n c _ h
    intro h' P s u v hs hsum hi
    apply hH P (fun i ↦ h'-i) s u v hs (by simpa only [hconv] using hsum)
    intro i hiP j hjP heq
    apply hi hiP hjP
    exact hw.inj _ (hk i) _ (hk j) heq
  let A : PrimeCell.Layer p (Fin K) t := ⟨D,H,
    fun r ↦ hw.ne_zero _ (hk r), fun r s ↦ hw.add_ne_zero _ (hk r) _ (hk s)⟩
  have : NeZero K := ⟨hK.ne'⟩
  refine ⟨A.asFamily ht, rfl, rfl, A.asFamily_good ht hw.odd ε ε ?_ ?_, ?_⟩
  · intro h n i hn
    refine (hflat h n i hn).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact_mod_cast h₁
  · intro h n c _
    have hstep : ((∑ i : Fin t, ∑ e, heavy H (D i) (D (h-i)) n c e : ℕ):ℝ) ≤ 512*((J:ℝ)*J)*B := by
      exact_mod_cast hrare h n c
    refine hstep.trans ?_
    have hB : (B:ℝ) ≤ 4*(R:ℝ)^3 := by
      have hc : B ≤ 4*R^3 := by dsimp [B]; omega
      exact_mod_cast hc
    calc
      _ ≤ 512*((J:ℝ)*J)*(4*(R:ℝ)^3) := by gcongr
      _ = (512*(4*(R:ℝ)^3))*((J:ℝ)*J) := by ring
      _ ≤ (ε*(R:ℝ)^4)*((J:ℝ)*J) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = ε*(t:ℝ) := by simp only [t,T,Nat.cast_mul,Nat.cast_pow]; ring
  · have hP : (A.asFamily ht).K = 4*K := by simp [PrimeCell.Layer.Palette]; omega
    change (t:ℝ)*(1+Real.log (A.asFamily ht).K) ≤ _
    rw [hP]
    calc
      _ ≤ (t:ℝ)*((C/(R:ℝ)^6)*Real.log p) := by gcongr; exact (log_palette hK).trans hlog
      _ = ((t:ℝ)*(C/(R:ℝ)^6))*Real.log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [t,T,J,Nat.cast_mul,Nat.cast_pow] using h₃)
          (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le))

/-- The two specialized analytic inputs in a form independent of color type,
followed by the canonical progression guarantee exposed to the schedule. -/
theorem supply_of_local (C : ℝ)
    (unmarked : ∀ (R L : ℕ) (_ : 0<R) (_ : 0<L) (w : LabelSetup.Word (R^4)),
      ∀ (p : ℕ) [Fact p.Prime], 2*L^2≤p → LabelSetup.AtPrime (R^4) p w.σ →
        Flat (T:=R^4) (L:=L) (p:=p) (6*(R:ℝ)^3))
    (hash : ∀ (R L : ℕ) (_ : 0<R) (_ : 0<L) (w : LabelSetup.Word (R^4)),
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], LabelSetup.AtPrime (R^4) p w.σ →
        ∃ K : ℕ, ∃ H : ZMod p → Fin K, 0<K ∧ Real.log ((16*K:ℕ):ℝ) ≤ C/(R:ℝ)^6 * Real.log p ∧
          Separates (value (R^4) (L^2)) H (2*(2*R^3-1))) :
    ∀ ε : ℝ, 0<ε → ∃ q : ℕ, ∃ a : ZMod q, ∃ t : ℕ, q≠0 ∧ IsUnit a ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → (p:ZMod q)=a →
        ∃ D : Erdos66.Layer.Family, D.p=p ∧ D.t=t ∧ D.Good ε ε ∧
          (D.t:ℝ)*(1+Real.log D.K) ≤ ε*Real.log p := by
  intro ε hε
  obtain ⟨L,R,hL,hR,h₁,h₂,h₃⟩ := exists_scales ε C hε
  let w := LabelSetup.word (R^4)
  refine ⟨w.Q, (w.u : ZMod w.Q), R^4*L^2*L^2, w.Q_ne, (ZMod.isUnit_iff_coprime ..).mpr w.coprime, ?_⟩
  filter_upwards [eventually_ge_atTop (2*L^2), eventually_ge_atTop w.P0, hash R L hR hL w] with p hpL hpW hpH
  intro hp hpu
  have : Fact p.Prime := ⟨hp⟩
  have hw := w.atPrime hpW ((ZMod.natCast_eq_natCast_iff ..).mp hpu)
  obtain ⟨K,H,hK,hlog,hH⟩ := hpH hw
  exact good_of_fields hR hL w hw (unmarked R L hR hL w p hpL hw) H hK hlog hH h₁ h₂ h₃

end Erdos66.Design
