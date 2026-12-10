import Submission.MixedScene1
import Submission.SunitBridge1

/-! AdicWindows1 -/
namespace Erdos101.AdicWindows1
open Finset Module NumberField IsDedekindDomain IntrinsicGain1 PairCapEnd1 DirectionEnd1 AdelicGain15
open Filter
open scoped Classical
noncomputable section
universe a e w k

structure Source (K W A E : Type*) [Field K] [AddCommGroup W] [Module K W] extends MixedScene1.Web K W A E where
  g₂ : E → Kˣ
  g₃ : E → Kˣ
  rel₂ : ∀ e, ∃ h : K, q (row 0 e) = (g₂ e : K) • q (row 1 e) + h • q (row 2 e)
  rel₃ : ∀ e, ∃ h : K, q (row 0 e) = (g₃ e : K) • q (row 1 e) + h • q (row 3 e)

namespace Source
variable {K W A E : Type*} [Field K] [NumberField K] [AddCommGroup W] [Module K W]
abbrev Pr (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
abbrev Vec (P : Finset (Pr K)) := {v : Pr K // v ∉ (P : Set (Pr K))} →₀ ℤ
abbrev Color (P : Finset (Pr K)) := K × Vec P
variable (B : Source K W A E)
def tag (P : Finset (Pr K)) (l r : A → Vec P) (e : E) : Color P :=
  ((B.g₂ e : K)/(B.g₃ e : K),primitiveGain (P : Set (Pr K)) (B.g₂ e) (l (B.row 0 e)) (r (B.row 1 e)))

private def cut (C : Finset A) (T : Finset E) (hx : ∀ e∈T, B.Hit C e) (z : K)
    (hc : ∀ e ∈ T, (B.g₂ e : K)/(B.g₃ e : K) = z) : Diagram K W C T := {
  point := fun a => B.q a, nz := fun a => B.nz a, apart := fun _ _ s h => Subtype.ext (B.apart _ _ s h),
  row := fun i e => ⟨B.row i e,hx e e.2 i⟩, sep := fun e _ _ h => B.sep e (congrArg Subtype.val h),
  pair := fun i j hij _ _ h => Subtype.ext (B.codeg i j hij (Prod.ext
    (congrArg (Subtype.val ∘ Prod.fst) h) (congrArg (Subtype.val ∘ Prod.snd) h))),
  g₂ := fun e => (B.g₂ e : K), g₃ := fun e => (B.g₃ e : K),
  rel₂ := fun e => B.rel₂ e, rel₃ := fun e => B.rel₃ e, shape := z, shape_eq := fun e => hc e e.2 }

theorem uniform_window (sp : Spatial) (K : Type k) [Field K] [NumberField K] (σ : K →+* ℝ)
    (P : Finset (Pr K)) (l : ℕ) (hl : 0 < l) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (W : Type w) (A : Type a) (E : Type e) [AddCommGroup W] [Module K W]
      (B : Source K W A E) (L R : A → Vec P) (C : Finset A), B.CapOn C → C.card ≤ n → ∀ S : Finset E, ∀ z : Color P,
      l*(S.filter fun e => B.tag P L R e = z).card < n^2 + l*(S.filter fun e => ¬ B.Hit C e).card := by
  let P' := (P : Set (Pr K)).toFinite.toFinset.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding
  have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
  obtain ⟨N,hN⟩ := PairCapEnd1.sparse sp K σ P' (δ:=(l:ℝ)⁻¹) (inv_pos.mpr hlr)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hl))
  refine ⟨l*N^2+1,?_⟩; intro n hn W A E _ _ B L R C hcap hcn S z
  let F := S.filter fun e => B.tag P L R e = z
  let T := F.filter (B.Hit C)
  have hT (e : T) : B.tag P L R e = z := (mem_filter.mp (mem_filter.mp e.property).1).2
  let Dg := B.cut C T (fun _ h => (mem_filter.mp h).2) z.1 (fun e h => congrArg Prod.fst (hT ⟨e,h⟩))
  have hraw : T.card ≤ C.card^2 := by
    simpa only [Fintype.card_coe,Fintype.card_prod,pow_two] using Fintype.card_le_of_injective _ (Dg.pair 0 1 (by decide))
  have hnum : l*T.card < n^2 := by
    by_cases hlarge : max N 1 ≤ C.card
    · have : Nonempty (↥C) := Finset.nonempty_coe_sort.mpr (card_pos.mp (le_trans (le_max_right N 1) hlarge))
      have hc' : PairCap K Dg.point := by
        intro i j hij
        refine (card_le_card_of_injOn Subtype.val (t:=C.filter fun a => B.q a ∈ Submodule.span K {B.q i,B.q j}) ?_ Subtype.val_injective.injOn).trans
          (hcap i i.2 j j.2 (fun he => hij (Subtype.ext he)))
        exact fun a ha => mem_filter.mpr ⟨a.2,(mem_filter.mp ha).2⟩
      have hsp := hN W C T Dg hc' univ (fun v hv a _ b _ c _ d _ hsq => by
        obtain ⟨h1,h2,h3,h4⟩ := hsq
        let i := B.row 0 a; let j := B.row 0 c; let k := B.row 1 a; let m := B.row 1 b
        have f (e : T) : primitiveGain (P : Set (Pr K)) (B.g₂ e) (L (B.row 0 e)) (R (B.row 1 e)) = z.2 := congrArg Prod.snd (hT e)
        have h1' : B.row 0 a = B.row 0 b := congrArg Subtype.val h1
        have h2' : B.row 0 c = B.row 0 d := congrArg Subtype.val h2
        have h3' : B.row 1 a = B.row 1 c := congrArg Subtype.val h3
        have h4' : B.row 1 b = B.row 1 d := congrArg Subtype.val h4
        apply SunitBridge1.c4_le_one_of_mem_unit P.finite_toSet _ v hv
        exact rect_unit _ _ _ _ _ (L i) (L j) (R k) (R m) z.2
          (f a) (by simpa only [i,m,←h1'] using f b) (by simpa only [j,k,←h3'] using f c)
          (by simpa only [j,m,←h2',←h4'] using f d))
        (by simpa using le_trans (le_max_left N 1) hlarge)
      simp only [card_univ,Fintype.card_coe] at hsp
      rw [←div_eq_inv_mul,lt_div_iff₀ hlr] at hsp
      exact (show l*T.card < C.card^2 by exact_mod_cast (show (l:ℝ)*T.card < (C.card:ℝ)^2 by simpa [mul_comm] using hsp)).trans_le (Nat.pow_le_pow_left hcn _)
    · have hle : C.card ≤ N := by omega
      have hlow : l*T.card ≤ l*N^2 := Nat.mul_le_mul_left _ (hraw.trans (Nat.pow_le_pow_left hle _))
      have : l*T.card < n := by omega
      exact this.trans_le (Nat.le_self_pow (by decide) _)
  have hbad : (F.filter fun e => ¬ B.Hit C e).card ≤ (S.filter fun e => ¬ B.Hit C e).card := by
    apply card_le_card; exact fun e h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  change l*F.card < _
  rw [← F.card_filter_add_card_filter_not (B.Hit C),mul_add]
  exact Nat.add_lt_add_of_lt_of_le hnum (Nat.mul_le_mul_left l hbad)

theorem fiber_decay (sp : Spatial) (σ : K →+* ℝ) (P : Finset (Pr K)) (L R : A → Vec P)
    (S : ℕ → Finset E)
    (hcat : ∀ l : ℕ, 0 < l → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ C : Finset A, B.CapOn C ∧ C.card ≤ c*r ∧
      l*((S r).filter fun e => ¬ B.Hit C e).card ≤ r^2) (l : ℕ) (hl : 0 < l) :
    ∀ᶠ r in atTop, ∀ z : Color P, l*((S r).filter fun e => B.tag P L R e = z).card < r^2 := by
  obtain ⟨c,hc⟩ := hcat (2*l) (by positivity)
  let q := c+1
  have hq : 0 < q := Nat.succ_pos _
  obtain ⟨N,hN⟩ := uniform_window sp K σ P (q^2*(2*l)) (by positivity)
  filter_upwards [hc,eventually_ge_atTop N] with r hC hr
  obtain ⟨C,hcap,hcard,hbad⟩ := hC
  have hnr : N ≤ q*r := hr.trans (Nat.le_mul_of_pos_left _ hq)
  have hsize : C.card ≤ q*r := hcard.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  intro z
  have hh := hN _ hnr W A E B L R C hcap hsize (S r) z
  simp only [mul_pow,mul_assoc] at hh hbad; rw [←Nat.mul_add] at hh
  have hfinal := (Nat.lt_of_mul_lt_mul_left hh).trans_le (Nat.add_le_add_left hbad _)
  rw [←two_mul] at hfinal
  exact Nat.lt_of_mul_lt_mul_left hfinal

end Source
end
end Erdos101.AdicWindows1
