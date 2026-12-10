import Submission.HeavyGlue713
import Submission.HeavyCore713
import Submission.HeavyPatchStrictBridge713

/-! Assembling the double-scale contradiction. All thresholds of the patch
lemma may depend on the chosen sheet parameter; the two error-control
parameters of the inverse and partition lemmas are chosen first. -/
namespace HeavyTag713.Controller
open SimpleGraph Finset Filter Route713
open scoped Classical

def UnitShadow : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop,
  let q := 3 * 2^j
  ∀ Q : SimpleGraph (Fin (q^2)), NonFano.B.Free Q →
    (1-ε)*(q:ℝ)^3 ≤ 2*(Q.edgeFinset.card:ℝ) →
    (Rounding.offExcess Q:ℝ) ≤ ε*(q:ℝ)^4 → False

def Cap {V : Type*} [Fintype V] (G Γ : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → HT713.p G Γ x y + HT713.p G Γ y x ≤ 2*s

def Cleanup : Prop := ∀ (s M : ℕ) (K : ℝ) (C : ℕ), ∀ᶠ n : ℕ in atTop,
  ∀ G Γ : SimpleGraph (Fin n), (H s).Free G → BookFree G M →
    (∀ x, (G.degree x:ℝ) ≤ K*Real.sqrt n) → (∀ x, Γ.degree x ≤ C) →
    (failedWeight G Γ:ℝ) ≤ (n:ℝ)^2 →
    ∃ J ≤ G, Cap J Γ s ∧ (G.edgeFinset.card:ℝ) ≤ J.edgeFinset.card + 5*(n:ℝ)*Real.sqrt n

def Partition : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ s q : ℕ, 0<s → 0<q →
  let n := s*q^2
  let D : ℝ := (s*q:ℕ)
  ∀ G Γ : SimpleGraph (Fin n), (H s).Free G → Cap G Γ s → (1-δ)*(n:ℝ)*D ≤ 2*(G.edgeFinset.card:ℝ) →
    (failedWeight G Γ:ℝ) + 2*(G.edgeFinset.card:ℝ) ≤ δ*(n:ℝ)^2 →
    (∀ ⦃x z⦄, x ≠ z → D/2 ≤ (cn G x z:ℝ) → Γ.Adj x z) →
    ∃ K ≤ G, ∃ (I : Finset (Fin n)) (part : ↥I → Finset (Fin n)), RoundInput K part s q ε

private theorem top_q : Tendsto (fun j : ℕ => 3*2^j : ℕ → ℕ) atTop atTop :=
  tendsto_atTop_mono (f := fun j : ℕ => 2^j) (fun j => by omega)
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

private theorem edge_le_of_le {V : Type*} [Fintype V] {J G : SimpleGraph V} (hle : J ≤ G) :
    (J.edgeFinset.card:ℝ) ≤ G.edgeFinset.card :=
  Nat.cast_le.mpr (Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr hle))

/-- The obstruction is for a single forbidden graph. In the proof `s` is fixed before `j`. -/
theorem not_power_of_interfaces (unit : UnitShadow) (clean : Cleanup) (part : Partition) : ¬ UniversalPowerLaw := by
  intro hyp
  obtain ⟨ε,hε,hnative⟩ := unit
  let τ := roundingTau (resizeTolerance ε)
  have hτ : 0 < τ := lt_min (div_pos (resizeTolerance_pos hε) (by norm_num)) (by norm_num)
  have τle : τ ≤ 1 := (min_le_right _ _).trans (by norm_num : (1/10^16:ℝ) ≤ 1)
  obtain ⟨δ,hδ,hpart⟩ := part (τ^2) (pow_pos hτ 2) (by nlinarith only [mul_self_le_mul_self hτ.le τle])
  let d := min δ 1 / 4
  have hd : 0 < d := div_pos (lt_min hδ (by norm_num)) (by norm_num)
  have hd4 : 4*d ≤ δ := by dsimp [d]; linarith only [min_le_left δ 1]
  have d1 : d ≤ 1 := by dsimp [d]; linarith only [min_le_right δ 1]
  obtain ⟨b,hb'⟩ := exists_nat_gt (max (100000/d) 100000)
  have bpos : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<100000)
      ((le_max_right _ _).trans hb'.le))
  have bbig : 100000 ≤ b := by exact_mod_cast (show (100000:ℝ) ≤ b from (le_max_right _ _).trans hb'.le)
  have db : (100000:ℝ) ≤ d*b := by simpa only [mul_comm] using (div_le_iff₀ hd).mp ((le_max_left _ _).trans hb'.le)
  let s := b^2
  have sBig : 10^10 ≤ s := calc
    _ = 100000^2 := by decide
    _ ≤ _ := Nat.pow_le_pow_left bbig 2
  have spos : 0 < s := by dsimp only [s]; positivity
  let k := Pages s
  let h := Fintype.card (Lab k)
  let M := k+h
  let K : ℝ := 3*(M:ℝ)+6
  obtain ⟨η,η0,η4,C,N,gam⟩ := exists_trim_and_patches M hd
  obtain ⟨N',cleanup⟩ := eventually_atTop.mp (clean s M K C)
  obtain ⟨qmin,qq⟩ := exists_nat_gt (max (1/τ) (K/d))
  obtain ⟨j,hj⟩ := (hnative.and ((top_q.eventually (eventually_ge_atTop (max (max N N') (max h qmin)))).and
    (top_q.eventually (eventually_dense_squares hyp s spos d hd)))).exists
  let q := 3*2^j
  let n := s*q^2
  let D : ℝ := (s*q:ℕ)
  have qpos : 0 < q := by dsimp only [q]; positivity
  have npos : 0 < n := by dsimp only [n]; positivity
  have qlarge : max (max N N') (max h qmin) ≤ q := hj.2.1
  have qh : h ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans qlarge)
  have qmn : qmin ≤ q := (le_max_right _ _).trans ((le_max_right _ _).trans qlarge)
  have qqR : max (1/τ) (K/d) ≤ (q:ℝ) := qq.le.trans (Nat.cast_le.mpr qmn)
  have qτ : 1 ≤ τ*(q:ℝ) := by simpa only [mul_comm] using (div_le_iff₀ hτ).mp ((le_max_left _ _).trans qqR)
  have qK : K ≤ d*(q:ℝ) := by simpa only [mul_comm] using (div_le_iff₀ hd).mp ((le_max_right _ _).trans qqR)
  have qn : q ≤ n := calc
    q ≤ q^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    _ ≤ _ := Nat.le_mul_of_pos_left _ spos
  have sqn : Real.sqrt n = (b:ℝ)*q := by
    have hn : (n:ℝ) = ((b:ℝ)*q)^2 := by dsimp only [n,s]; push_cast; ring
    rw [hn,Real.sqrt_sq (by positivity)]
  have D_eq : D = (b:ℝ)*Real.sqrt n := by dsimp only [D,s]; push_cast; rw [sqn]; ring
  have rtpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast npos)
  have qrt : (q:ℝ) ≤ Real.sqrt n := by rw [sqn]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast bpos)
  have hrt : (h:ℝ) ≤ Real.sqrt n := (Nat.cast_le.mpr qh).trans qrt
  have hKrt := qK.trans (mul_le_mul_of_nonneg_left qrt hd.le)
  have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  obtain ⟨G,hG,hen⟩ := hj.2.2
  change (1-d)*(n:ℝ)*D ≤ 2*(G.edgeFinset.card:ℝ) at hen
  obtain ⟨I,hIG,hI,lossI⟩ := strip_rich_edges k G hG
  simp only [Fintype.card_fin] at lossI
  change (G.edgeFinset.card:ℝ) ≤ I.edgeFinset.card + 12000*(n:ℝ)*Real.sqrt n + (h:ℝ)*n at lossI
  let T := trimAt I (K*Real.sqrt n)
  let Γ := gamma T (η*Real.sqrt n)
  obtain ⟨hTI,hT,hΔ,lossT,hΓ,bad⟩ := gam n (((le_max_left _ _).trans ((le_max_left _ _).trans qlarge)).trans qn) I hI
  change T ≤ I at hTI
  change ∀ x, (T.degree x:ℝ) ≤ K*Real.sqrt n at hΔ
  change (I.edgeFinset.card:ℝ) ≤ T.edgeFinset.card+(n:ℝ)*Real.sqrt n at lossT
  have hTG := hTI.trans hIG
  have hFT : (H s).Free T := fun c => hG (c.trans (IsContained.of_le hTG))
  have badT := (bad T le_rfl).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right d1 (sq_nonneg (n:ℝ)))
  obtain ⟨J,hJT,cap,lossJ⟩ := cleanup n (((le_max_right _ _).trans ((le_max_left _ _).trans qlarge)).trans qn)
    T Γ hFT hT hΔ (fun x => (Γ.degree_le_maxDegree x).trans hΓ) badT
  have hFJ : (H s).Free J := fun c => hFT (c.trans (IsContained.of_le hJT))
  have loss : (G.edgeFinset.card:ℝ) ≤ J.edgeFinset.card+12007*(n:ℝ)*Real.sqrt n := by
    nlinarith only [lossI,lossT,lossJ,mul_le_mul_of_nonneg_right hrt nn]
  have heJ : (1-δ)*(n:ℝ)*D ≤ 2*(J.edgeFinset.card:ℝ) := by
    have dD : 100000*Real.sqrt n ≤ d*D := by
      rw [D_eq]; simpa only [mul_assoc] using mul_le_mul_of_nonneg_right db rtpos.le
    have ddD : d*D ≤ (δ-d)*D := mul_le_mul_of_nonneg_right (by linarith only [hd4,hd.le]) (by dsimp only [D]; positivity)
    nlinarith only [hen,loss,mul_le_mul_of_nonneg_right (dD.trans ddD) nn,mul_nonneg nn rtpos.le]
  have small : (failedWeight J Γ:ℝ) + 2*(J.edgeFinset.card:ℝ) ≤ δ*(n:ℝ)^2 := by
    have bJ := bad J hJT
    have h1 : 2*(J.edgeFinset.card:ℝ) ≤ (n:ℝ)*(K*Real.sqrt n) :=
      (mul_le_mul_of_nonneg_left (edge_le_of_le hJT) (by norm_num)).trans (by simpa only [Fintype.card_fin] using edges_le_of_degree_bound T _ hΔ)
    have scale : K * Real.sqrt n ≤ d*(n:ℝ) := by
      convert! mul_le_mul_of_nonneg_right hKrt rtpos.le using 1
      rw [mul_assoc,← sq,Real.sq_sqrt nn]
    change (failedWeight J Γ:ℝ) ≤ d*(n:ℝ)^2 at bJ
    nlinarith only [bJ,h1.trans (mul_le_mul_of_nonneg_left scale nn),mul_le_mul_of_nonneg_right (show 2*d ≤ δ by linarith only [hd4,hd.le]) (sq_nonneg (n:ℝ))]
  have strong {x z : Fin n} (hne:x≠z) (hl:D/2 ≤ (cn J x z:ℝ)) : Γ.Adj x z := by
    refine ⟨hne, ?_⟩
    have hge : η*Real.sqrt n ≤ D/2 := by
      rw [D_eq]; have b1 : (1:ℝ) ≤ b := by exact_mod_cast bpos
      nlinarith only [mul_le_mul_of_nonneg_right η4 rtpos.le,mul_le_mul_of_nonneg_right b1 rtpos.le,rtpos.le]
    exact (hge.trans hl).trans (Nat.cast_le.mpr (Finset.card_le_card (HT713.commonN_mono hJT x z)))
  obtain ⟨Z,_,A,parts,rnd⟩ := hpart s q spos qpos J Γ hFJ cap heJ small (@strong)
  obtain ⟨R,hR,edgeR,excR⟩ := rounded_exact_order Z parts hε sBig qτ rnd
  exact hj.1 R hR edgeR excR

end HeavyTag713.Controller
