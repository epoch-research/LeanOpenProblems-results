import Submission.AdelicSwitch1

/-! IntrinsicGain1 -/
namespace Erdos101.IntrinsicGain1
open Module Finset NumberField AdelicSwitch1
noncomputable section

variable {K V A E : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem scalar_chart [Infinite K] [Finite A] (v : A → V) (hn : ∀ i, v i ≠ 0)
    (hap : ∀ i j (s : K), v i = s • v j → i=j) :
    ∃ D L : Dual K V, (∀ i, D (v i) ≠ 0) ∧ Function.Injective fun i => L (v i)/D (v i) := by
  classical
  obtain ⟨D,hD⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) v hn
  let n (a : A) : V := (D (v a))⁻¹ • v a
  have hh (a : A) : D (v a) • n a = v a := by simp [n, smul_smul,hD]
  have hni : Function.Injective n := by
    intro a b he; apply hap a b (D (v a) * (D (v b))⁻¹)
    rw [mul_smul, ←show n b = (D (v b))⁻¹ • v b from rfl,←he,hh]
  let J := {j : A × A // j.1 ≠ j.2}
  obtain ⟨L,hL⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K)
    (fun j : J => n j.val.1 - n j.val.2) fun j => sub_ne_zero.mpr (hni.ne j.2)
  refine ⟨D,L,hD,?_⟩
  intro a b hab; by_contra hn
  apply hL ⟨(a,b),hn⟩
  simpa [n,map_sub,map_smul,smul_eq_mul,div_eq_inv_mul,sub_eq_zero] using hab

theorem gain_change (D L : Dual K V) {u w b : V} {g h : K} (hrel : u = g • w + h • b)
    (hu : D u ≠ 0) (hw : D w ≠ 0) (hb : D b ≠ 0) (hn : L w/D w ≠ L b/D b) :
    ((L u / D u)-(L b / D b))/((L w / D w)-(L b / D b)) = D w / D u * g := by
  have hd : D u = g*D w + h*D b := by rw [hrel,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hl : L u = g*L w + h*L b := by rw [hrel,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply (div_eq_iff (sub_ne_zero.mpr hn)).2
  field_simp [hu,hw,hb]; rw [hl,hd]; ring

structure Diagram (K V A E : Type*) [Field K] [AddCommGroup V] [Module K V] where
  point : A → V
  nz : ∀ a, point a ≠ 0
  apart : ∀ i j (s : K), point i = s • point j → i=j
  row : Fin 4 → E → A
  pair (i j : Fin 4) : i ≠ j → Function.Injective fun e => (row i e,row j e)
  sep (e : E) : Function.Injective fun i => row i e
  g₂ : E → K
  g₃ : E → K
  rel₂ : ∀ e, ∃ h : K, point (row 0 e) = g₂ e • point (row 1 e) + h • point (row 2 e)
  rel₃ : ∀ e, ∃ h : K, point (row 0 e) = g₃ e • point (row 1 e) + h • point (row 3 e)
  shape : K
  shape_eq : ∀ e, g₂ e / g₃ e = shape

namespace Diagram
variable (Dg : Diagram K V A E)

def hol (a b c d : E) : K := Dg.g₂ a * Dg.g₂ d / (Dg.g₂ b * Dg.g₂ c)
structure Square (a b c d : E) : Prop where
  top : Dg.row 0 a = Dg.row 0 b
  bottom : Dg.row 0 c = Dg.row 0 d
  left : Dg.row 1 a = Dg.row 1 c
  right : Dg.row 1 b = Dg.row 1 d

theorem chart [Infinite K] [Finite A] :
    ∃ W : Web K A E, W.row = Dg.row ∧ W.shape = Dg.shape ∧
      ∃ n : A → K, (∀ i, n i ≠ 0) ∧ ∀ e, W.gain e = n (Dg.row 1 e) / n (Dg.row 0 e) * Dg.g₂ e := by
  obtain ⟨D,L,hD,hi⟩ := scalar_chart Dg.point Dg.nz Dg.apart
  let n i := D (Dg.point i)
  let X i := L (Dg.point i) / n i
  have hh (e : E) (j : Fin 4) (g : K) (hj : 1 ≠ j)
      (h : ∃ c : K, Dg.point (Dg.row 0 e) = g • Dg.point (Dg.row 1 e) + c • Dg.point (Dg.row j e)) :
      gainK (fun i => X (Dg.row i e)) j = n (Dg.row 1 e) / n (Dg.row 0 e) * g := by
    obtain ⟨c,h⟩ := h
    exact gain_change D L h (hD _) (hD _) (hD _) (hi.ne ((Dg.sep e).ne hj))
  have h2 e := hh e 2 _ (by decide) (Dg.rel₂ e)
  have h3 e := hh e 3 _ (by decide) (Dg.rel₃ e)
  let W : Web K A E := {
    X := X, row := Dg.row, pair := Dg.pair, shape := Dg.shape, sep := fun e => hi.comp (Dg.sep e),
    common := fun e => by rw [h2,h3,mul_div_mul_left _ _ (div_ne_zero (hD _) (hD _)),Dg.shape_eq] }
  exact ⟨W,rfl,rfl,n,hD,h2⟩

theorem chart_hol (W : Web K A E) (hr : W.row = Dg.row) (n : A → K) (hn : ∀ i, n i ≠ 0)
    (hg : ∀ e, W.gain e = n (Dg.row 1 e) / n (Dg.row 0 e) * Dg.g₂ e) {a b c d : E}
    (h : W.Square a b c d) : W.hol a b c d = Dg.hol a b c d := by
  have h' (e) : Dg.g₂ e ≠ 0 := by intro he; apply W.gain_ne_zero e; rw [hg,he,mul_zero]
  obtain ⟨h1,h2,h3,h4⟩ := h; rw [hr] at h1 h2 h3 h4
  simp only [Web.hol,hol,hg,h1,h2,h3,h4]
  field_simp [hn,h']

theorem intrinsic_flat [Fintype A] [Nonempty A] [NumberField K] (S : Finset E)
    (P : Finset (FinitePlace K)) (hSunit : ∀ p : FinitePlace K, p ∉ P → ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        ∀ d ∈ S, Dg.Square a b c d → p (Dg.hol a b c d) ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1) (hs : δ*(Fintype.card A : ℝ)^2 ≤ S.card) :
    ∃ U ⊆ S, (Web.shrink^[P.card + Fintype.card (InfinitePlace K)] δ)^4 * (Fintype.card A:ℝ)^2 ≤
      ((Web.catalogue K).card:ℝ) * U.card ∧
      ∃ f g : A → K, (∀ i, f i ≠ 0) ∧ (∀ i, g i ≠ 0) ∧ ∀ e ∈ U, Dg.g₂ e = f (Dg.row 0 e) * g (Dg.row 1 e) := by
  obtain ⟨W,hr,_,n,hn,hg⟩ := Dg.chart
  have hSat (p : FinitePlace K) (hp : p ∉ P) a (ha : a ∈ S) b (hb : b ∈ S) c (hc : c ∈ S)
      d (hd' : d ∈ S) (h : W.Square a b c d) : p (W.hol a b c d) ≤ 1 := by
    rw [Dg.chart_hol W hr n hn hg h]
    rcases h with ⟨h1,h2,h3,h4⟩; rw [hr] at h1 h2 h3 h4
    exact hSunit p hp a ha b hb c hc d hd' ⟨h1,h2,h3,h4⟩
  obtain ⟨U,hU,hm,F,G,hF,hG,hE⟩ := W.flat S P hSat hd h1 hs
  refine ⟨U,hU,hm, fun i => n i * F i, fun i => G i / n i,
      fun _ => mul_ne_zero (hn _) (hF _),fun _ => div_ne_zero (hG _) (hn _),?_⟩
  intro e he; have h := hE e he; rw [hg,hr] at h; field_simp [hn] at h ⊢; linear_combination h

end Diagram
end
end Erdos101.IntrinsicGain1
