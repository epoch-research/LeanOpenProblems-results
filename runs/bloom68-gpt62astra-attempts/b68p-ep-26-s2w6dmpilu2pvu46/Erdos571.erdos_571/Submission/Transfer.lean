import Submission.Capped
import Submission.EndFan
import Submission.Routing
import Submission.Rectangle
import Submission.Regularize
import Submission.LightLink

/-! The ordinary extremal upper-bound transfer: subdivide to length `k+1` and hook
all old vertices in each of the two old parts to a separate new vertex. -/
namespace E571
open SimpleGraph Function
noncomputable section

lemma cabled_mono {V W : Type} {H : SimpleGraph V} {G : SimpleGraph W} {P : Pattern}
    {k : ℕ} (hc : Cabled P k H) (h : H ⊑ G) : Cabled P k G := by
  obtain ⟨f,hf,hp⟩ := hc
  obtain ⟨g⟩ := h
  exact ⟨f.trans ⟨g,g.injective⟩,fun v ↦ g.toHom.map_rel' (hf v),
    fun e i ↦ g.toHom.map_rel' (hp e i)⟩

/-- The two-hook operation transfers an upper bound of order `n^(1+s)` to one of
order `n^(1+1/(k+2-s))`.  `P` has no parallel edges and its bipartition is rigid. -/
theorem forceCable (P : Pattern) (k : ℕ) (s : ℝ) (rig : P.Rigid)
    (simple : Injective (fun e ↦ (P.l e,P.r e))) (hs : 0 ≤ s) (hs' : s < 1)
    (hp : Forces P s) :
    ∃ B : ℝ, 0 < B ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      B*(Fintype.card V : ℝ)^(1+1/((k:ℝ)+2-s)) < G.edgeFinset.card → Cabled P k G := by
  let σ := 1/((k:ℝ)+2-s)
  have hden : 1 < (k:ℝ)+2-s := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hσ : 0 < σ := one_div_pos.mpr (by linarith)
  have hσ' : σ < 1 := (div_lt_one₀ (by linarith)).mpr hden
  obtain ⟨K,reg⟩ := regularize σ hσ hσ'
  obtain ⟨M,T,A,hA,cap⟩ := cappedOfRich (routingOfEndFan endFan) rectangle P k K
  obtain ⟨C,hC,light⟩ := lightLink P k K M A s rig simple hs hs' hp
  obtain ⟨B,hB,ex⟩ := reg (C+T) (by positivity)
  refine ⟨B,hB,?_⟩
  intro V _ G _ hcount
  obtain ⟨n,d,H,inst,hn,hd,hdeg,hHG⟩ := ex G hcount
  let _ := inst
  apply cabled_mono (G := G) (H := H) _ hHG
  by_contra hno
  have hpow : 1 ≤ (n:ℝ)^σ := Real.one_le_rpow (by exact_mod_cast hn) hσ.le
  have hlarge : C*(n:ℝ)^σ < d :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) T]) (by positivity)) hd
  have hT : T ≤ d := by
    have hle : (T:ℝ) ≤ (C+T)*(n:ℝ)^σ := calc
      _ ≤ C+T := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
    exact_mod_cast (hle.trans hd.le)
  obtain ⟨S,hpath,hcap,hsize⟩ := cap H d hT hdeg hno
  apply hno
  exact light H d S (by simpa using hn) (fun w ↦ (hdeg w).2) hpath hcap hsize (by simpa only [Fintype.card_fin] using hlarge)
end
end E571
