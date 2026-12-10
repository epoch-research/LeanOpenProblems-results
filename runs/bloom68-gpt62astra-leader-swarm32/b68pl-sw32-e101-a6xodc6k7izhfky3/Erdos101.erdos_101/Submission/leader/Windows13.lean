import Submission.ConstantSpan13
import Submission.ShadowRatio7


namespace Erdos101.FourLift.Web.Core
open Finset Set
variable {F K κ ρ : Type*} [Field F] [Field K] [CharZero K] [Algebra K F]
  [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] {W:Web F κ ρ} {k k0:ℕ}


theorem ratio_window (C0:W.Core k0) (G:W.Core k) (M:ℕ) (hk:0<k) (hn:Fintype.card κ≤M*k)
    (p:κ→Fin 3→F) (geom:Actual (W:=W) p) (sc:G.V→Fˣ)
    (const:∀ i:G.Rows, ∃ a b:K, (algebraMap K F) a=(G.H.twist sc).a i ∧ (algebraMap K F) b=(G.H.twist sc).b i)
    (rare:∀ x∈C0.V, (C0.V\G.V).card+1<(W.star C0.E x).card) :
    ∃ U:Submodule K F, ∃ _ : FiniteDimensional K U, Module.finrank K U ≤ (3*(4*Fintype.card Perm*M)^2+1)^32 ∧
      ∀ x∈C0.V, ∀ i b:Fin 3, p x b ≠ 0 → ∃ t∈U, t≠0 ∧ (p x i/p x b)*t∈U := by
  obtain ⟨A,hA,good⟩ := G.switched_window M hk hn p geom sc const
  let sh := G.extendSwitch sc
  let q := fun x:κ => (sh x:F) • p x
  obtain ⟨hne,hfaith,hline⟩ := C0.scaled_geometry p geom sh
  obtain ⟨U,hU,size,rat⟩ := ShadowRatio7.all_ratio (k:=K) A hA C0.cover G.V q
    (fun x hx => by rw [C0.cover_star]; exact rare x hx) good hne hfaith hline
  refine ⟨U,hU,by simpa only [Fintype.card_fin] using size,?_⟩
  intro x hx i b hb
  have hb' : q x b≠0 := mul_ne_zero (sh x).ne_zero hb
  obtain ⟨t,ht,ht0,mem⟩ := rat x hx i b hb'
  refine ⟨t,ht,ht0,?_⟩
  have eq : q x i/q x b=p x i/p x b := by
    change ((sh x:F)*p x i)/((sh x:F)*p x b)=_
    field_simp [(sh x).ne_zero,hb]
  rwa [eq] at mem


theorem Cut.ratio_original {C:W.Core k} {P:Finset ρ} {M:ℕ} (B:C.Cut M P) (C0:W.Core k0)
    (hk:2≤k) (hh:k≤k0) (hn:Fintype.card κ≤M*k) (budget:16*C.damage P≤k*k)
    (p:κ→Fin 3→F) (geom:Actual (W:=W) p) (sc:B.G.V→Fˣ)
    (const:∀ i:B.G.Rows, ∃ a b:K, (algebraMap K F) a=(B.G.H.twist sc).a i ∧ (algebraMap K F) b=(B.G.H.twist sc).b i) :
    ∃ U:Submodule K F, ∃ _ : FiniteDimensional K U, Module.finrank K U ≤ (3*(4*Fintype.card Perm*M)^2+1)^32 ∧
      ∀ x∈C0.V, ∀ i b:Fin 3, p x b ≠ 0 → ∃ t∈U, t≠0 ∧ (p x i/p x b)*t∈U := by
  apply C0.ratio_window B.G M (by omega) hn p geom sc const
  intro x hx
  have h := B.original_rare C0 hk hh budget x hx
  rw [C0.cover_star] at h
  exact h

end Erdos101.FourLift.Web.Core



