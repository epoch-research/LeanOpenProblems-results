import Submission.Proof.LocalKernel22
import Submission.Proof.SplitPhysical10
import Submission.Proof.MidActual21
import Submission.Proof.TrueWidth1
import Submission.Proof.RowRead13

/-! # Actual hot interval to a dense physical bad rectangle on the canonical wheel
The one geometric witness is a subset of the same genuine bad bank read on every original
edge. No branch on a surrogate interval and no parameter or sign change is involved. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Filter Finset Real
open scoped Classical
namespace Erdos970.Left22
open LocalKernel22 ShelfFiscal17 Third10 KernelCoeff1 BinKernel1 Frontier1

private theorem small_exponent {c:ℝ} (hc:0<c) : ∃s:ℕ,0<s ∧ 1/(s:ℝ)≤c :=by
  let s := ⌈1/c⌉₊ + 1
  have hs:0<s:=Nat.succ_pos _
  have hr: 0 < (s:ℝ) :=Nat.cast_pos.mpr hs
  have h: 1/c ≤ (s:ℝ):= (Nat.le_ceil _).trans (by dsimp [s];push_cast;linarith)
  exact ⟨s,hs,(div_le_iff₀ hr).mpr (by linarith [(div_le_iff₀ hc).mp h])⟩

/-- Left half of empirical capture: one gain and one positive density, chosen BEFORE
any mesh refinement or origin. The original physical predicate has the same `K`,`δ`,`c`
on all pairs of the selected bad set, not only on a residue-aggregated count. -/
theorem capture : ∃β>(0:ℝ),4<β*(log 2+1/2)∧∃K:ℕ,499≤K∧∃c>(0:ℝ),c<1 ∧
    ∃δ>(0:ℝ),∃α>(0:ℝ),α≤1 ∧ ∀N:ℕ,100≤N→∀ᶠH:ℕ in atTop,∀a:ℤ,
    2*H/(log H+β*log (log H)) < ((LocalKernel22.rows H.sqrt H a).card:ℝ) → ∃ B t,
      Box21.Dense B H.sqrt (Box21.depth (gridW (500*N) H) (K+1))
        (Box21.avoids ((gridW (500*N) H)^2).primesLE) α t ∧
      ∀v∈B,RowRead13.Row K δ c a H (meshBase (500*N) H) N v :=by
  obtain ⟨β,hβ,better,σ,hσ,hrow⟩ := LocalKernel22.selected_row
  obtain ⟨c,hc,hc1,K,hK,hsplit⟩ := Split10.compact σ hσ
  obtain ⟨s,hs,hsc⟩ := small_exponent hc
  have hη:0<σ/2:=by positivity
  obtain ⟨α,hα,hα1,hbox⟩:=Box21.mid_grid_receipt (K+1) s hs _ hη
  refine ⟨β,hβ,better,K,hK,c,hc,hc1,_,Tolerant1.tolerance_pos K,α,hα,hα1,?_⟩
  intro N hN
  have n₀:0<N:=by omega
  have g₀:0<500*N:=by positivity
  have bt:=mesh_tends g₀
  filter_upwards [hrow N K hN hK,bt.eventually (hsplit N n₀),bt.eventually (hbox N n₀),
    bt.eventually (TrueWidth1.base_paid _ g₀.ne'),BudgetClock22.radius n₀,bt.eventually_ge_atTop 4] with H row split box wid radius hbase
  intro a hot
  let b:=meshBase (500*N) H
  let w:=b^(500*N)
  let W:=b^(1000*N)
  let R:=H.sqrt
  let P:=R.primesLE\W.primesLE
  let Z:=Split10.rows W H a
  let E:=(H:ℝ)*fullV w
  let M:=(H:ℝ)*fullV W
  let D:=Row15.D (w:ℝ)
  let B:=Split10.bad P R H b N K D E M ((w:ℝ)^c) Z
  have bp:4≤b:=hbase
  have wp:1≤(w:ℝ):=by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have sw : w^2 = W :=by change (b^(500*N))^2=b^(1000*N); rw [←pow_mul];congr 1;omega
  have hB:B=Split10.realBad b N K H a c :=by simp only [Split10.realBad, ←sw, B,P,Z,M,E,D,W,R,w]
  have hp:∀p∈P,p.Prime:=fun _ hx=>(Nat.mem_primesLE.mp (mem_sdiff.mp hx).1).2
  have hw:∀p∈P,W<p:=fun p hx=>lt_of_not_ge (fun no=>(mem_sdiff.mp hx).2 (Nat.mem_primesLE.mpr ⟨no,hp p hx⟩))
  have price:=wid K
  have Wd:Width K D:=⟨price.1,price.2.1,price.2.2.1,price.2.2.2⟩
  have before := row a D Wd hot
  have tinycut : Real.log R ≤ (W:ℝ)/b :=by simpa only [W,Nat.cast_pow] using radius.2.1
  have surplus := split R H radius.1 tinycut (Nat.sqrt_le' _) P hp hw a D before
  have phy {v} (hv:v∈B) := Split10.physical bp hN (hB ▸ hv)
  have bank:B⊆Split10.bank P R :=fun _ h=>(Split10.mem_bad.mp h).1
  have bounds:∀v∈B,(w:ℝ)^(1/(s:ℝ))≤(H:ℝ)/(v.1.lcm v.2:ℝ) ∧ (H:ℝ)/(v.1.lcm v.2:ℝ) ≤ (w:ℝ)^(K+1) :=by
    intro v hv
    obtain ⟨_,_,_,hco,_⟩ := phy hv
    change (w:ℝ)^c+2 < (H:ℝ)/(v.1.lcm v.2:ℝ) ∧ _ at hco
    exact ⟨(Real.rpow_le_rpow_of_exponent_le wp hsc).trans (by linarith only [hco.1]),hco.2⟩
  obtain ⟨t,ht⟩ := box H R a P B (Nat.sqrt_le' _) radius.1 radius.2.1 hp hw bank bounds surplus.le
  refine ⟨B,t,?_,fun v hv=>?_⟩
  · change Box21.Dense B R (Box21.depth w (K+1)) (Box21.avoids (w^2).primesLE) α t;simpa only [sw] using ht
  · exact phy hv

#print axioms capture
end Erdos970.Left22
