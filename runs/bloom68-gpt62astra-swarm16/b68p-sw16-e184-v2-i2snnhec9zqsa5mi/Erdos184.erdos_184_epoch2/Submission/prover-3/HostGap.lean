import Submission.CutDense
import Submission.Shell
import Submission.ShellExtract

/-! A stable dense host, with an inherited core and a quantitative boundary gap. -/
open Finset SimpleGraph
open scoped Classical
universe u
namespace EGHost

variable {V : Type*}

/-- Numerical and graph-theoretic inputs to the dense peeling/routing step. -/
structure Data (G : SimpleGraph V) (S : Finset V) (A : ℕ) where
  H : Finset V
  B : Finset V
  L : ℕ
  depth : ℕ
  backed : EGShell.Backed G H B depth (S.card/L)
  block_sub : B ⊆ S
  seed_size : S.card ≤ 2*((S.card.log2+1)^8)*H.card
  seed_dense : ∀ T ⊆ H, T.card * (H \ T).card ≤ 2*((S.card.log2+1)^8)*(Rel.interedges G.Adj T (H \ T)).card
  depth_bound : depth ≤ S.card.log2
  low : (S.card.log2+1)^8 ≤ L
  large : 1024 ≤ L
  room : L^256 ≤ S.card
  ext_size : (EGCore.outside G S B (S.card/L^256)).card ≤ A*B.card

namespace Data
variable {G : SimpleGraph V} {S : Finset V} {A : ℕ} (t : Data G S A)

/-- New large-degree neighbors not belonging to the final block. -/
noncomputable def X : Finset V := EGCore.outside G S t.B (S.card/t.L^256)
/-- The low-degree part of the outward interface. -/
noncomputable def lowExt : Finset V := (S \ t.B) \ t.X
/-- Busy hubs whose outward load is too large for an ordinary terminal. -/
noncomputable def Z : Finset V := EGCore.hubs G t.B t.lowExt (S.card/t.L^32)

lemma seed_sub : t.H ⊆ t.B := t.backed.core_sub
lemma block_large : S.card ≤ 2*t.L*t.B.card := by
  exact t.seed_size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 t.low) (Finset.card_le_card t.seed_sub))

lemma X_bound : t.X.card ≤ A*t.B.card := t.ext_size
lemma X_subset : t.X ⊆ S \ t.B := Finset.filter_subset _ _
lemma Z_subset : t.Z ⊆ t.B := EGCore.hubs_subset ..
lemma Z_bound : t.Z.card * t.L^224 ≤ S.card :=
  EGCore.shell_hub_bound G S t.B t.L 256 32 224 (by have := t.large; omega) (by decide)
lemma forward_bound : ∑ v ∈ t.B, EGCore.degreeOn G t.lowExt v ≤ S.card * (S.card/t.L^256) :=
  EGCore.outside_sum ..
lemma forward_cap {v : V} (hv : v ∈ t.B \ t.Z) : EGCore.degreeOn G t.lowExt v ≤ S.card/t.L^32 :=
  EGCore.degreeOn_le_of_sdiff_hubs hv

end Data

private theorem backed_of_shells {G : SimpleGraph V} {h B : Finset V} {j k : ℕ}
    (hk : 0 < k) (hs : EGCore.Shells G h B j k) : Nonempty (EGShell.Backed G h B j k) := by
  obtain ⟨hh,r,hlev,hzero,hback⟩ := hs
  have many (x : V) (hx : x ∈ B) (hn : x ∉ h) : k ≤ (EGShell.preds G B r x).card := calc
    k ≤ EGCore.degreeOn G (B.filter (fun w ↦ r w < r x)) x := hback x (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
    _ = _ := by
      apply congrArg Finset.card
      ext y
      simp only [Finset.mem_filter, EGShell.mem_preds]
      tauto
  refine ⟨⟨r,hh,?_,hlev,many⟩⟩
  intro x hx; refine ⟨?_, hzero x⟩
  intro h0
  by_contra hn
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (hk.trans_le (many x hx hn))
  have := (EGShell.mem_preds.mp hw).2.2
  omega

/-- Uniformly in the graph and vertex type, a dense node admits data with all
constants for the reservoir, shell routing, and exterior spoke bound. -/
theorem exists_data : ∃ N A : ℕ, ∀ {V : Type u} (G : SimpleGraph V) (S : Finset V),
    N ≤ S.card → S.card^2 ≤ (S.card.log2+1)^8 * (Rel.interedges G.Adj S S).card →
    Nonempty (Data G S A) := by
  classical
  obtain ⟨N,A,_,h⟩ := EGCore.extract_shell.{u} 8 8 256 (by decide) (by decide) (by decide)
  refine ⟨max N 16,A,?_⟩
  intro V G S hs hm
  let n := S.card
  let k := (n.log2+1)^8
  have hn : 16 ≤ n := le_trans (le_max_right ..) hs
  have hnpos : 0 < S.card := by change 0 < n; omega
  have hkpos : 0 < k := by positivity
  obtain ⟨H,hHS,hh,hd⟩ := EGCluster.exists_dense_core G S (Finset.card_pos.mp hnpos) k hkpos hm
  obtain ⟨B,L,j,hB,hshell,hj,hL,hl2,hroom,hout⟩ :=
    h G S H (le_trans (le_max_left ..) hs) hHS hh
  have hkL : 1024 ≤ L := by
    have hu : 4 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
    change (n.log2+1)^8 ≤ L at hL
    calc 1024 ≤ 5^8 := by decide
         _ ≤ (n.log2+1)^8 := Nat.pow_le_pow_left (by omega) _
         _ ≤ L := hL
  obtain ⟨backup⟩ := backed_of_shells (Nat.div_pos ((Nat.le_self_pow (by decide : (256:ℕ)≠0) L).trans hroom) (by omega)) hshell
  exact ⟨⟨H,B,L,j,backup,hB,hh,hd,hj,hL,hkL,hroom,hout⟩⟩

end EGHost
