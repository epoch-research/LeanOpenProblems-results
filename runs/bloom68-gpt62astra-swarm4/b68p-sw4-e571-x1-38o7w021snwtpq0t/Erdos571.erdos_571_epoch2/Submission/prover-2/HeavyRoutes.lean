import Submission.HubRoutes
import Submission.FanCenters
import Submission.FanSelect

/-! A large common rectangle of rich pairs supports every two-apex path lift.
We route each edge through an alternating chain of `j`-blocks and a terminal
arm of length `k % j`. When an even number of blocks is needed, a second fan
with arms of length zero provides all the initial branch vertices on the same side.
-/
namespace Erdos571.Lift
open SimpleGraph Finset Fintype

private theorem fan_exists (M D : Type) [Fintype M] [Fintype D]
    (i j N C : ℕ) (hij : i < j) (hj : 2 ≤ j) :
    ∃ L₀ d₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (δ L : ℕ) (Y F : Finset V) (x : V), L₀ ≤ L → d₀ ≤ δ →
      (∀ v, G.degree v ≤ δ) → F.card ≤ N → x ∉ F → δ^(j-1) ≤ C*Y.card →
      (∀ y ∈ Y, Rich G j L x y) → ∃ f : Fan G Y i M D, Disjoint f.support F := by
  classical
  obtain ⟨B, hb⟩ := select_fan M D i
  obtain ⟨L₀, d₀, ho⟩ := fan_centers (card M) i j N C B hij hj
  refine ⟨L₀, d₀, ?_⟩
  intro V _ G _ δ L Y F x hL hδ hg hF hx hy hr
  obtain ⟨z,hz,S,hs,hu⟩ := ho G δ L Y F x hL hδ hg hF hx hy hr
  exact hb G δ Y F z S hg hz hs hu

theorem heavy_routes {W E : Type} [Fintype W] [Fintype E] (l r : E → W) (side : W → Bool)
    (hl : ∀ e, side (l e) = false) (hr : ∀ e, side (r e) = true) (k j : ℕ)
    (hj : 2 ≤ j) (hjk : j ≤ k) : ∃ A : ℕ, ∀ C : ℕ, ∃ L d₀ : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ),
      d₀ ≤ δ → (∀ v, G.degree v ≤ δ) →
      ¬ Nonempty (Routes G l r side k) → BlockForbidden G j A C L δ := by
  classical
  let h := k/j
  let i := k%j
  have hh : 0 < h := Nat.div_pos hjk (by omega)
  have hi : i < j := Nat.mod_lt k (by omega)
  have hk : h*j+i = k := by simpa [h,i,Nat.mul_comm] using Nat.div_add_mod k j
  obtain ⟨T, hT⟩ := hubs_routes l r side hl hr h j i hh (by omega)
  let N := card W + 1
  refine ⟨max T (N+1), fun C => ?_⟩
  obtain ⟨Lt,dt,et⟩ := fan_exists W E i j N C hi hj
  obtain ⟨Lz,dz,ez⟩ := fan_exists W E 0 j 0 C (by omega) hj
  let L := max T (max Lt Lz)
  let d₀ := max (C*T+1) (max dt dz)
  refine ⟨L,d₀,?_⟩
  intro V _ G _ δ hδ hg hno hblock
  obtain ⟨u,X,Y,hX,hY,hsep,_,hsx,hrich⟩ := hblock
  have hpow : δ ≤ δ^(j-1) := Nat.le_self_pow (by omega) _
  have hTY : T ≤ Y.card := by
    by_contra! lt
    have hm := Nat.mul_le_mul_left C lt.le
    have : C*T + 1 ≤ δ := (le_max_left ..).trans hδ
    omega
  have hTX : T ≤ X.card := (le_max_left ..).trans hX
  have hNX : N < X.card := (le_max_right ..).trans hX
  have hd₁ : dt ≤ δ := by exact le_trans (le_trans (le_max_left ..) (le_max_right ..)) hδ
  have hd₂ : dz ≤ δ := by exact le_trans (le_trans (le_max_right ..) (le_max_right ..)) hδ
  have hLt : Lt ≤ L := le_trans (le_max_left ..) (le_max_right ..)
  have hLz : Lz ≤ L := le_trans (le_max_right ..) (le_max_right ..)
  have ahub : Nonempty (Hub G (if h % 2 = 1 then X else Y) W) := by
    by_cases hh' : h % 2 = 1
    · rw [if_pos hh']
      have hW : card W ≤ X.card := by dsimp [N] at hNX; omega
      obtain ⟨b,hb⟩ := Function.Embedding.exists_of_card_le_finset hW
      exact ⟨⟨u,b,fun w => hsx _ (hb ⟨w,rfl⟩),fun w => hb ⟨w,rfl⟩⟩⟩
    · rw [if_neg hh']
      obtain ⟨x, hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hNX)
      obtain ⟨g,_⟩ := ez G δ L Y ∅ x hLz hd₂ hg (by simp) (by simp) hY (hrich x hx)
      exact ⟨⟨g.z, g.b, g.spoke, g.zero rfl⟩⟩
  obtain ⟨a⟩ := ahub
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (a.support_card_le.trans_lt hNX)
  obtain ⟨f,hf⟩ := et G δ L Y a.support x hLt hd₁ hg a.support_card_le hn hY (hrich x hx)
  apply hno
  rw [← hk]
  exact hT G X Y L a f hf.symm (le_max_left ..) hTX hTY hsep hrich

end Erdos571.Lift
