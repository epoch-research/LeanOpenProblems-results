import Submission.StageSix
import Submission.JacobiHost
import Submission.SpareMask
import Submission.RowFinal

/-! Assemble the cone graph, the spare masks and the Ramsey obstruction. -/
namespace Erdos595
open SimpleGraph
universe u

private def Safe {V : Type u} (G : SimpleGraph V) (d : V → V → ℕ) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → d a b = d a c → d a c = d b c → False

private theorem safe_of_cover {V : Type u} (G : SimpleGraph V)
    (h : ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) : ∃ d, Safe G d := by
  classical
  obtain ⟨H,hH,rfl⟩ := h
  let d (v w : V) := if he : ∃ i, (H i).Adj v w then he.choose else 0
  have hd (v w : V) (he : (⨆ i, H i).Adj v w) : (H (d v w)).Adj v w := by
    have hq := iSup_adj.mp he
    simpa [d,dif_pos hq] using hq.choose_spec
  refine ⟨d,fun a b c hab hac hbc e₁ e₂ => ?_⟩
  apply hH (d a b) {a,b,c}
  apply is3Clique_triple_iff.mpr
  exact ⟨hd a b hab,e₁ ▸ hd a c hac,(e₁.trans e₂) ▸ hd b c hbc⟩

theorem monster_exists : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬(∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) := by
  classical
  obtain ⟨θ,ι,hfork⟩ := RowFinal.exists_rowFork.{u}
  let J := θ.ToType
  let I := ι.ToType
  obtain ⟨i₀,_,_,x₀,_,_,_⟩ := hfork (fun _ _ _ _ => 0)
  let _ : Inhabited I := ⟨i₀⟩
  obtain ⟨K,hK,hm⟩ := Mask.exists_alphabet I (Six.Label J I)
  let _ : Inhabited K := Classical.inhabited_of_nonempty hK
  obtain ⟨H⟩ := Jacobi.host J (Six.Mask I K) (Six.Slot J I K)
  have hnV : Nonempty H.V := by
    obtain ⟨f,_⟩ := H.cones (fun _ _ => 0) x₀ (fun _ => ∅) (by simp) (by simp)
    exact ⟨f default⟩
  let _ : Inhabited H.V := Classical.inhabited_of_nonempty hnV
  have hunsafe (d : H.V → H.V → ℕ) : ¬Safe H.G d := by
    intro hd
    have hc : Six.Cones H.G H.level d I K := by
      refine ⟨fun a b h e => H.noSame a b e h,?_⟩
      intro z S hlt htf
      obtain ⟨f,hf,ha,hr⟩ := H.cones d z S hlt (fun m a b c aq bq cq => htf m a aq b bq c cq)
      exact ⟨fun m t => f (m,t),fun m t => hf (m,t),fun {_ _ _ _} e => congrArg Prod.snd (f.injective e),
        ha,fun u t a hl => hr u t default a hl⟩
    obtain ⟨D,hD⟩ := Six.avoidingRowFork hc hm hd
    obtain ⟨i,j,k,x,y,z,hij,hjk,hxy,hyz,he₁,he₂⟩ := hfork D
    exact hD i j k x y z hij hjk hxy hyz he₁ he₂
  have hinf : Infinite H.V := by
    apply not_finite_iff_infinite.mp
    intro hfin
    obtain ⟨f,hf⟩ := exists_injective_nat H.V
    exact hunsafe (fun _ b => f b) (fun _ _ _ _ _ hbc he _ => hbc.ne (hf he))
  exact ⟨H.V, hinf, H.G, H.free4, fun cover => (safe_of_cover H.G cover).elim hunsafe⟩
end Erdos595
