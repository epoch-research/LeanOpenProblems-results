import Submission.Stage14
import Submission.ConeHost
import Submission.Masks
import Submission.RowFinal

/-! # A K₄-free graph without a countable cover by triangle-free graphs -/
namespace Erdos595
open SimpleGraph Fusion14
universe u

theorem witness : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
    ¬ (∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) := by
  classical
  obtain ⟨θ,ι,hRam⟩ := RowFinal.exists_rowFork.{u}
  let J := θ.ToType
  let I := ι.ToType
  obtain ⟨K,hK,hm⟩ := Mask.exists_alphabet I (Reports I J)
  let _ : Inhabited K := Classical.inhabited_of_nonempty hK
  let D := Batch I J K
  let A := ConeConstruction.make J (ULift.{u} Unit) (ℕ × D)
  obtain ⟨_, _, _, j₀, _⟩ := hRam (fun _ _ _ _ => 0)
  obtain ⟨emb,_,_⟩ := A.cone (fun _ _ => 0) j₀ ⟨()⟩ ∅ (by simp) (by simp)
  let toV (n : ℕ) := emb (n,Batch.apex)
  have hInf : Infinite A.V := Infinite.of_injective toV (fun i j hij => congrArg Prod.fst (emb.injective hij))
  let _ : Inhabited A.V := ⟨toV 0⟩
  refine ⟨A.V, hInf, A.G, A.free4, ?_⟩
  rintro ⟨H,h3,hsup⟩
  let col (a b : A.V) : ℕ := if h : ∃ n, (H n).Adj a b then h.choose else 0
  have he (a b : A.V) (h : A.G.Adj a b) : (H (col a b)).Adj a b := by
    rw [hsup] at h
    have h' := iSup_adj.mp h
    simpa only [col, dif_pos h'] using h'.choose_spec
  have hav (a b c : A.V) (hab : A.G.Adj a b) (hac : A.G.Adj a c) (hbc : A.G.Adj b c)
      (q₁ : col a b=col a c) (q₂ : col a b=col b c) : False := by
    exact h3 (col a b) _ (is3Clique_triple_iff.mpr ⟨he a b hab,q₁ ▸ he a c hac,q₂ ▸ he b c hbc⟩)
  have hr : Realize A.G A.lvl col D := by
    intro z S hs ht
    obtain ⟨f,fl,_,fa,fc⟩ := A.cone col z ⟨()⟩ S hs ht
    let g : D ↪ (ℕ × D) := ⟨fun b => (0,b), fun _ _ h => congrArg Prod.snd h⟩
    exact ⟨g.trans f,fun b => fl _, fun b v hv => fa _ _ hv, fun v hv b b' => fc _ _ _ hv⟩
  obtain ⟨M,hM⟩ := exists_matrices hm hr (fun _ _ h => A.same h) hav
  let mat (a b : I) := if h : a<b then M ⟨(a,b),h⟩ else fun _ _ => 0
  obtain ⟨i,j,k,x,y,z,hij,hjk,hxy,hyz,he₁,he₂⟩ := hRam mat
  have hij' : i < j := hij
  have hjk' : j < k := hjk
  simp only [mat, dif_pos hij', dif_pos hjk'] at he₁ he₂
  exact hM ⟨(i,j),hij⟩ ⟨(j,k),hjk⟩ rfl _ _ _ hxy hyz he₁ (he₁.trans he₂)
end Erdos595
