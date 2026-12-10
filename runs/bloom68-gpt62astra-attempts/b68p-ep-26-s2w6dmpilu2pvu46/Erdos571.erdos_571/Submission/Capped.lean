import Submission.CappedWindows

/-! Iterative filtration of full `(k+3)`-paths. At each length the forbidden
windows are the robust-ended ones, charged separately at each position. -/

namespace E571
open Finset SimpleGraph
noncomputable section
namespace CappedProof

/-- Remove the union of the bad-position families. A position costs at most
`n*D^N` in the count scaled by `B`: each distinct rich window costs at most
`D^(N-j)` extensions. Shorter caps are inherited under deletion. -/
private lemma prune_length {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N j D M L B : ℕ} (hj : j ≤ N) (hD : ∀ v, G.degree v ≤ D)
    (S : Finset (Word V N)) (hp : ∀ f ∈ S, IsPath G f) (hc : WindowCap S (j-1) M)
    (budget : ∀ W : Finset (Word V j), (∀ w ∈ W, IsPath G w) → WindowCap W (j-1) M →
      (∀ w ∈ W, richEnded G L w) → B*W.card ≤ Fintype.card V * D^j) :
    ∃ Q ⊆ S, WindowCap Q j (M + (L + j*L*(M*M))) ∧
      B*(S.card-Q.card) ≤ (N+1)*(Fintype.card V * D^N) := by
  classical
  let Pos := Fin (N-j+1)
  have fits (u : Pos) : u.val+j ≤ N := by have := u.isLt; omega
  let win (u : Pos) (f : Word V N) := segment f u.val j (fits u)
  let bad (u : Pos) := S.filter (fun f ↦ richEnded G L (win u f))
  have path (u : Pos) (w) (hw : w ∈ S.image (win u)) : IsPath G w := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hw
    exact segment_path (hp _ hf) ..
  have cost (u : Pos) : B*(bad u).card ≤ Fintype.card V * D^N := by
    let W := (bad u).image (win u)
    have hw : W ⊆ S.image (win u) := image_mono _ (filter_subset ..)
    have hr : B*W.card ≤ Fintype.card V * D^j := by
      apply budget W (fun w h ↦ path u w (hw h)) (window_inherit hc (fits u) hw)
      intro w h
      obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hf).2
    calc
      _ ≤ B*(W.card * D^(N-j)) := Nat.mul_le_mul_left B
        (count_by_windows G hD (fits u) (bad u) (fun f hf ↦ hp f (mem_filter.mp hf).1))
      _ = (B*W.card) * D^(N-j) := (Nat.mul_assoc ..).symm
      _ ≤ (Fintype.card V * D^j) * D^(N-j) := Nat.mul_le_mul_right _ hr
      _ = _ := by rw [Nat.mul_assoc, ← pow_add, show j+(N-j) = N by omega]
  let Bad := univ.biUnion bad
  let Q := S \ Bad
  have hQ : Q ⊆ S := sdiff_subset
  refine ⟨Q,hQ,?_,?_⟩
  · intro a l hal hl hlj
    by_cases hshort : l ≤ j-1
    · exact fun xy ↦ (window_subset hQ hc a l hal hl hshort xy).trans (Nat.le_add_right ..)
    · have heql : l = j := by omega
      subst l
      let u : Pos := ⟨a, by omega⟩
      let W := Q.image (win u)
      have hw : W ⊆ S.image (win u) := image_mono _ hQ
      have hnew : Cap W (L + j*L*(M*M)) := by
        apply nonrich_cap W (fun w h ↦ path u w (hw h)) (window_inherit hc (fits u) hw)
        intro w h hr
        obtain ⟨f,hf,rfl⟩ := mem_image.mp h
        exact (mem_sdiff.mp hf).2 (mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨hQ hf,hr⟩⟩)
      exact fun xy ↦ (hnew xy).trans (Nat.le_add_left ..)
  · have hdiff : S.card - Q.card ≤ Bad.card := by
      have : S.card ≤ Q.card + Bad.card := card_le_card_sdiff_add_card
      omega
    calc
      _ ≤ B*Bad.card := Nat.mul_le_mul_left B hdiff
      _ ≤ B*∑ u : Pos, (bad u).card := Nat.mul_le_mul_left B card_biUnion_le
      _ = ∑ u : Pos, B*(bad u).card := mul_sum ..
      _ ≤ Fintype.card Pos * (Fintype.card V * D^N) := sum_le_card_nsmul _ _ _ (fun u _ ↦ cost u)
      _ ≤ _ := Nat.mul_le_mul_right _ (by simp only [Pos,Fintype.card_fin]; omega)

/-- Induction invariant, with a positive cap for the next rectangle estimate. -/
private def Stage (P : Pattern) (k K m : ℕ) : Prop :=
  ∃ M T A : ℕ, 0 < M ∧ 0 < A ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), T ≤ d →
      (∀ w, d ≤ G.degree w ∧ G.degree w ≤ K*d) → ¬Cabled P k G →
      ∃ S : Finset (Word V (k+3)), (∀ f ∈ S, IsPath G f) ∧
        WindowCap S m M ∧ Fintype.card V*d^(k+3) ≤ A*S.card

private lemma initial (P : Pattern) (k K : ℕ) : Stage P k K 1 := by
  let N := k+3
  refine ⟨1,2*N,2^N,by decide,by positivity,?_⟩
  intro V _ G _ d hd hdeg _
  refine ⟨paths G N,fun _ hf ↦ mem_paths.mp hf,edge_caps _,?_⟩
  have hfac : d ≤ 2*(d-N) := by omega
  calc
    Fintype.card V * d^N ≤ Fintype.card V * (2*(d-N))^N :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfac N)
    _ = 2^N * (Fintype.card V * (d-N)^N) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (greedy_count G (fun v ↦ (hdeg v).1) N)

/-- Set `B` relative to the *previous* density bound, so that losing all the
bad positions together costs at most half the current records. -/
private lemma advance (routing : RoutingStatement) (rect : RectangleStatement) (P : Pattern)
    (k K j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k+1) (prev : Stage P k K (j-1)) : Stage P k K j := by
  obtain ⟨M,T,C,hM,hC,old⟩ := prev
  let N := k+3
  let H := (N+1)*K^N + 1
  let B := H*(2*C)
  have hH : 0 < H := Nat.zero_lt_succ _
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨L,R,small⟩ := rich_budget routing rect P k j M B hj hjk hM hB
  refine ⟨M + (L + j*L*(M*M)),max T R,C*2,by positivity,by positivity,?_⟩
  intro V _ G _ d hT hd hno
  let D := K*d
  have hD (v : V) : G.degree v ≤ D := (hd v).2
  have hR (v : V) : R ≤ D := ((le_max_right T R).trans hT).trans ((hd v).1.trans (hD v))
  obtain ⟨S,hpath,hcap,hsize⟩ := old G d ((le_max_left T R).trans hT) hd hno
  obtain ⟨Q,hQS,hcq,hlost⟩ := prune_length G (show j ≤ k+3 by omega) hD S hpath hcap (small G D hR hD hno)
  have hcost : H*((2*C)*(S.card-Q.card)) ≤ H*(Fintype.card V*d^N) := calc
    _ = B*(S.card-Q.card) := (Nat.mul_assoc ..).symm
    _ ≤ (N+1)*(Fintype.card V * D^N) := hlost
    _ = ((N+1)*K^N)*(Fintype.card V*d^N) := by dsimp only [D]; rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hhalf : C*(2*(S.card-Q.card)) ≤ C*S.card := calc
    _ = (2*C)*(S.card-Q.card) := by ac_rfl
    _ ≤ _ := (Nat.le_of_mul_le_mul_left hcost hH).trans hsize
  have hkeep : S.card ≤ 2*Q.card := by
    have := Nat.le_of_mul_le_mul_left hhalf hC
    omega
  exact ⟨Q,fun f hf ↦ hpath f (hQS hf),hcq,
    hsize.trans ((Nat.mul_le_mul_left C hkeep).trans_eq (Nat.mul_assoc ..).symm)⟩

end CappedProof

open CappedProof in
/-- In a cable-free almost regular graph, a fixed fraction of full paths
survive with uniformly bounded multiplicities at all required windows. -/
theorem cappedOfRich : RoutingStatement → RectangleStatement → CappedStatement := by
  intro routing rect P k K
  have stages (i : ℕ) (hi : i ≤ k) : Stage P k K (i+1) := by
    induction i with
    | zero => exact initial P k K
    | succ i ih =>
      apply advance routing rect P k K (i+2) (by omega) (by omega)
      exact ih (by omega)
  obtain ⟨M,T,A,_,hA,build⟩ := stages k le_rfl
  exact ⟨M,T,A,hA,build⟩

end
end E571
