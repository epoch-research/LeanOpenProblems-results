import Submission.Interfaces

/-! Counts of simple words, from below by greedy extension and from above
by exposing the two outside pieces of a word with a specified window. -/

namespace E571.CappedProof
open Finset Function SimpleGraph
noncomputable section

variable {V : Type}

lemma mem_paths [Fintype V] {G : SimpleGraph V} {n : ℕ} {f : Word V n} :
    f ∈ paths G n ↔ IsPath G f := by classical simp [paths]

lemma segment_path {G : SimpleGraph V} {n : ℕ} {f : Word V n} (hf : IsPath G f)
    (a j : ℕ) (h : a+j ≤ n) : IsPath G (segment f a j h) := by
  constructor
  · intro i b he
    have he' := congrArg Fin.val (hf.1 he)
    exact Fin.ext (by simpa [segment] using he')
  · intro i
    exact hf.2 (⟨a+i.val, by have := i.isLt; omega⟩ : Fin n)

/-- Equal windows give equality at every covered coordinate. -/
lemma segment_agree {n a l : ℕ} {h : a+l ≤ n} {f g : Word V n}
    (he : segment f a l h = segment g a l h) (i : Fin (n+1))
    (h₁ : a ≤ i.val) (h₂ : i.val ≤ a+l) : f i = g i := by
  let u : Fin (l+1) := ⟨i.val-a, by omega⟩
  let v : Fin (n+1) := ⟨a+u.val, by have := u.isLt; omega⟩
  have hv : v = i := Fin.ext (by dsimp [v,u]; omega)
  exact hv ▸ (show f v = g v from congrFun he u)

section Counting
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At a greedy extension step, forbid all the coordinates of the existing
word. Distinct choices of a word and of its new first vertex stay distinct. -/
private lemma grow {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (i : ℕ) :
    (paths G i).card * (d-(i+1)) ≤ (paths G (i+1)).card := by
  classical
  let fresh (f : Word V i) := G.neighborFinset (f 0) \ univ.image f
  have enough (f : Word V i) : d-(i+1) ≤ (fresh f).card := by
    apply le_trans _ (le_card_sdiff ..)
    exact tsub_le_tsub (hd (f 0)) (by simpa using (card_image_le (f := f) (s := univ)))
  let prepend (q : Σ _ : Word V i, V) : Word V (i+1) := Fin.cons q.2 q.1
  calc
    _ = ∑ _ ∈ paths G i, (d-(i+1)) := by simp
    _ ≤ ∑ f ∈ paths G i, (fresh f).card := sum_le_sum fun f _ ↦ enough f
    _ = ((paths G i).sigma fresh).card := (card_sigma ..).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn prepend
      · rintro ⟨f,x⟩ h
        obtain ⟨hf,hx⟩ := mem_sigma.mp h
        obtain ⟨hadj,hnew⟩ := mem_sdiff.mp hx
        have hp := mem_paths.mp hf
        apply mem_paths.mpr
        constructor
        · apply Fin.cons_injective_of_injective _ hp.1
          rintro ⟨u,hu⟩
          exact hnew (mem_image.mpr ⟨u,mem_univ _,hu⟩)
        · intro u
          cases u using Fin.cases with
          | zero => exact (G.mem_neighborFinset ..).mp hadj |>.symm
          | succ u => exact hp.2 u
      · rintro ⟨f,x⟩ _ ⟨g,y⟩ _ h
        obtain ⟨rfl,rfl⟩ := Fin.cons_inj.mp h
        rfl

lemma greedy_count {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (N : ℕ) :
    Fintype.card V * (d-N)^N ≤ (paths G N).card := by
  have aux (i : ℕ) (hi : i ≤ N) : Fintype.card V * (d-N)^i ≤ (paths G i).card := by
    induction i with
    | zero =>
      simp only [pow_zero, mul_one]
      classical
      rw [← card_univ]
      apply card_le_card_of_injOn (fun x : V ↦ (fun _ ↦ x : Word V 0))
      · intro x _
        exact mem_paths.mpr ⟨fun a b _ ↦ (Fin.fin_one_eq_zero a).trans (Fin.fin_one_eq_zero b).symm, Fin.elim0⟩
      · intro x _ y _ h
        exact congrFun h 0
    | succ i ih =>
      rw [pow_succ, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul (ih (by omega)) (Nat.sub_le_sub_left hi d)).trans (grow G hd i)
  exact aux N le_rfl

/-- At most `D^i` paths of length `i` have any specified first vertex. -/
private lemma from_count {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (i : ℕ) (x : V)
    (S : Finset (Word V i)) (hs : ∀ f ∈ S, IsPath G f ∧ f 0 = x) : S.card ≤ D^i := by
  classical
  induction i generalizing x with
  | zero =>
    apply le_trans (card_le_card (t := {fun _ ↦ x}) _) (by simp)
    intro f hf
    apply mem_singleton.mpr
    funext u
    rw [Fin.fin_one_eq_zero u]
    exact (hs _ hf).2
  | succ i ih =>
    let tail (f : Word V (i+1)) : Word V i := fun u ↦ f u.succ
    let U := S.image tail
    have hu (g) (hg : g ∈ U) : IsPath G g ∧ g 0 ∈ G.neighborFinset x := by
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
      obtain ⟨hp,hx⟩ := hs f hf
      refine ⟨⟨hp.1.comp (Fin.succ_injective _), fun u ↦ hp.2 u.succ⟩, ?_⟩
      apply (G.mem_neighborFinset ..).mpr
      simpa only [tail, Fin.castSucc_zero, hx] using hp.2 (0 : Fin (i+1))
    calc
      S.card = U.card := Eq.symm <| card_image_of_injOn (by
        intro f hf g hg h
        funext u
        exact Fin.cases ((hs _ hf).2.trans (hs _ hg).2.symm) (congrFun h) u)
      _ = ∑ y ∈ G.neighborFinset x, (U.filter (fun g ↦ g 0 = y)).card :=
        card_eq_sum_card_fiberwise fun g hg ↦ (hu g hg).2
      _ ≤ (G.neighborFinset x).card * D^i := sum_le_card_nsmul _ _ _ (fun y _ ↦
        ih y _ (fun g hg ↦ ⟨(hu _ (mem_filter.mp hg).1).1,(mem_filter.mp hg).2⟩))
      _ ≤ D * D^i := Nat.mul_le_mul_right _ (hD x)
      _ = _ := (pow_succ' ..).symm

/-- Same estimate with the last vertex fixed, by reversal. -/
private lemma to_count {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (i : ℕ) (x : V)
    (S : Finset (Word V i)) (hs : ∀ f ∈ S, IsPath G f ∧ f (Fin.last i) = x) : S.card ≤ D^i := by
  classical
  let rev (f : Word V i) := f ∘ Fin.rev
  have hinj : Injective rev := fun _ _ h ↦ Fin.rev_surjective.injective_comp_right h
  rw [← card_image_of_injective S hinj]
  apply from_count G hD i x
  intro g hg
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
  obtain ⟨hp,hx⟩ := hs f hf
  refine ⟨⟨hp.1.comp Fin.rev_injective, fun u ↦ ?_⟩, by simpa [rev] using hx⟩
  simpa only [rev, comp_apply, Fin.rev_castSucc, Fin.rev_succ] using (hp.2 u.rev).symm

/-- In a fiber of the window map, the remaining prefix and suffix determine
all the coordinates. Their outside endpoints have no restrictions. -/
private lemma extension_fiber {D N a j : ℕ} (hD : ∀ v, G.degree v ≤ D) (h : a+j ≤ N)
    (S : Finset (Word V N)) (hp : ∀ f ∈ S, IsPath G f) (w : Word V j)
    (hw : ∀ f ∈ S, segment f a j h = w) : S.card ≤ D^(N-j) := by
  classical
  let b := N-(a+j)
  have hab : a+j+b = N := by dsimp [b]; omega
  let pre (f : Word V N) := segment f 0 a (by omega)
  let post (f : Word V N) := segment f (a+j) b hab.le
  let U := S.image pre
  let W := S.image post
  have hu : U.card ≤ D^a := by
    apply to_count G hD a (w 0)
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    refine ⟨segment_path (hp f hf) .., ?_⟩
    simpa [pre, segment] using congrFun (hw f hf) 0
  have hW : W.card ≤ D^b := by
    apply from_count G hD b (w (Fin.last j))
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    refine ⟨segment_path (hp f hf) .., ?_⟩
    simpa [post, segment] using congrFun (hw f hf) (Fin.last j)
  calc
    S.card ≤ (U ×ˢ W).card := by
      apply card_le_card_of_injOn (fun f ↦ (pre f,post f))
      · exact fun f hf ↦ mem_product.mpr ⟨mem_image_of_mem _ hf, mem_image_of_mem _ hf⟩
      · intro f hf g hg he
        funext u
        have := u.isLt
        by_cases h₁ : u.val ≤ a
        · exact segment_agree (a := 0) (l := a) (h := by omega) (congrArg Prod.fst he) u (by omega) (by omega)
        by_cases h₂ : u.val ≤ a+j
        · exact segment_agree ((hw f hf).trans (hw g hg).symm) u (by omega) h₂
        · exact segment_agree (a := a+j) (l := b) (h := hab.le) (congrArg Prod.snd he) u (by omega) (by omega)
    _ = _ := card_product U W
    _ ≤ D^a * D^b := Nat.mul_le_mul hu hW
    _ = _ := by rw [← pow_add, show a+b = N-j by omega]

open Classical in
lemma count_by_windows {D N a j : ℕ} (hD : ∀ v, G.degree v ≤ D) (h : a+j ≤ N)
    (S : Finset (Word V N)) (hp : ∀ f ∈ S, IsPath G f) :
    S.card ≤ (S.image (fun f ↦ segment f a j h)).card * D^(N-j) := by
  classical
  let win (f : Word V N) := segment f a j h
  calc
    S.card = ∑ w ∈ S.image win, (S.filter (fun f ↦ win f = w)).card := card_eq_sum_card_image ..
    _ ≤ _ := sum_le_card_nsmul _ _ _ fun w _ ↦ extension_fiber G hD h _
      (fun f hf ↦ hp _ (mem_filter.mp hf).1) w (fun _ hf ↦ (mem_filter.mp hf).2)

end Counting
end
end E571.CappedProof
