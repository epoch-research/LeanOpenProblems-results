import Submission.CappedPaths

/-! Multiplicity of nonrobust windows and scarcity of robust windows.
All caps here count *distinct words*, not their occurrences in longer paths. -/

namespace E571.CappedProof
open Finset Function SimpleGraph
noncomputable section

variable {V : Type}

lemma cap_subset {j M : ℕ} {S T : Finset (Word V j)} (h : T ⊆ S) (hc : Cap S M) : Cap T M := by
  classical
  exact fun xy ↦ (card_le_card (filter_subset_filter _ h)).trans (hc xy)

lemma window_subset {j m M : ℕ} {S T : Finset (Word V j)} (h : T ⊆ S)
    (hc : WindowCap S m M) : WindowCap T m M := by
  classical
  exact fun a l hal hl hlm ↦ cap_subset (image_mono _ h) (hc a l hal hl hlm)

open Classical in
/-- A shorter window of a window is already counted at a single position in
the original family. This also works for any subfamily of the windows. -/
lemma window_inherit {N a j m M : ℕ} {S : Finset (Word V N)} (hc : WindowCap S m M)
    (h : a+j ≤ N) {W : Finset (Word V j)} (hw : W ⊆ S.image (fun f ↦ segment f a j h)) :
    WindowCap W m M := by
  classical
  intro b l hbl hl hlm
  apply cap_subset _ (hc (a+b) l (by omega) hl hlm)
  intro z hz
  obtain ⟨w,hwin,rfl⟩ := mem_image.mp hz
  obtain ⟨f,hf,rfl⟩ := mem_image.mp (hw hwin)
  refine mem_image.mpr ⟨f,hf,?_⟩
  funext u
  exact congrArg f (Fin.ext (Nat.add_assoc ..))

lemma edge_caps {n : ℕ} (S : Finset (Word V n)) : WindowCap S 1 1 := by
  classical
  intro a l h hl hl'
  obtain rfl : l = 1 := by omega
  intro xy
  apply card_le_one.mpr
  intro p hp q hq
  have he := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  funext i
  fin_cases i
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

open Classical in
/-- After an interior hit and its position are specified, there are at most
`M²` words at the prescribed ends: record the prefix and suffix. -/
private lemma pin_count {j M : ℕ} (S : Finset (Word V j)) (hc : WindowCap S (j-1) M)
    (x y z : V) (i : Fin (j+1)) (hi₁ : 0 < i.val) (hi₂ : i.val < j) :
    (S.filter (fun f ↦ endpoints f = (x,y) ∧ f i = z)).card ≤ M*M := by
  classical
  let a := i.val
  let b := j-a
  have ha : 0 < a ∧ a ≤ j-1 := by dsimp [a]; omega
  have hb : 0 < b ∧ b ≤ j-1 := by dsimp [b,a]; omega
  have hab : a+b = j := by dsimp [b,a]; omega
  let pre (f : Word V j) := segment f 0 a (by omega)
  let post (f : Word V j) := segment f a b hab.le
  have hpre (f : Word V j) : endpoints (pre f) = (f 0, f i) := by
    apply Prod.ext <;> apply congrArg f <;> apply Fin.ext <;> simp [a]
  have hpost (f : Word V j) : endpoints (post f) = (f i, f (Fin.last j)) := by
    apply Prod.ext <;> apply congrArg f <;> apply Fin.ext <;> simp [hab, a]
  let U := (S.image pre).filter fun p ↦ endpoints p = (x,z)
  let W := (S.image post).filter fun p ↦ endpoints p = (z,y)
  have hu : U.card ≤ M := hc 0 a (by omega) ha.1 ha.2 _
  have hw : W.card ≤ M := hc a b hab.le hb.1 hb.2 _
  calc
    _ ≤ (U ×ˢ W).card := by
      apply card_le_card_of_injOn (fun p ↦ (pre p,post p))
      · intro f hf
        obtain ⟨hf,hxy,hz⟩ := mem_filter.mp hf
        have hx : f 0 = x := congrArg Prod.fst hxy
        have hy : f (Fin.last j) = y := congrArg Prod.snd hxy
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hf, by rw [hpre,hx,hz]⟩,
          mem_filter.mpr ⟨mem_image_of_mem _ hf, by rw [hpost,hz,hy]⟩⟩
      · intro f _ g _ he
        funext u
        have := u.isLt
        by_cases ha' : u.val ≤ a
        · exact segment_agree (a := 0) (l := a) (h := by omega) (congrArg Prod.fst he) u (by omega) (by omega)
        · exact segment_agree (a := a) (l := b) (h := hab.le) (congrArg Prod.snd he) u (by omega) (by omega)
    _ = _ := card_product U W
    _ ≤ _ := Nat.mul_le_mul hu hw

variable [Fintype V]

def richEnded (G : SimpleGraph V) (L : ℕ) {j : ℕ} (w : Word V j) :=
  Robust G j L (endpoints w).1 (endpoints w).2

/-- Negating `Robust` supplies a deletion set for which even the family of
*all* avoiding paths is small. The remaining words each have an interior hit. -/
lemma nonrich_cap {G : SimpleGraph V} {j M L : ℕ} (S : Finset (Word V j))
    (hp : ∀ f ∈ S, IsPath G f) (hc : WindowCap S (j-1) M)
    (hn : ∀ f ∈ S, ¬richEnded G L f) : Cap S (L + j*L*(M*M)) := by
  classical
  intro ⟨x,y⟩
  let F := S.filter (fun f ↦ endpoints f = (x,y))
  change F.card ≤ _
  by_cases hF : F.Nonempty
  · obtain ⟨f,hf⟩ := hF
    obtain ⟨hf,he⟩ := mem_filter.mp hf
    have hnon := hn f hf
    simp only [richEnded,he,Robust,not_forall,not_le] at hnon
    obtain ⟨Z,hZ,hs⟩ := hnon
    let A := (paths G j).filter (fun w ↦ endpoints w = (x,y) ∧ Avoids w Z)
    let I := univ.filter (fun i : Fin (j+1) ↦ 0 < i.val ∧ i.val < j)
    let pin (t : Fin (j+1) × V) := S.filter (fun w ↦ endpoints w = (x,y) ∧ w t.1 = t.2)
    have hi : I.card ≤ j := calc
      _ ≤ (range j).card := card_le_card_of_injOn Fin.val
        (fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2.2) Fin.val_injective.injOn
      _ = _ := card_range _
    have cover : F ⊆ A ∪ (I ×ˢ Z).biUnion pin := by
      intro w hw
      obtain ⟨hw,hxy⟩ := mem_filter.mp hw
      by_cases ha : Avoids w Z
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_paths.mpr (hp _ hw),hxy,ha⟩)
      · simp only [Avoids,not_forall,not_not] at ha
        obtain ⟨i,hi₀,hij,hit⟩ := ha
        have := i.isLt
        have hiI : i ∈ I := mem_filter.mpr ⟨mem_univ _, by omega⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨(i,w i),mem_product.mpr ⟨hiI,hit⟩,
          mem_filter.mpr ⟨hw,hxy,rfl⟩⟩)
    have bound (t) (ht : t ∈ I ×ˢ Z) : (pin t).card ≤ M*M := by
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp (mem_product.mp ht).1).2
      exact pin_count S hc x y t.2 t.1 h₁ h₂
    have hh : ((I ×ˢ Z).biUnion pin).card ≤ j*L*(M*M) := calc
      _ ≤ ∑ t ∈ I ×ˢ Z, (pin t).card := card_biUnion_le
      _ ≤ (I ×ˢ Z).card * (M*M) := sum_le_card_nsmul _ _ _ bound
      _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hi hZ)
    exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add hs.le hh))
  · simp [not_nonempty_iff_eq_empty.mp hF]

/-- Choose the routing part size before invoking the threshold-independent
rectangle estimate. Only after its coefficient is known do we choose `L`.
Partitioning rich words by their second vertex gives the scaled budget. -/
lemma rich_budget (routing : RoutingStatement) (rect : RectangleStatement) (P : Pattern)
    (k j M B : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k+1) (hM : 0 < M) (hB : 0 < B) :
    ∃ L T : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
      (∀ _ : V, T ≤ D) → (∀ v, G.degree v ≤ D) → ¬Cabled P k G →
      ∀ (W : Finset (Word V j)), (∀ w ∈ W, IsPath G w) → WindowCap W (j-1) M →
      (∀ w ∈ W, richEnded G L w) → B*W.card ≤ Fintype.card V * D^j := by
  classical
  obtain ⟨p,hp,router⟩ := routing P k j hj hjk
  obtain ⟨A,T,rectangle⟩ := rect j M B p hj hB hM hp
  obtain ⟨L,_,route⟩ := router A
  refine ⟨L,T,?_⟩
  intro V _ G _ D hT hD hno W hpath hcap hr
  let anchor (f : Word V j) := f ⟨1, by omega⟩
  let F (v : V) := W.filter (fun f ↦ anchor f = v)
  have bound (v : V) : B*(F v).card ≤ D^j := by
    by_contra! hbig
    obtain ⟨X,Y,hX,hpX,hpY,hfar,hxy⟩ := rectangle G D v (F v) (hT v) hD
      (fun f hf ↦ ⟨hpath f (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩)
      (window_subset (filter_subset ..) hcap) hbig.le
    apply hno (route G D v X Y hD hX hpX hpY hfar ?_)
    intro x hx y hy
    obtain ⟨f,hf,he⟩ := hxy x hx y hy
    simpa only [richEnded,he] using hr f (mem_filter.mp hf).1
  calc
    B*W.card = B*∑ v : V, (F v).card := congrArg (B*·)
      (card_eq_sum_card_fiberwise (f := anchor) (fun _ _ ↦ mem_univ _))
    _ = ∑ v : V, B*(F v).card := mul_sum ..
    _ ≤ _ := sum_le_card_nsmul _ _ _ (fun v _ ↦ bound v)

end
end E571.CappedProof
