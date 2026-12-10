import Submission.HeavyBase713
import Submission.HeavySkeleton713

/-! The rich-edge graph and the fresh-label extension of a skeleton copy.
All the bypasses, helpers and skeleton labels live in the same host type. -/
namespace HeavyTag713
open SimpleGraph Route713 NonFano Finset
open scoped Classical
namespace Core
variable {V : Type*}

/-- A matching of genuine three-edge bypasses, not counting the spine itself. -/
def Bypasses (G : SimpleGraph V) (M : ℕ) (x y : V) : Prop :=
  ∃ (u v : Fin M → V), Function.Injective (Sum.elim u v) ∧
    ∀ i, u i ≠ x ∧ u i ≠ y ∧ v i ≠ x ∧ v i ≠ y ∧ G.Adj x (u i) ∧ G.Adj (u i) (v i) ∧ G.Adj (v i) y

theorem Bypasses.symm {G : SimpleGraph V} {M : ℕ} {x y : V} (h : Bypasses G M x y) : Bypasses G M y x := by
  obtain ⟨u,v,hi,huv⟩ := h
  refine ⟨v,u,?_,fun i => ?_⟩
  · have he : Sum.elim v u = Sum.elim u v ∘ (Equiv.sumComm (Fin M) (Fin M)) := by funext z; cases z <;> rfl
    rw [he]; exact hi.comp (Equiv.sumComm _ _).injective
  · obtain ⟨ux,uy,vx,vy,h₁,h₂,h₃⟩ := huv i
    exact ⟨vy,vx,uy,ux,h₃.symm,h₂.symm,h₁.symm⟩

theorem Bypasses.mono {G K : SimpleGraph V} {M : ℕ} {x y : V} (h : Bypasses K M x y) (hle : K ≤ G) :
    Bypasses G M x y := by
  obtain ⟨u,v,hi,huv⟩ := h
  refine ⟨u,v,hi,fun i => ?_⟩
  obtain ⟨ux,uy,vx,vy,h₁,h₂,h₃⟩ := huv i
  exact ⟨ux,uy,vx,vy,hle h₁,hle h₂,hle h₃⟩

/-- Delete precisely these edges, with richness tested in the original graph. -/
def richGraph (G : SimpleGraph V) (M : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ Bypasses G M x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem bookFree_sdiff_rich (G : SimpleGraph V) (M : ℕ) : BookFree (G \ richGraph G M) M := by
  intro x y e h
  obtain ⟨hxy,hn⟩ := (sdiff_adj ..).mp e
  exact hn ⟨hxy,(show Bypasses (G \ richGraph G M) M x y from h).mono sdiff_le⟩

/-- Remove forbidden pages by charging each damaged page to one of its vertices.
The charge is injective *between* pages even if both ends of one page are hit. -/
private theorem avoid_indices {k h : ℕ} (u v : Fin (k+h) → V) (hi : Function.Injective (Sum.elim u v))
    (S : Finset V) (hs : S.card ≤ h) :
    ∃ e : Fin k ↪ Fin (k+h), ∀ i, u (e i) ∉ S ∧ v (e i) ∉ S := by
  classical
  let bad := univ.filter fun i => u i ∈ S ∨ v i ∈ S
  let hit (i : Fin (k+h)) : Fin (k+h) ⊕ Fin (k+h) := if u i ∈ S then .inl i else .inr i
  have recov (i : Fin (k+h)) : (Sum.elim id id) (hit i) = i := by by_cases hi : u i ∈ S <;> simp [hit,hi]
  have hi' : Function.Injective hit := fun a b e => (recov a).symm.trans ((congrArg (Sum.elim id id) e).trans (recov b))
  have hc : bad.card ≤ S.card := by
    apply card_le_card_of_injOn (Sum.elim u v ∘ hit) _ (hi.comp hi').injOn
    intro i hb
    obtain h' := (mem_filter.mp hb).2
    by_cases hu : u i ∈ S
    · simp [hit,hu]
    · simpa [hit,hu] using h'.resolve_left hu
  have hek : Fintype.card (Fin k) ≤ Fintype.card (↥(badᶜ : Finset (Fin (k+h)))) := by
    simp only [Fintype.card_coe,card_compl,Fintype.card_fin]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hek
  refine ⟨e.trans (Function.Embedding.subtype _),fun i => ?_⟩
  have ht := (e i).2
  simpa [bad] using ht

private abbrev Slot (k : ℕ) := Unit ⊕ (Fin k ⊕ Fin k)
private abbrev helper {k : ℕ} : Slot k := .inl ()
private abbrev pageU {k : ℕ} (i : Fin k) : Slot k := .inr (.inl i)
private abbrev pageV {k : ℕ} (i : Fin k) : Slot k := .inr (.inr i)

/-- Skeleton labels, plus a disjoint block of fresh slots at every mark. -/
private def splitLab (k : ℕ) : Lab k ≃ JLab ⊕ Mark × Slot k where
  toFun
    | .port p => .inl (.inr p)
    | .tag m .root => .inl (.inl m)
    | .tag m .helper => .inr (m,helper)
    | .tag m (.u i) => .inr (m,pageU i)
    | .tag m (.v i) => .inr (m,pageV i)
  invFun
    | .inl (.inl m) => .tag m .root
    | .inl (.inr p) => .port p
    | .inr (m,.inl ()) => .tag m .helper
    | .inr (m,.inr (.inl i)) => .tag m (.u i)
    | .inr (m,.inr (.inr i)) => .tag m (.v i)
  left_inv a := by cases a with
    | port => rfl
    | tag m z => cases z <;> rfl
  right_inv z := by
    rcases z with (m|p) | ⟨m, _ | (i|i)⟩ <;> rfl

private theorem card_lab_split (k : ℕ) : Fintype.card (Lab k) =
    Fintype.card JLab + Fintype.card Mark * Fintype.card (Slot k) := by
  rw [Fintype.card_congr (splitLab k), Fintype.card_sum, Fintype.card_prod]

/-- Size of a whole tester, including its 103 private tagged books. -/
theorem card_lab (k : ℕ) : Fintype.card (Lab k) = 250 + 206*k := by
  rw [card_lab_split,card_jlab,card_mark]
  simp only [Slot,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  ring

private def Block {k : ℕ} (G : SimpleGraph V) (x : V) (g : Slot k → V) : Prop :=
  G.Adj x (g helper) ∧ ∀ i, G.Adj x (g (pageU i)) ∧ G.Adj (g (pageU i)) (g (pageV i)) ∧
    G.Adj (g (pageV i)) (g helper)

private theorem fresh_block [Fintype V] (G : SimpleGraph V) (k h : ℕ) (x : V)
    (hx : h < (richGraph G (k+h)).degree x) (S : Finset V) (hs : S.card ≤ h) :
    ∃ g : Slot k → V, Function.Injective g ∧ (∀ q, g q ∉ S) ∧ Block G x g := by
  classical
  let N := (richGraph G (k+h)).neighborFinset x
  have hn : ¬ N ⊆ S := fun hh => hx.not_ge (((card_neighborFinset_eq_degree ..).symm.le.trans
    (card_le_card hh)).trans hs)
  obtain ⟨y,hy,ys⟩ := Finset.not_subset.mp hn
  obtain ⟨xy,u,v,hi,huv⟩ := (mem_neighborFinset ..).mp hy
  obtain ⟨e,he⟩ := avoid_indices u v hi S hs
  let ev := Sum.elim u v ∘ e.sumMap e
  let g : Slot k → V := Sum.elim (fun _ => y) ev
  have evi : Function.Injective ev := hi.comp (e.sumMap e).injective
  have gi : Function.Injective g := Function.Injective.sumElim (fun _ _ _ => Subsingleton.elim _ _) evi (by
    rintro _ (i|i)
    · exact (huv (e i)).2.1.symm
    · exact (huv (e i)).2.2.2.1.symm)
  refine ⟨g,gi,?_,xy,fun i => (huv (e i)).2.2.2.2⟩
  rintro (_ | (i|i)); exacts [ys,(he i).1,(he i).2]

/-- Every skeleton copy whose marks have sufficiently many rich neighbors
extends to an ordinary injective copy of the entire tester. -/
theorem extend_skeleton [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (φ : JLab → V) (hi : Function.Injective φ) (edge : ∀ {a b}, J.Adj a b → G.Adj (φ a) (φ b))
    (hh : ∀ m : Mark, Fintype.card (Lab k) < (richGraph G (k + Fintype.card (Lab k))).degree (φ (.inl m))) :
    graph k ⊑ G := by
  classical
  let : Nonempty V := ⟨φ (.inl (.center (.inl .p1)))⟩
  let S := univ.image φ
  have hc : S.card ≤ Fintype.card JLab := card_image_le.trans_eq card_univ
  obtain ⟨f,fi,fd,hf⟩ := chooseBlocks S (fun m g => Block (k := k) G (φ (.inl m)) g) (by
    intro m T hT
    apply fresh_block G k (Fintype.card (Lab k)) _ (hh m) T
    rw [card_lab_split]; exact hT.trans (Nat.add_le_add_right hc _))
  let F := Sum.elim φ f ∘ splitLab k
  have inj : Function.Injective F := (hi.sumElim fi (by
    intro a z e; exact fd z (e ▸ mem_image_of_mem _ (mem_univ a)))).comp (splitLab k).injective
  have H {a b : Lab k} (w : Forward k a b) : G.Adj (F a) (F b) := by
    cases w with
    | flag a => exact edge (Or.inl (.flag a) : J.Adj _ _)
    | tc p b => exact edge (Or.inl (.tc p b) : J.Adj _ _)
    | tp p b => exact edge (Or.inl (.tp p b) : J.Adj _ _)
    | spine m => exact (hf m).1
    | xu m i => exact ((hf m).2 i).1
    | uv m i => exact ((hf m).2 i).2.1
    | vy m i => exact ((hf m).2 i).2.2
  exact ⟨{ toHom := ⟨F, fun h => h.elim H (fun w => (H w).symm)⟩, injective' := inj }⟩

private theorem mark_incident (m : Mark) : ∃ z, J.Adj (.inl m) z := by
  cases m with
  | witness p b => exact ⟨_,Or.inr (.tp p b)⟩
  | center a =>
    have all_roles : ∀ a : Vertex, ∃ p : Port, p.role = a := by decide
    obtain ⟨p,rfl⟩ := all_roles a
    exact ⟨_,Or.inl (.tc p false)⟩

/-- Spanning version of `G[A]`: the other vertices are isolated. -/
def onHigh [Fintype V] (G : SimpleGraph V) (M h : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ h < (richGraph G M).degree x ∧ h < (richGraph G M).degree y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem onHigh_free [Fintype V] (G : SimpleGraph V) (k : ℕ) (hG : (graph k).Free G) :
    J.Free (onHigh G (k + Fintype.card (Lab k)) (Fintype.card (Lab k))) := by
  rintro ⟨φ⟩
  apply hG
  apply extend_skeleton G k φ φ.injective (fun h => (φ.toHom.map_rel' h).1)
  intro m
  obtain ⟨z,hz⟩ := mark_incident m
  exact (φ.toHom.map_rel' hz).2.1

end Core
end HeavyTag713
