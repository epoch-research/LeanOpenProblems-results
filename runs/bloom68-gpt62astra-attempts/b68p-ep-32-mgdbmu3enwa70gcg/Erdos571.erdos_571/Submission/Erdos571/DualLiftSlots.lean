import Submission.Erdos571.DualLiftCount
import Submission.Erdos571.DualLiftWindow

/-! Position slots for vertices; category and local owner slots for marks.
For a pole and a mark, only neighbours of that *one pole* need owner numbers. -/
namespace E571Work.Dual.Lift
open Finset Function
noncomputable section
open scoped Classical
variable {V M : Type} {s b B L : ℕ} {H : Host V M} {P Q : V} {X Y : Finset (Window V s)}

/-- Slot certificates on a retained subfamily. Marks on pole edges are read
outwards even at the right pole. -/
structure Slots (H : Host V M) (P Q : V) (Y : Finset (Window V s)) where
  vertex : V → Fin (s+4)
  position : ∀ p ∈ Y, ∀ i, vertex (p i) = i
  mark : M → Fin 3
  leftMark : ∀ p ∈ Y, ∀ c ∈ H.marks P (Window.left p), mark c = 0
  midMark : ∀ p ∈ Y, ∀ i c, c ∈ lab H (Window.central p) i → mark c = 1
  rightMark : ∀ p ∈ Y, ∀ c ∈ H.marks Q (Window.right p), mark c = 2
  leftClean : ∀ p ∈ Y, ∀ q ∈ Y, Window.left p ≠ Window.left q →
    Disjoint (H.marks P (Window.left p)) (H.marks P (Window.left q))
  rightClean : ∀ p ∈ Y, ∀ q ∈ Y, Window.right p ≠ Window.right q →
    Disjoint (H.marks Q (Window.right p)) (H.marks Q (Window.right q))

lemma vertex_slots [Fintype V] (hX : Cut H P Q L X) :
    ∃ (g : V → Fin (s+4)) (Y : Finset (Window V s)), Y ⊆ X ∧
      X.card ≤ (s+4)^(s+4)*Y.card ∧ ∀ p ∈ Y, ∀ i, g (p i) = i := by
  let ok (p : Window V s) (g : V → Fin (s+4)) := ∀ i, g (p i) = i
  apply (by simpa only [Fintype.card_fin] using exists_slots X (s+4) ok : _ → _)
  intro p hp
  refine ⟨univ.image p, invFun p, card_image_le.trans (by simp), ?_⟩
  intro g h i; exact (h _ (mem_image_of_mem _ (mem_univ i))).trans (leftInverse_invFun (hX.good p hp).2.1 i)

/-- For each local mark fibre, number its neighbours injectively. Numbering
is independent at different poles and for different marks. -/
lemma owners [Fintype V] (hb : Bounded H b B) :
    ∃ a : V → M → V → Fin (B+1), ∀ x c y z, H.G.Adj x y → c ∈ H.marks x y →
      H.G.Adj x z → c ∈ H.marks x z → a x c y = a x c z → y = z := by
  let N (x : V) (c : M) := univ.filter (fun y ↦ H.G.Adj x y ∧ c ∈ H.marks x y)
  have emb (x c) : Nonempty (↥(N x c) ↪ Fin (B+1)) := by
    apply Embedding.nonempty_of_card_le; rw [Fintype.card_coe,Fintype.card_fin]; exact (hb.2 x c).trans (by omega)
  let a (x c y) : Fin (B+1) := if h : y ∈ N x c then (emb x c).some ⟨y,h⟩ else 0
  refine ⟨a,?_⟩; intro x c y z hy hcy hz hcz he
  have h₁ : y ∈ N x c := mem_filter.mpr ⟨mem_univ _,hy,hcy⟩
  have h₂ : z ∈ N x c := mem_filter.mpr ⟨mem_univ _,hz,hcz⟩
  simp only [a,dif_pos h₁,dif_pos h₂,Embedding.apply_eq_iff_eq,Subtype.mk.injEq] at he
  exact he

abbrev Palette (B : ℕ) := Fin 3 × Fin (B+1)

def code (a : V → M → V → Fin (B+1)) (P Q : V) (p : Window V s) (i : Fin (s+3)) (c : M) : Palette B :=
  if i = 0 then (0,a P c (Window.left p)) else if i = Fin.last (s+2) then (2,a Q c (Window.right p)) else (1,0)

@[simp] lemma code_first (a : V → M → V → Fin (B+1)) (p : Window V s) (c : M) :
    code a P Q p 0 c = (0,a P c (Window.left p)) := by simp [code]

@[simp] lemma code_last (a : V → M → V → Fin (B+1)) (p : Window V s) (c : M) :
    code a P Q p (Fin.last (s+2)) c = (2,a Q c (Window.right p)) := by simp [code,Fin.ext_iff]

@[simp] lemma code_mid (a : V → M → V → Fin (B+1)) (p : Window V s) (i : Fin (s+1)) (c : M) :
    code a P Q p (midEdge i) c = (1,0) := by
  have hz : midEdge i ≠ 0 := fun he ↦ Nat.succ_ne_zero _ (congrArg Fin.val he)
  have hl : midEdge i ≠ Fin.last (s+2) := (Fin.castSucc_lt_last _).ne
  simp only [code,if_neg hz,if_neg hl]

/-- Because the edge lists of an individual window are pairwise disjoint,
even the refined (category, owner) mark tests form one partial assignment. -/
lemma mark_slots [Fintype V] [Fintype M] (hb : Bounded H b B) (hX : Cut H P Q L X)
    (a : V → M → V → Fin (B+1)) :
    ∃ (g : M → Palette B) (Y : Finset (Window V s)), Y ⊆ X ∧
      X.card ≤ (3*(B+1))^((s+3)*b)*Y.card ∧
      ∀ p ∈ Y, ∀ i c, c ∈ lab H p i → g c = code a P Q p i c := by
  let ok (p : Window V s) (g : M → Palette B) := ∀ i c, c ∈ lab H p i → g c = code a P Q p i c
  apply (by simpa only [Palette,Fintype.card_prod,Fintype.card_fin] using
    exists_slots X ((s+3)*b) ok : _ → _)
  intro p hp
  let localCode (c : M) : Palette B := if h : ∃ i, c ∈ lab H p i then code a P Q p h.choose c else (1,0)
  refine ⟨univ.biUnion (lab H p),localCode,?_,?_⟩
  · simpa only [card_univ,Fintype.card_fin] using card_biUnion_le_card_mul univ (lab H p) b
      (fun i _ ↦ hb.1 _ _ ((hX.good p hp).1 i))
  · intro g hg i c hc
    rw [hg _ (mem_biUnion.mpr ⟨i,mem_univ _,hc⟩)]
    have he : ∃ j, c ∈ lab H p j := ⟨i,hc⟩
    have hi : he.choose = i := by
      by_contra hn; exact disjoint_left.mp ((hX.good p hp).2.2 hn) he.choose_spec hc
    simp [localCode,dif_pos he,hi]

def slotCost (s b B : ℕ) : ℕ := (s+4)^(s+4) * (3*(B+1))^((s+3)*b)

theorem slot_windows [Fintype V] [Fintype M] (hb : Bounded H b B) (hX : Cut H P Q L X) :
    ∃ Y ⊆ X, X.card ≤ slotCost s b B * Y.card ∧ Nonempty (Slots H P Q Y) := by
  obtain ⟨v,Z,hZ,hsize,hv⟩ := vertex_slots hX
  obtain ⟨a,ha⟩ := owners hb
  obtain ⟨g,Y,hY,hsize',hg⟩ := mark_slots hb (cut_mono hX hZ) a
  have sub : Y ⊆ X := hY.trans hZ
  have left (p) (hp : p ∈ Y) (c) (hc : c ∈ H.marks P (Window.left p)) : g c = (0,a P c (Window.left p)) := by
    rw [leftLab (hX.start _ (sub hp))] at hc; simpa using hg p hp 0 c hc
  have right (p) (hp : p ∈ Y) (c) (hc : c ∈ H.marks Q (Window.right p)) : g c = (2,a Q c (Window.right p)) := by
    rw [rightLab (hX.stop _ (sub hp))] at hc; simpa using hg p hp (Fin.last (s+2)) c hc
  refine ⟨Y,sub,?_,⟨⟨v,fun p hp ↦ hv p (hY hp),fun c ↦ (g c).1,?_,?_,?_,?_,?_⟩⟩⟩
  · unfold slotCost; rw [mul_assoc]; exact hsize.trans (Nat.mul_le_mul_left _ hsize')
  · intro p hp c hc; rw [left p hp c hc]
  · intro p hp i c hc; rw [midLab] at hc; rw [hg p hp _ _ hc,code_mid]
  · intro p hp c hc; rw [right p hp c hc]
  · intro p hp q hq hn; apply disjoint_left.mpr; intro c hc hc'
    exact hn (ha P c _ _ (leftAdj hX (sub hp)) hc (leftAdj hX (sub hq)) hc'
      (congrArg Prod.snd ((left p hp c hc).symm.trans (left q hq c hc'))))
  · intro p hp q hq hn; apply disjoint_left.mpr; intro c hc hc'
    exact hn (ha Q c _ _ (rightAdj hX (sub hp)) hc (rightAdj hX (sub hq)) hc'
      (congrArg Prod.snd ((right p hp c hc).symm.trans (right q hq c hc'))))

end
end E571Work.Dual.Lift
