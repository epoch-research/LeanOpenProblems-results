import Submission.KillTileBasic

/-! Prune the two exceptional observation positions **before** averaging.
The resulting fibre consists of distinct maps which agree at every nonactive
role, so its full cardinality counts feasible vectors, without extension weights. -/
namespace E571.KillTile
open Filter Finset SimpleGraph Chain Chain.Word Chain.Piece Abundance
noncomputable section

variable {n K d M C l h : ℕ} {W : Word} {b : Bool} {H : Host n}

def framePos (W : Word) {l h : ℕ} (ok : W.Valid l h) : Position (W.testGraph l h) :=
  .induced _ (W.frameSet l h) (W.frame_tree ok).connected ∅

open scoped Classical in
def loss (W : Word) (l h K L : ℕ) := 4*L*K^(W.testGraph l h).edgeFinset.card

def frameCost (W : Word) {l h : ℕ} (ok : W.Valid l h) (K L : ℕ) :=
  (2*(2*L))*K^(framePos W ok).edges

open scoped Classical in
/-- Thinning a single named position doubles the density denominator. -/
private theorem thin {A : Type*} [Fintype A] {T : SimpleGraph A} {L : ℕ} (tree : T.IsTree)
    (deg : ∀ v, H.G.degree v ≤ K*d) (F : Finset (A → Fin n)) (hom : MapsEdges T H.G F)
    (dense : n*d^T.edgeFinset.card ≤ L*#F) (a : A) (E : Finset (Fin n))
    (room : (2*L*K^T.edgeFinset.card)*#E ≤ n) :
    n*d^T.edgeFinset.card ≤ (2*L)*(F.filter fun f => f a ∉ E).card := by
  classical
  let bad := F.filter fun f => f a ∈ E
  let good := F.filter fun f => f a ∉ E
  have cnt : #bad ≤ #E*(K*d)^T.edgeFinset.card := card_vertex_in tree deg a E bad
    (fun f hf => hom f (mem_filter.mp hf).1) (fun f hf => (mem_filter.mp hf).2)
  have part : #bad + #good = #F := card_filter_add_card_filter_not _
  let e := T.edgeFinset.card
  have small : (2*L)*#bad ≤ n*d^e := calc
    _ ≤ (2*L)*(#E*(K*d)^e) := Nat.mul_le_mul_left _ cnt
    _ = ((2*L*K^e)*#E)*d^e := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ room
  change n*d^e ≤ _ at dense
  rw [← part,Nat.mul_add] at dense
  rw [Nat.mul_assoc] at small ⊢; change n*d^e ≤ 2*(L*#good); omega

/-- Nonempty dense fibre at one fixed labelled frame. -/
structure Fibre (W : Word) (b : Bool) (l h : ℕ) (H : Host n) (d M C : ℕ) where
  rows : Finset (Row W l h n)
  base : Row W l h n
  mem : base ∈ rows
  ample : ∀ f ∈ rows, f ∈ ampleCopies (W.testGraph l h) H (paint W b l h) (W.testRoots l h) M
  fixed : ∀ f ∈ rows, ∀ v : TV W l h, v.val ∉ W.active l h → f v = base v
  dense : d^(W.width l h) ≤ C*rows.card

open scoped Classical in
private theorem fixed_frame {A V : Type*} [Fintype A] [Fintype V] {T : SimpleGraph A} {G : SimpleGraph V}
    {L : ℕ} (p : Position T) (tree : T.IsTree) (deg : ∀ v, G.degree v ≤ K*d) (O : Finset (A → V))
    (hom : MapsEdges T G O) (hn : 0 < Fintype.card V) (hd : 0 < d)
    (mass : Fintype.card V*d^T.edgeFinset.card ≤ L*#O) :
    ∃ (F : Finset (A → V)) (f₀ : A → V), f₀ ∈ F ∧ F ⊆ O ∧
      (∀ f ∈ F, p.view f = p.view f₀) ∧ d^(T.edgeFinset.card-p.edges) ≤ (L*K^p.edges)*#F := by
  classical
  obtain ⟨g,hg,dg⟩ := p.exists_dense_frame tree deg O hom hn hd mass
  obtain ⟨f₀,h₀,eq₀⟩ := mem_image.mp hg
  exact ⟨p.extensions O g,f₀,p.mem_extensions.mpr ⟨h₀,eq₀⟩,fun _ hf => (p.mem_extensions.mp hf).1,
    fun _ hf => (p.mem_extensions.mp hf).2.trans eq₀.symm,dg⟩

/-- `loss` and `frameCost` do not depend on the power or the amplitude. -/
theorem find_fibre {L : ℕ} (ok : W.Valid l h) (reg : H.Regular d K) (hn : 0 < n) (hd : 0 < d)
    (E : End → Finset (Fin n)) (small : ∀ e, loss W l h K L * (E e).card ≤ n)
    (sig : TileSignal W b l h H d M L) :
    ∃ F : Fibre W b l h H d M (frameCost W ok K L), ∀ e, F.base (pen ok e) ∉ E e := by
  classical
  let O := ampleCopies (W.testGraph l h) H (paint W b l h) (W.testRoots l h) M
  let O₁ := O.filter fun f => f (pen ok .left) ∉ E .left
  let O₂ := O₁.filter fun f => f (pen ok .right) ∉ E .right
  have ho : MapsEdges (W.testGraph l h) H.G O := fun _ hf => (mem_ampleCopies.mp hf).1.adj
  have h₁ : MapsEdges (W.testGraph l h) H.G O₁ := fun f hf => ho f (mem_filter.mp hf).1
  have h₂ : MapsEdges (W.testGraph l h) H.G O₂ := fun f hf => h₁ f (mem_filter.mp hf).1
  let e := (W.testGraph l h).edgeFinset.card
  have deg := fun v => (reg v).2
  have den₁ : n*d^e ≤ (2*L)*#O₁ := thin (W.tile_tree ok) deg O ho sig (pen ok .left) _
    ((show (2*L*K^e)*(E .left).card ≤ (4*L*K^e)*(E .left).card by gcongr; decide).trans (small _))
  have den₂ : n*d^e ≤ (2*(2*L))*#O₂ := thin (W.tile_tree ok) deg O₁ h₁ den₁ (pen ok .right) _ (by
    simpa only [loss,← Nat.mul_assoc] using small .right)
  let p := framePos W ok
  have hsize : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hmass : Fintype.card (Fin n) * d^(W.testGraph l h).edgeFinset.card ≤ 2*(2*L)*O₂.card := by
    rw [Fintype.card_fin]; exact den₂
  obtain ⟨F,f₀,hmem,sub,agree,dg⟩ := fixed_frame p (W.tile_tree ok) deg O₂ h₂ hsize hd hmass
  have h₀ := sub hmem
  have ar := W.frame_edges ok
  change p.edges + W.width l h = (W.testGraph l h).edgeFinset.card at ar
  refine ⟨⟨F,f₀,hmem,fun f hf => (mem_filter.mp (mem_filter.mp (sub hf)).1).1,?_,?_⟩,?_⟩
  · intro f hf v hv
    have hh := agree f hf
    exact congrFun hh (show p.Vertex from ⟨v,mem_roots.mpr hv⟩)
  · rwa [show (W.testGraph l h).edgeFinset.card-p.edges = W.width l h by omega] at dg
  · intro e; cases e
    · exact (mem_filter.mp (mem_filter.mp h₀).1).2
    · exact (mem_filter.mp h₀).2

namespace Fibre
variable (F : Fibre W b l h H d M C) (ok : W.Valid l h)

lemma copy {f : Row W l h n} (hf : f ∈ F.rows) : IsCopy (W.testGraph l h) H (paint W b l h) f :=
  (mem_ampleCopies.mp (F.ample _ hf)).1

abbrev anchor (e : End) := F.base (pen ok e)

/-- Only the permanent tile labels have to be reserved when growing the
satellites. The old penultimates can become their shared guards. -/
def reserved : Finset (Fin n) := ((W.tile l h).roots W.k (Permanent W.k)).image F.base

lemma card_reserved : F.reserved.card ≤ Fintype.card (TV W l h) := card_image_le.trans (card_le_univ _)

lemma perm_reserved {f : Row W l h n} (hf : f ∈ F.rows) {v : TV W l h} (hv : Permanent W.k v.val) : f v ∈ F.reserved := by
  rw [F.fixed f hf v (perm_frame hv)]; exact mem_image_of_mem _ (mem_roots.mpr hv)

lemma anchor_free (e : End) (ex : W.Exits l h e) : F.anchor ok e ∉ F.reserved := by
  intro hm; obtain ⟨v,hv,eq⟩ := mem_image.mp hm
  have he := (F.copy F.mem).inj eq; subst v
  have hp := mem_roots.mp hv; rw [pen_val ok e ex] at hp; exact W.penult_private e hp

lemma anchors_ne (a : W.Exits l h .left) (b' : W.Exits l h .right) : F.anchor ok .left ≠ F.anchor ok .right := by
  intro eqn; have hh := congrArg Subtype.val ((F.copy F.mem).inj eqn)
  rw [pen_val ok _ a,pen_val ok _ b'] at hh; exact W.penults_distinct ok a hh

open scoped Classical in
lemma neighbor {f : Row W l h n} (hf : f ∈ F.rows) (e : End) (ex : W.Exits l h e) :
    f (tip ok e ex) ∈ H.G.neighborFinset (F.anchor ok e) := by
  apply (H.G.mem_neighborFinset ..).mpr
  rw [anchor,← F.fixed f hf _ (pen_frame ok e)]; exact (F.copy hf).adj (tip_neighbor ok e ex)

lemma ext_rows {f g : Row W l h n} (hf : f ∈ F.rows) (hg : g ∈ F.rows)
    (ports : ∀ e (ex : W.Exits l h e), f (tip ok e ex) = g (tip ok e ex)) : f = g := by
  funext v; by_cases ha : v.val ∈ W.active l h
  · obtain ⟨e,ex,he⟩ := W.active_iff_port.mp ha
    rw [show v = tip ok e ex from Subtype.ext he]; exact ports e ex
  · exact (F.fixed _ hf _ ha).trans (F.fixed _ hg _ ha).symm

end Fibre
end
end E571.KillTile
