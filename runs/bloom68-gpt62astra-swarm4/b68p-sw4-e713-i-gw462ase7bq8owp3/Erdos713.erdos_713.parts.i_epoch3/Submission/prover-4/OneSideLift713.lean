import Submission.OneSideLock713
import Mathlib.Combinatorics.Hall.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Sharpness of the projection and the rooted minimum-degree lift. -/
namespace Erdos713.OneSide
open SimpleGraph Finset Polarity

inductive Local where | x | y | w | a | c deriving DecidableEq
instance : Fintype Local := ⟨{.x,.y,.w,.a,.c},by rintro ⟨⟩ <;> decide⟩

abbrev Tag := SVertex ⊕ (Spoke × Local)

def pt (p : P) : Tag := .inl (.inl p)
def ll (l : L) : Tag := .inl (.inr l)
def aux (s : Spoke) (z : Local) : Tag := .inr (s,z)

def localEnc : BookRole → Local × Fin 5
  | .x => (.x,0)
  | .y => (.y,0)
  | .w => (.w,0)
  | .a (false,i) => (.a,i.succ)
  | .b (false,i) => (.x,i.succ)
  | .a (true,i) => (.w,i.succ)
  | .b (true,i) => (.c,i.succ)

def portEnc : Option Port → Fin 5
  | none => 0
  | some i => i.succ

def encode : Role → Tag × Fin 5
  | .line l => (ll l,0)
  | .root p i => (pt p,portEnc i)
  | .gadget s b => (aux s (localEnc b).1,(localEnc b).2)

theorem localEnc_inj : Function.Injective localEnc := by
  unfold Function.Injective; decide

theorem portEnc_inj : Function.Injective portEnc := by
  unfold Function.Injective; decide

theorem encode_inj : Function.Injective encode := by
  rintro (l|⟨p,i⟩|⟨s,b⟩) (m|⟨q,j⟩|⟨t,c⟩) h <;> simp_all [encode,ll,pt,aux]
  · exact portEnc_inj h.2
  · exact localEnc_inj (Prod.ext h.1.2 h.2)

variable {V : Type*} {B : SimpleGraph V}

/-- A rooted five-tag forest attached to the expanded skeleton. -/
structure Layout (B : SimpleGraph V) where
  emb : Tag ↪ V
  flag : ∀ p l, inc p l → B.Adj (emb (pt p)) (emb (ll l))
  ux : ∀ s, B.Adj (emb (pt s.1)) (emb (aux s .x))
  uy : ∀ s, B.Adj (emb (pt s.1)) (emb (aux s .y))
  xw : ∀ s, B.Adj (emb (aux s .x)) (emb (aux s .w))
  xa : ∀ s, B.Adj (emb (aux s .x)) (emb (aux s .a))
  wc : ∀ s, B.Adj (emb (aux s .w)) (emb (aux s .c))

private theorem local_arcs {u v : BookRole} (h : bookArc u v) :
    let i := (localEnc u).1; let j := (localEnc v).1
    (i = .x ∧ j = .w) ∨ (i = .w ∧ j = .x) ∨ (i = .x ∧ j = .a) ∨
    (i = .a ∧ j = .x) ∨ (i = .w ∧ j = .c) ∨ (i = .c ∧ j = .w) := by
  revert u v; decide

private theorem enc_law (e : Layout B) {u v : Role} (h : arc u v) :
    B.Adj (e.emb (encode u).1) (e.emb (encode v).1) := by
  rcases u with l|⟨p,i⟩|⟨s,b⟩ <;> rcases v with m|⟨q,j⟩|⟨t,c⟩ <;> (try cases j)
    <;> try exact False.elim h
  · rename_i j
    exact (e.flag q l ((inc_iff_has_slot q l).2 ⟨j,h⟩)).symm
  · rcases t with ⟨q,j⟩
    obtain ⟨rfl,_,rfl|rfl⟩ := h
    · exact e.ux (p,j)
    · exact e.uy (p,j)
  · obtain ⟨rfl,h⟩ := h
    change B.Adj (e.emb (aux s (localEnc b).1)) (e.emb (aux s (localEnc c).1))
    rcases local_arcs h with ⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩ <;> rw [hi,hj]
    · exact e.xw _
    · exact (e.xw _).symm
    · exact e.xa _
    · exact (e.xa _).symm
    · exact e.wc _
    · exact (e.wc _).symm

/-- All dummy leaves and all sixteen internal page labels per spoke accounted for. -/
def Layout.toCopy (e : Layout B) : Copy F (blow B 5) where
  toHom := ⟨fun u => (e.emb (encode u).1,(encode u).2), fun h =>
    h.elim (enc_law e) (fun hvu => (enc_law e hvu).symm)⟩
  injective' := fun _ _ he => encode_inj (Prod.ext (e.emb.injective (congrArg Prod.fst he)) (congrArg (fun a : V × Fin 5 => a.2) he))

section Finite
variable [Fintype V] [DecidableRel B.Adj]

/-- Extend an injection by one layer of fresh neighbours; no compatibility
between different requests is needed. -/
private theorem grow {A I : Type*} [Fintype A] [Fintype I] (e : A ↪ V) (parent : I → A)
    (hd : ∀ i, Fintype.card A + Fintype.card I ≤ B.degree (e (parent i))) :
    ∃ e' : A ⊕ I ↪ V, (∀ a, e' (.inl a) = e a) ∧
      ∀ i, B.Adj (e (parent i)) (e' (.inr i)) := by
  classical
  let U := univ.map e
  let T (i : I) := B.neighborFinset (e (parent i)) \ U
  have bound (i : I) : Fintype.card I ≤ (T i).card := by
    have hu : U.card = Fintype.card A := by simp [U]
    have hh := hd i
    have hc := card_le_card (inter_subset_left (s₂:=B.neighborFinset (e (parent i))) (s₁:=U))
    dsimp only [T]; rw [card_sdiff,SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨g,hg,hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective T).1 (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    · exact (card_le_univ s).trans ((bound i).trans (card_le_card (subset_biUnion_of_mem T hi))))
  have join (a : A) (i : I) : e a ≠ g i := by
    intro he
    exact (mem_sdiff.1 (hmem i)).2 (mem_map.2 ⟨a,mem_univ _,he⟩)
  refine ⟨⟨Sum.elim e g,?_⟩, fun _ => rfl, fun i => (B.mem_neighborFinset _ _).1 (mem_sdiff.1 (hmem i)).1⟩
  rintro (a|i) (b|j) he
  · exact congrArg Sum.inl (e.injective he)
  · exact (join _ _ he).elim
  · exact (join _ _ he.symm).elim
  · exact congrArg Sum.inr (hg he)

abbrev Layer := Spoke × Bool
abbrev Level1 := SVertex ⊕ Layer
abbrev Level2 := Level1 ⊕ Layer
abbrev Level3 := Level2 ⊕ Spoke

private def tagLevel : Tag → Level3
  | .inl v => .inl (.inl (.inl v))
  | .inr (s,.x) => .inl (.inl (.inr (s,false)))
  | .inr (s,.y) => .inl (.inl (.inr (s,true)))
  | .inr (s,.w) => .inl (.inr (s,false))
  | .inr (s,.a) => .inl (.inr (s,true))
  | .inr (s,.c) => .inr s

private theorem tagLevel_inj : Function.Injective tagLevel := by
  rintro (v|⟨s,z⟩) (v'|⟨s',z'⟩) he <;> (try cases z) <;> (try cases z') <;> simp_all [tagLevel]

theorem point_card : Fintype.card P = 36 := by decide
theorem line_card : Fintype.card L = 11 := by decide
private theorem lvl1card : Fintype.card SVertex + Fintype.card Layer = 335 := by
  simp [SVertex,Layer,Spoke,Port,(by decide : Fintype.card Point = 8), (by decide : Fintype.card Line = 7)]
private theorem lvl2card : Fintype.card Level1 + Fintype.card Layer = 623 := by
  simp [Level1,SVertex,Layer,Spoke,Port,(by decide : Fintype.card Point = 8), (by decide : Fintype.card Line = 7)]
private theorem lvl3card : Fintype.card Level2 + Fintype.card Spoke = 767 := by
  simp [Level2,Level1,SVertex,Layer,Spoke,Port,(by decide : Fintype.card Point = 8), (by decide : Fintype.card Line = 7)]

/-- A fixed minimum degree, independent of the base order, suffices. -/
theorem exists_layout (f : Copy skeleton B) (hd : ∀ v, 0 < B.degree v → 767 ≤ B.degree v) :
    ∃ e : Layout B, ∀ a, e.emb (.inl a) = f a := by
  let e0 := f.toEmbedding
  have active (p : P) : 0 < B.degree (e0 (.inl p)) := by
    have hex : ∀ q : P, ∃ l, inc q l := by decide
    obtain ⟨l,hi⟩ := hex p
    exact (f.toHom.map_rel (show skeleton.Adj (.inl p) (.inr l) from hi)).degree_pos_left
  obtain ⟨e1,h1,a1⟩ := grow e0 (fun i : Layer => Sum.inl i.1.1 : Layer → SVertex) (by
    intro i; rw [lvl1card]; exact le_trans (by decide) (hd _ (active i.1.1)))
  obtain ⟨e2,h2,a2⟩ := grow e1 (fun i : Layer => Sum.inr (i.1,false) : Layer → Level1) (by
    intro i; rw [lvl2card]; exact le_trans (by decide) (hd _ (a1 (i.1,false)).degree_pos_right))
  obtain ⟨e3,h3,a3⟩ := grow e2 (fun s : Spoke => Sum.inr (s,false) : Spoke → Level2) (by
    intro i; rw [lvl3card]; exact hd _ (a2 (i,false)).degree_pos_right)
  let emb : Tag ↪ V := ⟨e3 ∘ tagLevel, e3.injective.comp tagLevel_inj⟩
  have base (a : SVertex) : emb (.inl a) = e0 a := by simp [emb,tagLevel,h3,h2,h1]
  have X (s : Spoke) : emb (aux s .x) = e1 (.inr (s,false)) := by simp [emb,aux,tagLevel,h3,h2]
  have Y (s : Spoke) : emb (aux s .y) = e1 (.inr (s,true)) := by simp [emb,aux,tagLevel,h3,h2]
  have W (s : Spoke) : emb (aux s .w) = e2 (.inr (s,false)) := by simp [emb,aux,tagLevel,h3]
  have A (s : Spoke) : emb (aux s .a) = e2 (.inr (s,true)) := by simp [emb,aux,tagLevel,h3]
  refine ⟨⟨emb, ?_, ?_, ?_, ?_, ?_, ?_⟩,base⟩
  · intro p l hi; rw [pt,ll,base,base]; exact f.toHom.map_rel (show skeleton.Adj (.inl p) (.inr l) from hi)
  · intro s; rw [pt,base,X]; exact a1 (s,false)
  · intro s; rw [pt,base,Y]; exact a1 (s,true)
  · intro s; rw [X,W]; exact a2 (s,false)
  · intro s; rw [X,A]; exact a2 (s,true)
  · intro s; rw [W]; exact a3 s

theorem lift_skeleton (f : Copy skeleton B) (hd : ∀ v, 0 < B.degree v → 767 ≤ B.degree v) : Nonempty (Copy F (blow B 5)) := by
  obtain ⟨e,_⟩ := exists_layout f hd
  exact ⟨e.toCopy⟩

theorem iff_skeleton (hB : CodegUnique B) (hd : ∀ v, 0 < B.degree v → 767 ≤ B.degree v) :
    Nonempty (Copy F (blow B 5)) ↔ Nonempty (Copy skeleton B) :=
  ⟨fun ⟨f⟩ => ⟨projectSkeleton f hB⟩, fun ⟨g⟩ => lift_skeleton g hd⟩
end Finite
end Erdos713.OneSide
