import Submission.LinkPacket

/-! The link graph uses *role* colors, not colors of the original host. Its
vertex set is the disjoint union of the two used pole pools. -/
namespace T571.PairedLink
open Finset SimpleGraph
open scoped Sym2
variable {X : Type} {m : ℕ}

noncomputable def pool (Q : Finset (Raw X m)) (b : Bool) : Finset X := by
  classical exact Q.image (· (poleIdx m b))
abbrev Vertex (Q : Finset (Raw X m)) := (b : Bool) × ↥(pool Q b)

variable {Q : Finset (Raw X m)}

def point (x : Vertex Q) : X := x.2.val

def node (p : Q) (b : Bool) : Vertex Q :=
  ⟨b, p.val (poleIdx m b), by classical exact mem_image_of_mem _ p.property⟩

theorem exists_node (x : Vertex Q) : ∃ (p : Q) (b : Bool), x = node p b := by
  classical
  obtain ⟨b,x,hx⟩ := x
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact ⟨⟨p,hp⟩,b,rfl⟩

theorem poleIdx_injective : Function.Injective (poleIdx m) := by
  intro a b h
  have he := congrArg Fin.val h
  cases a <;> cases b <;> simp [poleIdx] at he ⊢

theorem point_injective (hpos : ByPosition Q) : Function.Injective (point (Q := Q)) := by
  classical
  rintro ⟨a,⟨x,hx⟩⟩ ⟨b,⟨y,hy⟩⟩ h
  change x = y at h
  obtain ⟨p,hp,he⟩ := mem_image.mp hx
  obtain ⟨q,hq,he'⟩ := mem_image.mp hy
  have hij := hpos _ hp _ hq _ _ (he.trans (h.trans he'.symm))
  obtain rfl := poleIdx_injective hij
  obtain rfl := h
  rfl

def graph (Q : Finset (Raw X m)) : SimpleGraph (Vertex Q) where
  Adj x y := ∃ (p : Q) (b : Bool), x = node p b ∧ y = node p (!b)
  symm.symm := by
    rintro x y ⟨p,b,hx,hy⟩
    exact ⟨p,!b,hy,by simpa using hx⟩
  loopless.irrefl := by
    rintro x ⟨p,b,hx,hy⟩
    have eq : b = !b := congrArg Sigma.fst (hx.symm.trans hy)
    cases b <;> contradiction

theorem graph_proper (Q : Finset (Raw X m)) : Proper (graph Q) Sigma.fst := by
  rintro x y ⟨p,b,rfl,rfl⟩
  change b ≠ !b
  cases b <;> decide

/-- Each retained path gives a different unordered link edge. -/
theorem paths_le_edges (ht : Thinned Q) : Q.card ≤ ec (graph Q) := by
  classical
  let E (p : Q) : Sym2 (Vertex Q) := s(node p false, node p true)
  have hE (p : Q) : E p ∈ (graph Q).edgeFinset :=
    mem_edgeFinset.mpr (show (graph Q).Adj (node p false) (node p true) from ⟨p,false,rfl,rfl⟩)
  have inj : Function.Injective E := by
    intro p q h
    rcases Sym2.eq_iff.mp h with ⟨hl,hr⟩ | ⟨hl,_⟩
    · exact Subtype.ext (ht _ p.property _ q.property
        (Or.inl ⟨congrArg point hl, congrArg point hr⟩))
    · exact False.elim (Bool.false_ne_true (congrArg Sigma.fst hl))
  let f (p : Q) : (graph Q).edgeFinset := ⟨E p,hE p⟩
  have h := Fintype.card_le_of_injective f (fun _ _ he ↦ inj (congrArg Subtype.val he))
  simpa only [ec, Fintype.card_coe] using h

def anchor (u v : X) : Bool → X | false => u | true => v

def ancIdx (m : ℕ) : Bool → Fin (m+3+1) | false => 0 | true => Fin.last (m+3)

variable {G : SimpleGraph X} {u v : X}

theorem anc_eq (h : Rooted Q G u v) (p : Q) (b : Bool) :
    p.val (ancIdx m b) = anchor u v b := by
  cases b
  · exact (h _ p.property).2.1
  · exact (h _ p.property).2.2

theorem short (h : Rooted Q G u v) (p : Q) (b : Bool) :
    G.Adj (p.val (poleIdx m b)) (anchor u v b) := by
  obtain ⟨hp,hu,hv⟩ := h _ p.property
  cases b
  · exact hu ▸ (hp.2 0).symm
  · exact hv ▸ hp.2 (Fin.last (m+2))

theorem point_adj (h : Rooted Q G u v) (x : Vertex Q) : G.Adj (point x) (anchor u v x.1) := by
  obtain ⟨p,b,rfl⟩ := exists_node x
  exact short h p b

/-- The two pools lie in the respective anchor neighborhoods. -/
theorem size_le [Fintype X] {d K : ℕ} (h : Rooted Q G u v) (ha : Almost G d K) :
    Fintype.card (Vertex Q) ≤ (2*K)*d := by
  classical
  have cardPool (b : Bool) : (pool Q b).card ≤ K*d := by
    have sub : pool Q b ⊆ G.neighborFinset (anchor u v b) := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (G.mem_neighborFinset ..).mpr (short h ⟨p,hp⟩ b).symm
    exact (card_le_card sub).trans (by simpa using (ha (anchor u v b)).2)
  rw [Fintype.card_sigma, Fintype.sum_bool]
  simp only [Fintype.card_coe]
  calc
    _ ≤ K*d + K*d := Nat.add_le_add (cardPool true) (cardPool false)
    _ = _ := by ring

end T571.PairedLink
