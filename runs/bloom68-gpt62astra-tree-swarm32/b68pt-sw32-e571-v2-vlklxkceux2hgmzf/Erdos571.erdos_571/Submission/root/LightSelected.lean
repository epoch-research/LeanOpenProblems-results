import Submission.LightAux

/-! Translate a separated family of paths with private interiors to a dense bipartite shadow. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos571.Light

variable {V : Type*} {k : ℕ}

abbrev Full (V : Type*) (k : ℕ) := Fin (k+3) → V

def firstPos (k : ℕ) : Fin (k+3) := ⟨0,by omega⟩
def leftPos (k : ℕ) : Fin (k+3) := ⟨1,by omega⟩
def innerPos (k : ℕ) (i : Fin (k-1)) : Fin (k+3) := ⟨i.val+2,by omega⟩
def rightPos (k : ℕ) : Fin (k+3) := ⟨k+1,by omega⟩
def lastPos (k : ℕ) : Fin (k+3) := ⟨k+2,by omega⟩

/-- `P` consists of colored paths from z to w of length k+2. Each ordered branch pair has a
single witness in `P`, and interior vertices from positions 2 to k belong to just one path.
The multiplication factor `k−1` handles zero interiors in the k=1 case. -/
structure Selected (G : SimpleGraph V) (k : ℕ) where
  z : V
  w : V
  χ : V → Fin (k+3)
  P : Finset (Full V k)
  proper : ∀ p ∈ P, ∀ i, χ (p i) = i
  ends₀ : ∀ p ∈ P, p (firstPos k) = z
  ends₁ : ∀ p ∈ P, p (lastPos k) = w
  walk : ∀ p ∈ P, ∀ i : Fin (k+2), G.Adj (p i.castSucc) (p i.succ)
  injPair : Set.InjOn (fun p : Full V k => (p (leftPos k),p (rightPos k))) P
  privateInterior : ∀ p ∈ P, ∀ q ∈ P, ∀ i j : Fin (k-1),
    p (innerPos k i) = q (innerPos k j) → p = q

namespace Selected

variable {G : SimpleGraph V} (S : Selected G k)

def A (x : V) : Prop := G.Adj S.z x ∧ S.χ x = leftPos k
def B (x : V) : Prop := G.Adj S.w x ∧ S.χ x = rightPos k

theorem mem_A {p} (hp : p∈S.P) : S.A (p (leftPos k)) := by
  refine ⟨?_, S.proper _ hp _⟩
  rw [← S.ends₀ p hp]
  exact S.walk p hp (0 : Fin (k+2))

theorem mem_B {p} (hp : p∈S.P) : S.B (p (rightPos k)) := by
  refine ⟨?_, S.proper _ hp _⟩
  rw [← S.ends₁ p hp]
  exact (S.walk p hp (Fin.last (k+1))).symm

def pairMap : S.P → (Subtype S.A × Subtype S.B) :=
  fun p => (⟨p.val (leftPos k),S.mem_A p.prop⟩,⟨p.val (rightPos k),S.mem_B p.prop⟩)

theorem pairMap_injective : Function.Injective S.pairMap := by
  intro ⟨p,hp⟩ ⟨q,hq⟩ he
  apply Subtype.ext
  apply S.injPair hp hq
  exact congrArg (fun pair : Subtype S.A × Subtype S.B => (pair.1.val,pair.2.val)) he

noncomputable def edgePairs : Finset (Subtype S.A × Subtype S.B) :=
  univ.map ⟨S.pairMap, S.pairMap_injective⟩

@[simp] theorem card_edgePairs : S.edgePairs.card = S.P.card := by simp [edgePairs]

noncomputable def witness (a : Subtype S.A) (b : Subtype S.B) (h : (a,b)∈S.edgePairs) : S.P :=
  Classical.choose ((Finset.mem_map (f := ⟨S.pairMap, S.pairMap_injective⟩)).mp h)

@[simp] theorem pair_witness {a b} (h : (a,b)∈S.edgePairs) : S.pairMap (S.witness a b h) = (a,b) := by
  let he := Classical.choose_spec ((Finset.mem_map (f := ⟨S.pairMap, S.pairMap_injective⟩)).mp h)
  exact he.2

variable [Fintype V]

noncomputable instance finA : Fintype (Subtype S.A) := Fintype.ofFinite _
noncomputable instance finB : Fintype (Subtype S.B) := Fintype.ofFinite _

theorem card_sides_le [DecidableRel G.Adj] {D : ℕ} (hD : ∀v, G.degree v ≤ D) :
    Fintype.card (Subtype S.A) + Fintype.card (Subtype S.B) ≤ 2*D := by
  have sideA : Fintype.card (Subtype S.A) ≤ G.degree S.z := by
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective (fun x : Subtype S.A => (⟨x.val,x.prop.1⟩ : G.neighborSet S.z))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  have sideB : Fintype.card (Subtype S.B) ≤ G.degree S.w := by
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective (fun x : Subtype S.B => (⟨x.val,x.prop.1⟩ : G.neighborSet S.w))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  have := hD S.z; have := hD S.w
  omega

end Selected
end Erdos571.Light

namespace Erdos571.Light
open Finset SimpleGraph
open scoped Classical

/-- Orient the maximum pinning fiber for a path family. -/
theorem large_endFiber {V : Type*} [Fintype V] [Nonempty V] {k : ℕ} (P : Finset (Full V k)) :
    ∃ z w : V, P.card ≤ Fintype.card V ^ 2 *
      (P.filter (fun p => p (firstPos k)=z ∧ p (lastPos k)=w)).card := by
  classical
  obtain ⟨⟨z,w⟩,h⟩ := largeFiber P (fun p => (p (firstPos k), p (lastPos k)))
  exact ⟨z,w, by simpa [pow_two] using h⟩

/-- The `n` from counting all starting positions cancels one of the two pinned endpoints. -/
theorem count_after_pins {n l d c₁ c₂ c₃ g p s q : ℕ}
    (hn : 0 < n) (hg : n*d^l ≤ c₁*g) (hp : g ≤ c₂*p)
    (hs : p ≤ n^2*s) (hq : s ≤ c₃*q) :
    d^l ≤ (c₁*c₂*c₃)*n*q := by
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n*d^l ≤ c₁*g := hg
    _ ≤ c₁*(c₂*p) := Nat.mul_le_mul_left _ hp
    _ ≤ c₁*(c₂*(n^2*s)) := by gcongr
    _ ≤ c₁*(c₂*(n^2*(c₃*q))) := by gcongr
    _ = n*((c₁*c₂*c₃)*n*q) := by ring

namespace Selected
variable {V W : Type*} {k : ℕ} {G : SimpleGraph V} (S : Selected G k)

theorem leftPos_ne_rightPos (hk : 0<k) : leftPos k ≠ rightPos k := by
  intro h
  have := congrArg Fin.val h
  simp [leftPos,rightPos] at this
  omega

def readBranch : (Subtype S.A ⊕ Subtype S.B) → V := Sum.elim Subtype.val Subtype.val

theorem readBranch_injective (hk : 0<k) : Function.Injective S.readBranch := by
  rintro (⟨l,hl⟩|⟨r,hr⟩) (⟨a,ha⟩|⟨b,hb⟩) h
  · simp_all [readBranch]
  · have he : l=b := h
    subst b
    exact False.elim (leftPos_ne_rightPos hk (hl.2.symm.trans hb.2))
  · have he : r=a := h
    subst a
    exact False.elim (leftPos_ne_rightPos hk (ha.2.symm.trans hr.2))
  · simp_all [readBranch]

noncomputable def branches {F : SimpleGraph W} (hk : 0<k) (f : Copy F (crossGraph S.edgePairs)) : W ↪ V :=
  ⟨S.readBranch ∘ f, (S.readBranch_injective hk).comp f.injective⟩

theorem branch_color (b : Subtype S.A ⊕ Subtype S.B) :
    S.χ (S.readBranch b) = if b.isRight then rightPos k else leftPos k := by
  rcases b with l|r
  · exact l.prop.2
  · exact r.prop.2

theorem branch_adj (b : Subtype S.A ⊕ Subtype S.B) :
    G.Adj (if b.isRight then S.w else S.z) (S.readBranch b) := by
  rcases b with l|r
  · exact l.prop.1
  · exact r.prop.1

/-- An edge of the shadow comes with its single path witness. -/
theorem pathFor {x y : Subtype S.A ⊕ Subtype S.B} (h : (crossGraph S.edgePairs).Adj x y) :
    ∃ p : S.P, p.val (leftPos k) = (if x.isRight then S.readBranch y else S.readBranch x) ∧
      p.val (rightPos k) = (if x.isRight then S.readBranch x else S.readBranch y) := by
  rcases x with a|b <;> rcases y with c|d
  · contradiction
  · let p := S.witness a d h
    have hp := S.pair_witness h
    exact ⟨p, congrArg (fun pair : Subtype S.A × Subtype S.B => pair.1.val) hp,
      congrArg (fun pair : Subtype S.A × Subtype S.B => pair.2.val) hp⟩
  · let p := S.witness c b h
    have hp := S.pair_witness h
    exact ⟨p, congrArg (fun pair : Subtype S.A × Subtype S.B => pair.1.val) hp,
      congrArg (fun pair : Subtype S.A × Subtype S.B => pair.2.val) hp⟩
  · contradiction

variable [Fintype V]

/-- An edge deficit in the extracted shadow bounds the path count. Otherwise the shadow
contains a copy of the connected old graph aligned with the anchor sides up to a flip. -/
theorem deficit_or_copy [DecidableRel G.Adj] {D : ℕ} (hD : ∀v, G.degree v ≤D)
    {F : SimpleGraph W} (c : W → Bool) (hc : ∀ {x y}, F.Adj x y → c x ≠ c y)
    (hconn : F.Connected) :
    (∃ m ≤ 2*D, S.P.card ≤ extremalNumber m F) ∨
    ∃ f : Copy F (crossGraph S.edgePairs), ∃ flip : Bool,
      ∀ x, (f x).isRight = (c x ^^ flip) := by
  by_cases hv : S.P.card ≤ extremalNumber (Fintype.card (Subtype S.A) +
    Fintype.card (Subtype S.B)) F
  · exact Or.inl ⟨_, S.card_sides_le hD,hv⟩
  · exact Or.inr (exists_shadowCopy c (fun h => hc h) hconn S.edgePairs (by simpa using Nat.lt_of_not_ge hv))

end Selected
end Erdos571.Light
