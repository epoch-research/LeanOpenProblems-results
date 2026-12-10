import Submission.ReadyDefs
import Submission.ExpandRing

/-! A quotient cycle is described by a sequence of visits; each visit has an incoming and
outgoing original terminal, differing only at a named core vertex. The linking edges are
genuine distinct edges of the original graph. -/
namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev AliasV (K : Finset V) (q : ℕ) := (↥(Kᶜ : Finset V) ⊕ Fin q)

noncomputable def tag (K : Finset V) {q : ℕ} (col : V → Fin q) (x : V) : AliasV K q :=
  if h : x ∈ K then Sum.inr (col x) else Sum.inl ⟨x,Finset.mem_compl.mpr h⟩

/-- The edges with at least one endpoint outside the core. -/
def Outer (P : SimpleGraph V) (K : Finset V) : SimpleGraph V where
  Adj x y := P.Adj x y ∧ (x ∉ K ∨ y ∉ K)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The reduced graph on the ordinary vertices and the named ports. -/
noncomputable def Aliased (P : SimpleGraph V) (K : Finset V) {q : ℕ} (col : V → Fin q) :=
  (Outer P K).map (tag K col)

structure Template (P : SimpleGraph V) (K : Finset V) {q : ℕ} (col : V → Fin q) where
  n : ℕ
  ring : Fin n → Ring (AliasV K q)
  src : ∀ c, Fin (ring c).n → V  -- arrival terminal of the visit
  dst : ∀ c, Fin (ring c).n → V  -- departure terminal of the visit
  hs : ∀ c i, tag K col (src c i) = (ring c).v i
  ht : ∀ c i, tag K col (dst c i) = (ring c).v i
  adj : ∀ c i, (Outer P K).Adj (dst c i) (src c ((ring c).next i))
  F : Finset (Sym2 V) -- true outer edges whose quotients are singletons
  bound : n + F.card ≤ cost (Aliased P K col)
  inj : Function.Injective (fun (z : Σ c, Fin (ring c).n) => s(dst z.1 z.2, src z.1 ((ring z.1).next z.2)))
  disj : Disjoint F (Finset.univ.image (fun (z : Σ c, Fin (ring c).n) => s(dst z.1 z.2, src z.1 ((ring z.1).next z.2))))
  cover : F ∪ Finset.univ.image (fun (z : Σ c, Fin (ring c).n) => s(dst z.1 z.2, src z.1 ((ring z.1).next z.2))) = (Outer P K).edgeFinset

namespace Template
variable {P : SimpleGraph V} {K : Finset V} {q : ℕ} {col : V → Fin q} (T : Template P K col)

abbrev Pos := Σ c, Fin (T.ring c).n
abbrev Visit := {z : T.Pos // T.src z.1 z.2 ∈ K}

def group (i : T.Visit) : Fin T.n := i.1.1

def start (i : T.Visit) : ↥K := ⟨_,i.property⟩

theorem dst_mem_iff (c i) : T.dst c i ∈ K ↔ T.src c i ∈ K := by
  have he := (T.ht c i).trans (T.hs c i).symm
  by_cases h : T.src c i ∈ K <;> by_cases h' : T.dst c i ∈ K <;> simp_all [tag]

def stop (i : T.Visit) : ↥K := ⟨_,(T.dst_mem_iff _ _).mpr i.property⟩

theorem dst_eq_src_of_out {c i} (ho : T.src c i ∉ K) : T.dst c i = T.src c i := by
  have h : T.dst c i ∉ K := mt (T.dst_mem_iff _ _).mp ho
  have he := (T.ht c i).trans (T.hs c i).symm
  simpa [tag,h,ho] using he

def wire (z : T.Pos) : Sym2 V := s(T.dst z.1 z.2,T.src z.1 ((T.ring z.1).next z.2))
end Template
end EG184
