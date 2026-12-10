import Submission.Erdos571CleanCharts
import Submission.Erdos571CleanTemplate

/-!
# From unlabelled copies to the finite family of layouts

An ordered edge in the actual incidence host is recovered from its entire
left endpoint and the input part of its right endpoint. This is proved
*after* imposing adjacency; deleting output coordinates need not preserve
distinctness for arbitrary pairs. The master polynomial covers both side
orientations, every probe coordinate and every pivot list.
-/

namespace Erdos571Clean

open Finset MvPolynomial SimpleGraph Erdos571Incidence
noncomputable section

abbrev KeyIndex (B P : ℕ) := Fin B ⊕ Fin P
abbrev Scalars (B P m : ℕ) := Coeff (KeyIndex B P) (B-P) m
abbrev HostVertex (E : Type) (B P : ℕ) := (Fin B → E) ⊕ (Fin P → E) × (Fin (B-P) → E)

def hostSide {A U : Type} : A ⊕ U → Bool := Sum.elim (fun _ => false) (fun _ => true)

def blocks {B P : ℕ} (h : P ≤ B) : Fin P ⊕ Fin (B-P) ≃ Fin B :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

def coords {E : Type} {B P : ℕ} (h : P ≤ B) : HostVertex E B P → Fin B → E :=
  Sum.elim id fun p => Sum.elim p.1 p.2 ∘ (blocks h).symm

section Hosts
variable {B P m : ℕ} {E : Type}

@[simp] theorem coords_left (h : P ≤ B) (v : Fin B → E) : coords h (.inl v) = v := rfl
@[simp] theorem coords_input (h : P ≤ B) (u : Fin P → E) (w : Fin (B-P) → E) (j) :
    coords h (.inr (u,w)) (blocks h (.inl j)) = u j := by simp [coords]
@[simp] theorem coords_output (h : P ≤ B) (u : Fin P → E) (w : Fin (B-P) → E) (j) :
    coords h (.inr (u,w)) (blocks h (.inr j)) = w j := by simp [coords]

theorem vertex_ext (h : P ≤ B) {x y : HostVertex E B P} (hs : hostSide x = hostSide y)
    (he : coords h x = coords h y) : x = y := by
  rcases x with x | ⟨u,w⟩ <;> rcases y with y | ⟨u',w'⟩
  · exact congrArg Sum.inl he
  · contradiction
  · contradiction
  · apply congrArg Sum.inr; apply Prod.ext
    · exact funext fun j => by simpa using congrFun he (blocks h (.inl j))
    · exact funext fun j => by simpa using congrFun he (blocks h (.inr j))

def edgeKey (h : P ≤ B) (x y : HostVertex E B P) : KeyIndex B P → E :=
  Sum.elim (coords h x) (fun j => coords h y (blocks h (.inl j)))

@[simp] theorem edgeKey_pair (h : P ≤ B) (x : Fin B → E) (u : Fin P → E) (w : Fin (B-P) → E) :
    edgeKey h (.inl x) (.inr (u,w)) = Sum.elim x u := by
  funext k; cases k <;> simp [edgeKey]

variable [Field E]

/-- Use the original incidence file's exact-edge-count host. -/
abbrev rule (c : Scalars B P m → E) := polynomialRule (fun l e => c (l,e))
abbrev fieldGraph (c : Scalars B P m → E) := host (rule c)

theorem hostSide_adj {A U W : Type} {f : A → U → W} {x y} (h : (host f).Adj x y) :
    hostSide x ≠ hostSide y := by
  cases x <;> cases y <;> simp_all [hostSide,host]

private theorem decode_edge {c : Scalars B P m → E} {x y : HostVertex E B P}
    (hs : hostSide x = false) (ha : (fieldGraph c).Adj x y) :
    ∃ v u, x = .inl v ∧ y = .inr (u,rule c v u) := by
  rcases x with v | v
  · rcases y with v' | ⟨u,w⟩
    · exact ha.elim
    · change rule c v u = w at ha
      exact ⟨v,u,rfl,congrArg (fun z => Sum.inr (u,z)) ha.symm⟩
  · contradiction

theorem key_unique (h : P ≤ B) {c : Scalars B P m → E} {x y x' y' : HostVertex E B P}
    (hs : hostSide x = false) (ha : (fieldGraph c).Adj x y)
    (hs' : hostSide x' = false) (ha' : (fieldGraph c).Adj x' y')
    (hk : edgeKey h x y = edgeKey h x' y') : x = x' ∧ y = y' := by
  obtain ⟨v,u,rfl,rfl⟩ := decode_edge hs ha
  obtain ⟨v',u',rfl,rfl⟩ := decode_edge hs' ha'
  simp only [edgeKey_pair] at hk
  obtain rfl : v = v' := funext fun j => congrFun hk (.inl j)
  obtain rfl : u = u' := funext fun j => congrFun hk (.inr j)
  exact ⟨rfl,rfl⟩

theorem key_equation (h : P ≤ B) {c : Scalars B P m → E} {x y : HostVertex E B P}
    (hs : hostSide x = false) (ha : (fieldGraph c).Adj x y) (l : Fin (B-P)) :
    ∑ e : Col (KeyIndex B P) m, c (l,e) * ∏ k, edgeKey h x y k ^ (e k).val =
      coords h y (blocks h (.inr l)) := by
  obtain ⟨v,u,rfl,rfl⟩ := decode_edge hs ha
  rw [coords_output, edgeKey_pair]; rfl

end Hosts

namespace Template
variable {r a b B P s : ℕ} (T : Template r a b)

abbrev Slot (r a s B : ℕ) := PowerVertex r a s × Fin B

private def src (rev : Bool) (i : Fin (s*b)) :=
  (if rev then T.rightAt else T.leftAt) (finProdFinEquiv.symm i)
private def dst (rev : Bool) (i : Fin (s*b)) :=
  (if rev then T.leftAt else T.rightAt) (finProdFinEquiv.symm i)

private theorem oriented_adj (rev : Bool) (i : Fin (s*b)) : (T.power s).Adj (T.src rev i) (T.dst rev i) := by
  cases rev
  · exact T.power_adj_ends _
  · exact (T.power_adj_ends _).symm

private theorem oriented_inj (rev : Bool) :
    Function.Injective fun i : Fin (s*b) => (T.src rev i,T.dst rev i) := by
  cases rev
  · exact T.power_ends_injective.comp finProdFinEquiv.symm.injective
  · intro i j he
    exact finProdFinEquiv.symm.injective (T.power_ends_injective (congrArg Prod.swap he))

/-- Formal indices for *one* orientation and *one* projection. All edges
incident to a given vertex refer to the same slots. -/
def layout (h : P ≤ B) (star : Fin a) (rev : Bool) (j : Fin B) :
    Layout (Slot r a s B) (KeyIndex B P) (B-P) (s*b) s where
  key i := Sum.elim (fun k => (T.src rev i,k)) (fun k => (T.dst rev i,blocks h (.inl k)))
  rhs i l := (T.dst rev i,blocks h (.inr l))
  probe i := (.inr (i,star),j)

private def point {E : Type} [Field E] (h : P ≤ B) {m : ℕ} {c : Scalars B P m → E}
    (g : (T.power s).Copy (fieldGraph c)) (p : Slot r a s B) := coords h (g p.1) p.2

private theorem layout_realized {E : Type} [Field E] (h : P ≤ B) (star : Fin a)
    (c : Scalars B P (s*b) → E) (g : (T.power s).Copy (fieldGraph c))
    (rev : Bool) (hs : ∀ i, hostSide (g (T.src rev i)) = false) (j : Fin B) :
    let L := T.layout (s := s) h star rev j
    L.Fits (T.point h g) c ∧ Function.Injective (fun i k => T.point h g (L.key i k)) := by
  let L := T.layout (s := s) h star rev j
  let x := T.point h g
  have hk (i : Fin (s*b)) : (fun k => x (L.key i k)) = edgeKey h (g (T.src rev i)) (g (T.dst rev i)) := by
    funext k; cases k <;> rfl
  have ha (i) := g.toHom.map_adj (T.oriented_adj rev i)
  constructor
  · intro i l
    change (∑ e : Col (KeyIndex B P) (s*b), c (l,e) * ∏ k, (fun u => x (L.key i u)) k ^ (e k).val) = _
    rw [hk]; exact key_equation h (hs i) (ha i) l
  · intro i i' he
    change (fun k => x (L.key i k)) = (fun k => x (L.key i' k)) at he
    rw [hk, hk] at he
    obtain ⟨he₁,he₂⟩ := key_unique h (hs i) (ha i) (hs i') (ha i') he
    exact T.oriented_inj rev (Prod.ext (g.injective he₁) (g.injective he₂))

/-- One fixed polynomial for the `B*r+1`-copy test, with the base field
chosen *before* the eventual host orders. The input copy need not preserve
labels or colours: its orientation is obtained from connectivity. -/
theorem master_relation (F : Type) [Field F] (hc : T.graph.Preconnected) (hr : 0 < r)
    (star : Fin a) (hb : 0 < b) (h : P ≤ B) (balance : B*a = (B-P)*b) :
    let s := B*r+1
    ∃ Q : MvPolynomial (Obs (KeyIndex B P) (B-P) (s*b) s) F, Q ≠ 0 ∧
    ∀ (E : Type) [Field E] (emb : F →+* E) (c : Scalars B P (s*b) → E)
      (g : (T.power s).Copy (fieldGraph c)) (j : Fin B),
      eval₂Hom emb (Sum.elim (fun i => coords h (g (.inr (i,star))) j) c) Q = 0 := by
  classical
  let s := B*r+1
  have hs : 0 < s := Nat.succ_pos _
  have hcnt : Fintype.card (Slot r a s B) + 1 = s + (B-P) * (s*b) := by
    simp only [Slot, PowerVertex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    calc (r+s*a)*B+1 = (B*r+1)+s*(B*a) := by ring
         _ = s + (B-P)*(s*b) := by rw [balance]; ring
  let L (z : Bool × Fin B) := T.layout (s := s) h star z.1 z.2
  choose q hn hq using fun z => (L z).relation F (Nat.mul_pos hs hb) hcnt
  refine ⟨∏ z, q z, prod_ne_zero_iff.mpr (fun z _ => hn z), ?_⟩
  intro E _ emb c g j
  obtain ⟨rev,ho⟩ := colors_rigid (T.power_preconnected hc hr hs) (.inl ⟨0,hr⟩)
    (T.side ∘ forget) (hostSide ∘ g) (fun a => T.side_adj a)
    (fun a => hostSide_adj (g.toHom.map_adj a))
  have hs' (i) : hostSide (g (T.src (s := s) rev i)) = false := by
    have hh := ho (T.src (s := s) rev i)
    cases rev <;>
      simpa only [src,leftAt,rightAt,Function.comp_apply,forget_slice,T.side_left,T.side_right,
        Bool.false_eq_true, if_false, if_true, Bool.not_true] using hh
  obtain ⟨hf,hi⟩ := T.layout_realized h star c g rev hs' j
  rw [map_prod,prod_eq_zero_iff]
  exact ⟨(rev,j),mem_univ _, hq (rev,j) E emb (T.point h g) c hf hi⟩

end Template
end
end Erdos571Clean
