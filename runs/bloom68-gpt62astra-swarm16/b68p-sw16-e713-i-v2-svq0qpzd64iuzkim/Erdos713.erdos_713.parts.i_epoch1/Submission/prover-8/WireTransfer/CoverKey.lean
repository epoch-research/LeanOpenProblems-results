import Submission.WireTransfer.GeoBase

/-! # Conditional finite encodings for incidence counts

`Key n F` supplies n codes, with equal codes implying the relation `F`.
In particular `F` may be an implication: an entry can then be decoded once
other entries are known. Combining entries multiplies the budgets.
-/

namespace Erdos713.WGeo.Cover

variable {X A P : Type*} {q k m n : ℕ} {R : P → P → Prop}

private noncomputable def pack (A : Type*) [Finite A] {n : ℕ} (h : Nat.card A ≤ n) : A ↪ Fin n :=
  (Finite.equivFin A).toEmbedding.trans (Fin.castLEEmb h)

def Key (k : ℕ) (F : X → X → Prop) : Prop := ∃ f : X → Fin k, ∀ x y, f x = f y → F x y

namespace Key

variable {F G : X → X → Prop}

theorem ofFun [Finite A] (f : X → A) (hA : Nat.card A ≤ k) (hf : ∀ x y, f x = f y → F x y) :
    Key k F := ⟨_, fun x y e => hf x y ((pack A hA).injective e)⟩

theorem and (h : Key k F) (h' : Key m G) : Key (k*m) (fun x y => F x y ∧ G x y) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  exact ofFun (fun x => (f x, g x)) (by simp) (fun x y e =>
    ⟨hf x y (congrArg Prod.fst e), hg x y (congrArg Prod.snd e)⟩)

theorem map (h : Key k F) (hh : ∀ x y, F x y → G x y) : Key k G := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f, fun x y e => hh x y (hf x y e)⟩

theorem card (h : Key k F) (hh : ∀ x y, F x y → x = y) : Nat.card X ≤ k := by
  obtain ⟨f,hf⟩ := h
  simpa using Nat.card_le_card_of_injective f (fun {x y} he => hh x y (hf x y he))

theorem free [Finite A] (hk : Nat.card A ≤ k) (f : X → A) : Key k (fun x y => f x = f y) :=
  ofFun f hk (fun _ _ h => h)

/-- Record a neighbor by a bounded ordinal in its neighbor set. -/
theorem nbr [Finite P] (d : DegreeBound R q) (a l : X → P) (ha : ∀ x, R (a x) (l x)) :
    Key q (fun x y => l x = l y → a x = a y) := by
  let f (t p : P) (hp : R p t) := pack {v // R v t} (d t) ⟨p, hp⟩
  refine ⟨fun x => f (l x) (a x) (ha x), ?_⟩
  intro x y e el
  dsimp only at e
  have aux (t t' v v' : P) (ht : R v t) (ht' : R v' t') (et : t = t')
      (ef : f t v ht = f t' v' ht') : v = v' := by
    subst t'
    exact congrArg Subtype.val ((pack {w // R w t} (d t)).injective ef)
  exact aux _ _ _ _ _ _ el e

theorem all (I : Type*) [Finite I] {F : I → X → X → Prop} (h : ∀ i, Key k (F i)) :
    Key (k^Nat.card I) (fun x y => ∀ i, F i x y) := by
  classical choose f hf using h
  exact ofFun (fun x i => f i x) (by simp [Nat.card_fun]) (fun x y e i => hf i x y (congrFun e i))

end Key

/-- Predicate-count interface to union bounds. -/
def Budget (s : X → Prop) (n : ℕ) := Nat.card {x // s x} ≤ n

namespace Budget

variable {s t : X → Prop}

theorem mono [Finite X] (h : ∀ x, s x → t x) (ht : Budget t n) : Budget s n :=
  (Nat.card_le_card_of_injective (fun x : {x // s x} => (⟨x.val, h _ x.property⟩ : {x // t x}))
    (fun _ _ he => Subtype.ext (congrArg (Subtype.val (p := t)) he))).trans ht


theorem or (hs : Budget s m) (ht : Budget t n) : Budget (fun x => s x ∨ t x) (m+n) :=
  (Set.ncard_union_le (s : Set X) (t : Set X)).trans (Nat.add_le_add hs ht)

theorem indexed {I : Type*} [Fintype I] {f : I → X → Prop} (h : ∀ i, Budget (f i) n) :
    Budget (fun x => ∃ i, f i x) (Fintype.card I * n) := by
  classical
  change ({x | ∃ i, f i x} : Set X).ncard ≤ _
  rw [show {x | ∃ i, f i x} = ⋃ i, (f i : Set X) by ext x; exact Set.mem_iUnion.symm]
  exact (Set.ncard_iUnion_le_of_fintype _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq
    (by simp))

end Budget

/-- A center equal or incident to a specified original label has at most `2*q` options. -/
theorem nearCap [Finite P] (hq : 0 < q) (d : DegreeBound R q) :
    DegreeBound (fun a l => a = l ∨ R a l) (2*q) := by
  intro l
  have h : Budget (fun a => a = l) 1 := by
    change ({a | a = l} : Set P).ncard ≤ 1
    simp
  exact (h.or (show Budget (fun a => R a l) q from d l)).trans (by omega)

end Erdos713.WGeo.Cover
