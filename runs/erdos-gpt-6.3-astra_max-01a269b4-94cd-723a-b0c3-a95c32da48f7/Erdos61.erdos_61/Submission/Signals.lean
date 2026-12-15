import Submission.Locks
import Submission.Traces

/-!
# Adjacency certificates from locked pairs

The certificate for the color of `x,y` consists of a small sample of probes (not
including `x` or `y`) and the bits read by `x` at those probes. For each fixed `y`,
if there are sufficiently many sample points without certificates, we can lock a
pattern on these and extend it by a vertex with arbitrary prescribed bits.
-/

namespace Erdos61

open Function SimpleGraph Finset

variable {X I V : Type}

/-- Distinguishing the distinguished vertices by the other positions. -/
def Separated (A : SimpleGraph X) (e : I ↪ X) : Prop :=
  ∀ i j, i ≠ j → ∃ w, w ≠ e i ∧ w ≠ e j ∧ ¬(A.Adj (e i) w ↔ A.Adj (e j) w)

namespace Age

/-- For some vertex of a member, both colors occur on pairs with that vertex. -/
def Mixed (C : Age) : Prop :=
  ∃ (X : Type) (_ : Finite X) (B : SimpleGraph X), C.has B ∧
    ∃ z a b, B.Adj z a ∧ z ≠ b ∧ ¬B.Adj z b

variable (C : Age)

lemma lock_separated [Finite I] {P : SimpleGraph I} (hc : C.Mixed) (hp : C.has P) :
    ∃ (X : Type) (_ : Fintype X) (A : SimpleGraph X) (e : I ↪ X),
      C.has A ∧ P = A.comap e ∧ Separated A e ∧ ∀ i j, C.Locked A (e i) (e j) := by
  classical
  obtain ⟨Y,_,B,hB,z,a,b,ha,hb,hb'⟩ := hc
  obtain ⟨X,hX,A,g,hA,hg,hl⟩ := C.lock_all (C.lex hp hB)
  let f : I ↪ I × Y := ⟨fun i => (i,z),fun _ _ he => congrArg Prod.fst he⟩
  have h (u v : I × Y) : A.Adj (g u) (g v) ↔ (lexGraph P B).Adj u v := by
    rw [hg]
    rfl
  refine ⟨X,Fintype.ofFinite X,A,f.trans g,hA,?_,?_,fun i j => hl (f i) (f j)⟩
  · ext i j
    change P.Adj i j ↔ A.Adj (g (i,z)) (g (j,z))
    rw [h]
    simp [lexGraph]
  · intro i j hij
    change ∃ w, w ≠ g (i,z) ∧ w ≠ g (j,z) ∧ ¬(A.Adj (g (i,z)) w ↔ A.Adj (g (j,z)) w)
    by_cases hji : P.Adj j i
    · refine ⟨g (i,b),g.injective.ne (fun he => hb (congrArg Prod.snd he.symm)),
        g.injective.ne (fun he => hij (congrArg Prod.fst he)),?_⟩
      rw [h,h]
      simp [lexGraph,hb',hji]
    · refine ⟨g (i,a),g.injective.ne (fun he => ha.ne (congrArg Prod.snd he.symm)),
        g.injective.ne (fun he => hij (congrArg Prod.fst he)),?_⟩
      rw [h,h]
      simp [lexGraph,ha,hji,hij.symm]

variable {A : SimpleGraph X} {G : SimpleGraph V} {e : I ↪ X} {f : X ↪ V} {u : I → V}

/-- `u i` can individually replace `f (e i)` without changing any of the incidences. -/
def Replacements (A : SimpleGraph X) (e : I ↪ X) (G : SimpleGraph V)
    (f : X ↪ V) (u : I → V) : Prop :=
  ∀ i w, w ≠ e i → u i ≠ f w ∧ (G.Adj (u i) (f w) ↔ A.Adj (e i) w)

omit C in
lemma Replacements.injective (hr : Replacements A e G f u) (hs : Separated A e) :
    Injective u := by
  intro i j hij
  by_contra hn
  obtain ⟨w,hi,hj,hw⟩ := hs i j hn
  apply hw
  rw [← (hr i w hi).2,← (hr j w hj).2,hij]

omit C in
private lemma replaced_pair (hr : Replacements A e G f u) {i j : I} (hij : i ≠ j)
    (hu : Injective u) :
    ∃ g : X ↪ V, g (e i) = u i ∧ g (e j) = u j ∧
      ∀ w, w ≠ e i → w ≠ e j → g w = f w := by
  classical
  let v (x : X) := if x = e i then u i else if x = e j then u j else f x
  have hv : Injective v := by
    intro x y he
    have h (r : I) (w : X) (he' : u r = f w) : w = e r :=
      by_contra fun hn => (hr r w hn).1 he'
    have h1 := h i x
    have h2 := h i y
    have h3 := h j x
    have h4 := h j y
    have h5 := hu.ne hij
    have h6 : f x = f y → x = y := fun h => f.injective h
    unfold v at he
    split_ifs at he <;> grind
  refine ⟨⟨v,hv⟩,?_,?_,?_⟩
  · change v (e i) = _
    simp [v]
  · change v (e j) = _
    simp [v,e.injective.ne hij.symm]
  · intro w hw hw'
    change v w = _
    simp [v,hw,hw']

/-- Locking converts valid single replacements into arbitrary simultaneous replacements. -/
theorem simultaneous [Finite X] (hl : ∀ i j, C.Locked A (e i) (e j))
    (hs : Separated A e) (hG : ∀ g : X ↪ V, C.has (G.comap g)) (hf : A = G.comap f)
    (hr : Replacements A e G f u) : A.comap e = G.comap (⟨u,hr.injective hs⟩ : I ↪ V) := by
  ext i j
  by_cases hij : i = j
  · subst i; simp
  obtain ⟨g,hi,hj,hg⟩ := replaced_pair hr hij (hr.injective hs)
  have hm (x y : X) (h1 : y ≠ e i) (h2 : y ≠ e j) : A.Adj x y ↔ G.Adj (g x) (g y) := by
    rw [hg y h1 h2]
    by_cases h : x = e i
    · subst x; rw [hi]; exact (hr i _ h1).2.symm
    by_cases h' : x = e j
    · subst x; rw [hj]; exact (hr j _ h2).2.symm
    rw [hg x h h',hf]
    rfl
  have hc : Change A (G.comap g) (e i) (e j) := by
    intro x y hxy
    rw [comap_adj]
    by_cases hx : x = e i ∨ x = e j
    · by_cases h : x = y
      · simp [h]
      exact hm x y (by grind) (by grind)
    rw [A.adj_comm,G.adj_comm]
    exact hm y x (by grind) (by grind)
  change A.Adj (e i) (e j) ↔ G.Adj (u i) (u j)
  rw [← hi,← hj]
  exact hl i j _ (hG g) hc

end Age

/-- Knowing the adjacencies of `x` to a small subset of `T` suffices to determine
its adjacency to `y`. Replacement vertices must be distinct from the probes. -/
def Certified (G : SimpleGraph V) (T : Finset V) (m : ℕ) (x y : V) : Prop :=
  ∃ S ⊆ T, #S ≤ m ∧ x ∉ S ∧ y ∉ S ∧
    ∀ z, z ≠ y → z ∉ S → (∀ w ∈ S, G.Adj z w ↔ G.Adj x w) → (G.Adj z y ↔ G.Adj x y)

namespace Age

variable (C : Age)

/-- A fixed extension of `P` forces all additional-vertex traces on `P`, provided the
vertices in the extension have no small certificates for the additional vertex. -/
theorem signal_pattern [Finite I] (hc : C.Mixed) {P : SimpleGraph I} (hp : C.has P) :
    ∃ (X : Type) (_ : Fintype X) (A : SimpleGraph X), C.has A ∧
      ∀ {V : Type} {G : SimpleGraph V}, (∀ g : X ↪ V, C.has (G.comap g)) →
      ∀ (T : Finset V) (y : V) (f : X ↪ V), A = G.comap f →
        (∀ u, f u ∈ T ∧ f u ≠ y ∧ ¬Certified G T (Fintype.card X) (f u) y) →
        ∀ c : I → Bool, WithTrace P G c := by
  classical
  obtain ⟨X,hX,A,e,hA,he,hs,hl⟩ := C.lock_separated hc hp
  refine ⟨X,hX,A,hA,?_⟩
  intro V G hG T y f hf ht c
  have h (i : I) : ∃ z, z ≠ y ∧ (G.Adj z y ↔ c i = true) ∧
      ∀ w, w ≠ e i → z ≠ f w ∧ (G.Adj z (f w) ↔ A.Adj (e i) w) := by
    by_cases he' : G.Adj (f (e i)) y ↔ c i = true
    · exact ⟨_,(ht _).2.1,he',fun _ hw => ⟨f.injective.ne hw.symm,by rw [hf]; rfl⟩⟩
    let S := (univ.erase (e i)).map f
    have hS : S ⊆ T := by
      intro z hz
      obtain ⟨w,_,rfl⟩ := mem_map.mp hz
      exact (ht w).1
    have hS' : #S ≤ Fintype.card X := by
      unfold S
      rw [card_map]
      exact card_le_univ _
    have hi : f (e i) ∉ S := by simp [S]
    have hy : y ∉ S := by
      intro hy'
      obtain ⟨w,_,hw⟩ := mem_map.mp hy'
      exact (ht w).2.1 hw
    by_contra hn
    apply (ht (e i)).2.2
    refine ⟨S,hS,hS',hi,hy,?_⟩
    intro z hz hz' hw
    by_contra hh
    have hc' : G.Adj z y ↔ c i = true := by tauto
    apply hn
    refine ⟨z,hz,hc',?_⟩
    intro w hw'
    have hw'' : f w ∈ S := mem_map.mpr ⟨w,mem_erase.mpr ⟨hw',mem_univ _⟩,rfl⟩
    exact ⟨fun heq => hz' (heq.symm ▸ hw''),(hw _ hw'').trans (by rw [hf]; rfl)⟩
  choose u hu using h
  have hr : Replacements A e G f u := fun i => (hu i).2.2
  exact ⟨⟨u,hr.injective hs⟩,he.trans (C.simultaneous hl hs hG hf hr),y,
    fun i => (hu i).1,fun i => (hu i).2.1⟩

end Age
end Erdos61
