import Submission.E713.ConcentratedFocus

/-! # Iterating the star construction

The first family's leaves all see the surviving pool in the certification
relation. The second family's leaves are chosen from this pool. Vertices of
both families, centers as well as leaves, are reserved without repetitions.
-/
namespace E713.Pack.Conc
open SimpleGraph Finset
open scoped Classical

variable {V I : Type*} {G : SimpleGraph V} [Fintype I]

noncomputable def HostStar.foot (s : HostStar G I) := univ.map s.lab

theorem HostStar.mem_foot (s : HostStar G I) (i : Option I) : s.lab i ∈ s.foot := mem_map_of_mem _ (mem_univ _)

theorem HostStar.fresh {s : HostStar G I} {Z : Finset V} (h : ∀ i, s.lab i ∉ Z) : Disjoint s.foot Z := by
  refine Finset.disjoint_left.mpr ?_; intro z hz; obtain ⟨i,_,rfl⟩ := mem_map.mp hz; exact h i

structure Family (G : SimpleGraph V) (I : Type*) [Fintype I] (n : ℕ) where
  stars : Finset (HostStar G I)
  count : stars.card = n
  apart : (stars : Set (HostStar G I)).PairwiseDisjoint HostStar.foot

namespace Family
variable {n : ℕ} (A : Family G I n)

noncomputable def used := A.stars.biUnion HostStar.foot

theorem mem_used {s : HostStar G I} (hs : s ∈ A.stars) (i : Option I) : s.lab i ∈ A.used :=
  mem_biUnion.mpr ⟨s,hs,s.mem_foot i⟩

theorem size_used : A.used.card ≤ n*(Fintype.card I+1) := card_biUnion_le.trans (by
  simp [HostStar.foot,A.count])

def empty : Family G I 0 := ⟨∅,rfl,by simp⟩

noncomputable def push (s : HostStar G I) (fresh : Disjoint s.foot A.used) : Family G I (n+1) where
  stars := insert s A.stars
  count := by
    have hn : s ∉ A.stars := fun h => disjoint_left.mp fresh (s.mem_foot none) (A.mem_used h none)
    rw [card_insert_of_notMem hn,A.count]
  apart := by
    rw [coe_insert,Set.pairwiseDisjoint_insert]; exact ⟨A.apart,fun j hj _ => disjoint_of_subset_right (subset_biUnion_of_mem _ hj) fresh⟩

@[simp] theorem used_push (s : HostStar G I) (fresh : Disjoint s.foot A.used) :
    (A.push s fresh).used = s.foot ∪ A.used := biUnion_insert ..

end Family

variable [Fintype V]

/-- Reciprocal surviving density after `n` focusings, initially the minimum-degree bound. -/
def denom (K D k : ℕ) : ℕ → ℕ
  | 0 => D
  | n+1 => nextDen K D k (denom K D k n)

theorem first_family {K R D M : ℕ} (win : Window G R K) (P : Pool G R K D M) (hR : 0 < R) (hD : 0 < D)
    (n : ℕ) (hM : (2*D)*D*(fanout K D (Fintype.card I)+2*(n*(Fintype.card I+1)))*K^2 < M) :
    ∃ A : Family G I n, ∃ Q ⊆ P.S, R ≤ denom K D (Fintype.card I) n * Q.card ∧
      ∀ s ∈ A.stars, ∀ i x, x ∈ Q → P.F (s.lab (some i)) x := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := P.nonempty
    refine ⟨.empty,P.S,Subset.rfl,(P.degree x hx).trans (Nat.mul_le_mul_left D (card_filter_le ..)),?_⟩
    simp [Family.empty]
  | succ n ih =>
    have hM' : (2*D)*D*(fanout K D (Fintype.card I)+2*(n*(Fintype.card I+1)))*K^2 < M := by
      apply lt_of_le_of_lt _ hM; gcongr; omega
    obtain ⟨A,Q,sub,size,link⟩ := ih hM'
    obtain ⟨s,fresh,Q',sub',size',link'⟩ := focus_star win P hR hD hM' sub size A.used A.size_used
    refine ⟨A.push s (HostStar.fresh fresh),Q',sub'.trans sub,size',?_⟩
    intro u hu i x hx; rcases mem_insert.mp hu with rfl|hu
    · exact link' i x hx
    · exact link u hu i x (sub' hx)

theorem second_family {K R D M B t : ℕ} (win : Window G R K) (P : Pool G R K D M) (hR : 0 < R)
    {Q : Finset V} (sub : Q ⊆ P.S) (size : R ≤ B*Q.card) (Z : Finset V) (ht : Z.card ≤ t)
    (n : ℕ) (hM : B*D*(Fintype.card I+2*(t+n*(Fintype.card I+1)))*K^2 < M) :
    ∃ A : Family G I n, Disjoint A.used Z ∧ ∀ s ∈ A.stars, ∀ i, s.lab (some i) ∈ Q := by
  induction n with
  | zero => exact ⟨.empty,by simp [Family.empty,Family.used],by simp [Family.empty]⟩
  | succ n ih =>
    have hM' : B*D*(Fintype.card I+2*(t+n*(Fintype.card I+1)))*K^2 < M := by
      apply lt_of_le_of_lt _ hM; gcongr; omega
    obtain ⟨A,old,mem⟩ := ih hM'
    obtain ⟨s,fresh,mem'⟩ := plain_star win P hR hM' sub size (Z ∪ A.used) ((card_union_le ..).trans (Nat.add_le_add ht A.size_used))
    obtain ⟨out,apart⟩ := disjoint_union_right.mp (HostStar.fresh fresh)
    refine ⟨A.push s apart,by rw [Family.used_push]; exact disjoint_union_left.mpr ⟨out,old⟩,?_⟩
    intro u hu i; rcases mem_insert.mp hu with rfl|hu
    · exact mem' i
    · exact mem u hu i

/-- A uniform strict multiplicity threshold for two named families. -/
def bankCost (K D k : ℕ) : ℕ :=
  (2*D)*D*(fanout K D k+2*(k*(k+1)))*K^2 +
  denom K D k k*D*(k+2*(k*(k+1)+k*(k+1)))*K^2

/-- Index both families injectively. All pairs of leaves across them are related. -/
theorem banks {K R D M : ℕ} (win : Window G R K) (P : Pool G R K D M) (hR : 0 < R) (hD : 0 < D)
    (hM : bankCost K D (Fintype.card I) < M) :
    ∃ g : (Bool × I × Option I) ↪ V,
      (∀ b j i, G.Adj (g (b,j,none)) (g (b,j,some i))) ∧
      ∀ a i b j, P.F (g (false,a,some i)) (g (true,b,some j)) := by
  let k := Fintype.card I
  unfold bankCost at hM
  obtain ⟨A,Q,sub,size,links⟩ := first_family (I := I) win P hR hD k (by dsimp only [k]; omega)
  obtain ⟨B,sep,leaves⟩ := second_family (I := I) win P hR sub size A.used A.size_used k (by dsimp only [k]; omega)
  have index (C : Family G I k) : ∃ f : I ↪ HostStar G I, ∀ i, f i ∈ C.stars := by
    obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset C.count.ge
    exact ⟨f,fun i => hf ⟨i,rfl⟩⟩
  obtain ⟨a,ha⟩ := index A; obtain ⟨b,hb⟩ := index B
  let pack (f : I ↪ HostStar G I) (z : I × Option I) := (f z.1).lab z.2
  have inj (C : Family G I k) (f : I ↪ HostStar G I) (hf : ∀ i, f i ∈ C.stars) : Function.Injective (pack f) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    change (f i).lab x = (f j).lab y at he
    by_cases h : i = j
    · subst j; exact congrArg (Prod.mk i) ((f i).lab.injective he)
    · exact (disjoint_left.mp (C.apart (hf i) (hf j) (f.injective.ne h)) ((f i).mem_foot x)
        (he.symm ▸ (f j).mem_foot y)).elim
  have cross (u v : I × Option I) : pack a u ≠ pack b v := by
    intro he; change (a u.1).lab u.2 = (b v.1).lab v.2 at he
    exact Finset.disjoint_left.mp sep (B.mem_used (hb v.1) v.2) (he ▸ A.mem_used (ha u.1) u.2)
  let g : (Bool × I × Option I) ↪ V := ⟨fun (e,z) => Gadget.pick (pack a z) (pack b z) e, by
    rintro ⟨(_|_),u⟩ ⟨(_|_),v⟩ he
    · exact congrArg (Prod.mk false) (inj A a ha he)
    · exact (cross u v he).elim
    · exact (cross v u he.symm).elim
    · exact congrArg (Prod.mk true) (inj B b hb he)⟩
  refine ⟨g,?_,fun i j i' j' => links _ (ha i) j _ (leaves _ (hb i') j')⟩
  rintro (_|_) j i; exact (a j).adj i; exact (b j).adj i

end E713.Pack.Conc
