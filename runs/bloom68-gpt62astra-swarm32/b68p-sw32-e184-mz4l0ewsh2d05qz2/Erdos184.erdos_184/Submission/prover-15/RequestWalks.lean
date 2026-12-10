import FormalConjecturesUtil

/-! # Routing along a chain of inter-block proxy edges

There is one local request per visit of the simple block path to a block. Its two
terminals are either one of the original endpoints or a head of a proxy. Distinct
proxy requests use distinct edges, which controls the total incidence load.
-/
noncomputable section
namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical
universe uI uV uK

namespace RequestWalk

variable {I : Type uI} {V : Type uV} {K : Type uK}

abbrev Visit (n : I → ℕ) := (i : I) × Fin (n i + 1)
abbrev Hop (n : I → ℕ) := (i : I) × Fin (n i)

/-- The incoming terminal at each visit (the start, or a proxy head). -/
def enter {n : I → ℕ} (a : I → V) (head : Hop n → V) (v : Visit n) : V :=
  Fin.cases (a v.1) (fun h => head ⟨v.1,h⟩) v.2

/-- The outgoing terminal at each visit (a proxy tail, or the final endpoint). -/
def exit {n : I → ℕ} (b : I → V) (tail : Hop n → V) (v : Visit n) : V :=
  Fin.lastCases (b v.1) (fun h => tail ⟨v.1,h⟩) v.2

@[simp] lemma enter_zero {n : I → ℕ} (a : I → V) (head : Hop n → V) (i : I) :
    enter a head ⟨i,0⟩ = a i := by simp [enter]
@[simp] lemma enter_succ {n : I → ℕ} (a : I → V) (head : Hop n → V) (i : I) (j : Fin (n i)) :
    enter a head ⟨i,j.succ⟩ = head ⟨i,j⟩ := by simp [enter]
@[simp] lemma exit_last {n : I → ℕ} (b : I → V) (tail : Hop n → V) (i : I) :
    exit b tail ⟨i,Fin.last _⟩ = b i := by simp [exit]
@[simp] lemma exit_castSucc {n : I → ℕ} (b : I → V) (tail : Hop n → V) (i : I) (j : Fin (n i)) :
    exit b tail ⟨i,j.castSucc⟩ = tail ⟨i,j⟩ := by simp [exit]

lemma card_enter [Fintype I] {n : I → ℕ} (a : I → V) (head : Hop n → V) (v : V) :
    (univ.filter (fun r => enter a head r = v)).card =
    (univ.filter (fun i => a i = v)).card + (univ.filter (fun h => head h = v)).card := by
  rw [card_filter, card_filter, card_filter, Fintype.sum_sigma, Fintype.sum_sigma]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp

lemma card_exit [Fintype I] {n : I → ℕ} (b : I → V) (tail : Hop n → V) (v : V) :
    (univ.filter (fun r => exit b tail r = v)).card =
    (univ.filter (fun i => b i = v)).card + (univ.filter (fun h => tail h = v)).card := by
  rw [card_filter, card_filter, card_filter, Fintype.sum_sigma, Fintype.sum_sigma]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_castSucc]
  simp [add_comm]

/-- Concatenating local walks separated by single joining edges. -/
theorem stitch {G : SimpleGraph V} (n : ℕ) (l r : Fin (n+1) → V)
    (p : ∀ j, G.Walk (l j) (r j)) (h : ∀ j : Fin n, G.Adj (r j.castSucc) (l j.succ)) :
    ∃ w : G.Walk (l 0) (r (Fin.last n)),
      (∀ x ∈ w.support, ∃ j, x ∈ (p j).support) ∧
      (∀ e ∈ w.edges, (∃ j, e ∈ (p j).edges) ∨ (∃ j : Fin n, e = s(r j.castSucc, l j.succ))) := by
  induction n with
  | zero =>
    refine ⟨p 0, fun x hx => ⟨0,hx⟩, fun e he => .inl ⟨0,he⟩⟩
  | succ n ih =>
    obtain ⟨w,hwV,hwE⟩ := ih (fun j => l j.succ) (fun j => r j.succ)
      (fun j => p j.succ) (fun j => h j.succ)
    have h0 : G.Adj (r 0) (l (Fin.succ (0 : Fin (n+1)))) := h 0
    refine ⟨(p 0).append (.cons h0 w), ?_, ?_⟩
    · intro x hx
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hx
      rcases hx with hx|hx|hx
      · exact ⟨0,hx⟩
      · exact ⟨0,hx ▸ (p 0).end_mem_support⟩
      · obtain ⟨j,hj⟩ := hwV x hx
        exact ⟨j.succ,hj⟩
    · intro e he
      rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons] at he
      rcases he with he|he|he
      · exact Or.inl ⟨0,he⟩
      · exact Or.inr ⟨0,he⟩
      · rcases hwE e he with ⟨j,hj⟩|⟨j,hj⟩
        · exact Or.inl ⟨j.succ,hj⟩
        · exact Or.inr ⟨j.succ,hj⟩

lemma orient_proxy (f : V → K) (e : Sym2 V) {x y : K} (he : Sym2.map f e = s(x,y)) :
    ∃ l r, s(l,r) = e ∧ f l = x ∧ f r = y := by
  induction e using Sym2.ind with | h v w =>
  rcases Sym2.eq_iff.mp he with hv|hv
  · exact ⟨v,w,rfl,hv⟩
  · exact ⟨w,v,Sym2.eq_swap,hv.2,hv.1⟩

section Proxies
variable {f : V → K} {a b : I → V} (q : ∀ i, (completeGraph K).Walk (f (a i)) (f (b i)))

abbrev Size (i : I) : ℕ := (q i).length
abbrev CHop := Hop (Size q)
abbrev CVisit := Visit (Size q)

/-- A visit from the block walk's index corresponds to an unoriented edge in it. -/
def blockStep (h : CHop q) : {c : Sym2 K // c ∈ (q h.1).edges} :=
  ⟨s((q h.1).getVert h.2, (q h.1).getVert (h.2.val + 1)),
    ((q h.1).mk_mem_edges_iff_exists).mpr ⟨h.2,h.2.isLt,rfl⟩⟩

lemma blockStep_injective (hq : ∀ i, (q i).IsPath) :
    Function.Injective (fun h : CHop q => (⟨h.1,blockStep q h⟩ :
      (i : I) × {c : Sym2 K // c ∈ (q i).edges})) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  obtain rfl : i = i' := congrArg Sigma.fst h
  have he := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
  have hj : j.val < (q i).edges.length := by simp
  have hj' : j'.val < (q i).edges.length := by simp
  have hjj' := (hq i).isTrail.edges_nodup.getElem_inj_iff (i := j.val) (hi := hj)
    (j := j'.val) (hj := hj')
  have hval : j.val = j'.val := hjj'.mp (by simpa only [Walk.getElem_edges, blockStep] using he)
  rw [Fin.ext hval]

lemma card_visits [Fintype I] [Fintype K] (hq : ∀ i, (q i).IsPath) :
    Fintype.card (CVisit q) ≤ Fintype.card I * Fintype.card K := by
  rw [Fintype.card_sigma]
  simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset I) (fun i => Fintype.card (Fin (Size q i+1)))
    (Fintype.card K) (fun i _ => by simpa using Nat.succ_le_of_lt (hq i).length_lt)

end Proxies

/-- A set of distinct auxiliary edges in pools of incidence cap `L` can supply at
most `card C * L` terminals at any given vertex, on either side of the edges. -/
lemma pool_load {C H : Type*} [Fintype C] [Fintype H] (J : C → Finset (Sym2 V))
    (L : ℕ) (hL : ∀ c v, ((J c).filter (v ∈ ·)).card ≤ L)
    (e : H → Sym2 V) (he : Function.Injective e) (hJ : ∀ h, ∃ c, e h ∈ J c)
    (u : H → V) (hu : ∀ h, u h ∈ e h) (v : V) :
    (univ.filter (fun h => u h = v)).card ≤ Fintype.card C * L := by
  classical
  calc
    _ ≤ (univ.biUnion (fun c => (J c).filter (v ∈ ·))).card := by
      apply card_le_card_of_injOn e _ he.injOn
      intro h hh
      obtain ⟨c,hc⟩ := hJ h
      exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨hc,(mem_filter.mp hh).2 ▸ hu h⟩⟩
    _ ≤ _ := card_biUnion_le
    _ ≤ _ := by simpa using sum_le_card_nsmul univ _ L (fun c _ => hL c v)

/-- A simultaneous local routing oracle, used only on the specific finite type of
visits to blocks. The endpoint load is counted per request, even if the two
terminals coincide. Every internal vertex is reserved, and every edge used by
the oracle touches the reservation. -/
def IntraOracle.{r} (G : SimpleGraph V) (f : V → K) (T U : Finset V) (N D : ℕ) : Prop :=
  ∀ {R : Type r} [Fintype R] (s t : R → V), Fintype.card R ≤ N →
    (∀ r, s r ∈ T ∧ t r ∈ T) → (∀ r, f (s r) = f (t r)) →
    (∀ v, (univ.filter (fun r => s r = v ∨ t r = v)).card ≤ D) →
    ∃ (p : ∀ r, G.Walk (s r) (t r)),
      Pairwise (fun r j => Disjoint (p r).edges.toFinset (p j).edges.toFinset) ∧
      (∀ r v, v ∈ (p r).support → v = s r ∨ v = t r ∨ v ∈ U) ∧
      (∀ r e, e ∈ (p r).edges → ∃ v ∈ e, v ∈ U)

/-- Linked walks from prescribed endpoints, following distinct selected proxies
and using one local request at each block visit. These walks need not be simple;
erasing loops retains the disjointness and vertex/edge exclusions. -/
theorem closing_walks [Fintype I] [Fintype K] (G : SimpleGraph V) (f : V → K)
    (X T U : Finset V) (hXU : Disjoint X U) (hTU : Disjoint T U)
    (a b : I → V) (ha : ∀ i, a i ∈ T) (hb : ∀ i, b i ∈ T)
    (D L : ℕ) (hd : ∀ v, (univ.filter (fun i => a i = v)).card +
      (univ.filter (fun i => b i = v)).card ≤ D)
    (q : ∀ i, (completeGraph K).Walk (f (a i)) (f (b i))) (hq : ∀ i, (q i).IsPath)
    (J : Sym2 K → Finset (Sym2 V)) (hL : ∀ c v, ((J c).filter (v ∈ ·)).card ≤ L)
    (hJG : ∀ c e, e ∈ J c → e ∈ G.edgeSet)
    (hJf : ∀ c e, e ∈ J c → Sym2.map f e = c)
    (hJT : ∀ c e, e ∈ J c → ∀ v ∈ e, v ∈ T ∧ v ∉ X)
    (proxy : (i : I) → {c : Sym2 K // c ∈ (q i).edges} → Sym2 V)
    (hproxy : ∀ i c, proxy i c ∈ J c.val)
    (huniq : Function.Injective (fun z : (i : I) × {c : Sym2 K // c ∈ (q i).edges} =>
      proxy z.1 z.2))
    (oracle : IntraOracle.{uV,uK,uI} G f T U (Fintype.card I * Fintype.card K)
      (D + 2 * (Fintype.card (Sym2 K) * L))) :
    ∃ (w : ∀ i, G.Walk (a i) (b i)),
      Pairwise (fun i j => Disjoint (w i).edges.toFinset (w j).edges.toFinset) ∧
      (∀ i x, x ∈ (w i).support → x ∈ X → x = a i ∨ x = b i) ∧
      (∀ i e, e ∈ (w i).edges → ∃ v ∈ e, v ∉ X) := by
  classical
  let edge (h : CHop q) := proxy h.1 (blockStep q h)
  have heinj : Function.Injective edge := huniq.comp (blockStep_injective q hq)
  have heJ (h : CHop q) : edge h ∈ J (blockStep q h).val := hproxy _ _
  have hm (h : CHop q) : Sym2.map f (edge h) =
      s((q h.1).getVert h.2, (q h.1).getVert (h.2.val+1)) := hJf _ _ (heJ h)
  choose lo hi hPair hlo hhi using fun h => orient_proxy f (edge h) (hm h)
  have hloMem (h : CHop q) : lo h ∈ edge h := by simp [← hPair h]
  have hhiMem (h : CHop q) : hi h ∈ edge h := by simp [← hPair h]
  have hLoT (h : CHop q) := hJT _ _ (heJ h) _ (hloMem h)
  have hHiT (h : CHop q) := hJT _ _ (heJ h) _ (hhiMem h)
  have hAdj (h : CHop q) : G.Adj (lo h) (hi h) := by
    rw [← G.mem_edgeSet,hPair]
    exact hJG _ _ (heJ h)
  let s := enter a hi
  let t := exit b lo
  have hs (i : I) (j : Fin (Size q i + 1)) : f (s ⟨i,j⟩) = (q i).getVert j.val := by
    induction j using Fin.cases with
    | zero => simp [s]
    | succ j => exact hhi ⟨i,j⟩
  have ht (i : I) (j : Fin (Size q i + 1)) : f (t ⟨i,j⟩) = (q i).getVert j.val := by
    induction j using Fin.lastCases with
    | last => simp [t,Size]
    | cast j => simpa [t] using hlo ⟨i,j⟩
  have hsT (i : I) (j : Fin (Size q i + 1)) : s ⟨i,j⟩ ∈ T := by
    induction j using Fin.cases with
    | zero => simpa [s] using ha i
    | succ j => simpa [s] using (hHiT ⟨i,j⟩).1
  have htT (i : I) (j : Fin (Size q i + 1)) : t ⟨i,j⟩ ∈ T := by
    induction j using Fin.lastCases with
    | last => simpa [t] using hb i
    | cast j => simpa [t] using (hLoT ⟨i,j⟩).1
  have hsX (i : I) (j : Fin (Size q i + 1)) : s ⟨i,j⟩ ∈ X → s ⟨i,j⟩ = a i := by
    induction j using Fin.cases with
    | zero => simp [s]
    | succ j => intro h; exact False.elim ((hHiT ⟨i,j⟩).2 (by simpa [s] using h))
  have htX (i : I) (j : Fin (Size q i + 1)) : t ⟨i,j⟩ ∈ X → t ⟨i,j⟩ = b i := by
    induction j using Fin.lastCases with
    | last => simp [t]
    | cast j => intro h; exact False.elim ((hLoT ⟨i,j⟩).2 (by simpa [t] using h))
  have hload (v : V) : (univ.filter (fun u => s u = v ∨ t u = v)).card ≤
      D + 2 * (Fintype.card (Sym2 K) * L) := by
    let hs' := pool_load J L hL edge heinj (fun h => ⟨_,heJ h⟩) hi hhiMem v
    let ht' := pool_load J L hL edge heinj (fun h => ⟨_,heJ h⟩) lo hloMem v
    have hd' := hd v
    calc
      _ ≤ (univ.filter (s · = v)).card + (univ.filter (t · = v)).card := by
        rw [Finset.filter_or]
        exact card_union_le ..
      _ ≤ _ := by
        dsimp only [s,t]
        rw [card_enter,card_exit,add_add_add_comm,two_mul]
        exact Nat.add_le_add hd' (Nat.add_le_add hs' ht')
  obtain ⟨p, hpdis, hpV, hpE⟩ := oracle s t (card_visits q hq)
    (fun ⟨i,j⟩ => ⟨hsT i j,htT i j⟩) (fun ⟨i,j⟩ => (hs i j).trans (ht i j).symm) hload
  have hbuild (i : I) : ∃ w : G.Walk (a i) (b i),
      (∀ x ∈ w.support, ∃ j, x ∈ (p ⟨i,j⟩).support) ∧
      (∀ e ∈ w.edges, (∃ j, e ∈ (p ⟨i,j⟩).edges) ∨ (∃ j : Fin (Size q i), e = edge ⟨i,j⟩)) := by
    obtain ⟨w,hwV,hwE⟩ := stitch (Size q i) (fun j => s ⟨i,j⟩) (fun j => t ⟨i,j⟩)
      (fun j => p ⟨i,j⟩) (fun j => by simpa [s,t] using hAdj ⟨i,j⟩)
    refine ⟨w.copy (by simp [s]) (by simp [t]), by simpa using hwV, ?_⟩
    intro e he
    rcases hwE e (by simpa using he) with h|⟨j,h⟩
    · exact .inl h
    · exact .inr ⟨j,h.trans (by simpa [s,t] using hPair ⟨i,j⟩)⟩
  choose w hwV hwE using hbuild
  have separate {i : I} {j : Fin (Size q i+1)} {h : CHop q} : edge h ∉ (p ⟨i,j⟩).edges := by
    intro he
    obtain ⟨v,hv,hu⟩ := hpE _ _ he
    exact Finset.disjoint_left.mp hTU (hJT _ _ (heJ h) _ hv).1 hu
  refine ⟨w,?_,?_,?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro e hi' hj'
    rcases hwE i e (List.mem_toFinset.mp hi') with ⟨r,hr⟩|⟨r,rfl⟩ <;>
      rcases hwE j _ (List.mem_toFinset.mp hj') with ⟨z,hz⟩|⟨z,hz⟩
    · have hh : (⟨i,r⟩ : CVisit q) ≠ ⟨j,z⟩ := fun h => hij (congrArg Sigma.fst h)
      exact Finset.disjoint_left.mp (hpdis hh) (List.mem_toFinset.mpr hr) (List.mem_toFinset.mpr hz)
    · exact separate (hz ▸ hr)
    · exact separate hz
    · exact hij (congrArg Sigma.fst (heinj hz))
  · intro i x hx hxX
    obtain ⟨j,hj⟩ := hwV i x hx
    rcases hpV _ x hj with rfl|rfl|hu
    · exact Or.inl (hsX i j hxX)
    · exact Or.inr (htX i j hxX)
    · exact (Finset.disjoint_left.mp hXU hxX hu).elim
  · intro i e he
    rcases hwE i e he with ⟨j,hj⟩|⟨h,rfl⟩
    · obtain ⟨v,hv,hu⟩ := hpE _ e hj
      exact ⟨v,hv,fun hx => Finset.disjoint_left.mp hXU hx hu⟩
    · exact ⟨_,hloMem ⟨i,h⟩,(hLoT ⟨i,h⟩).2⟩

end RequestWalk
end Erdos184Aux
