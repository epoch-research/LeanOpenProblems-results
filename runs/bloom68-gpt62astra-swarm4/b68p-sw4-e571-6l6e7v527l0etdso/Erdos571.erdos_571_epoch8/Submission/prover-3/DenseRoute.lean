import FormalConjecturesUtil

/-! Routing and selection lemmas for dense families of internally replaceable paths. -/
namespace Erdos571.DenseRoute
open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A simple path of exactly `n` edges, with all its private vertices outside `S`. -/
def OpenPath (G : SimpleGraph V) (n : ℕ) (x y : V) (S : Finset V) : Prop :=
  ∃ L : List V, L.length + 1 = n ∧ (x :: (L ++ [y])).IsChain G.Adj ∧
    L.Nodup ∧ x ≠ y ∧ ∀ z ∈ L, z ∉ S ∧ z ≠ x ∧ z ≠ y

/-- An `n`-path remains available after forbidding `M` private vertices. -/
def Fresh (G : SimpleGraph V) (n M : ℕ) (x y : V) : Prop :=
  ∀ S : Finset V, #S ≤ M → OpenPath G n x y S

lemma OpenPath.mono {n : ℕ} {x y : V} {S T : Finset V} (h : OpenPath G n x y T)
    (hst : S ⊆ T) : OpenPath G n x y S := by
  obtain ⟨L,hL,hp,hn,hne,hf⟩ := h
  exact ⟨L,hL,hp,hn,hne,fun z hz ↦ ⟨fun hs ↦ (hf z hz).1 (hst hs), (hf z hz).2⟩⟩

lemma OpenPath.symm {n : ℕ} {x y : V} {S : Finset V} (h : OpenPath G n x y S) :
    OpenPath G n y x S := by
  obtain ⟨L,hL,hp,hn,hne,hf⟩ := h
  refine ⟨L.reverse, by simpa using hL, ?_, by simpa using hn, hne.symm, ?_⟩
  · have hh : (x :: (L ++ [y])).reverse.IsChain G.Adj := List.isChain_reverse.mpr
      (hp.imp fun _ _ hab ↦ hab.symm)
    simpa using hh
  · intro z hz
    rcases hf z (List.mem_reverse.mp hz) with ⟨hz,hx,hy⟩
    exact ⟨hz,hy,hx⟩

lemma Fresh.symm {n M : ℕ} {x y : V} (h : Fresh G n M x y) : Fresh G n M y x :=
  fun _ hs ↦ (h _ hs).symm

lemma Fresh.mono {n M M' : ℕ} {x y : V} (h : Fresh G n M x y) (hle : M' ≤ M) :
    Fresh G n M' x y := fun _ hs ↦ h _ (hs.trans hle)

/-- Concatenate replaceable paths through a new vertex not in the forbidden set. -/
lemma join_paths {a b : ℕ} {x y z : V} {S : Finset V} (hxy : x ≠ y)
    (hz : z ∉ S) (h₁ : OpenPath G a x z (insert y S))
    (h₂ : Fresh G b (#S + a + 1) z y) : OpenPath G (a+b) x y S := by
  rcases h₁ with ⟨L,hL,hp,hn,hxz,hf⟩
  let T := insert x (S ∪ L.toFinset)
  have hT : #T ≤ #S + a + 1 := by
    calc
      _ ≤ #(S ∪ L.toFinset) + 1 := card_insert_le _ _
      _ ≤ #S + #L.toFinset + 1 := by gcongr; exact card_union_le _ _
      _ ≤ _ := by have := List.toFinset_card_le L; omega
  rcases h₂ T hT with ⟨P,hP,hq,hm,hzy,hg⟩
  have hdf (t : V) (ht : t ∈ L) : t ∉ S ∧ t ≠ x ∧ t ≠ z ∧ t ≠ y := by
    rcases hf t ht with ⟨h1,h2,h3⟩
    simp only [mem_insert, not_or] at h1
    exact ⟨h1.2,h2,h3,h1.1⟩
  have hds (t : V) (ht : t ∈ P) : t ∉ S ∧ t ∉ L ∧ t ≠ x ∧ t ≠ z ∧ t ≠ y := by
    rcases hg t ht with ⟨h1,h2,h3⟩
    simp [T, not_or] at h1
    exact ⟨h1.2.1,h1.2.2,h1.1,h2,h3⟩
  refine ⟨L ++ z :: P, by simp; omega, ?_, ?_, hxy, ?_⟩
  · have ht := List.IsChain.append_overlap (l₁ := x :: L) (l₂ := [z]) (l₃ := P ++ [y])
      (by simpa using hp) (by simpa using hq) (by simp)
    simpa using ht
  · apply List.nodup_append.mpr
    refine ⟨hn, List.nodup_cons.mpr ⟨fun he ↦ (hds _ he).2.2.2.1 rfl, hm⟩, ?_⟩
    intro t ht t' hh he; subst t'
    rcases List.mem_cons.mp hh with rfl|hh
    · exact (hdf _ ht).2.2.1 rfl
    · exact (hds t hh).2.1 ht
  · intro t ht
    rcases List.mem_append.mp ht with hl|hr
    · exact ⟨(hdf t hl).1,(hdf t hl).2.1,(hdf t hl).2.2.2⟩
    · rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨hz,hxz.symm,hzy⟩
      · exact ⟨(hds t hr).1,(hds t hr).2.2.1,(hds t hr).2.2.2.2⟩

/-- If every `b` sees a fixed positive fraction of `A`, extract any fixed number
of vertices in `A` with a common neighborhood of positive relative size. -/
theorem common_pool {C t : ℕ} {A B : Finset V} (R : V → V → Prop) [DecidableRel R]
    (hC : 0 < C) (hA : 2*C*t < #A) (hB : B.Nonempty)
    (hR : ∀ b ∈ B, #A ≤ C * #(A.filter fun a ↦ R a b)) :
    ∃ X ⊆ A, #X = t ∧ ∃ Y ⊆ B, #B ≤ (2*C)^t * #Y ∧ ∀ a ∈ X, ∀ b ∈ Y, R a b := by
  classical
  induction t with
  | zero => exact ⟨∅,empty_subset _,by simp,B,Subset.rfl,by simp,by simp⟩
  | succ t ih =>
    have hAt : 2*C*t < #A := by nlinarith
    obtain ⟨X,hX,hxc,Y,hY,hy,hxy⟩ := ih hAt
    have hypos : 0 < #Y := by by_contra! h; simp [show #Y = 0 by omega] at hy; exact hB.ne_empty hy
    let A' := A \ X
    have hdeg (b : V) (hb : b ∈ Y) : #A ≤ 2*C * #(A'.filter fun a ↦ R a b) := by
      have he : A.filter (fun a ↦ R a b) ⊆ X ∪ (A'.filter fun a ↦ R a b) := by
        intro a ha; simp only [mem_filter] at ha
        by_cases hx : a ∈ X
        · exact mem_union_left _ hx
        · exact mem_union_right _ <| by simp [A',ha.1,hx,ha.2]
      have h1 := (card_le_card he).trans (card_union_le _ _)
      rw [hxc] at h1
      have h2 := (hR b (hY hb)).trans (Nat.mul_le_mul_left C h1)
      rw [Nat.mul_add] at h2
      nlinarith
    have htot : #Y * #A ≤ 2*C * ∑ a ∈ A', #(Y.filter fun b ↦ R a b) := by
      calc
        _ = ∑ _b ∈ Y, #A := by simp
        _ ≤ ∑ b ∈ Y, 2*C * #(A'.filter fun a ↦ R a b) := sum_le_sum hdeg
        _ = _ := by rw [← mul_sum]; congr 1; exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := R) (s := A') (t := Y)).symm
    have haex : ∃ a ∈ A', #Y ≤ 2*C * #(Y.filter fun b ↦ R a b) := by
      by_contra! hn
      have hap : A'.Nonempty := by
        by_contra! he
        have hm : #Y * #A ≤ 0 := by simpa [he] using htot
        exact (Nat.mul_pos hypos (by omega : 0 < #A)).not_ge hm
      have hstrict := Finset.sum_lt_sum_of_nonempty hap hn
      rw [sum_const, nsmul_eq_mul, ← mul_sum] at hstrict
      have ha' : #A' ≤ #A := card_le_card (sdiff_subset)
      nlinarith [Nat.mul_le_mul_right (#Y) ha']
    obtain ⟨a,ha,hgood⟩ := haex
    have han : a ∉ X := (mem_sdiff.mp ha).2
    refine ⟨insert a X,insert_subset (mem_sdiff.mp ha).1 hX,by simp [han,hxc],
        Y.filter (fun b ↦ R a b), (filter_subset _ _).trans hY, ?_, ?_⟩
    · rw [pow_succ, mul_assoc]; exact hy.trans (Nat.mul_le_mul_left _ hgood)
    · intro z hz b hb; rcases mem_insert.mp hz with rfl|hz
      · exact (mem_filter.mp hb).2
      · exact hxy z hz b (mem_filter.mp hb).1

/-- End class of an alternating chain with `r+1` steps, starting in `A`. -/
def endPool : ℕ → Finset V → Finset V → Finset V
  | 0, _, B => B
  | r+1, A, B => endPool r B A

lemma endPool_cases (r : ℕ) (A B : Finset V) : endPool r A B = A ∨ endPool r A B = B := by
  induction r generalizing A B with
  | zero => exact Or.inr rfl
  | succ r ih => exact (ih B A).symm

/-- Arbitrarily route alternating chains of fresh paths in a complete bipartite relation. -/
lemma chain_fresh {j M r T : ℕ} {A B : Finset V} {x y : V}
    (hR : ∀ a ∈ A, ∀ b ∈ B, Fresh G j M a b)
    (hsize : T + (r+1)*(j+3) + 3 ≤ min M (min #A #B))
    (hx : x ∈ A) (hy : y ∈ endPool r A B) (hxy : x ≠ y) : Fresh G ((r+1)*j) T x y := by
  induction r generalizing T x y A B with
  | zero => simpa [endPool] using (hR x hx y hy).mono (by omega : T ≤ M)
  | succ r ih =>
    intro S hs
    have hc : #(insert x (insert y S)) < #B := by
      have := card_insert_le x (insert y S); have := card_insert_le y S
      rw [Nat.succ_add, Nat.succ_mul] at hsize
      omega
    obtain ⟨z,hz,hzr⟩ := exists_mem_notMem_of_card_lt_card hc
    simp only [mem_insert,not_or] at hzr
    have h1 : OpenPath G j x z (insert y S) := hR x hx z hz _ (by
      have := card_insert_le y S; rw [Nat.succ_add,Nat.succ_mul] at hsize; omega)
    have hsz : #S + j + 1 + (r+1)*(j+3) + 3 ≤ min M (min #B #A) := by
      rw [min_comm #B]; rw [Nat.succ_add,Nat.succ_mul] at hsize; omega
    have h2 := ih (fun b hb a ha ↦ (hR a ha b hb).symm) hsz hz hy hzr.2.1
    simpa only [Nat.succ_add,Nat.succ_mul,add_comm j] using
      (join_paths hxy hzr.2.2 h1 h2)

section Stems
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Walks from a vertex to `B` in exactly the indicated number of steps, avoiding `S`. -/
noncomputable def ways (S B : Finset V) : ℕ → V → ℕ
  | 0, x => if x ∉ S ∧ x ∈ B then 1 else 0
  | n+1, x => if x ∈ S then 0 else ∑ y ∈ G.neighborFinset x, ways S B n y

/-- At least `P` continuations at every level of a prefix tree ending in `B`. -/
noncomputable def ready (S B : Finset V) (P : ℕ) : ℕ → V → Prop
  | 0, x => x ∉ S ∧ x ∈ B
  | n+1, x => by classical exact x ∉ S ∧ P ≤ #((G.neighborFinset x).filter (ready S B P n))

lemma ready_out {S B : Finset V} {P n : ℕ} {x : V} (h : ready G S B P n x) : x ∉ S := by
  cases n <;> exact h.1

lemma ready_succ {S B : Finset V} {P n : ℕ} {x : V} (h : ready G S B P (n+1) x) :
    ∃ U : Finset V, P ≤ #U ∧ ∀ y ∈ U, G.Adj x y ∧ ready G S B P n y := by
  classical
  refine ⟨(G.neighborFinset x).filter (ready G S B P n),h.2, ?_⟩
  intro y hy; simpa using hy

lemma ready_descend {S B : Finset V} {P n l : ℕ} {x : V}
    (h : ready G S B P n x) (hp : 0 < P) (hl : l ≤ n) : ∃ y, ready G S B P l y := by
  induction n generalizing x with
  | zero => exact ⟨x,by simpa [show l=0 by omega] using h⟩
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hl with rfl|hl
    · exact ⟨x,h⟩
    · obtain ⟨U,hu,hh⟩ := ready_succ G h
      obtain ⟨v,hv⟩ := card_pos.mp (hp.trans_le hu)
      exact ih (hh v hv).2 (by omega)

lemma ways_bound {D : ℕ} (hm : ∀ x, G.degree x ≤ D) (S B : Finset V) (n : ℕ) (x : V) :
    ways G S B n x ≤ D^n := by
  induction n generalizing x with
  | zero => simp [ways]; split <;> omega
  | succ n ih =>
    by_cases hx : x ∈ S
    · simp [ways,hx]
    · simp only [ways,hx,if_false]
      calc
        _ ≤ ∑ _y ∈ G.neighborFinset x, D^n := sum_le_sum (fun y _ ↦ ih y)
        _ ≤ _ := by simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_right (D^n) (hm x)

/-- Failure of a branching prefix tree bounds the number of walks, with a full
factor of the maximum degree saved. The form multiplied by `D` treats length zero too. -/
lemma ways_bad {D P : ℕ} (hm : ∀ x, G.degree x ≤ D) (S B : Finset V) (n : ℕ) (x : V)
    (h : ¬ready G S B P n x) : ways G S B n x * D ≤ n*P*D^n := by
  classical
  induction n generalizing x with
  | zero => change ¬ (x ∉ S ∧ x ∈ B) at h; simp [ways,h]
  | succ n ih =>
    by_cases hx : x ∈ S
    · simp [ways,hx]
    · simp only [ways,hx,if_false]
      let U := G.neighborFinset x
      let Q := ready G S B P n
      have hs : #(U.filter Q) ≤ P := by
        change ¬ (_ ∧ _ ) at h
        by_contra! he
        exact h ⟨hx,he.le⟩
      have h1 : (∑ y ∈ U with Q y, ways G S B n y*D) ≤ P*(D^n*D) := by
        calc
          _ ≤ ∑ _y ∈ U with Q _y, D^n*D := sum_le_sum (fun y _ ↦ Nat.mul_le_mul_right _ (ways_bound G hm S B n y))
          _ ≤ _ := by simpa using Nat.mul_le_mul_right _ hs
      have h2 : (∑ y ∈ U with ¬Q y, ways G S B n y*D) ≤ D*(n*P*D^n) := by
        calc
          _ ≤ ∑ _y ∈ U with ¬Q _y, n*P*D^n := sum_le_sum (fun y hy ↦ ih y (mem_filter.mp hy).2)
          _ ≤ _ := by
            have hcr := (card_filter_le U (fun y ↦ ¬Q y)).trans (by simpa [U] using hm x : #U ≤ D)
            simpa using Nat.mul_le_mul_right (n*P*D^n) hcr
      have hh := Nat.add_le_add h1 h2
      rw [sum_filter_add_sum_filter_not] at hh
      rw [sum_mul]; exact hh.trans (by rw [pow_succ]; nlinarith)

lemma ways_sum_ends (S B : Finset V) (n : ℕ) (x : V) :
    ways G S B n x = ∑ b ∈ B, ways G S {b} n x := by
  induction n generalizing x with
  | zero => by_cases hx : x ∈ S <;> simp [ways,hx]
  | succ n ih =>
    by_cases hx : x ∈ S
    · simp [ways,hx]
    · simp only [ways,hx,if_false]; rw [sum_comm]; exact sum_congr rfl (fun y _ ↦ ih y)

/-- A chain supplies a walk to its last vertex in the recursion. -/
lemma chain_ways_pos {S : Finset V} (b : V) (L : List V) (x : V)
    (hc : (x::(L++[b])).IsChain G.Adj) (ha : ∀ z ∈ x::(L++[b]), z ∉ S) :
    0 < ways G S {b} (L.length + 1) x := by
  induction L generalizing x with
  | nil =>
    have hxb : G.Adj x b := List.isChain_pair.mp hc
    simp only [List.length_nil,zero_add,ways,ha x (by simp),if_false]
    apply Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    exact ⟨b,(G.mem_neighborFinset _ _).mpr hxb, by simp [ha b (by simp)]⟩
  | cons y L ih =>
    have hy := List.isChain_cons_cons.mp hc
    simp only [List.length_cons,ways,ha x (by simp),if_false]
    apply Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    exact ⟨y,(G.mem_neighborFinset _ _).mpr hy.1, ih y hy.2 (fun z hz ↦ ha z (List.mem_cons_of_mem x hz))⟩

/-- Fresh multi-step paths guarantee many walks even after forbidding a finite set. -/
lemma ways_fresh {S : Finset V} {M N n : ℕ} {x b : V} (h : Fresh G (n+2) M x b)
    (hM : #S+N ≤ M) (hx : x ∉ S) (hb : b ∉ S) : N ≤ ways G S {b} (n+2) x := by
  classical
  let U := (G.neighborFinset x).filter fun y ↦ 0 < ways G S {b} (n+1) y
  have hu : N ≤ #U := by
    by_contra! he
    have hctr : #(S ∪ U) ≤ M := (card_union_le _ _).trans (by omega)
    obtain ⟨L,hL,hc,_hn,_hxb,ha⟩ := h (S ∪ U) hctr
    rcases L with _|⟨y,L⟩
    · simp at hL
    · have hh := List.isChain_cons_cons.mp hc
      have hy : y ∉ S ∪ U := (ha y (by simp)).1
      have hp : 0 < ways G S {b} (n+1) y := by
        have hl : L.length=n := by simp at hL; omega
        rw [← hl]; apply chain_ways_pos G b L y hh.2
        intro w hw; simp at hw
        rcases hw with rfl|hw|rfl
        · exact fun h ↦ hy (mem_union_left _ h)
        · exact fun h ↦ (ha _ (List.mem_cons_of_mem y hw)).1 (mem_union_left _ h)
        · exact hb
      exact hy (mem_union_right _ <| mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hh.1,hp⟩)
  calc
    _ ≤ #U := hu
    _ = ∑ _y ∈ U, 1 := by simp
    _ ≤ ∑ y ∈ U, ways G S {b} (n+1) y := sum_le_sum (fun _ hy ↦ (mem_filter.mp hy).2)
    _ ≤ ways G S {b} (n+2) x := by
      simp only [ways,hx,if_false] at *
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _); simp

/-- Positive density of fresh `j`-neighbors in the terminal pool makes the root
ready for a prescribed finite tree all the way to depth `j`. -/
lemma ready_of_many {S B : Finset V} {M n d K E P : ℕ} {x : V}
    (hdeg : ∀ v, G.degree v ≤ K*d) (hD : 0<K*d) (hx : x ∉ S)
    (hB : d^(n+1) ≤ E * #(B \ S))
    (hM : #S + E*((n+2)*P*K^(n+1)+1) ≤ M)
    (hR : ∀ b ∈ B, Fresh G (n+2) M x b) : ready G S B P (n+2) x := by
  classical
  let T := (n+2)*P*K^(n+1)+1
  have hw : E*#(B \ S)*T ≤ ways G S B (n+2) x := by
    rw [ways_sum_ends G S B]
    calc
      _ = ∑ _b ∈ B \ S, E*T := by simp; ring
      _ ≤ ∑ b ∈ B \ S, ways G S {b} (n+2) x := sum_le_sum (fun b hb ↦
        ways_fresh G (hR b (mem_sdiff.mp hb).1) hM hx (mem_sdiff.mp hb).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by simp)
  have hh := (Nat.mul_le_mul_right T hB).trans hw
  by_contra hn
  have hbad := ways_bad G hdeg S B _ x hn
  have hbad' : ways G S B (n+2) x * (K*d) ≤ ((n+2)*P*(K*d)^(n+1))*(K*d) := by
    simpa only [pow_succ (K*d) (n+1), mul_assoc] using hbad
  have hf := Nat.le_of_mul_le_mul_right hbad' hD
  rw [mul_pow] at hf
  have hd : 0 < d := by by_contra! he; simp [show d=0 by omega] at hD
  have hp := pow_pos hd (n+1)
  dsimp [T] at hh
  nlinarith

/-- Exit a `P`-branching prefix tree by a simple positive-length path, avoiding
any fixed `W` at its internal vertices AND its eventual chosen endpoint. -/
lemma ready_exit {S B W : Finset V} {P n : ℕ} {x : V} (h : ready G S B P (n+1) x)
    (hP : #W + (n+1) < P) : ∃ b ∈ B, b ∉ W ∧ OpenPath G (n+1) x b W := by
  classical
  induction n generalizing x W with
  | zero =>
    obtain ⟨U,hu,hr⟩ := ready_succ G h
    obtain ⟨b,hb,hbw⟩ := exists_mem_notMem_of_card_lt_card (show #W < #U by omega)
    have he := (hr b hb).1
    exact ⟨b,(hr b hb).2.2,hbw,[],rfl,List.isChain_pair.mpr he,.nil,he.ne,by simp⟩
  | succ n ih =>
    obtain ⟨U,hu,hr⟩ := ready_succ G h
    obtain ⟨y,hy,hyw⟩ := exists_mem_notMem_of_card_lt_card (show #W < #U by omega)
    have hw : #(insert x W)+(n+1)<P := by have := card_insert_le x W; omega
    obtain ⟨b,hb,hbw,L,hl,hc,hn,hyb,hz⟩ := ih (hr y hy).2 hw
    simp only [mem_insert,not_or] at hbw
    refine ⟨b,hb,hbw.2,y::L,by simp [hl],List.isChain_cons_cons.mpr ⟨(hr y hy).1,hc⟩,
      List.nodup_cons.mpr ⟨fun hm ↦ (hz y hm).2.1 rfl,hn⟩,Ne.symm hbw.1,?_⟩
    intro z hmem
    rcases List.mem_cons.mp hmem with rfl|hmem
    · exact ⟨hyw,(hr z hy).1.ne.symm,hyb⟩
    · obtain ⟨ho,_hne,he⟩ := hz z hmem
      simp only [mem_insert,not_or] at ho
      exact ⟨ho.2,ho.1,he⟩

end Stems
/-- Disjoint endpoints on two apex stars, with a robust route for every cross pair. -/
structure Grid (G : SimpleGraph V) (k q T : ℕ) where
  a : V
  b : V
  X : Finset V
  Y : Finset V
  xcard : #X = q
  ycard : #Y = q
  apex_ne : a ≠ b
  a_not_left : a ∉ X
  a_not_right : a ∉ Y
  b_not_left : b ∉ X
  b_not_right : b ∉ Y
  disj : Disjoint X Y
  left : ∀ x ∈ X, G.Adj a x
  right : ∀ y ∈ Y, G.Adj b y
  cross : ∀ x ∈ X, ∀ y ∈ Y, Fresh G k T x y

/-- Central dense-relation forcing lemma in quotient/remainder form.
All thresholds are uniform in the finite graph and the size of the degree scale `d`. -/
theorem force_grid_QR (n r s q T C K : ℕ) (hs : s < n+2) (hC : 0 < C) (hK : 0 < K) :
    ∃ M D₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), D₀ ≤ d →
      (∀ z, G.degree z ≤ K*d) → ∀ (a₀ : V) (A B : Finset V) (R : V → V → Prop) [DecidableRel R],
      (∀ x ∈ A, G.Adj a₀ x) → d ≤ C * #A → d^(n+1) ≤ C * #B →
      (∀ b ∈ B, #A ≤ C * #(A.filter fun x ↦ R x b)) →
      (∀ x ∈ A, ∀ b ∈ B, R x b → Fresh G (n+2) M x b) →
      Nonempty (Grid G ((r+1)*(n+2)+s) q T) := by
  let P := T + s + q + 4
  let N := (T+s+2) + (r+1)*(n+2+3)+3+q+4
  let E := C*(2*C)^N
  let M := N+(q+1)+2*E*((n+2)*P*K^(n+1)+1)
  let D₀ := C*(2*C*N)+1 + E*(N+2*(q+1)+1)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨M, D₀, ?_⟩
  intro V _ _ G _ d hd hdeg a₀ A B R _ hNbr hA hB hR hpaths
  have hdpos : 0 < d := by dsimp [D₀] at hd; omega
  have hdp : d ≤ d^(n+1) := by simpa using Nat.pow_le_pow_right hdpos (show 1 ≤ n+1 by omega)
  have hbigA : 2*C*N < #A := by
    by_contra! hn; have hh := Nat.mul_le_mul_left C hn
    dsimp [D₀] at hd; omega
  have hBp : B.Nonempty := by
    by_contra! he; simp [he] at hB; omega
  obtain ⟨X,hXA,hX,Y,hYB,hY,hXY⟩ := common_pool R hC hbigA hBp hR
  have hYd : d^(n+1) ≤ E * #Y := by
    calc
      _ ≤ C * #B := hB
      _ ≤ C * ((2*C)^N * #Y) := Nat.mul_le_mul_left _ hY
      _ = _ := by dsimp [E]; ring
  have hbigY : N+2*(q+1) ≤ #Y := by
    by_contra! hh
    have h₁ := Nat.mul_le_mul_left E hh.le
    have h₂ : E*(N+2*(q+1)) < D₀ := by dsimp [D₀]; rw [Nat.mul_add E _ 1]; omega
    omega
  have hXYf (x) (hx : x ∈ X) (b) (hb : b ∈ Y) : Fresh G (n+2) M x b :=
    hpaths x (hXA hx) b (hYB hb) (hXY x hx b hb)
  have hnq : q+1 < N := by dsimp [N]; omega
  have hpq : q ≤ P := by dsimp [P]; omega
  have htrees (S : Finset V) (hS : #S ≤ q+1) (l : ℕ) (hl : l ≤ n+2) :
      ∃ z, ready G S Y P l z := by
    obtain ⟨x,hx,hxs⟩ := exists_mem_notMem_of_card_lt_card (show #S < #X by omega)
    have hy : #Y ≤ 2*#(Y \ S) := by
      have := card_le_card_sdiff_add_card (s := Y) (t := S); omega
    have hg : d^(n+1) ≤ (2*E)*#(Y \ S) := by
      calc _ ≤ E*#Y := hYd
           _ ≤ E*(2*#(Y \ S)) := Nat.mul_le_mul_left _ hy
           _ = _ := by ring
    have hh := ready_of_many G (M := M) (P := P) hdeg (Nat.mul_pos hK hdpos) hxs hg
      (by dsimp [M]; omega) (hXYf x hx)
    exact ready_descend G hh (by dsimp [P]; omega) hl
  let Z := endPool r Y X
  have hlft : ∃ c : V, ∃ L : Finset V, #L=q ∧ ∀ x ∈ L, G.Adj c x ∧ x ∈ Z := by
    rcases endPool_cases r Y X with hZ|hZ
    · obtain ⟨c,hc⟩ := htrees ∅ (by simp) 1 (by omega)
      obtain ⟨U,hU,hu⟩ := ready_succ G hc
      obtain ⟨L,hL,hqL⟩ := exists_subset_card_eq (hpq.trans hU)
      refine ⟨c,L,hqL,fun x hx ↦ ⟨(hu x (hL hx)).1, ?_⟩⟩
      simpa [Z,hZ] using (hu x (hL hx)).2.2
    · obtain ⟨L,hL,hqL⟩ := exists_subset_card_eq (show q ≤ #X by omega)
      exact ⟨a₀,L,hqL,fun x hx ↦ ⟨hNbr x (hXA (hL hx)), by simpa [Z,hZ] using hL hx⟩⟩
  obtain ⟨c,L,hL,hhL⟩ := hlft
  let S₁ := insert c L
  obtain ⟨c',hc'⟩ := htrees S₁ (by dsimp [S₁]; have := card_insert_le c L; omega) (s+1) hs
  obtain ⟨U,hU,hu⟩ := ready_succ G hc'
  obtain ⟨I,hI,hi⟩ := exists_subset_card_eq (hpq.trans hU)
  have hco : c' ≠ c ∧ c' ∉ L := by simpa [S₁,not_or] using ready_out G hc'
  have hio (y : V) (hy : y ∈ I) : y ≠ c ∧ y ∉ L := by
    simpa [S₁,not_or] using ready_out G (hu y (hI hy)).2
  refine ⟨⟨c,c',L,I,hL,hi,Ne.symm hco.1, fun hc ↦ (hhL c hc).1.ne rfl,
    fun hc ↦ (hio c hc).1 rfl, hco.2, fun hc ↦ (hu c' (hI hc)).1.ne rfl,
    Finset.disjoint_left.mpr (fun {z} hx hy ↦ (hio z hy).2 hx),
    fun x hx ↦ (hhL x hx).1,fun y hy ↦ (hu y (hI hy)).1,?_⟩⟩
  intro x hx y hy
  have hneq : y ≠ x := fun he ↦ (hio y hy).2 (he ▸ hx)
  have hchain (b : V) (hb : b ∈ Y) (hne : b ≠ x) : Fresh G ((r+1)*(n+2)) (T+s+2) b x :=
    chain_fresh (fun y hy x hx ↦ (hXYf x hx y hy).symm) (by dsimp [M,N] at *; omega)
      hb (hhL x hx).2 hne
  cases s with
  | zero => simpa using ((hchain y (hu y (hI hy)).2.2 hneq).symm.mono (by omega : T ≤ T+0+2))
  | succ s =>
    intro W hW
    have hr := (hu y (hI hy)).2
    have hw : #(insert x W) + (s+1) < P := by dsimp [P]; have := card_insert_le x W; omega
    obtain ⟨b,hb,ho,hpath⟩ := ready_exit G hr hw
    simp only [mem_insert,not_or] at ho
    have h₂ := (hchain b hb ho.1).mono (by omega : #W + (s+1) + 1 ≤ T+(s+1)+2)
    simpa only [add_comm (s+1)] using (join_paths hneq ho.2 hpath h₂).symm

end Erdos571.DenseRoute
