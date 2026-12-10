import FormalConjecturesUtil

/-! From sparse visited block pairs to many dense tiles with a common C-block, both
other site rosters pairwise disjoint. All marks are counted with their actual
multiplicities; no independent resampling of the three sites is used. -/

namespace Erdos104.BlockTiles
noncomputable section
open Finset
variable {I A U W : Type*} [Fintype I] [Fintype A] [Fintype U] [Fintype W]

def scope (v : I → ℕ) : Finset I := univ.filter fun i => 0 < v i

def trim (T k x : ℕ) := if k ≤ T*x then x else 0

theorem trim_le (T k x) : trim T k x ≤ x := by unfold trim; split <;> omega

theorem light_loss (v : I → ℕ) (T k : ℕ) : T * ∑ i, v i ≤
    (scope v).card*k + T* ∑ i, trim T k (v i) := by
  have hs : (scope v).card*k = ∑ i, if 0 < v i then k else 0 := by
    rw [← sum_filter]; simp [scope]
  rw [hs,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum; intro i _
  by_cases h : k ≤ T*(v i)
  · simp [trim,h]
  · by_cases hv : 0 < v i
    · simp [trim,h,hv,le_of_not_ge h]
    · simp [trim, Nat.eq_zero_of_not_pos hv]

structure Budget (cnt : A → U × W → ℕ) (n k r d j : ℕ) : Prop where
  ownerCount : Fintype.card A ≤ n
  leftCount : Fintype.card U * k ≤ r*n
  rightCount : Fintype.card W * k ≤ r*n
  visits : ∀ a, (scope (cnt a)).card*k ≤ r*n
  cellCap : ∀ p, ∑ a, cnt a p ≤ d*k^2
  ownerCap : ∀ a w, ∑ u, cnt a (u,w) ≤ d*k
  dense : n^2 ≤ j*(∑ a, ∑ p, cnt a p)

variable (cnt : A → U × W → ℕ) (T k : ℕ)

def roster (p : U×W) : Finset A := univ.filter fun a => k ≤ T*cnt a p

def mass (p : U×W) := ∑ a, trim T k (cnt a p)

def bins (w : W) : Finset U := univ.filter fun u => k^2 ≤ T*mass cnt T k (u,w)

omit [Fintype U] [Fintype W] in
theorem mass_eq (p) : mass cnt T k p = ∑ a ∈ roster cnt T k p, cnt a p := by
  simp only [mass,roster,sum_filter,trim]

omit [Fintype U] [Fintype W] in
theorem mass_le (p) : mass cnt T k p ≤ ∑ a, cnt a p := sum_le_sum fun _ _ => trim_le ..

variable {cnt T k} {n r d j : ℕ}

theorem roster_bound (B : Budget cnt n k r d j) (hk : 0<k) (p) :
    (roster cnt T k p).card ≤ T*d*k := by
  have h1 : (roster cnt T k p).card * k ≤ T * mass cnt T k p := by
    rw [mass_eq, mul_sum, ← Nat.nsmul_eq_mul]
    apply card_nsmul_le_sum
    intro a h; exact (mem_filter.mp h).2
  have h2 := Nat.mul_le_mul_left T ((mass_le cnt T k p).trans (B.cellCap p))
  apply (mul_le_mul_iff_left₀ hk).mp
  calc _ ≤ _ := h1.trans h2
       _ = _ := by ring

theorem owner_multiplicity (B : Budget cnt n k r d j) (hk : 0 < k) (a w) :
    (univ.filter fun u : U => k ≤ T * cnt a (u,w)).card ≤ T*d := by
  let S := univ.filter fun u : U => k ≤ T*cnt a (u,w)
  have h1 : S.card*k ≤ ∑ u ∈ S, T*cnt a (u,w) := by
    rw [← Nat.nsmul_eq_mul]; apply card_nsmul_le_sum
    intro u hu; exact (mem_filter.mp hu).2
  have h2 : ∑ u ∈ S, T*cnt a (u,w) ≤ T*∑ u, cnt a (u,w) := by
    rw [mul_sum]; apply sum_le_sum_of_subset (subset_univ _)
  apply (mul_le_mul_iff_left₀ hk).mp
  calc _ ≤ _ := h1.trans (h2.trans (Nat.mul_le_mul_left T (B.ownerCap a w)))
       _ = _ := by ring

/-- All light owner visits and all subsequent light cells can be discarded for
an explicit loss. This estimate is independent of the pair capacities. -/
theorem loss (B : Budget cnt n k r d j) (T) :
    T*(∑ a, ∑ p, cnt a p) ≤ (r+r^2)*n^2 + T*(∑ p, trim T (k^2) (mass cnt T k p)) := by
  have h1 : T*(∑ a, ∑ p, cnt a p) ≤ (Fintype.card A)*(r*n) + T*∑ p, mass cnt T k p := by
    rw [mul_sum,mul_sum]
    calc _ ≤ ∑ a, (r*n + T * ∑ p, trim T k (cnt a p)) := sum_le_sum
                fun a _ => (light_loss _ _ _).trans (Nat.add_le_add_right (B.visits a) _)
         _ = _ := by simp [sum_add_distrib,mul_sum,mass,sum_comm (s:=univ) (t:=univ)
           (f:=fun (a:A) (p:U×W) => T*trim T k (cnt a p))]
  have h2 := light_loss (mass cnt T k) T (k^2)
  have sc : (scope (mass cnt T k)).card ≤ Fintype.card U * Fintype.card W := by
    simpa using card_le_univ (scope (mass cnt T k))
  have h3 : (scope (mass cnt T k)).card*k^2 ≤ r^2*n^2 := by
    calc _ ≤ _ := Nat.mul_le_mul_right _ sc
         _ = (Fintype.card U*k)*(Fintype.card W*k) := by ring
         _ ≤ (r*n)*(r*n) := Nat.mul_le_mul B.leftCount B.rightCount
         _ = _ := by ring
  have h4 := Nat.mul_le_mul_right (r*n) B.ownerCount
  nlinarith only [h1,h2,h3,h4]

def threshold (r j : ℕ) := 2*j*(r+r^2) + 1

def degree (T d k : ℕ) := 1 + (T*d*k)*(T*d)

/-- For a sufficiently large ambient diagram, some C-block participates in many
fully rich B-blocks. This is before trimming repeating owners. -/
theorem many_bins (B : Budget cnt n k r d j) (s : ℕ) (hbig : 2*j*d*k*r*s < n) :
    ∃ w, s ≤ (bins cnt (threshold r j) k w).card := by
  by_contra! h
  let T := threshold r j
  have hv (w) : ∑ u, trim T (k^2) (mass cnt T k (u,w)) ≤ s*(d*k^2) := by
    change ∑ u : U, (if k^2 ≤ T*mass cnt T k (u,w) then mass cnt T k (u,w) else 0) ≤ _
    rw [← sum_filter]; change ∑ u ∈ bins cnt T k w, _ ≤ _
    calc _ ≤ (bins cnt T k w).card • (d*k^2) := sum_le_card_nsmul _ _ _
                  (fun u _ => (mass_le ..).trans (B.cellCap _))
         _ ≤ _ := Nat.mul_le_mul_right _ (h w).le
  have hb : (∑ p, trim T (k^2) (mass cnt T k p)) ≤ d*k*r*n*s := by
    rw [Fintype.sum_prod_type, sum_comm]
    calc _ ≤ Fintype.card W • (s*(d*k^2)) := (sum_le_card_nsmul _ _ _ (fun w _ => hv w))
         _ = (Fintype.card W*k)*(d*k*s) := by simp; ring
         _ ≤ (r*n)*(d*k*s) := Nat.mul_le_mul_right _ B.rightCount
         _ = _ := by ring
  have hd := Nat.mul_le_mul_left T B.dense
  have hh := Nat.mul_le_mul_left j (loss B T)
  have ha := Nat.mul_le_mul_left (j*T) hb
  have ht : 0 < T := Nat.zero_lt_succ _
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hbig
  have hsmall := Nat.mul_lt_mul_of_pos_right hbig (Nat.mul_pos ht hn)
  dsimp [T,threshold] at hd hh ha hsmall
  nlinarith only [hd, hh, ha, hsmall]

omit [Fintype U] [Fintype A] in
/-- Greedy finite packing, recording disjointness of the actual owner rosters. -/
theorem pack (B : Finset U) (F : U → Finset A) (bad : U → Finset U) {D : ℕ}
    (hD : 0 < D) (hs : ∀ u, u ∈ bad u) (hb : ∀ u, (bad u).card ≤ D)
    (hfree : ∀ i j, j ∉ bad i → Disjoint (F i) (F j))
    (s : ℕ) (hlarge : s*D ≤ B.card) :
    ∃ S ⊆ B, S.card = s ∧ (↑S : Set U).PairwiseDisjoint F := by
  classical
  induction s with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ s ih =>
    obtain ⟨S,hSB,hSc,hSf⟩ := ih <| (Nat.mul_le_mul_right D (Nat.le_succ s)).trans hlarge
    have hsmall : (S.biUnion bad).card < B.card := by
      have := card_biUnion_le_card_mul S bad D (fun u _ => hb u)
      rw [hSc] at this
      rw [Nat.succ_mul] at hlarge
      omega
    obtain ⟨x,hx,hbx⟩ := Finset.not_subset.mp (fun h => hsmall.not_ge (card_le_card h))
    have hnew (i) (h : i ∈ S) : x ∉ bad i := fun hbad => hbx (mem_biUnion.mpr ⟨i,h,hbad⟩)
    have hxS : x ∉ S := fun h => hnew x h (hs x)
    refine ⟨insert x S, insert_subset hx hSB, by simp [hxS,hSc], ?_⟩
    intro i hi j hj hij
    change i ∈ insert x S at hi
    change j ∈ insert x S at hj
    rw [mem_insert] at hi hj
    rcases hi with hix|his
    · have hjs := hj.resolve_left (fun hjx => hij (hix.trans hjx.symm)); subst i
      exact (hfree _ _ (hnew _ hjs)).symm
    · rcases hj with hjx|hjs
      · subst j; exact hfree _ _ (hnew _ his)
      · exact hSf his hjs hij

/-- A block count, visit count, two pair capacities and the true density suffice.
For arbitrary requested number `t` of dense tiles (and fixed scale `k`), the
ambient size threshold is explicit. No owners are repeated in different tiles. -/
theorem extract (B : Budget cnt n k r d j) (hk : 0 < k) (t : ℕ)
    (hlarge : 2*j*d*k*r*(t * degree (threshold r j) d k) < n) :
    ∃ w, ∃ S : Finset U, S.card = t ∧
      (↑S : Set U).PairwiseDisjoint (fun u => roster cnt (threshold r j) k (u,w)) ∧
      ∀ u ∈ S, let F := roster cnt (threshold r j) k (u,w)
               F.card ≤ threshold r j*d*k ∧ k^2 ≤ threshold r j * ∑ a ∈ F, cnt a (u,w) := by
  classical
  let T := threshold r j
  let D := degree T d k
  obtain ⟨w,hw⟩ := many_bins B _ hlarge
  let F (u : U) := roster cnt T k (u,w)
  let links (a : A) : Finset U := univ.filter fun u => k ≤ T*cnt a (u,w)
  let bad (u : U) := insert u ((F u).biUnion links)
  have hb u : (bad u).card ≤ D := by
    have hcard := card_biUnion_le_card_mul (F u) links (T*d) (fun a _ => owner_multiplicity B hk a w)
    calc (bad u).card ≤ ((F u).biUnion links).card + 1 := card_insert_le ..
         _ ≤ _ := by dsimp only [D,degree]; nlinarith [hcard,
                       Nat.mul_le_mul_right (T*d) (roster_bound (T:=T) B hk (u,w))]
  have hf i j (h : j ∉ bad i) : Disjoint (F i) (F j) := by
    apply disjoint_left.mpr; intro a hai haj
    have hj : j ∈ links a := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp haj).2⟩
    exact h (mem_insert_of_mem (mem_biUnion.mpr ⟨a,hai,hj⟩))
  have hd : 0 < D := by dsimp [D,degree]; omega
  obtain ⟨S,hS,hcard,hdis⟩ := pack (bins cnt T k w) F bad hd (fun i => mem_insert_self ..) hb hf t hw
  refine ⟨w,S,hcard,hdis,fun u hu => ⟨roster_bound B hk _,?_⟩⟩
  have h := (mem_filter.mp (hS hu)).2
  simpa only [mass_eq] using h

end
end Erdos104.BlockTiles
