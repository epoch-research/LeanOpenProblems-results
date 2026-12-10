import Submission.CapFertileCharge

/-! Finite selection inside a *single neighborhood*. The underlying density is
relative to that neighborhood, not relative to the entire vertex set. -/
namespace Cap713.Sample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}

lemma dense_center_of_weight (G : Graph n) (R : Fin n → Fin n → Prop) (B : ℝ) (hn : 0<n)
    (h : n*B ≤ rootWeight G R) : ∃ l, B ≤ ∑ p ∈ G.neighborFinset l, ∑ q ∈ G.neighborFinset l, oneIf (R p q) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [rootWeight_eq_wedge,wedge_center] at h
  have hsum : ∑ _l : Fin n, B ≤ ∑ l : Fin n, ∑ p ∈ G.neighborFinset l, ∑ q ∈ G.neighborFinset l, oneIf (R p q) := by
    calc
      _ = n*B := by simp
      _ ≤ _ := h
      _ ≤ _ := by
        refine sum_le_sum fun l _ => sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
        unfold oneIf; split_ifs <;> simp_all
  obtain ⟨l,_,hl⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨l,hl⟩

/-- A dense relation on `U × U` contains a list of distinct targets with many
common sources. The singleton bans in `select_columns` impose distinctness. -/
theorem dense_targets {V J : Type*} [Fintype J] (U : Finset V) (hU : U.Nonempty)
    (R : V → V → Prop) (s d : ℝ) (hs : 0<s) (hd : 0<d)
    (hsum : 2*s*size U ≤ ∑ x ∈ U, ∑ y ∈ U, oneIf (R x y))
    (hmargin : d*size U + Fintype.card J ≤ s) :
    ∃ (y : J ↪ V) (S : Finset V), s*d^Fintype.card J ≤ size S ∧ ∀ x ∈ S, ∀ j, R x (y j) := by
  classical
  have : Nonempty U := nonempty_coe_sort.mpr hU
  let row (x : U) := univ.filter fun z : U => R x.val z.val
  let M := (Fintype.card U : ℝ)
  have hM : 0<M := Nat.cast_pos.mpr Fintype.card_pos
  have hMU : M = size U := by simp [M,size]
  have he : (∑ x : U, size (row x)) = ∑ x ∈ U, ∑ z ∈ U, oneIf (R x z) := by
    calc
      _ = ∑ x : U, ∑ z : U, oneIf (R x.val z.val) := by simp only [row,sum_oneIf]
      _ = ∑ x : U, ∑ z ∈ U, oneIf (R x.val z) := sum_congr rfl fun x _ => sum_coe_sort U (fun z => oneIf (R x.val z))
      _ = _ := sum_coe_sort U (fun x => ∑ z ∈ U, oneIf (R x z))
  let S₀ := univ.filter fun x : U => s ≤ size (row x)
  have hpop := sum_popular (fun x : U => size (row x)) hs.le (fun x => size_le_univ (row x))
  change _ ≤ M*s + size S₀*M at hpop
  have h₀ : s ≤ size S₀ := by
    apply (mul_le_mul_iff_left₀ hM).mp
    rw [← he,← hMU] at hsum
    linarith only [hsum,hpop]
  obtain ⟨f,A,_,hA,hr,hsep⟩ := select_columns (J:=J) S₀ row (fun _ z => {z}) d 1 hd.le zero_le_one
    (by intro x hx; rw [mul_one]; exact (hMU ▸ hmargin : d*M + Fintype.card J ≤ s) |>.trans (mem_filter.mp hx).2)
    (by intro _ _ _ _; simp [size])
  have hsz := (mul_le_mul_of_nonneg_right h₀ (pow_nonneg hd.le (Fintype.card J))).trans hA
  have hpos : 0 < size A := (mul_pos hs (pow_pos hd _)).trans_le hsz
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by unfold size at hpos; exact_mod_cast hpos)
  have hinj : Function.Injective f := by
    intro j k h; by_contra hn
    rcases hsep x hx j k hn with h₁|h₂ <;> simp_all
  let y := (⟨f,hinj⟩ : J ↪ U).trans (Function.Embedding.subtype _)
  refine ⟨y,A.map (Function.Embedding.subtype _),by simpa [size] using hsz,?_⟩
  intro z hz j; obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
  exact (mem_filter.mp (hr a ha j)).2

/-- Count incidences from neighbors of `y` into `S` via common-neighbor pools. -/
lemma sum_into_sources (G : Graph n) (S : Finset (Fin n)) (y : Fin n) :
    ∑ l ∈ G.neighborFinset y, size (S ∩ G.neighborFinset l) = ∑ x ∈ S, size (pool G x y) := by
  let T := G.neighborFinset y
  have left (l) : size (S ∩ G.neighborFinset l) = ∑ x ∈ S, oneIf (G.Adj x l) := by
    rw [sum_oneIf]; congr 1; ext; simp [G.adj_comm l]
  have right (x) : size (pool G x y) = ∑ l ∈ T, oneIf (G.Adj x l) := by
    rw [sum_oneIf]; congr 1; ext; simp [pool,T,and_comm]
  simp_rw [left,right]; exact sum_comm

/-- A large total incidence count forces enough fresh centers each able to service
an arbitrary fixed number of leaf positions. No pairwise independence is assumed. -/
theorem rich_centers_of_tail (G : Graph n) (S P : Finset (Fin n)) (y : Fin n) (k m K : ℕ)
    (hk : ∀ x ∈ S, K ≤ code G x y) (hS : 0<size S)
    (hgap : (G.degree y : ℝ)*m + (k + size P)*size S ≤ K*size S) :
    ∃ c : Fin k ↪ Fin n, ∀ j, c j ∉ P ∧ m ≤ (S ∩ G.neighborFinset (c j)).card := by
  classical
  let U := G.neighborFinset y
  let A (l : Fin n) := S ∩ G.neighborFinset l
  let T := U.filter fun l => m ≤ (A l).card
  have hpop : (∑ l ∈ U, size (A l)) ≤ size U*m + size T*size S := by
    calc
      _ ≤ ∑ l ∈ U, ((m:ℝ) + if m ≤ (A l).card then size S else 0) := by
        refine sum_le_sum fun l _ => ?_
        split_ifs with hm
        · linarith only [size_mono (inter_subset_left : A l ⊆ S),Nat.cast_nonneg (α:=ℝ) m]
        · rw [add_zero]; unfold size; exact_mod_cast (le_of_lt (lt_of_not_ge hm))
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [size,T]
  have hmass : (K:ℝ)*size S ≤ ∑ l ∈ U, size (A l) := by
    change _ ≤ ∑ l ∈ G.neighborFinset y, size (S ∩ G.neighborFinset l)
    rw [sum_into_sources]
    calc
      _ = ∑ _x ∈ S, (K:ℝ) := by simp [size,mul_comm]
      _ ≤ _ := sum_le_sum fun x hx => by unfold size; exact_mod_cast (hk x hx).trans (pool_ge_code ..)
  have hmany : (k:ℝ) + size P ≤ size T := by
    apply (mul_le_mul_iff_left₀ hS).mp
    change (size U)*m + _ ≤ _ at hgap
    linarith only [hmass,hgap,hpop]
  have hh : k ≤ (T \ P).card := by
    have h := size_sdiff (S:=T) (T:=P)
    have h' : (k:ℝ) ≤ size (T \ P) := by linarith only [hmany,h]
    unfold size at h'; exact_mod_cast h'
  let c := (takeMembers (T \ P) k hh).trans (Function.Embedding.subtype _)
  refine ⟨c,fun j => ?_⟩
  obtain ⟨hc,hP⟩ := mem_sdiff.mp (takeMembers (T \ P) k hh j).property
  exact ⟨hP,(mem_filter.mp hc).2⟩

end
end Cap713.Sample
