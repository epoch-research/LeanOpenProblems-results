import Submission.D713RouteLarge

/-! §3 in the large-order and weak-edge formulations. A guard is not required
to miss the tested edge's labels. All constants are uniform over the label type. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section
variable {V Z : Type*} {G : SimpleGraph V} {l : Labels V Z}

/-- A length-`L` alternative for every guard off the two endpoints. -/
def Strong (G : SimpleGraph V) (l : Labels V Z) (L K : ℕ) (x y : V) : Prop :=
  ∀ S : Finset (V ⊕ Z), S.card ≤ K → Sum.inl x ∉ S → Sum.inl y ∉ S →
    ∃ p : G.Walk x y, p.length = L ∧ Valid l p ∧ Disjoint (names l p) S

def weakEdges [Fintype V] (G : SimpleGraph V) (l : Labels V Z) (L K : ℕ) :=
  G.edgeFinset.filter fun e ↦ ∃ x y, e = s(x,y) ∧ ¬ Strong G l L K x y

theorem strong_of_not_weak [Fintype V] {x y} {L K : ℕ} (adj : G.Adj x y)
    (h : s(x,y) ∉ weakEdges G l L K) : Strong G l L K x y :=
  by_contra fun hn ↦ h (mem_filter.mpr ⟨G.mem_edgeFinset.mpr adj,x,y,rfl,hn⟩)

/-- Quantitative weak-edge substitution, for `L = 4r-1` (in particular 65535).
The right side is O(n^(1+1/1024)), even for arbitrarily large fixed q and K. -/
theorem weak_estimate (q K r : ℕ) (hr : 16384 ≤ r) : ∃ B : ℝ, 0 < B ∧
    ∀ {V Z : Type*} [Fintype V] (G : SimpleGraph V) (l : Labels V Z) (T : Finset V),
      Cross G T → Local (G := G) l univ q → 0 < Fintype.card V →
      (weakEdges G l (4*r-1) K).card ≤ 2^(2+q+K)*⌈B*(Fintype.card V:ℝ)^(1+gamma)⌉₊ := by
  classical
  obtain ⟨B,hB,force⟩ := routing q r 2 2 (by decide) hr
  refine ⟨B,hB,?_⟩; intro V Z inst G l T cross H hn
  let W := weakEdges G l (4*r-1) K
  have sub : W ⊆ G.edgeFinset := filter_subset ..
  have guards (e : Sym2 V) : ∃ S : Finset (V ⊕ Z), e ∈ W → S.card ≤ K ∧
      ∀ x y, e = s(x,y) → Sum.inl x ∉ S ∧ ∀ p : G.Walk x y, p.length = 4*r-1 → Valid l p → ¬Disjoint (names l p) S := by
    by_cases he : e ∈ W
    · obtain ⟨u,v,rfl,fail⟩ := (mem_filter.mp he).2
      unfold Strong at fail; push Not at fail; obtain ⟨S,hk,hu,hv,hp⟩ := fail
      refine ⟨S,fun _ ↦ ⟨hk,?_⟩⟩; intro x y eqn
      rcases Sym2.eq_iff.mp eqn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hu,hp⟩
      · exact ⟨hv,fun p hl hg ↦ by simpa using hp p.reverse (by simpa using hl) ((valid_rev ..).mpr hg)⟩
    · exact ⟨∅,fun h ↦ (he h).elim⟩
  choose S g using guards
  apply weak_bound W sub S (q := q) (K := K) (L := 4*r-1)
  · intro e he; refine ⟨?_,(g e he).1⟩; induction e using Sym2.ind with | _ x y =>
      exact H.size x (mem_univ _) y (mem_filter.mpr ⟨mem_univ _, G.mem_edgeFinset.mp (sub he)⟩)
  · exact fun x y he ↦ ((g _ he).2 x y rfl).1
  · exact fun x y he ↦ ((g _ he).2 x y rfl).2
  · intro J le many
    obtain ⟨net⟩ := force J l T (fun x y h ↦ cross x y (le h)) (H.restrict le Subset.rfl) hn
      ((Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr many.le))
    exact grid_rim net (by omega) (i := 0) (j := 1) (by decide) (b := 0) (c := 1) (by decide)

/-- At most `n` names, at least `n^(1+1/512)` edges, prescribed terminal side. -/
theorem routing_eventually (q h m r : ℕ) (hh : h ≤ 8) (hr : 16384 ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ {V Z : Type*} [Fintype V] (G : SimpleGraph V) (l : Labels V Z) (T : Finset V),
      Fintype.card V ≤ n → (n:ℝ)^(1+1/512:ℝ) ≤ G.edgeFinset.card → Cross G T → Local (G := G) l univ q →
      Nonempty (Grid G l T r h m) := by
  obtain ⟨B,hB,force⟩ := routing q r h m hh hr
  have lim := (tendsto_rpow_atTop (by norm_num : 0 < gamma)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_ge_atTop B,eventually_gt_atTop (0:ℕ)] with n hn hp
  intro V Z inst G l T size edges cross H
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  have e : 0 < G.edgeFinset.card := by exact_mod_cast (Real.rpow_pos_of_pos hn' _).trans_le edges
  have v : 0 < Fintype.card V := by
    obtain ⟨e,he⟩ := card_pos.mp e; induction e using Sym2.ind with | _ x y => exact Fintype.card_pos_iff.mpr ⟨x⟩
  apply force G l T cross H v
  calc B*(Fintype.card V:ℝ)^(1+gamma) ≤ (n:ℝ)^gamma * (n:ℝ)^(1+gamma) :=
         mul_le_mul hn (Real.rpow_le_rpow (by positivity) (by exact_mod_cast size) (by norm_num)) (by positivity) (by positivity)
       _ = (n:ℝ)^(1+1/512:ℝ) := by rw [← Real.rpow_add hn']; norm_num [gamma]
       _ ≤ _ := edges

section Collision
variable {T : Finset V} {r h m : ℕ} (net : Grid G l T r h m) (hr : 0 < r)

private theorem end_foot {x y} {p : G.Walk x y} (hl : 0 < p.length) : Sum.inl y ∈ foot l p := by
  simpa [foot] using p.end_mem_tail_support (Walk.not_nil_iff_lt_length.mpr hl)

include hr

theorem Grid.router_ne_terminal (i : Fin h) (j : Fin m) : net.router i ≠ (net.fan j).t := by
  let F := net.fan j; have e := end_foot (l := l) (p := F.p i) (by simpa [F.len] using hr)
  simp only [foot,inl_mem_disjSum,List.mem_toFinset] at e
  exact fun eq ↦ not_start (F.valid i).1 ((congrArg (fun v ↦ v ∈ (F.p i).support.tail) eq).mp e)

theorem Grid.router_injective (j : Fin m) : Function.Injective net.router := by
  let F := net.fan j
  have rt i := end_foot (l := l) (p := F.p i) (by simpa [F.len] using hr)
  intro i k eq; by_contra ne; exact Finset.disjoint_left.mp (F.sep i k ne) (rt i) ((congrArg (fun v ↦ Sum.inl v ∈ foot l (F.p k)) eq).mpr (rt k))

theorem Grid.terminal_injective (i : Fin h) : Function.Injective (fun j ↦ (net.fan j).t) := by
  have term j : Sum.inl (net.fan j).t ∈ (net.fan j).used := mem_biUnion.mpr ⟨i,mem_univ _,end_foot (by simpa [(net.fan j).len] using hr)⟩
  intro j k eq; by_contra ne; exact Finset.disjoint_left.mp (net.across j k ne) (term j) ((congrArg (fun v ↦ Sum.inl v ∈ (net.fan k).used) eq).mpr (term k))

/-- Exact intersection rule for distinct legs of the subdivision, including
when their endpoints are on the same side. No label can be shared. -/
theorem Grid.collision {i k : Fin h} {j b : Fin m} (ne : (i,j) ≠ (k,b)) {u : V ⊕ Z}
    (one : u ∈ names l ((net.fan j).p i)) (two : u ∈ names l ((net.fan b).p k)) :
    (j = b ∧ u = .inl (net.fan j).t) ∨ (i = k ∧ u = .inl (net.router i)) := by
  have other {j : Fin m} {i k : Fin h} (hk : i ≠ k) : Sum.inl (net.router i) ∉ names l ((net.fan j).p k) := by
    intro z; rw [names_eq,mem_insert] at z; rcases z with e|e
    · exact net.router_ne_terminal hr i j (Sum.inl.inj e)
    · apply Finset.disjoint_left.mp ((net.fan j).sep i k hk) _ e
      exact end_foot (by simpa [(net.fan j).len] using hr)
  by_cases jb : j = b
  · subst b; left; refine ⟨rfl,?_⟩; by_contra hn
    rw [names_eq,mem_insert] at one two
    exact Finset.disjoint_left.mp ((net.fan j).sep i k (fun e ↦ ne (by simp [e]))) (one.resolve_left hn) (two.resolve_left hn)
  · have mem {a : Fin m} {d : Fin h} (h : u ∈ names l ((net.fan a).p d)) : u = .inl (net.router d) ∨ u ∈ (net.fan a).used := by
      rw [← names_rev,names_eq,mem_insert] at h; exact h.imp_right fun h ↦ mem_biUnion.mpr ⟨d,mem_univ _,h⟩
    have eq : u = .inl (net.router i) ∨ u = .inl (net.router k) := by
      by_contra! hn; exact Finset.disjoint_left.mp (net.across j b jb) ((mem one).resolve_left hn.1) ((mem two).resolve_left hn.2)
    right; by_cases ik : i = k
    · subst k; exact ⟨rfl,or_self_iff.mp eq⟩
    · rcases eq with rfl|rfl
      · exact (other ik two).elim
      · exact (other (Ne.symm ik) one).elim
end Collision
end
end D713.Route
