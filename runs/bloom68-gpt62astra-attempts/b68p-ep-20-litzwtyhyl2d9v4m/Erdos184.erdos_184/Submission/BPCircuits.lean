import Submission.Base

/-! # Cutting a low-descent circuit partition into simple cycles

`circ F l` sums a transition cost around a nonempty cyclic list. At a cut
through two occurrences of the same vertex all but two terms are unchanged.
The two new descent indicators exceed the old ones by at most one. Each
finished cycle has at least two descents, one from a maximum on each shore.
-/

namespace EG184.BP
namespace Circuits
open Finset Function
open scoped Classical

variable {I V : Type*}

/-- Sum the transitions starting at `a`, passing through `r` and ending at `z`. -/
private def run (F : I → I → ℕ) (a : I) : List I → I → ℕ
  | [], z => F a z
  | b :: r, z => F a b + run F b r z

private def circ (F : I → I → ℕ) : List I → ℕ
  | [] => 0
  | a :: r => run F a r a

private theorem run_join (F : I → I → ℕ) (a : I) (p : List I) (b : I) (q : List I) (z : I) :
    run F a (p ++ b::q) z = run F a p b + run F b q z := by
  induction p generalizing a with
  | nil => simp [run]
  | cons c r ih => simp [run, ih, Nat.add_assoc]

private theorem run_change (F : I → I → ℕ) (a : I) (r : List I) (x y : I) :
    run F a r x + F (r.getLastD a) y = run F a r y + F (r.getLastD a) x := by
  induction r generalizing a with
  | nil => simp [run, Nat.add_comm]
  | cons b r ih => simp only [run, List.getLastD_cons]; have := ih b; omega

/-- Accounting identity before and after cutting between the two intervals. -/
private theorem cut (F : I → I → ℕ) (a : I) (p : List I) (b : I) (q : List I) :
    circ F (a::p) + circ F (b::q) + F (p.getLastD a) b + F (q.getLastD b) a =
      circ F ((a::p) ++ (b::q)) + F (p.getLastD a) a + F (q.getLastD b) b := by
  simp only [List.cons_append, circ, run_join]
  have := run_change F a p a b
  have := run_change F b q b a
  omega

private theorem run_map (F : I → I → ℕ) (P : I → I) (a : I) (r : List I) (z : I)
    (hc : (a::r).IsChain (fun x y => P x = y)) (hl : P ((a::r).getLast (by simp)) = z) :
    run F a r z = ((a::r).map (fun x => F x (P x))).sum := by
  induction r generalizing a with
  | nil => simp_all [run]
  | cons b r ih =>
    obtain ⟨hab,hbr⟩ := List.isChain_cons_cons.mp hc
    simp only [List.getLast_cons_cons] at hl
    rw [run, ih b hbr hl]; simp [hab]

private theorem circ_eq_sum [DecidableEq I] (F : I → I → ℕ) (l : List I) (hn : l.Nodup) :
    circ F l = ∑ a ∈ l.toFinset, F a (l.formPerm a) := by
  cases l with
  | nil => simp [circ]
  | cons a r =>
    rw [List.sum_toFinset _ hn]
    apply run_map
    · exact List.isChain_iff_getElem.mpr ((a::r).formPerm_apply_lt_getElem hn)
    · exact List.formPerm_apply_getLast _ _

private theorem circ_rot [DecidableEq I] (F : I → I → ℕ) {l l' : List I} (hn : l.Nodup)
    (h : l ~r l') : circ F l = circ F l' := by
  rw [circ_eq_sum _ _ hn, circ_eq_sum _ _ (h.nodup_iff.mp hn), List.formPerm_eq_of_isRotated hn h,
    List.toFinset_eq_of_perm _ _ h.perm]

/-- A non-simple source list admits two equal sources with two nonempty cyclic intervals. -/
private theorem repeats_aux (src : I → V) (l : List I) (hs : ¬ (l.map src).Nodup) :
    ∃ u a p b q, l = u ++ a :: (p ++ b :: q) ∧ src a = src b := by
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    by_cases hm : src a ∈ l.map src
    · obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      obtain ⟨p,q,hl⟩ := List.mem_iff_append.mp hb
      exact ⟨[],a,p,b,q, by simp [hl], he.symm⟩
    · have ht : ¬ (l.map src).Nodup := fun ht => hs (List.nodup_cons.mpr ⟨hm,ht⟩)
      obtain ⟨u,b,p,c,q,hl,he⟩ := ih ht
      exact ⟨a::u,b,p,c,q, by simp [hl], he⟩

private theorem repeats (src : I → V) (l : List I) (hs : ¬ (l.map src).Nodup) :
    ∃ a p b q, (l ~r ((a::p) ++ (b::q))) ∧ src a = src b := by
  obtain ⟨u,a,p,b,q,rfl,he⟩ := repeats_aux src l hs
  refine ⟨a,p,b,q++u,?_,he⟩
  simpa [List.append_assoc] using (List.isRotated_append (l := u) (l' := a :: (p ++ b :: q)))

variable [LinearOrder V] (src dst : I → V)

private def turn (a b : I) : ℕ := if dst b < src a then 1 else 0
private def gap (a b : I) : ℕ := if dst a = src b then 0 else 1
private def arcEdge (a : I) : Sym2 V := s(src a,dst a)
private def drawn [DecidableEq I] (l : List I) := l.toFinset.image (arcEdge src dst)

private theorem turn_switch (x y a b : I) :
    turn src dst x a + turn src dst y b ≤ turn src dst x b + turn src dst y a + 1 := by
  simp only [turn]; split_ifs <;> first | omega | order

private theorem cycle_cut (a : I) (p : List I) (b : I) (q : List I) (h : src a = src b)
    (hc : circ (gap src dst) ((a::p) ++ (b::q)) = 0) :
    circ (gap src dst) (a::p) = 0 ∧ circ (gap src dst) (b::q) = 0 ∧
      circ (turn src dst) (a::p) + circ (turn src dst) (b::q) ≤
      circ (turn src dst) ((a::p) ++ (b::q)) + 1 := by
  have h₁ := cut (gap src dst) a p b q
  have eq (e : I) : gap src dst e a = gap src dst e b := by simp [gap, h]
  rw [hc, eq, eq] at h₁
  have h₂ := cut (turn src dst) a p b q
  have h₃ := turn_switch src dst (p.getLastD a) (q.getLastD b) a b
  omega

/-- Read off the underlying vertex walk, including its final vertex. -/
private theorem path_edges_run [DecidableEq I] (a : I) (r : List I) (z : I)
    (hc : run (gap src dst) a r z = 0) :
    pathEdges ((a::r).map src ++ [src z]) = drawn src dst (a::r) := by
  induction r generalizing a with
  | nil =>
    have he : dst a = src z := by simpa [run, gap] using hc
    simp [pathEdges, drawn, arcEdge, he]
  | cons b r ih =>
    obtain ⟨he,hr⟩ := Nat.add_eq_zero_iff.mp hc
    have he : dst a = src b := by simpa [gap] using he
    change insert s(src a,src b) (pathEdges ((b::r).map src ++ [src z])) = _
    rw [ih b hr]; simp [drawn, arcEdge, he]

private theorem no_loop (A : Finset V) (hb : ∀ a, src a ∈ A ↔ dst a ∉ A) (a : I) :
    src a ≠ dst a := by
  intro he
  have h := hb a
  rw [he] at h; tauto

/-- Each shore supplies a maximum whose next two-step move is strictly down.
No two-step move can return to its source, by uniqueness of undirected edges. -/
private theorem ring_bounds [DecidableEq I] (A : Finset V)
    (inj : Injective (arcEdge src dst)) (hb : ∀ a, src a ∈ A ↔ dst a ∉ A)
    (S : Finset I) (P : I → I) (hne : S.Nonempty)
    (hn : ∀ a ∈ S, P a ∈ S) (hc : ∀ a ∈ S, dst a = src (P a)) :
    3 ≤ S.card ∧ 2 ≤ ∑ a ∈ S, turn src dst a (P a) := by
  classical
  have n₁ (a) (ha : a ∈ S) : a ≠ P a := fun he => no_loop src dst A hb a
    ((congrArg src he).trans (hc a ha).symm)
  have n₂ (a) (ha : a ∈ S) : dst (P a) ≠ src a := by
    intro h
    apply n₁ a ha
    apply inj
    simp only [arcEdge, h, ← hc a ha, Sym2.eq_swap]
  obtain ⟨a,ha⟩ := hne
  have hpa := hn a ha
  have hppa := hn _ hpa
  constructor
  · have h₂ : a ≠ P (P a) := fun h => n₂ a ha ((hc _ hpa).trans (congrArg src h).symm)
    have hsub : ({a,P a,P (P a)} : Finset I) ⊆ S := by simp [insert_subset_iff,ha,hpa,hppa]
    simpa [n₁ a ha, n₁ _ hpa, h₂] using card_le_card hsub
  · have flip (a) (ha : a ∈ S) : src a ∈ A ↔ src (P a) ∉ A := (hc a ha) ▸ hb a
    have find (u) (hu : u ∈ S) :
        ∃ x ∈ S, (src x ∈ A ↔ src u ∈ A) ∧ turn src dst x (P x) = 1 := by
      let T := S.filter (fun x => src x ∈ A ↔ src u ∈ A)
      obtain ⟨x,hx,hmax⟩ := T.exists_max_image src ⟨u, mem_filter.mpr ⟨hu,Iff.rfl⟩⟩
      obtain ⟨hxs,hside⟩ := mem_filter.mp hx
      have hpx := hn x hxs
      have h₁ := flip x hxs
      have h₂ := flip _ hpx
      have hpp : P (P x) ∈ T := mem_filter.mpr ⟨hn _ hpx, by tauto⟩
      have hle := hmax _ hpp
      rw [← hc _ hpx] at hle
      exact ⟨x,hxs,hside, if_pos (lt_of_le_of_ne hle (n₂ x hxs))⟩
    obtain ⟨x,hx,hsx,htx⟩ := find a ha
    obtain ⟨y,hy,hsy,hty⟩ := find _ hpa
    have hxy : x ≠ y := by rintro rfl; have := flip a ha; tauto
    have hsub : ({x,y} : Finset I) ⊆ S := by simp [insert_subset_iff,hx,hy]
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun a => turn src dst a (P a)) hsub
      (fun _ _ _ => Nat.zero_le _)
    simpa [hxy,htx,hty] using hh

private theorem pack_ring [DecidableEq I] (A : Finset V)
    (inj : Injective (arcEdge src dst)) (hb : ∀ a, src a ∈ A ↔ dst a ∉ A)
    (l : List I) (hn : l.Nodup) (hne : l ≠ []) (hc : circ (gap src dst) l = 0) :
    ∃ k, Pack (drawn src dst l) k ∧ k + 1 ≤ circ (turn src dst) l := by
  classical
  by_cases hs : (l.map src).Nodup
  · have hconn (a) (ha : a ∈ l.toFinset) : dst a = src (l.formPerm a) := by
      rw [circ_eq_sum _ _ hn] at hc
      have hh := (sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ l.toFinset) => Nat.zero_le _)).mp hc a ha
      simpa [gap] using hh
    obtain ⟨hlen,hturn⟩ := ring_bounds src dst A inj hb l.toFinset l.formPerm
      ((List.toFinset_nonempty_iff l).mpr hne) (by simp) hconn
    have hed : cycleEdges (l.map src) = drawn src dst l := by
      cases l with
      | nil => contradiction
      | cons a r => exact path_edges_run src dst a r a hc
    refine ⟨1, hed ▸ Pack.cycle (l.map src) hs ?_, ?_⟩
    · simpa [List.toFinset_card_of_nodup hn] using hlen
    · rwa [circ_eq_sum _ _ hn]
  · obtain ⟨a,p,b,q,hr,he⟩ := repeats src l hs
    have hj := hr.nodup_iff.mp hn
    obtain ⟨hp,hq,hdis⟩ := List.nodup_append.mp hj
    have hc' := (circ_rot (gap src dst) hn hr).symm.trans hc
    obtain ⟨hc₁,hc₂,hbound⟩ := cycle_cut src dst a p b q he hc'
    obtain ⟨i,hi,bi⟩ := pack_ring A inj hb (a::p) hp (by simp) hc₁
    obtain ⟨j,hj,bj⟩ := pack_ring A inj hb (b::q) hq (by simp) hc₂
    have hed : drawn src dst l = drawn src dst (a::p) ∪ drawn src dst (b::q) := by
      simp only [drawn, List.toFinset_eq_of_perm _ _ hr.perm, List.toFinset_append, image_union]
    have hd : Disjoint (drawn src dst (a::p)) (drawn src dst (b::q)) :=
      (disjoint_image inj).2 (disjoint_iff_ne.mpr fun x hx y hy => hdis x (List.mem_toFinset.mp hx) y
        (List.mem_toFinset.mp hy))
    refine ⟨i+j, hed ▸ Pack.union hi hj hd, ?_⟩
    have := circ_rot (turn src dst) hn hr
    omega
termination_by l.length
decreasing_by all_goals have hh := hr.perm.length_eq; simp only [List.length_append, List.length_cons] at *; omega

/-- Peel permutation orbits from an orbit-closed set of edges. -/
private theorem pack_orbits [Fintype I] [DecidableEq I] (P : Equiv.Perm I) (A : Finset V)
    (inj : Injective (arcEdge src dst)) (hb : ∀ a, src a ∈ A ↔ dst a ∉ A)
    (conn : ∀ a, dst a = src (P a)) (S : Finset I)
    (hS : ∀ x ∈ S, ∀ y, P.SameCycle x y → y ∈ S) :
    Pack (S.image (arcEdge src dst)) (∑ a ∈ S, turn src dst a (P a)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simpa using (Pack.empty (V := V))
  have hfix : x ∈ P.support := Equiv.Perm.mem_support.mpr fun he =>
    no_loop src dst A hb x ((congrArg src he).symm.trans (conn _).symm)
  let l := P.toList x
  let T := l.toFinset
  have ht (a) : a ∈ T ↔ P.SameCycle x a := by simp [T,l, Equiv.Perm.mem_toList_iff,hfix]
  have hxt := (ht x).2 (Equiv.Perm.SameCycle.refl _ _)
  have hsub : T ⊆ S := fun y hy => hS x hx y ((ht y).1 hy)
  have hn : l.Nodup := P.nodup_toList _
  have hnemp : l ≠ [] := (List.toFinset_nonempty_iff l).mp ⟨x,hxt⟩
  have hP (a) (ha : a ∈ l.toFinset) : l.formPerm a = P a := by
    have ha := List.mem_toFinset.mp ha
    rw [List.formPerm_apply_mem_eq_next hn a ha]; exact P.next_toList_eq_apply x a ha
  have hsum (F : I → I → ℕ) : circ F l = ∑ a ∈ T, F a (P a) := by
    rw [circ_eq_sum _ _ hn]; exact sum_congr rfl (fun a ha => by rw [hP a ha])
  have hc : circ (gap src dst) l = 0 := by rw [hsum]; simp [gap, conn]
  obtain ⟨k,hk,hbnd⟩ := pack_ring src dst A inj hb l hn hnemp hc
  have hT : Pack (T.image (arcEdge src dst)) (∑ a ∈ T, turn src dst a (P a)) :=
    hk.weaken ((Nat.le_succ _).trans (hbnd.trans_eq (hsum _)))
  have hrem : ∀ u ∈ S \ T, ∀ v, P.SameCycle u v → v ∈ S \ T := by
    intro u hu v huv
    obtain ⟨hus,hut⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨hS u hus v huv, fun hv => hut ((ht _).2 (((ht _).1 hv).trans huv.symm))⟩
  have H := pack_orbits P A inj hb conn (S \ T) hrem
  have hd : Disjoint ((S \ T).image (arcEdge src dst)) (T.image (arcEdge src dst)) :=
    (disjoint_image inj).2 (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 h₂)
  have HH := Pack.union H hT hd
  rwa [← image_union, sdiff_union_of_subset hsub, sum_sdiff hsub] at HH
termination_by S.card
decreasing_by exact card_lt_card (sdiff_ssubset hsub ⟨x,hxt⟩)

end Circuits
 
open Finset Function

/-- A directed routing of a simple bipartite graph packs at a cost bounded
by its total number of descending transitions. -/
theorem permutation_pack {I V : Type*} [Fintype I] [LinearOrder V] (src dst : I → V)
    (P : Equiv.Perm I) (A : Finset V) (inj : Injective (fun a => s(src a,dst a)))
    (hb : ∀ a, src a ∈ A ↔ dst a ∉ A) (conn : ∀ a, dst a = src (P a)) :
    Pack (univ.image (fun a => s(src a,dst a))) (∑ a, if dst (P a) < src a then 1 else 0) := by
  classical
  exact Circuits.pack_orbits src dst P A inj hb conn univ (by simp)

end EG184.BP
