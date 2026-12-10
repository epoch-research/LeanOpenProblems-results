import Submission.EG.LocalGeometry

/-! # The cyclic shift of the oriented neighbor pairs

Each turn goes from the incoming slot of one pair to the outgoing slot of
the next. Strictly inside its forward arc only the two other slots and the
single skipped neighbor can occur. -/
namespace EG184.Local
open Finset SimpleGraph
variable {V : Type*} [Fintype V]

open Classical in
noncomputable def rad (G : SimpleGraph V) (x : V → ℕ) (l : ℕ) (u v : V) :=
  max (radius x l v ((G.neighborFinset u).erase v) false)
    (radius x l v ((G.neighborFinset u).erase v) true)

theorem mem_group (G : SimpleGraph V) (x : V → ℕ) (l : ℕ) (u v : V) :
    v ∈ group G x l u ↔ G.Adj u v ∧ Across x l u v := by classical simp [group]

omit [Fintype V] in
theorem across_symm {x : V → ℕ} {l : ℕ} {u v : V} (h : Across x l u v) : Across x l v u :=
  ⟨h.1.symm,h.2.symm⟩

theorem same_group_cell {G : SimpleGraph V} {x : V → ℕ} {l : ℕ} {u v w : V}
    (hv : v ∈ group G x l u) (hw : w ∈ group G x l u) : cell x l v = cell x l w := by
  have h := ((mem_group ..).mp hv).2
  have h' := ((mem_group ..).mp hw).2
  simp only [Across,parent_cell] at h h'; omega

private theorem rotate_cases {n : ℕ} (i : Fin n) :
    ((finRotate n i).val = i.val+1 ∧ i.val+1 < n) ∨
    ((finRotate n i).val = 0 ∧ i.val+1 = n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [coe_finRotate]; split_ifs with he
    · subst i; exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl, Nat.succ_lt_succ (Fin.val_lt_last he)⟩

/-- An open arc in a circle represented in the half-open interval. -/
private def inside (s t a : ℕ) := if s ≤ t then s < a ∧ a < t else s < a ∨ a < t

private theorem inside_of_short {p s t a : ℕ} (hs : s < p) (ht : t < p) (ha : a < p) :
    (s ≠ a ∧ gap p s a < gap p s t) ∨ (t ≠ a ∧ gap p a t < gap p s t) → inside s t a := by
  rw [gap_eq hs ha,gap_eq ha ht,gap_eq hs ht]; unfold inside
  split_ifs <;> omega

private theorem radius_of_few (x : V → ℕ) (l : ℕ) (v : V) (cmp small : Finset V)
    (back : Bool) (travel : ℕ) (ht : travel ≤ 2^l) (hsmall : small.card < 4)
    (h : ∀ w ∈ cmp, cell x l w = cell x l v →
      (if back then circ x l w v else circ x l v w) < travel → w ∈ small) :
    travel ≤ radius x l v cmp back := by
  classical
  calc
    travel = (range travel).card := (card_range _).symm
    _ ≤ _ := by
      apply card_le_card
      intro k hk
      have hkt := mem_range.mp hk
      refine mem_filter.mpr ⟨mem_range.mpr (hkt.trans_le ht),?_⟩
      apply lt_of_le_of_lt (card_le_card ?_) hsmall
      intro w hw
      obtain ⟨hw, hc, hle⟩ := mem_filter.mp hw
      exact h w hw hc (hle.trans_lt hkt)

private theorem budget {n p : ℕ} (I O : Fin n → ℕ) (hI : ∀ i, I i < p) (hO : ∀ i, O i < p)
    (hsep : ∀ i j, i < j → I i < O j ∧ O i < I j) :
    ∑ i, gap p (I i) (O (finRotate n i)) ≤ 2*p := by
  let R := finRotate n
  let extra (i : Fin n) := if i.val+1 = n then p else 0
  have hextra : (∑ i, extra i) ≤ p := by
    cases n with
    | zero => simp
    | succ n =>
      have he (i : Fin (n+1)) : extra i = if i = Fin.last n then p else 0 := by
        simp [extra, Fin.ext_iff]
      simp [he]
  have h1 (i : Fin n) : gap p (I i) (O (R i)) + I i ≤ O (R i) + extra i := by
    rw [gap_eq (hI _) (hO _)]
    rcases rotate_cases i with h | h
    · have hlt : i < R i := by change i.val < (finRotate n i).val; omega
      have := (hsep _ _ hlt).1
      rw [if_pos (by omega),show extra i = 0 from if_neg (by omega)]
      omega
    · rw [show extra i = p from if_pos h.2]; split_ifs <;> have := hI i <;> omega
  have h2 (i : Fin n) : O i ≤ I (R i) + extra i := by
    rcases rotate_cases i with h | h
    · have hlt : i < R i := by change i.val < (finRotate n i).val; omega
      have := (hsep _ _ hlt).2; omega
    · rw [show extra i = p from if_pos h.2]; have := hO i; omega
  have h := sum_le_sum (s := univ) (fun i _ => h1 i)
  have h' := sum_le_sum (s := univ) (fun i _ => h2 i)
  simp only [sum_add_distrib] at h h'
  have ho := Equiv.sum_comp R O
  have hi := Equiv.sum_comp R I
  change ∑ i, gap p (I i) (O (R i)) ≤ _; omega

/-- The interface used when attaching the candidates to right-to-left units. -/
structure Turns (G : SimpleGraph V) (x : V → ℕ) (l : ℕ) (u : V)
    (skip : V → Option V) (d : V → V → Bool) where
  n : ℕ
  inc : Fin n → V
  out : Fin n → V
  inc_inj : Function.Injective inc
  out_inj : Function.Injective out
  inc_mem : ∀ i, inc i ∈ group G x l u
  out_mem : ∀ i, out i ∈ group G x l u
  inc_dir : ∀ i, d u (inc i) = false
  out_dir : ∀ i, d u (out i) = true
  inc_all : ∀ w ∈ group G x l u, skip u ≠ some w → d u w = false → ∃ i, inc i = w
  out_all : ∀ w ∈ group G x l u, skip u ≠ some w → d u w = true → ∃ i, out i = w
  pos : ∀ i, 0 < circ x l (inc i) (out i)
  total : ∑ i, circ x l (inc i) (out i) ≤ 2*(2^l)
  back : ∀ i, circ x l (inc i) (out i) ≤ rad G x l u (out i)
  fwd : ∀ i, circ x l (inc i) (out i) ≤ rad G x l u (inc i)

/-- Construct all turns at a single pivot. -/
theorem turns_nonempty (G : SimpleGraph V) (x : V → ℕ) (hx : Function.Injective x)
    (l : ℕ) (skip : V → Option V) (d : V → V → Bool) (pairs : LocalPairs G x l skip d) (u : V) :
    Nonempty (Turns G x l u skip d) := by
  classical
  obtain ⟨P,hpw,hcov,hdir⟩ := pairs u
  let n := P.length
  let slot (p : V × V) := [p.1,p.2]
  let pair (i : Fin n) := P.get i
  let I (i : Fin n) := if d u (pair i).1 then (pair i).2 else (pair i).1
  let O (i : Fin n) := if d u (pair i).1 then (pair i).1 else (pair i).2
  let R := finRotate n
  let p := 2^l
  let res (v : V) := x v % p
  have hb (v : V) : res v < p := Nat.mod_lt _ (by dsimp [p]; positivity)
  have hIO (i : Fin n) : I i ∈ slot (pair i) ∧ O i ∈ slot (pair i) ∧
      d u (I i) = false ∧ d u (O i) = true := by
    have hd := hdir (pair i) (List.get_mem ..)
    cases h1 : d u (pair i).1 <;> cases h2 : d u (pair i).2 <;> simp_all [I,O,slot]
  have memS (i : Fin n) {w : V} (hm : w ∈ slot (pair i)) : w ∈ group G x l u :=
    ((hcov w).mp (List.mem_flatMap.mpr ⟨pair i,List.get_mem ..,hm⟩)).1
  have hsep {i j : Fin n} (hij : i < j) {v w : V} (hv : v ∈ slot (pair i)) (hw : w ∈ slot (pair j)) :
      res v < res w := by
    apply (res_lt_iff x l (same_group_cell (memS i hv) (memS j hw))).mpr
    exact List.pairwise_iff_get.mp (List.pairwise_flatMap.mp hpw).2 i j hij v hv w hw
  have cover (w : V) (hw : w ∈ group G x l u) (hs : skip u ≠ some w) : ∃ i, w = I i ∨ w = O i := by
    obtain ⟨b,hb,hw'⟩ := List.mem_flatMap.mp ((hcov w).mpr ⟨hw,hs⟩)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    refine ⟨i,?_⟩
    change w ∈ slot (pair i) at hw'
    simp only [slot,List.mem_cons,List.not_mem_nil,or_false] at hw'
    cases hh : d u (pair i).1 <;> simp [I,O,hh] <;> tauto
  have ne_res {v w : V} (hv : v ∈ group G x l u) (hw : w ∈ group G x l u) (hne : v ≠ w) : res v ≠ res w := by
    rcases lt_or_gt_of_ne (fun h => hne (hx h)) with h | h
    · exact ((res_lt_iff x l (same_group_cell hv hw)).mpr h).ne
    · exact ((res_lt_iff x l (same_group_cell hw hv)).mpr h).ne'
  have hI (i : Fin n) := (hIO i).1
  have hO (i : Fin n) := (hIO i).2.1
  have hi : Function.Injective I := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact ((hsep h (hI _) (hI _)).ne (congrArg res he)).elim
    · exact h
    · exact ((hsep h (hI _) (hI _)).ne (congrArg res he.symm)).elim
  have ho : Function.Injective O := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact ((hsep h (hO _) (hO _)).ne (congrArg res he)).elim
    · exact h
    · exact ((hsep h (hO _) (hO _)).ne (congrArg res he.symm)).elim
  have small (i : Fin n) (w : V) (hw : w ∈ group G x l u)
      (hin : inside (res (I i)) (res (O (R i))) (res w)) :
      w ∈ insert (O i) (insert (I (R i)) (skip u).toFinset) := by
    by_cases hs : skip u = some w
    · simp [hs]
    obtain ⟨k,hk⟩ := cover w hw hs
    have hslot : w ∈ slot (pair k) := hk.elim (fun h => h ▸ hI k) (fun h => h ▸ hO k)
    have other : res w ≠ res (I i) ∧ res w ≠ res (O (R i)) := by unfold inside at hin; split at hin <;> omega
    by_cases he : k = i
    · subst k; rcases hk with h | h
      · exact (other.1 (congrArg res h)).elim
      · simp [h]
    by_cases he' : k = R i
    · subst k; rcases hk with h | h
      · simp [h]
      · exact (other.2 (congrArg res h)).elim
    exfalso
    have hne : k.val ≠ i.val := fun e => he (Fin.ext e)
    have hne' : k.val ≠ (R i).val := fun e => he' (Fin.ext e)
    rcases rotate_cases i with hn | hn
    · change (R i).val = i.val+1 ∧ _ at hn
      have hh := hsep (i := i) (j := R i) (by change i.val < (R i).val; omega) (hI _) (hO _)
      rw [inside,if_pos hh.le] at hin
      rcases lt_or_ge k i with hk' | hk'
      · have := hsep hk' hslot (hI _); omega
      · have hk'' : R i < k := by change (R i).val < k.val; change i.val ≤ k.val at hk'; omega
        have := hsep hk'' (hO _) hslot; omega
    · change (R i).val = 0 ∧ _ at hn
      have h1 : R i < k := by change (R i).val < k.val; omega
      have h2 : k < i := by change k.val < i.val; have := k.isLt; omega
      have hh1 := hsep h1 (hO _) hslot
      have hh2 := hsep h2 hslot (hI _)
      unfold inside at hin; split at hin <;> omega
  let dist (i : Fin n) := circ x l (I i) (O (R i))
  have hrad (i : Fin n) (b : Bool) :
      let v := if b then O (R i) else I i
      dist i ≤ radius x l v ((G.neighborFinset u).erase v) b := by
    intro v
    have hv : v ∈ group G x l u := by
      cases b
      · exact memS i (hI i)
      · exact memS _ (hO (R i))
    apply radius_of_few _ _ _ _ (insert (O i) (insert (I (R i)) (skip u).toFinset)) _ _
      (Nat.le_of_lt (Nat.mod_lt _ (by positivity : 0 < 2^l)))
    · have h := card_insert_le (O i) (insert (I (R i)) (skip u).toFinset)
      have h' := card_insert_le (I (R i)) (skip u).toFinset
      have hs : (skip u).toFinset.card ≤ 1 := by cases skip u <;> simp
      omega
    · intro w hw hc hshort
      obtain ⟨hne,hn⟩ := mem_erase.mp hw
      have hw' : w ∈ group G x l u := by
        apply (mem_group ..).mpr ⟨(G.mem_neighborFinset ..).mp hn,?_⟩
        have h := ((mem_group ..).mp hv).2
        simpa only [Across,parent_cell,hc] using h
      apply small i w hw'
      apply inside_of_short (hb _) (hb _) (hb _)
      have hn' := ne_res hv hw' hne.symm
      cases b
      · exact Or.inl ⟨hn',hshort⟩
      · exact Or.inr ⟨hn',hshort⟩
  refine ⟨⟨n,I,fun i => O (R i),hi,ho.comp R.injective,fun i => memS i (hI i),fun i => memS _ (hO _),
    fun i => (hIO i).2.2.1,fun i => (hIO _).2.2.2,?_,?_,?_,?_,?_,?_⟩⟩
  · intro w hw hs hd
    obtain ⟨i,h | h⟩ := cover w hw hs
    · exact ⟨i,h.symm⟩
    · rw [h,(hIO i).2.2.2] at hd; contradiction
  · intro w hw hs hd
    obtain ⟨i,h | h⟩ := cover w hw hs
    · rw [h,(hIO i).2.2.1] at hd; contradiction
    · exact ⟨R.symm i,by rw [R.apply_symm_apply,h]⟩
  · intro i
    have hne : I i ≠ O (R i) := fun h => by have h' := (hIO i).2.2.1; rw [h,(hIO _).2.2.2] at h'; contradiction
    have := ne_res (memS i (hI i)) (memS _ (hO _)) hne
    change 0 < gap p (res (I i)) (res (O (R i)))
    rw [gap_eq (hb _) (hb _)]; split <;> have := hb (I i) <;> omega
  · exact budget (res ∘ I) (res ∘ O) (fun _ => hb _) (fun _ => hb _)
      (fun _ _ h => ⟨hsep h (hI _) (hO _),hsep h (hO _) (hI _)⟩)
  · exact fun i => (hrad i true).trans (le_max_right ..)
  · exact fun i => (hrad i false).trans (le_max_left ..)

end EG184.Local
