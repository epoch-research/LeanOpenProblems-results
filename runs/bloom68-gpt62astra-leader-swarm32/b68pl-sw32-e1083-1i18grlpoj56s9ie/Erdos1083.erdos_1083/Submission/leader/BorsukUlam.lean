import Submission.TuckerMesh
import FormalConjecturesUtil

/-! Basic finite chains in an augmented simplex, over the field with two elements.
These model the target of the combinatorial Borsuk–Ulam argument. -/
namespace Tucker
open Finset Finsupp Classical

abbrev K := ZMod 2
abbrev Ch (V : Type*) := (Finset V) →₀ K
noncomputable def elt {V : Type*} (s : Finset V) : Ch V := Finsupp.single s 1

variable {V : Type*}

private theorem char_two_ch (x : Ch V) : x + x = 0 := by
  ext1 s
  simp [ZMod.charP, CharTwo.add_self_eq_zero]

noncomputable def bd : Ch V →ₗ[K] Ch V := by
  classical
  exact Finsupp.linearCombination K fun s => ∑ v ∈ s, elt (s.erase v)

@[simp] theorem bd_elt (s : Finset V) : bd (Tucker.elt s) = ∑ v ∈ s, elt (s.erase v) := by
  classical
  simp [bd, elt]

noncomputable def cone (v : V) : Ch V →ₗ[K] Ch V := by
  classical
  exact Finsupp.linearCombination K fun s => if v ∈ s then 0 else elt (insert v s)

@[simp] theorem cone_elt (v : V) (s : Finset V) : cone v (Tucker.elt s) = if v ∈ s then 0 else elt (insert v s) := by
  classical
  unfold cone elt
  simp

private theorem cone_homotopy_elt (v : V) (s : Finset V) : bd (cone v (Tucker.elt s)) + cone v (bd (Tucker.elt s)) = elt s := by
  classical
  by_cases hv : v ∈ s
  · simp only [cone_elt, if_pos hv, map_zero, zero_add, bd_elt, map_sum, mem_erase,
      if_neg, ite_eq_left_iff]
    rw [Finset.sum_eq_single v]
    · simp [hv]
    · intro u hu huv
      simp [huv.symm, hv]
    · simp [hv]
  · simp only [cone_elt, if_neg hv, bd_elt, Finset.sum_insert hv, erase_insert hv,
      map_sum, mem_erase, hv, and_false, if_false]
    rw [add_assoc, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero (fun u hu => by
      rw [Finset.erase_insert_of_ne (show v ≠ u from fun h => hv (h ▸ hu))]; exact char_two_ch _), add_zero]

@[simp] theorem cone_homotopy (v : V) (x : Ch V) : bd (cone v x) + cone v (bd x) = x := by
  suffices h : (bd.comp (cone v)) + (cone v).comp bd = (LinearMap.id : Ch V →ₗ[K] Ch V) by
    exact DFunLike.congr_fun h x
  apply Finsupp.lhom_ext
  intro s c
  rw [← Finsupp.smul_single_one]
  simp only [map_smul, RingHom.id_apply]
  congr 1
  exact cone_homotopy_elt v s

theorem ch_ext {M : Type*} [AddCommMonoid M] [Module K M] {L L' : Ch V →ₗ[K] M}
    (h : ∀ s, L (Tucker.elt s) = L' (Tucker.elt s)) : L = L' := by
  apply Finsupp.lhom_ext
  intro s c
  rw [← Finsupp.smul_single_one]
  simp only [map_smul]
  congr 1
  exact h s

@[simp] theorem bd_bd (x : Ch V) : bd (bd x) = 0 := by
  suffices h : (bd.comp bd : Ch V →ₗ[K] Ch V) = 0 by
    exact DFunLike.congr_fun h x
  apply ch_ext
  intro s
  change bd (bd (Tucker.elt s)) = 0
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    have h1 := cone_homotopy v (Tucker.elt s)
    have h2 := cone_homotopy v (bd (Tucker.elt s))
    simp only [ih, map_zero, add_zero] at h2
    simp only [cone_elt, if_neg hv] at h1
    have h3 := congrArg bd h1
    rw [map_add, h2] at h3
    exact add_right_cancel (b := bd (Tucker.elt s)) (c := 0) (by simpa only [zero_add] using h3)

/-- Every simplex on which a chain has nonzero coefficient satisfies `P`. -/
def Carr (P : Finset V → Prop) (x : Ch V) : Prop := ∀ s ∈ x.support, P s

theorem Carr.mono {P Q : Finset V → Prop} {x : Ch V} (h : Carr P x)
    (hPQ : ∀ s, P s → Q s) : Carr Q x := fun s hs => hPQ s (h s hs)

theorem Carr.zero (P : Finset V → Prop) : Carr P 0 := by simp [Carr]

theorem Carr.elt {P : Finset V → Prop} {s : Finset V} (h : P s) : Carr P (Tucker.elt s) := by
  simpa [Carr, Tucker.elt] using h

theorem Carr.add {P : Finset V → Prop} {x y : Ch V} (hx : Carr P x) (hy : Carr P y) : Carr P (x+y) := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h|h
  · exact hx s h
  · exact hy s h

theorem Carr.lc {I : Type*} {P : Finset V → Prop} {x : I →₀ K} {y : I → Ch V}
    (h : ∀ i ∈ x.support, Carr P (y i)) : Carr P (Finsupp.linearCombination K y x) := by
  classical
  intro s hs
  by_contra hP
  apply Finsupp.mem_support_iff.mp hs
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply, Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have : (y i) s = 0 := Finsupp.notMem_support_iff.mp (fun hs => hP (h i hi s hs))
  simp [this]

theorem Carr.map {M : Type*} {P : Finset V → Prop} {L : Ch M →ₗ[K] Ch V} {x : Ch M}
    (h : ∀ s ∈ x.support, Carr P (L (Tucker.elt s))) : Carr P (L x) := by
  have hL : L = Finsupp.linearCombination K (fun s => L (Tucker.elt s)) := by
    apply ch_ext; intro s; simp [Tucker.elt]
  rw [hL]
  exact Carr.lc h

theorem Carr.cone {P : Finset V → Prop} (v : V) (x : Ch V)
    (h : ∀ s ∈ x.support, v ∉ s → P (insert v s)) : Carr P (cone v x) := by
  apply Carr.map
  intro s hs
  by_cases hv : v ∈ s
  · rw [cone_elt, if_pos hv]; exact Carr.zero _
  · rw [cone_elt, if_neg hv]; exact Carr.elt (h s hs hv)

theorem Carr.sum {I : Type*} {P : Finset V → Prop} {s : Finset I} {f : I → Ch V}
    (h : ∀ i ∈ s, Carr P (f i)) : Carr P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Carr.zero P
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]; exact .add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem Carr.bd {P : Finset V → Prop} (x : Ch V)
    (h : ∀ s ∈ x.support, ∀ v ∈ s, P (s.erase v)) : Carr P (Tucker.bd x) := by
  apply Carr.map
  intro s hs
  rw [bd_elt]
  exact Carr.sum (fun v hv => Carr.elt (h s hs v hv))

abbrev Lbl (k : ℕ) := (Fin k) × Bool
noncomputable local instance (priority := high) {k : ℕ} : DecidableEq (Lbl k) := Classical.decEq _

def op {k : ℕ} : Lbl k ≃ Lbl k where
  toFun z := (z.1, !z.2)
  invFun z := (z.1, !z.2)
  left_inv z := by simp
  right_inv z := by simp

@[simp] theorem op_symm {k : ℕ} : (op : Lbl k ≃ Lbl k).symm = op := rfl
@[simp] theorem op_op {k : ℕ} (v : Lbl k) : op (op v) = v := op.left_inv v

noncomputable def turn {k : ℕ} : Ch (Lbl k) →ₗ[K] Ch (Lbl k) :=
  Finsupp.lmapDomain K K op.finsetCongr

@[simp] theorem turn_elt {k : ℕ} (s : Finset (Lbl k)) : turn (Tucker.elt s) = Tucker.elt (s.map op.toEmbedding) := by
  simp [turn, Tucker.elt, Finsupp.lmapDomain_apply]

@[simp] theorem turn_coeff {k : ℕ} (x : Ch (Lbl k)) (s : Finset (Lbl k)) : turn x s = x (op.finsetCongr s) := by
  rw [turn, Finsupp.lmapDomain_apply, Finsupp.mapDomain_equiv_apply]; rfl

@[simp] theorem turn_cone {k : ℕ} (v : Lbl k) (x : Ch (Lbl k)) : turn (cone v x) = cone (op v) (turn x) := by
  refine DFunLike.congr_fun ((ch_ext ?_) : turn.comp (cone v) = (cone (op v)).comp turn) x
  intro s
  simp only [LinearMap.comp_apply, cone_elt, turn_elt]
  by_cases hv : v ∈ s <;> simp [hv]

@[simp] theorem turn_bd {k : ℕ} (x : Ch (Lbl k)) : turn (bd x) = bd (turn x) := by
  refine DFunLike.congr_fun ((ch_ext ?_) : turn.comp bd = (bd.comp turn : Ch (Lbl k) →ₗ[K] _)) x
  intro s
  simp only [LinearMap.comp_apply, turn_elt, bd_elt, map_sum, Finset.sum_map, Finset.map_erase]

/-- The nondegeneracy condition on faces of the cross-polytope. -/
def Good {k : ℕ} (j : ℕ) (s : Finset (Lbl k)) : Prop := s.card = j+1 ∧ ∀ v ∈ s, op v ∉ s

private theorem good_card {k j : ℕ} {s : Finset (Lbl k)} (h : Good j s) : s.card ≤ k := by
  have h_inj : Set.InjOn Prod.fst (s : Set (Lbl k)) := by
    rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' he
    have : a = a' := he
    subst a'
    cases b <;> cases b' <;> first | rfl | exact ((h.2 _ hab) hab').elim
  rw [← Finset.card_image_of_injOn h_inj]
  simpa using Finset.card_le_univ (s.image Prod.fst)

private theorem good_erase {k j : ℕ} {s : Finset (Lbl k)} (h : Good (j+1) s) {v : Lbl k} (hv : v ∈ s) :
    Good j (s.erase v) := by
  refine ⟨by simp [Finset.card_erase_of_mem hv, h.1], ?_⟩
  intro a ha ha'
  exact h.2 a (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase ha')

private theorem good_not_fixed {k j : ℕ} {s : Finset (Lbl k)} (hs : Good j s) : op.finsetCongr s ≠ s := by
  intro he
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.1]; omega)
  apply hs.2 v hv
  rw [← he]
  exact Finset.mem_map.mpr ⟨v,hv,rfl⟩

private theorem turn_split {k j : ℕ} {x : Ch (Lbl k)} (h : Carr (Good j) x) (h0 : x + turn x = 0) :
    ∃ y, Carr (Good j) y ∧ x = y + turn y := by
  classical
  let e := Fintype.equivFin (Finset (Lbl k))
  let f := (op (k := k)).finsetCongr
  have hff (s) : f (f s) = s := f.left_inv s
  have hinv (s) : x (f s) = x s := by
    have hz := (DFunLike.congr_fun h0 s)
    rw [Finsupp.add_apply, turn_coeff, Finsupp.zero_apply, add_eq_zero_iff_neg_eq, CharTwo.neg_eq] at hz
    exact hz.symm
  let p (s : Finset (Lbl k)) := e s < e (f s)
  refine ⟨x.filter p, fun s hs => h s (Finset.mem_filter.mp (Finsupp.support_filter p x ▸ hs)).1, ?_⟩
  ext s
  simp only [Finsupp.add_apply, turn_coeff, Finsupp.filter_apply]
  change x s = (if e s < e (f s) then x s else 0) + if e (f s) < e (f (f s)) then x (f s) else 0
  rw [hff, hinv]
  rcases lt_trichotomy (e s) (e (f s)) with hl | he | hg
  · simp [hl, not_lt_of_gt hl]
  · have hx : x s = 0 := Finsupp.notMem_support_iff.mp (fun hs => good_not_fixed (h s hs) (e.injective he).symm)
    simp [hx]
  · simp [hg, not_lt_of_gt hg]

/-- An antipodal Smith chain cannot have one odd point in dimension zero. -/
theorem obstruction (k : ℕ) (C : ℕ → Ch (Lbl k)) (hc : ∀ j, j ≤ k → Carr (Good j) (C j))
    (hb : ∀ j, j<k → bd (C (j+1)) = C j + turn (C j)) : bd (C 0) ∅ = 0 := by
  classical
  have htop : C k = 0 := by
    ext s
    apply Finsupp.notMem_support_iff.mp
    intro hs
    have H := hc k le_rfl s hs
    have hle := good_card H
    rw [H.1] at hle; omega
  let P (j : ℕ) := ∃ b t : Ch (Lbl k), Carr (Good j) b ∧ C j = bd t + (b + turn b)
  have hP : P k := ⟨0,0,Carr.zero _,by simp [htop]⟩
  have H0 : P 0 := by
    apply Nat.decreasingInduction' (P := P) (n := k) _ (Nat.zero_le k) hP
    intro j hj _ h
    obtain ⟨b,t,hb',he⟩ := h
    have hbd : C j + turn (C j) = bd b + turn (bd b) := by
      rw [← hb j hj, he]; simp
    have hx : (C j + bd b) + turn (C j + bd b) = 0 := by
      rw [map_add]; calc
        _ = (C j + turn (C j)) + (bd b + turn (bd b)) := by abel
        _ = 0 := by rw [hbd, char_two_ch]
    obtain ⟨b',hgood,hb''⟩ := turn_split (Carr.add (hc j hj.le)
      (Carr.bd _ fun s hs v hv => good_erase (hb' s hs) hv)) hx
    refine ⟨b',b,hgood,?_⟩
    rw [← hb'']; symm; calc
      _ = C j + (bd b + bd b) := by abel
      _ = _ := by rw [char_two_ch, add_zero]
  obtain ⟨b,t,_,he⟩ := H0
  rw [he]; simp [← turn_bd, CharTwo.add_self_eq_zero, Equiv.finsetCongr_apply]


section Mesh
variable {Ω : Type*} {k : ℕ}
abbrev FCh (Ω : Type*) := Ω →₀ K
noncomputable def one (a : Ω) : FCh Ω := Finsupp.single a 1

theorem active_ext {M : Type*} [AddCommMonoid M] [Module K M] (x : FCh Ω) (L L' : FCh Ω →ₗ[K] M)
    (h : ∀ c ∈ x.support, L (one c) = L' (one c)) : L x = L' x := by
  classical
  rw [← Finsupp.sum_single x]
  change L (∑ c ∈ x.support, Finsupp.single c (x c)) = L' (∑ c ∈ x.support, Finsupp.single c (x c))
  rw [map_sum, map_sum]; apply Finset.sum_congr rfl
  intro c hc; rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (x c • ·) (h c hc)

variable (D : FCh Ω →ₗ[K] FCh Ω) (L : Ω → Lbl k)

/-- Recursive coning for a cubical cell. Only values at cells of dimension `j` matter. -/
private noncomputable def perCell : ℕ → Ω → Ch (Lbl k)
  | 0, c => elt {L c}
  | j+1, c => cone (L c) ((Finsupp.linearCombination K (perCell j)) (D (one c)))

private noncomputable def byDim (j : ℕ) := Finsupp.linearCombination K (perCell D L j)

@[simp] private theorem byDim_one (j : ℕ) (c : Ω) : byDim D L j (one c) = perCell D L j c := by
  simp [one, byDim]

private theorem byDim0_bd (x : FCh Ω) : bd (byDim D L 0 x) =
    (Finsupp.linearCombination K (fun _ : Ω => (1:K)) x) • elt ∅ := by
  let f := Finsupp.linearCombination K (fun _ : Ω => (1:K))
  refine active_ext x (bd.comp (byDim D L 0)) (f.smulRight (elt ∅)) ?_
  intro c hc
  change bd (byDim D L 0 (one c)) = f (one c) • elt ∅
  simp [f, perCell, byDim, one]

/-- The finite combinatorial Tucker obstruction, phrased to work with cell complexes
whose chains are presented over `ZMod 2`. -/
theorem noMesh
    (R : FCh Ω →ₗ[K] FCh Ω) (deg : Ω → ℕ) (rev : Ω → Ω)
    (on : Ω → Prop) (below : Ω → Ω → Prop)
    (hrefl : ∀ c, below c c) (htrans : ∀ {a b c}, below a b → below b c → below a c)
    (hon : ∀ {a c}, below a c → on c → on a)
    (hbd : ∀ {a c}, a ∈ (D (one c)).support → below a c ∧ deg a + 1 = deg c)
    (hbd2 : ∀ x, D (D x) = 0)
    (haug : ∀ c, Finsupp.linearCombination K (fun _ : Ω => (1:K)) (D (one c)) = 0)
    (hrev : ∀ c, R (one c) = one (rev c)) (hcomm : ∀ x, D (R x) = R (D x))
    (H : ℕ → FCh Ω) (hH : ∀ j, j≤k → ∀ a ∈ (H j).support, on a ∧ deg a = j)
    (hHsucc : ∀ j, j<k → D (H (j+1)) = H j + R (H j)) (hHz : ∃ a, H 0 = one a)
    (hLanti : ∀ c, on c → L (rev c) = op (L c))
    (hLc : ∀ c, on c → ∀ a, below a c → ∀ b, below b c → op (L a) ≠ L b) : False := by
  classical
  let F := byDim D L
  let f := perCell D L
  have hgrade : ∀ j c, on c → deg c = j → Carr
      (fun s => s.card = j+1 ∧ ∀ v ∈ s, ∃ a, below a c ∧ L a = v) (f j c) := by
    intro j; induction j with
    | zero =>
      intro c hc hd; apply Carr.elt
      exact ⟨by simp, fun v hv => ⟨c,hrefl c,(Finset.mem_singleton.mp hv).symm⟩⟩
    | succ j ih =>
      intro c hc hd
      let p := fun s : Finset (Lbl k) => s.card = j+1 ∧ ∀ v ∈ s, ∃ a, below a c ∧ L a = v
      have hpart : Carr p (F j (D (one c))) := by
        apply Carr.lc
        intro a ha
        obtain ⟨hac,hd'⟩ := hbd ha
        refine Carr.mono (Q := p) (ih a (hon hac hc) (by omega)) ?_
        rintro s ⟨hs,hl⟩; refine ⟨hs,?_⟩
        intro v hv; obtain ⟨b,hb,he⟩ := hl v hv
        exact ⟨b,htrans hb hac,he⟩
      apply Carr.cone
      intro s hs hnot
      change s ∈ (F j (D (one c))).support at hs
      rcases hpart s hs with ⟨hd',hg'⟩
      refine ⟨by rw [Finset.card_insert_of_notMem hnot, hd'],?_⟩
      intro v hv; rcases Finset.mem_insert.mp hv with h|h
      · exact ⟨c,hrefl c,h.symm⟩
      · exact hg' v h
  have hface : ∀ j c, on c → deg c = j+1 → bd (f (j+1) c) = F j (D (one c)) := by
    intro j; induction j with
    | zero =>
      intro c hc hdeg; change bd (cone (L c) (F 0 (D (one c)))) = _
      have h0 : bd (F 0 (D (one c))) = 0 := by rw [byDim0_bd, haug, zero_smul]
      simpa only [h0, map_zero, add_zero] using cone_homotopy (L c) (F 0 (D (one c)))
    | succ j ih =>
      intro c hc hdeg; change bd (cone (L c) (F (j+1) (D (one c)))) = _
      have h0 : bd (F (j+1) (D (one c))) = F j (D (D (one c))) := by
        apply active_ext _ (bd.comp (F (j+1))) ((F j).comp D)
        intro a ha; rcases hbd ha with ⟨hac,hda⟩
        simpa [F, f, LinearMap.comp_apply] using ih a (hon hac hc) (by omega)
      rw [hbd2,map_zero] at h0
      simpa only [h0, map_zero, add_zero] using cone_homotopy (L c) (F (j+1) (D (one c)))
  have hanti : ∀ j c, on c → deg c = j → turn (f j c) = f j (rev c) := by
    intro j; induction j with
    | zero =>
      intro c hc hd; simp [f, perCell, hLanti c hc]
    | succ j ih =>
      intro c hc hd
      change turn (cone (L c) (F j (D (one c)))) = cone (L (rev c)) (F j (D (one (rev c))))
      rw [← hrev, hcomm, turn_cone, hLanti c hc]; congr 1
      apply active_ext _ (turn.comp (F j)) ((F j).comp R)
      intro a ha; rcases hbd ha with ⟨hac,hda⟩
      simpa [F, f, LinearMap.comp_apply, hrev] using ih a (hon hac hc) (by omega)
  have hcell : ∀ j≤k, Carr (Good j) (F j (H j)) := by
    intro j hj; apply Carr.lc
    intro c hc; rcases hH j hj c hc with ⟨hon',hd⟩
    refine Carr.mono (Q := Good j) (hgrade j c hon' hd) ?_
    rintro s ⟨hg,hl⟩; refine ⟨hg,?_⟩
    intro v hv ho; rcases hl v hv with ⟨a,ha,rfl⟩; rcases hl (op (L a)) ho with ⟨b,hb,he⟩
    exact hLc c hon' a ha b hb he.symm
  have hchain : ∀ j<k, bd (F (j+1) (H (j+1))) = F j (H j) + turn (F j (H j)) := by
    intro j hj
    calc
      _ = F j (D (H (j+1))) := by
        apply active_ext _ (bd.comp _) ((F j).comp D)
        intro c hc; rcases hH (j+1) hj c hc with ⟨ha,hc'⟩
        simpa [F, f, LinearMap.comp_apply] using hface j c ha hc'
      _ = _ := by
        rw [hHsucc j hj, map_add]; congr 1
        apply active_ext _ ((F j).comp R) (turn.comp (F j))
        intro c hc; rcases hH j hj.le c hc with ⟨ha,hc'⟩
        simpa [F,f,LinearMap.comp_apply,hrev] using (hanti j c ha hc').symm
  have hz := obstruction k (fun j => F j (H j)) hcell hchain
  obtain ⟨a,ha⟩ := hHz
  rw [ha] at hz
  change bd (byDim D L 0 (one a)) ∅ = 0 at hz
  rw [byDim_one, perCell, bd_elt, Finset.sum_singleton] at hz
  simpa [Tucker.elt] using hz
end Mesh
end Tucker

/-! Passage from a sufficiently fine cubical labelling lemma to the odd-map theorem. -/
namespace Tucker
open Classical Finset Metric

private noncomputable def argMax {n : ℕ} [Nonempty (Fin n)] (w : Fin n → ℝ) : Fin n :=
  (Finset.exists_max_image Finset.univ w Finset.univ_nonempty).choose

private theorem argMax_max {n : ℕ} [Nonempty (Fin n)] (w : Fin n → ℝ) (i : Fin n) : w i ≤ w (argMax w) :=
  (Finset.exists_max_image Finset.univ w Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

private noncomputable def peak {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ℝ) : Fin n :=
  argMax (fun i => |u i|)

private theorem peak_norm {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ℝ) : |u (peak u)| = ‖u‖ := by
  apply le_antisymm
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm u (peak u)
  · exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by simpa [Real.norm_eq_abs,peak] using argMax_max (fun j => |u j|) i

@[simp] private theorem peak_neg {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ℝ) : peak (-u) = peak u := by simp [peak]

private noncomputable def label {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ℝ) : Lbl n :=
  (peak u,decide (0 ≤ u (peak u)))

private theorem label_neg {n : ℕ} [Nonempty (Fin n)] (u : Fin n → ℝ) (hu : u ≠ 0) : label (-u) = op (label u) := by
  have hn := (abs_pos.mp (peak_norm u ▸ norm_pos_iff.mpr hu))
  rcases lt_or_gt_of_ne hn with h | h
  · simp [label,op,h.le,not_le_of_gt h]
  · simp [label,op,h.le,not_le_of_gt h]

private theorem labels_not_op {n : ℕ} [Nonempty (Fin n)] (u v : Fin n → ℝ) (h : dist u v < ‖u‖) :
    op (label u) ≠ label v := by
  intro he
  have hi : peak u = peak v := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  change (!decide (0 ≤ u (peak u))) = decide (0 ≤ v (peak v)) at hb
  rw [← hi] at hb
  have hd := (dist_pi_lt_iff (dist_nonneg.trans_lt h)).1 h (peak u)
  rw [Real.dist_eq, ← peak_norm u] at hd
  by_cases hu : 0 ≤ u (peak u)
  · rw [abs_of_nonneg hu, abs_lt] at hd
    have hv : 0 ≤ v (peak u) := by linarith [hd.2]
    simp [hu,hv] at hb
  · rw [abs_of_nonpos (le_of_not_ge hu),abs_lt] at hd
    have hv : ¬0 ≤ v (peak u) := by linarith [hd.1]
    simp [hu,hv] at hb

/-- Integer grid defining the shell of the cube before rescaling. -/
def GShell {n : ℕ} (M : ℕ) (c : Fin n → ℤ) : Prop :=
  (∀ i, |c i| ≤ (2 : ℤ) * M) ∧ ∃ i, |c i| = (2 : ℤ) * M

/-- Combinatorial form of Borsuk-Ulam on a cubical subdivision. -/
def MeshNoLabel (k : ℕ) : Prop := ∀ (M : ℕ), 0 < M → ∀ L : (Fin (k+1) → ℤ) → Lbl k,
  (∀ c, GShell M c → L (-c) = op (L c)) → ∃ a b, GShell M a ∧ GShell M b ∧
    (∀ i, |a i - b i| ≤ 2) ∧ op (L a) = L b

private theorem cube_norm {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) :
    ‖x‖ = 1 ↔ ((∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1) := by
  constructor
  · intro hx
    refine ⟨?_,⟨peak x, (peak_norm x).trans hx⟩⟩
    intro i; simpa only [Real.norm_eq_abs,hx] using norm_le_pi_norm x i
  · rintro ⟨hx,⟨i,hi⟩⟩
    apply le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by simpa [Real.norm_eq_abs] using hx i))
    rw [← hi]; simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

/-- An argument on a compact cube sphere needs only sufficiently fine meshes. -/
theorem cube_antipodal_of_mesh (k : ℕ) (hmesh : MeshNoLabel k)
    (f : (Fin (k+1) → ℝ) → (Fin k → ℝ)) (hf : Continuous f) (hneg : ∀ x, f (-x) = -f x) :
    ∃ x, (∀ i, |x i| ≤ 1) ∧ (∃ i, |x i| = 1) ∧ f x = 0 := by
  classical
  by_cases hk : k = 0
  · subst k; exact ⟨fun _ => (1:ℝ),by simp,⟨0,by simp⟩,Subsingleton.elim _ _⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  by_contra h
  let S := Metric.sphere (0 : Fin (k+1) → ℝ) 1
  have hS (x : Fin (k+1) → ℝ) : x ∈ S ↔ ((∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1) := by
    simpa only [S, Metric.mem_sphere,dist_zero_right] using cube_norm x
  have hs' : S.Nonempty := ⟨fun _ => 1, (hS _).2 ⟨by simp,0,by simp⟩⟩
  have hs : IsCompact S := isCompact_sphere _ _
  obtain ⟨u,hu,hm⟩ := hs.exists_isMinOn hs' hf.norm.continuousOn
  have hfne {x} (hx : x ∈ S) : f x ≠ 0 := fun hy => h ⟨x,((hS _).1 hx).1,((hS _).1 hx).2,hy⟩
  have heps : 0 < ‖f u‖ := norm_pos_iff.mpr (hfne hu)
  have huc := Metric.uniformContinuousOn_iff.mp (hs.uniformContinuousOn_of_continuous hf.continuousOn)
  obtain ⟨δ,hδ,hcont⟩ := huc _ heps
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  let M := N+1
  have hM : 0 < M := Nat.zero_lt_succ _
  have hM' : 1/(M:ℝ) < δ := by simpa [M] using hN
  let res (c : Fin (k+1) → ℤ) (i : Fin (k+1)) : ℝ := c i / (2 * (M:ℝ))
  have hres {c} (hc : GShell M c) : res c ∈ S := by
    apply (hS _).2
    have hp : 0 < 2*(M:ℝ) := by positivity
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only [res]; rw [abs_div, abs_of_pos hp, div_le_one hp]
      exact_mod_cast hc.1 i
    · obtain ⟨i,hi⟩ := hc.2
      refine ⟨i,?_⟩
      dsimp only [res]; rw [abs_div, abs_of_pos hp, div_eq_one_iff_eq hp.ne']
      exact_mod_cast hi
  let L := fun c => label (f (res c))
  obtain ⟨a,b,ha,hb,hab,hop⟩ := hmesh M hM L (fun c hc => by
    have hn : res (-c) = -res c := by ext i; simp [res, neg_div]
    change label (f (res (-c))) = _
    rw [hn,hneg,label_neg _ (hfne (hres hc))])
  have hd : dist (res a) (res b) < δ := by
    refine (dist_pi_lt_iff hδ).2 fun i => ?_
    change |(a i : ℝ)/(2*M) - (b i : ℝ)/(2*M)| < δ
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*M)]
    apply lt_of_le_of_lt _ hM'
    have hab' : |(a i : ℝ) - (b i : ℝ)| ≤ 2 := by exact_mod_cast hab i
    calc _ ≤ 2/(2*(M:ℝ)) := by gcongr
         _ = _ := by field_simp
  exact (labels_not_op _ _ ((hcont _ (hres ha) _ (hres hb) hd).trans_le (hm (hres ha)))) hop

end Tucker

/-! A cubical version of Borsuk–Ulam, by an equivariant parity chain argument. -/
namespace Tucker

theorem mesh_no_label (k : ℕ) : MeshNoLabel k := by
  classical
  intro M _ L hL
  by_contra h
  apply noMesh (TuckerMesh.bd (k+1)) L (TuckerMesh.flip (k+1)) TuckerMesh.dim
    (- ·) (TuckerMesh.OnShell M) TuckerMesh.Below TuckerMesh.below_refl TuckerMesh.below_trans
    TuckerMesh.below_onshell TuckerMesh.bd_unit_support TuckerMesh.bd_bd
    (fun _ => TuckerMesh.augment_bd _) TuckerMesh.flip_unit TuckerMesh.bd_flip
    (TuckerMesh.H M (k+1)) (fun _ h _ ha => TuckerMesh.H_support (Nat.lt_succ_of_le h) ha)
    (fun _ h => TuckerMesh.bd_H_succ (Nat.succ_lt_succ h)) (TuckerMesh.H_zero_point (Nat.succ_pos _)) hL
  intro c hc a ha b hb hcomp
  apply h ⟨a,b,TuckerMesh.below_onshell ha hc,TuckerMesh.below_onshell hb hc,?_,hcomp⟩
  intro i
  have h₁ := TuckerMesh.below_close ha i
  have h₂ := TuckerMesh.below_close hb i
  rw [abs_le] at h₁ h₂ ⊢; omega

/-- The boundary of the `(k+1)`-cube has no nowhere-zero, continuous, odd
map to the `k`-dimensional real vector space. -/
theorem cube_antipodal_zero (k : ℕ) (f : (Fin (k+1) → ℝ) → (Fin k → ℝ))
    (hf : Continuous f) (hneg : ∀ x, f (-x) = -f x) :
    ∃ x, (∀ i, |x i| ≤ 1) ∧ (∃ i, |x i| = 1) ∧ f x = 0 :=
  cube_antipodal_of_mesh k (mesh_no_label k) f hf hneg

end Tucker
