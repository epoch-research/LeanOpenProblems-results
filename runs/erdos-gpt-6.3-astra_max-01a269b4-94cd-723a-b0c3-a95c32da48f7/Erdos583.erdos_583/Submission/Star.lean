import Submission.Sparse

/-!
## Restoring a star

All roots in a fan can be counted in one step. If all the missing spokes
have a tip at the outer end, more missing spokes than passing neighbors
suffice to send one tip inward. Repeat until enough tips have accumulated
at the center to restore all remaining spokes in the opposite direction.
-/

namespace Erdos583
variable {V : Type*} [Fintype V] [DecidableEq V] {x y : V} {S U B : Finset V}
  {E F : Multiset (Sym2 V)} {t : Multiset V}

/-- At least one absent tip in the old neighborhood is needed per failed root.
Equivalently, a strict surplus of roots guarantees a successful insertion. -/
theorem Pack.inward (d : Pack E t) (hd : Simple E) (hy : y ∉ U)
    (ha : ∀ x ∈ U, s(y,x) ∉ E) (ht : ∀ x ∈ U, x ∈ t)
    (hb : ∀ x, s(y,x) ∈ E → x ∉ t → x ∈ B) (hc : B.card < U.card) :
    ∃ x ∈ U, ∃ r, t = x ::ₘ r ∧ Pack (s(y,x) ::ₘ E) (y ::ₘ r) := by
  classical
  obtain ⟨A,f,k,d⟩ := d.arms y
  let P (z : V) := ∃ x ∈ U, ∃ r, t = x ::ₘ r ∧
      Arms.Position y (s(y,x) ::ₘ E) r f k A z
  have hp (x : V) (hx : x ∈ U) : P x := by
    obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem (ht x hx)
    exact ⟨x,hx,r,hr,E,A,rfl,hr ▸ d,rfl⟩
  by_cases he : ∃ z ∈ f, P z
  · obtain ⟨z,hz,x,hx,r,hr,pos⟩ := he
    obtain ⟨_,_,_,d',_⟩ := pos.fill hz
    exact ⟨x,hx,r,hr,d'.pack⟩
  have step (a b : V) (hab : s(a,b) ∈ Arms.pairs A) (pa : P a) : P b := by
    obtain ⟨x,hx,r,hr,pos⟩ := pa
    exact ⟨x,hx,r,hr,pos.move (Multiset.nodup_cons.mpr ⟨ha x hx,hd.1⟩) hab⟩
  let X := Finset.univ.filter P
  have hx (v : V) : v ∈ X ↔ P v := by simp [X]
  have hu : U ⊆ X := fun v hv => (hx v).mpr (hp v hv)
  have loc (v : V) (hv : v ∈ X) : v ∈ U ∨ s(y,v) ∈ E := by
    obtain ⟨x,hx',r,_,pos⟩ := (hx v).mp hv
    rcases Multiset.mem_cons.mp pos.mem with h|h
    · have : v = x := by rcases Sym2.eq_iff.mp h with h|h; exact h.2; exact h.2.trans h.1
      exact .inl (this.symm ▸ hx')
    · exact .inr h
  have py : y ∉ X := fun h => (loc y h).elim hy (hd.2 y)
  have hzero : f.countP (· ∈ X) = 0 :=
    Multiset.countP_eq_zero.mpr fun a hm pa => he ⟨a,hm,(hx a).mp pa⟩
  have hbal : (A.map Prod.fst).countP (· ∈ X) = (A.map Prod.snd).countP (· ∈ X) := by
    rw [Multiset.countP_map, Multiset.countP_map, ← Multiset.countP_eq_card_filter,
      ← Multiset.countP_eq_card_filter]
    apply Multiset.countP_congr rfl
    rintro ⟨a,b⟩ hab
    change (a ∈ X) = (b ∈ X)
    have hm : s(a,b) ∈ Arms.pairs A := Multiset.mem_map.mpr ⟨_,hab,rfl⟩
    rw [hx, hx]
    exact propext ⟨step a b hm,step b a (Sym2.eq_swap ▸ hm)⟩
  have hnd : (A.map Prod.snd).Nodup :=
    Multiset.Nodup.of_map _ (Multiset.nodup_of_le d.spokes hd.1)
  have hle : (A.map Prod.snd).filter (· ∈ X) ≤ (X \ U).val := by
    apply (Multiset.le_iff_subset (hnd.filter _)).mpr
    intro a hm
    obtain ⟨hh,hx'⟩ := Multiset.mem_filter.mp hm
    exact Finset.mem_sdiff.mpr ⟨hx', fun h => ha _ h (d.spoke hh)⟩
  have hcnt : (X.filter (· ∈ t)).card ≤ (X \ U).card := by
    have h1 : (X.filter (· ∈ t)).val ≤ t.filter (· ∈ X) := by
      apply (Multiset.le_iff_subset (Finset.nodup _)).mpr
      intro a hm
      exact Multiset.mem_filter.mpr (Finset.mem_filter.mp hm).symm
    have h2 : t.countP (· ∈ X) ≤ (X \ U).card := by
      rw [d.ends _ py, hzero, add_zero, hbal, Multiset.countP_eq_card_filter]
      exact Multiset.card_le_card hle
    rw [Multiset.countP_eq_card_filter] at h2
    exact (Multiset.card_le_card h1).trans h2
  have hz : X.filter (· ∉ t) ⊆ B := by
    intro v hv
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hv
    exact hb v ((loc _ h1).resolve_left (fun h => h2 (ht v h))) h2
  have := Finset.card_le_card hz
  have := Finset.card_sdiff_add_card_eq_card hu
  have := Finset.card_filter_add_card_filter_not (s := X) (· ∈ t)
  omega

/-- The ordinary single-edge restoration with a bound on the exceptional neighbors. -/
theorem Pack.outward (d : Pack E t) (hd : Simple (s(y,x) ::ₘ E))
    (hb : ∀ z, s(x,z) ∈ E → z ∉ t → z ∈ B) (hc : B.card < t.count y) :
    ∃ r, t = y ::ₘ r ∧ Pack (s(y,x) ::ₘ E) (x ::ₘ r) := by
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (Nat.zero_lt_of_lt hc))
  obtain ⟨A,f,k,da⟩ := d.arms x
  rw [Sym2.eq_swap (a := y)] at hd ⊢
  rcases da.fan hd.1 (hd.2 x) with ⟨_,_,_,d',_⟩|⟨X,hy,hl,hc'⟩
  · exact ⟨_,rfl,d'.pack⟩
  have hz : (X.erase y).filter (· ∉ r) ⊆ B := by
    intro z h
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp h
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
    apply hb z _ (by simp [hne,h'])
    exact (Multiset.mem_cons.mp (hl _ hm)).resolve_left (by intro hh; rcases Sym2.eq_iff.mp hh with h|h; exact hne h.2; exact hne (h.2.trans h.1))
  have hp : ((X.erase y).filter (· ∈ r)).val ≤ r.filter (· ∈ X.erase y) := by
    apply (Multiset.le_iff_subset (Finset.nodup _)).mpr
    intro a ha
    exact Multiset.mem_filter.mpr (Finset.mem_filter.mp ha).symm
  have hcount : r.count y + (r.filter (· ∈ X.erase y)).card = (r.filter (· ∈ X)).card := by
    rw [Multiset.count_eq_card_filter_eq]
    clear * - hy
    induction r using Multiset.induction_on with
    | empty => simp
    | @cons a r ih =>
      by_cases h : y = a
      · subst a; simp [hy] at *; omega
      · by_cases h' : a ∈ X <;> simp [h, Ne.symm h,h'] at * <;> omega
  rw [Multiset.countP_cons_of_pos _ hy, Multiset.countP_eq_card_filter] at hc'
  change (r.filter (fun a => a ∈ X)).card + 1 + 1 ≤ X.card at hc'
  rw [Multiset.count_cons_self] at hc
  have := Finset.card_le_card hz
  have hpp : ((X.erase y).filter (· ∈ r)).card ≤ (r.filter (· ∈ X.erase y)).card :=
    Multiset.card_le_card hp
  have := Finset.card_erase_add_one hy
  have := Finset.card_filter_add_card_filter_not (s := X.erase y) (· ∈ r)
  omega

/-! ### Parity and star arithmetic -/

def deg (E : Multiset (Sym2 V)) (x : V) := E.countP (x ∈ ·)

omit [Fintype V] in
theorem Line.parity {a b : V} {L : List V} (h : Line a b L) (v : V) :
    deg (links L) v % 2 = ((if v = a then 1 else 0) + (if v = b then 1 else 0)) % 2 := by
  induction L generalizing a with
  | nil => cases h.fst
  | cons x L ih =>
    have : x = a := by simpa using h.fst
    subst x
    cases L with
    | nil =>
      have : a = b := by simpa using h.lst
      subst b
      simp [deg,links]; split <;> decide
    | cons y L =>
      obtain ⟨ha,nd⟩ := List.nodup_cons.mp h.nd
      have hne : a ≠ y := fun e => ha (by simp [e])
      have h' := ih (a := y) ⟨nd,rfl,List.getLast?_cons_cons.symm.trans h.lst⟩
      simp only [deg,links,Multiset.countP_cons,Sym2.mem_iff] at *
      split_ifs at * <;> first | omega | grind

omit [Fintype V] in
theorem Pack.parity (d : Pack E t) (v : V) : deg E v % 2 = t.count v % 2 := by
  induction d with
  | nil => simp [deg]
  | step h _ ih =>
    have := h.parity v
    simp only [deg,Multiset.countP_add,Multiset.count_cons] at *
    omega

omit [Fintype V] in
theorem Pack.even (d : Pack E t) (ht : x ∉ t) : deg E x % 2 = 0 := by
  rw [d.parity, Multiset.count_eq_zero.mpr ht]

def star (y : V) (U : Finset V) : Multiset (Sym2 V) := U.val.map (fun x => s(y,x))

omit [Fintype V] [DecidableEq V] in
theorem star_mem (y x : V) (hx : x ∈ U) : s(y,x) ∈ star y U :=
  Multiset.mem_map.mpr ⟨_,hx,rfl⟩

omit [Fintype V] in
theorem star_erase (hx : x ∈ U) (y : V) (E : Multiset (Sym2 V)) :
    star y U + E = star y (U.erase x) + (s(y,x) ::ₘ E) := by
  have h : U.val = x ::ₘ (U.erase x).val := by
    rw [Finset.erase_val]; exact (Multiset.cons_erase hx).symm
  unfold star
  rw [h,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons]

omit [Fintype V] in
theorem deg_star (U : Finset V) (y z : V) :
    deg (star y U + E) z = deg E z + if z = y then U.card else if z ∈ U then 1 else 0 := by
  rw [deg,Multiset.countP_add,add_comm]
  congr 1
  split
  · subst z
    rw [Multiset.countP_eq_card.mpr, star, Multiset.card_map]
    · rfl
    · intro a ha
      obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp ha
      simp
  · rename_i h
    simp only [star, Multiset.countP_map, Sym2.mem_iff,h,false_or, ← Multiset.count_eq_card_filter_eq]
    split
    · exact Multiset.count_eq_one_of_mem U.nodup (by assumption)
    · exact Multiset.count_eq_zero.mpr (by assumption)

omit [Fintype V] [DecidableEq V] in
theorem Simple.right (h : Simple (E+F)) : Simple F :=
  ⟨(Multiset.nodup_add.mp h.1).2.1,fun z h' => h.2 z (Multiset.mem_add.mpr (.inr h'))⟩

def evenNbr (F : Multiset (Sym2 V)) (y : V) : Finset V :=
  Finset.univ.filter fun x => s(y,x) ∈ F ∧ deg F x % 2 = 0

@[simp] theorem mem_evenNbr (x y : V) :
    x ∈ evenNbr F y ↔ s(y,x) ∈ F ∧ deg F x % 2 = 0 := by simp [evenNbr]

/-- Insert the star on the even neighbors of `y`. We can allow `b` exceptional
neighbors at each leaf provided that, halfway through, the accumulated
supply at the center will suffice for the remaining insertions. -/
theorem Pack.fill (d : Pack E t) (hd : Simple F) (hF : F = star y U + E)
    (hu : U ⊆ evenNbr F y) (b : ℕ)
    (hb : ∀ x ∈ U, ((evenNbr F x).erase y).card ≤ b)
    (hc : U.card + b ≤ t.count y ∨
      (evenNbr F y).card ≤ t.count y + U.card ∧
      (∀ i : ℕ, 0 < i → 2 * i ≤ (evenNbr F y).card → 2 * i + b ≤ t.count y + U.card)) :
    ∃ t', Pack F t' ∧ t'.card = t.card := by
  induction U using Finset.strongInductionOn generalizing E t with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp [star] at hF
      exact ⟨_,hF.symm ▸ d,rfl⟩
    have hd' : Simple (star y U + E) := hF ▸ hd
    obtain ⟨hstar,_,hdis⟩ := Multiset.nodup_add.mp hd'.1
    have hne : y ∉ U := fun h => hd.2 y ((mem_evenNbr y y).mp (hu h)).1
    have new (x : V) (hx : x ∈ U) : s(y,x) ∉ E :=
      Multiset.disjoint_left.mp hdis (star_mem _ _ hx)
    have rest (z : V) (hz : z ≠ y) (ht : z ∉ t) : z ∈ U ∨ deg F z % 2 = 0 := by
      by_cases h : z ∈ U
      · exact .inl h
      right
      rw [hF,deg_star,if_neg hz,if_neg h,add_zero,d.even ht]
    have hit (z : V) (hz : z ∈ U) : z ∈ t := by
      by_contra ht
      have hh := ((mem_evenNbr z y).mp (hu hz)).2
      rw [hF,deg_star,if_neg (show z ≠ y from fun h => hne (h ▸ hz)), if_pos hz] at hh
      have := d.even ht
      omega
    have sub : E ⊆ F := by rw [hF]; exact fun _ h => Multiset.mem_add.mpr (.inr h)
    by_cases hc' : U.card + b ≤ t.count y
    · obtain ⟨x,hx⟩ := hU
      have hxy : y ≠ x := fun h => hne (h.symm ▸ hx)
      have had : Simple (s(y,x) ::ₘ E) :=
        Simple.right ((star_erase hx y E) ▸ hd')
      have hpos := Finset.card_pos.mpr (show U.Nonempty from ⟨x,hx⟩)
      have hlt : ((evenNbr F x).erase y).card < t.count y := by
        have := hb x hx; omega
      have avoid (z : V) (hz : s(x,z) ∈ E) (ht : z ∉ t) : z ∈ (evenNbr F x).erase y := by
        have hzy : z ≠ y := by
          rintro rfl
          exact new _ hx (Sym2.eq_swap ▸ hz)
        exact Finset.mem_erase.mpr ⟨hzy, (mem_evenNbr _ _).mpr
          ⟨sub hz,(rest z hzy ht).resolve_left fun h => ht (hit z h)⟩⟩
      obtain ⟨r,hr,d'⟩ := d.outward had avoid hlt
      have hcard := Finset.card_erase_add_one hx
      have hcnt : (U.erase x).card + b ≤ (x ::ₘ r).count y := by
        rw [hr,Multiset.count_cons_self] at hc'
        rw [Multiset.count_cons, if_neg hxy]; omega
      obtain ⟨t',d'',ht'⟩ := ih _ (Finset.erase_ssubset hx) d'
        (hF.trans (star_erase hx y E)) (fun _ h => hu (Finset.mem_of_mem_erase h))
        (fun v h => hb v (Finset.mem_of_mem_erase h)) (.inl hcnt)
      exact ⟨_,d'',by rw [ht',hr]; simp⟩
    · obtain ⟨hs,hbound⟩ := hc.resolve_left hc'
      have hlt : (evenNbr F y \ U).card < U.card := by
        have hh := hbound U.card (Finset.card_pos.mpr hU)
        have := Finset.card_sdiff_add_card_eq_card hu
        omega
      have avoid (z : V) (hz : s(y,z) ∈ E) (ht : z ∉ t) : z ∈ evenNbr F y \ U := by
        have hzy : z ≠ y := by rintro rfl; exact hd'.right.2 _ hz
        have hz' : z ∉ U := fun h => new z h hz
        exact Finset.mem_sdiff.mpr ⟨(mem_evenNbr _ _).mpr
          ⟨sub hz,(rest z hzy ht).resolve_left hz'⟩,hz'⟩
      obtain ⟨x,hx,r,hr,d'⟩ := d.inward hd'.right hne new hit avoid hlt
      have hcnt : (y ::ₘ r).count y + (U.erase x).card = t.count y + U.card := by
        have hxy : y ≠ x := fun h => hne (h.symm ▸ hx)
        rw [hr,Multiset.count_cons_self,Multiset.count_cons,if_neg hxy]
        have := Finset.card_erase_add_one hx
        omega
      obtain ⟨t',d'',ht'⟩ := ih _ (Finset.erase_ssubset hx) d'
        (hF.trans (star_erase hx y E)) (fun _ h => hu (Finset.mem_of_mem_erase h))
        (fun v h => hb v (Finset.mem_of_mem_erase h))
        (.inr ⟨hcnt.symm ▸ hs,by rw [hcnt]; exact hbound⟩)
      exact ⟨_,d'',by rw [ht',hr]; simp⟩

end Erdos583
