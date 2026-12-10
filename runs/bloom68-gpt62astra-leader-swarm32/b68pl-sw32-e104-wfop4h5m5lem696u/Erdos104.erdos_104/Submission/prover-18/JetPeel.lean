import Submission.JetResidue

/-!
# The bounded-depth contact estimate for arbitrary function fields

In a finite set of test places, incident records may be repeated. Weights are
implemented by indexing the individual records by `J`. There is a pair budget
`Pcap` over all places and a per-place, per-endpoint budget `B`. Each record is
also a genuine tangent contact, expressed in the integral ring of its place.
-/

open Finset Polynomial
open scoped Polynomial.Bivariate

namespace Erdos104.JetInterpolation

variable {k F V I J : Type*} [Field k] [Field F] [Algebra k F]

/-- The local ring data used to turn a polynomial vanishing on two contact
records into a zero of its derivative. The residue-field identification may be
different at each test value. -/
structure ResidueRings (S : PoleResidues k F V) where
  ring : V → Subring F
  mem_iff : ∀ v x, x ∈ ring v ↔ S.pole x v = 0
  reduce : ∀ v, ring v →+* k
  eval_reduce : ∀ v (x : ring v), S.residue v x = reduce v x

/-- A proper ordinary contact: the first-coordinate difference is strictly smaller
than the second-coordinate difference, and that second-coordinate difference
itself belongs to the maximal ideal. -/
def Contact {S : PoleResidues k F V} (O : ResidueRings S) (v : V) (x y x' y' : F) : Prop :=
  ∃ a b r d : O.ring v, x = a ∧ y = b ∧ x' = (a+d*r : O.ring v) ∧ y' = (b+d : O.ring v) ∧
    O.reduce v r = 0 ∧ O.reduce v d = 0 ∧ d ≠ 0

theorem Contact.symm {S : PoleResidues k F V} {O : ResidueRings S} {v : V} {x y x' y' : F}
    (hc : Contact O v x y x' y') : Contact O v x' y' x y := by
  rcases hc with ⟨a,b,r,d,rfl,rfl,rfl,rfl,hr,hd,hne⟩
  exact ⟨a+d*r,b+d,r,-d,rfl,rfl,by simp,by simp,hr,by simp [hd],neg_ne_zero.mpr hne⟩

/-- Local residue root test for the outer derivative of a bivariate polynomial. -/
theorem Contact.derivative_zero {S : PoleResidues k F V} {O : ResidueRings S} {v : V}
    {x y x' y' : F} (hc : Contact O v x y x' y') {Q : F[X][Y]}
    (hcfs : ∀ i j, S.pole ((Q.coeff i).coeff j) v = 0)
    (hQ₁ : Q.evalEval x y = 0) (hQ₂ : Q.evalEval x' y' = 0) :
    S.pole (Q.derivative.evalEval x y) v = 0 ∧ S.residue v (Q.derivative.evalEval x y) = 0 := by
  rcases hc with ⟨a,b,r,d,rfl,rfl,rfl,rfl,hr,hd,hne⟩
  let ι := (O.ring v).subtype
  have lift : Q ∈ lifts (mapRingHom ι) := by
    apply (lifts_iff_coeff_lifts _).2
    intro i
    exact (mem_lifts _).mp ((lifts_iff_coeff_lifts _).2 fun j =>
      ⟨⟨_,(O.mem_iff ..).2 (hcfs i j)⟩,rfl⟩)
  obtain ⟨Q', rfl⟩ := (mem_lifts _).1 lift
  have h₁ : Q'.evalEval a b = 0 := by
    change (Q'.map (mapRingHom ι)).evalEval (ι a) (ι b) = 0 at hQ₁
    rw [map_mapRingHom_evalEval] at hQ₁
    exact Subtype.ext hQ₁
  have h₂ : Q'.evalEval (a+d*r) (b+d) = 0 := by
    change (Q'.map (mapRingHom ι)).evalEval (ι (a + d*r)) (ι (b + d)) = 0 at hQ₂
    rw [map_mapRingHom_evalEval] at hQ₂
    exact Subtype.ext hQ₂
  let A := Q'.derivative.evalEval a b
  change S.pole (_ : F) v = 0 ∧ S.residue v _ = 0
  rw [derivative_map, show (map _ Q'.derivative).evalEval (a:F) (b:F) = ι A from
    map_mapRingHom_evalEval ι Q'.derivative a b]
  exact ⟨(O.mem_iff ..).mp A.2, (O.eval_reduce v A).trans (residue_deriv_zero (O.reduce v) hr hd hne h₁ h₂)⟩

/-- All coefficients from a common pole space, including after taking an outer derivative. -/
structure Box (a b : ℕ) (U : Submodule k F) (Q : F[X][Y]) : Prop where
  degY : Q.natDegree ≤ b
  degX : ∀ j, (Q.coeff j).natDegree ≤ a
  coeff_mem : ∀ j t, (Q.coeff j).coeff t ∈ U

theorem Box.deriv {a b} {U : Submodule k F} {Q : F[X][Y]} (h : Box a b U Q) :
    Box a b U Q.derivative := by
  refine ⟨(natDegree_derivative_le _).trans <| (Nat.sub_le _ _).trans h.degY, ?_, ?_⟩
  · intro j; rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
    rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast, coeff_eq_zero_of_natDegree_lt ((h.degX _).trans_lt hn), zero_mul]
  · intro j t
    rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast, mul_comm, ← nsmul_eq_mul]
    exact U.toAddSubmonoid.nsmul_mem (h.coeff_mem ..) _

theorem Box.eval_mem {S : PoleSpaces k F V} {E A B : V →₀ ℕ} {a b} {Q : F[X][Y]}
    (h : Box a b (S.space E) Q) {x y : F} (hx : x ∈ S.space A) (hy : y ∈ S.space B) :
    Q.evalEval x y ∈ S.space (E+a•A+b•B) := by
  let c : Fin (a+1) → Fin (b+1) → F := fun t j => (Q.coeff j).coeff t
  have eqn : rect c = Q := by
    ext j t
    rw [rect_coeff]
    split_ifs with ht hj
    · rfl
    · have hd := h.degY
      simp [coeff_eq_zero_of_natDegree_lt (n := j) (by omega : Q.natDegree < j)]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h.degX _) (Nat.lt_of_not_ge <| by omega))]
  rw [← eqn, rect_eval]
  apply (S.space _).sum_mem; intro j _
  apply (S.space _).sum_mem; intro t _
  apply S.mono _ <| S.mul_mem (S.mul_mem (h.coeff_mem ..) (S.pow_mem hx (t:ℕ))) (S.pow_mem hy (j:ℕ))
  exact add_le_add (add_le_add (le_refl E) (nsmul_le_nsmul_left (a := A) zero_le (Nat.le_of_lt_succ t.isLt)))
    (nsmul_le_nsmul_left (a := B) zero_le (Nat.le_of_lt_succ j.isLt))

private theorem mass_mono' {D E : V →₀ ℕ} (h : D ≤ E) : mass V D ≤ mass V E := by
  obtain ⟨A,rfl⟩ := exists_add_of_le h; rw [map_add]; omega

private theorem card_support_le_mass (D : V →₀ ℕ) : D.support.card ≤ mass V D := by
  classical
  change D.support.card ≤ D.sum (fun i n => (AddMonoidHom.id ℕ) n)
  simpa [Finsupp.sum] using (Finset.sum_le_sum (s := D.support) (f := fun _ => 1) (g := fun v => D v)
    fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))

variable {S : PoleResidues k F V} {O : ResidueRings S} {x y : I → F}

/-- A line in the incidence pattern is a set of neighboring sites at one place.
The hypothesis describes the supporting neighbor PER individual test place (not a
shared neighbor at all places). -/
theorem exists_light_flags [CharZero F] [Infinite V] {A B : I → V →₀ ℕ} {E : V →₀ ℕ} {a b : ℕ}
    {Q : F[X][Y]} (hQ : Q ≠ 0) (hbox : Box a b (S.bounded E) Q)
    (T : Finset I) (hx_inj : Set.InjOn x (T : Set I))
    (hx : ∀ i ∈ T, S.pole (x i) ≤ A i) (hy : ∀ i ∈ T, S.pole (y i) ≤ B i)
    (hT : ∀ i ∈ T, Q.evalEval (x i) (y i) = 0) (large : a < T.card)
    (places : I → Finset V) (truth : ∀ i ∈ T, ∀ v ∈ places i,
      ∃ j ∈ T, Contact O v (x i) (y i) (x j) (y j)) :
    ∃ i ∈ T, (places i).card ≤ 2*mass V E + a*mass V (A i) + b*mass V (B i) := by
  classical
  by_contra! hbad
  generalize he : Q.natDegree = n
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases hn : Q.natDegree = 0
    · have Qeq := eq_C_of_natDegree_eq_zero hn
      have non : Q.coeff 0 ≠ 0 := fun e => hQ <| by rw [Qeq, e, C_0]
      have m : T.image x ⊆ (Q.coeff 0).roots.toFinset := by
        intro z hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        apply Multiset.mem_toFinset.mpr; apply (mem_roots non).2
        have hh := hT i hi; rwa [Qeq, evalEval_C] at hh
      have := (card_le_card m).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
      rw [card_image_of_injOn hx_inj] at this
      exact Nat.not_lt_of_ge (this.trans (hbox.degX _)) large
    · have hDb := hbox.deriv
      have nextP (i : I) (hi : i ∈ T) : Q.derivative.evalEval (x i) (y i) = 0 := by
        by_contra hu
        have hC : ∀ v ∈ places i \ E.support,
            S.pole (Q.derivative.evalEval (x i) (y i)) v = 0 ∧ S.residue v (Q.derivative.evalEval (x i) (y i)) = 0 := by
          intro v hv
          obtain ⟨j,hj,hcont⟩ := truth i hi v (mem_sdiff.mp hv).1
          apply hcont.derivative_zero _ (hT i hi) (hT j hj)
          intro l t
          have hm : S.pole ((Q.coeff l).coeff t) v ≤ E v := hbox.coeff_mem l t v
          exact Nat.eq_zero_of_le_zero <| (Finsupp.notMem_support_iff.mp (mem_sdiff.mp hv).2) ▸ hm
        have hCard := S.zeros _ _ hu hC
        have hm := (Box.eval_mem (S := S.toPoleSpaces) hDb (hx i hi) (hy i hi))
        have hP := hCard.trans <| mass_mono' (show S.pole _ ≤ _ from hm)
        rw [map_add, map_add, map_nsmul, map_nsmul] at hP
        simp only [nsmul_eq_mul, Nat.cast_id] at hP
        have hA := card_le_card (inter_subset_right (s₁ := places i) (s₂ := E.support))
        have hmass := card_support_le_mass E
        have hsum := card_sdiff_add_card_inter (places i) E.support
        have hbad' := hbad i hi
        omega
      apply ih Q.derivative.natDegree (he ▸ natDegree_derivative_lt hn) (derivative_ne_zero.mpr hn) hDb nextP rfl

open scoped Classical in
/-- Finite pruning by local true contacts. `Pcap` is the *total* capacity of an
ordered site pair; the per-site bound `K` is imposed at each place. -/
theorem small_contacts [CharZero F] [Infinite V] {A B : I → V →₀ ℕ} {E : V →₀ ℕ}
    {a b H G : ℕ} {Q : F[X][Y]} (hQ : Q ≠ 0) (hbox : Box a b (S.bounded E) Q)
    (U : Finset I) (hx_inj : Set.InjOn x (U : Set I))
    (hx : ∀ i ∈ U, S.pole (x i) ≤ A i) (hy : ∀ i ∈ U, S.pole (y i) ≤ B i)
    (hhx : ∀ i ∈ U, mass V (A i) ≤ H) (hhy : ∀ i ∈ U, mass V (B i) ≤ G)
    (hU : ∀ i ∈ U, Q.evalEval (x i) (y i) = 0) (T : Finset J) (l r : J → I) (p : J → V)
    (ht : ∀ j ∈ T, l j ∈ U ∧ r j ∈ U)
    (true_mark : ∀ j ∈ T, Contact O (p j) (x (l j)) (y (l j)) (x (r j)) (y (r j)))
    (K Pcap : ℕ) (hK : ∀ i v, (T.filter fun j => (l j=i ∨ r j=i) ∧ p j=v).card ≤ K)
    (hPair : ∀ i i', (T.filter fun j => l j=i ∧ r j=i').card ≤ Pcap) :
    T.card ≤ K * (2*mass V E + a*H + b*G) * U.card + Pcap * (a*a) := by
  classical
  let ind (W : Finset I) := T.filter fun j => l j ∈ W ∧ r j ∈ W
  have mono {Z W : Finset I} (h : Z ⊆ W) : ind Z ⊆ ind W := by
    intro j hj; simp only [ind, mem_filter] at *; exact ⟨hj.1, h hj.2.1, h hj.2.2⟩
  let D := 2*mass V E + a*H + b*G
  have aux (W : Finset I) (sub : W ⊆ U) : (ind W).card ≤ K * D * W.card + Pcap*(a*a) := by
    induction W using Finset.strongInduction with
    | _ W ih =>
      by_cases hsize : W.card ≤ a
      · have qq := Finset.card_le_mul_card_image_of_maps_to (s := ind W) (t := W ×ˢ W)
          (f := fun j => (l j,r j))
          (fun j hj => mem_product.mpr (mem_filter.mp hj).2) Pcap (fun ij _ =>
            (card_le_card (fun j hj => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,
              congrArg Prod.fst (mem_filter.mp hj).2, congrArg Prod.snd (mem_filter.mp hj).2⟩)).trans
              (hPair ij.1 ij.2))
        rw [card_product] at qq
        exact qq.trans <| (Nat.mul_le_mul_left _ (Nat.mul_le_mul hsize hsize)).trans (Nat.le_add_left _ _)
      · let star (i : I) := (ind W).filter fun j => l j=i ∨ r j=i
        let flags (i : I) := (star i).image p
        have hct (i : I) (_ : i ∈ W) (v : V) (hv : v ∈ flags i) :
            ∃ j ∈ W, Contact O v (x i) (y i) (x j) (y j) := by
          obtain ⟨e,he,rfl⟩ := mem_image.mp hv
          obtain ⟨h₁,h₂⟩ := mem_filter.mp he
          obtain ⟨hT,hl,hr⟩ := mem_filter.mp h₁
          rcases h₂ with rfl | rfl
          · exact ⟨_,hr,true_mark _ hT⟩
          · exact ⟨_,hl,(true_mark _ hT).symm⟩
        obtain ⟨i,hi,hf⟩ := exists_light_flags hQ hbox W (hx_inj.mono sub)
          (fun i hi => hx i (sub hi)) (fun i hi => hy i (sub hi))
          (fun i hi => hU i (sub hi)) (Nat.lt_of_not_ge hsize) flags hct
        have hm : (flags i).card ≤ D := hf.trans <|
          add_le_add (add_le_add (le_refl _) (Nat.mul_le_mul_left a (hhx i (sub hi))))
            (Nat.mul_le_mul_left b (hhy i (sub hi)))
        have hs : (star i).card ≤ K * D := by
          refine (Finset.card_le_mul_card_image_of_maps_to (f := p) (s := star i) (t := flags i)
            (fun j hj => mem_image_of_mem _ hj) K (fun v _ => ?_)).trans <| Nat.mul_le_mul_left K hm
          refine (card_le_card (fun j hj => mem_filter.mpr ⟨?_, ?_, (mem_filter.mp hj).2⟩)).trans (hK i v)
          · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hj).1).1).1
          · exact (mem_filter.mp (mem_filter.mp hj).1).2
        have remain := mono (erase_subset i W)
        have hRest : ind W \ ind (W.erase i) ⊆ star i := by
          intro j hj; obtain ⟨hW,hn⟩ := mem_sdiff.mp hj
          apply mem_filter.mpr ⟨hW,?_⟩
          by_contra! h
          exact hn (mem_filter.mpr ⟨(mem_filter.mp hW).1,
            mem_erase.mpr ⟨h.1,(mem_filter.mp hW).2.1⟩, mem_erase.mpr ⟨h.2,(mem_filter.mp hW).2.2⟩⟩)
        have hIH := ih (W.erase i) (erase_ssubset hi) ((erase_subset i W).trans sub)
        have hadd := card_sdiff_add_card_eq_card remain
        have hAnn := (card_le_card hRest).trans hs
        have hcard := card_erase_add_one hi
        calc
          (ind W).card = (ind W \ ind (W.erase i)).card + (ind (W.erase i)).card := hadd.symm
          _ ≤ K*D + (K*D*(W.erase i).card + Pcap*(a*a)) := Nat.add_le_add hAnn hIH
          _ = K*D*W.card+Pcap*(a*a) := by rw [← hcard]; ring
  have heq : ind U = T := filter_eq_self.mpr ht
  simpa [heq, D] using aux U (Subset.rfl)

open scoped Classical in
/-- Explicit version with a coefficient ladder instead of a given polynomial.
Unlike a uniform-root estimate on every pair, the square-loss term only involves
`a`, the abscissa interpolation degree. -/
theorem small_contacts_of_ladder [CharZero F] [Infinite V]
    (U : Finset I) (hx_inj : Set.InjOn x (U : Set I)) {a b H G : ℕ}
    (boxdim : 2*U.card ≤ (a+1)*(b+1))
    (hx : ∀ i ∈ U, mass V (S.pole (x i)) ≤ H) (hy : ∀ i ∈ U, mass V (S.pole (y i)) ≤ G)
    {E₀ B : V →₀ ℕ} (hd : 0 < mass V B)
    (hbasis : ∀ l : ℕ, mass V B * (l+1) ≤ Module.finrank k (S.bounded (E₀+l•B)))
    (T : Finset J) (l r : J → I) (p : J → V) (ht : ∀ j ∈ T, l j ∈ U ∧ r j ∈ U)
    (true_mark : ∀ j ∈ T, Contact O (p j) (x (l j)) (y (l j)) (x (r j)) (y (r j)))
    (K Pcap : ℕ) (hK : ∀ i v, (T.filter fun j => (l j=i ∨ r j=i) ∧ p j=v).card ≤ K)
    (hPair : ∀ i i', (T.filter fun j => l j=i ∧ r j=i').card ≤ Pcap) :
    T.card ≤ K * (4*mass V E₀ + 3*(a*H) + 3*(b*G) + 2) * U.card + Pcap*(a*a) := by
  classical
  obtain ⟨E,hE,Q,hQ,hb,ha,hcoeff,h₀⟩ := interpolate_ladder S.toPoleSpaces
    (fun i : U => x i) (fun i : U => y i) a b H G E₀ B
    (fun i => S.pole (x i)) (fun i => S.pole (y i)) (fun i => (le_refl (S.pole (x i)))) (fun i => (le_refl (S.pole (y i))))
    (fun i => hx i i.2) (fun i => hy i i.2) hd hbasis (by simpa using boxdim)
  have hmass := small_contacts (A := fun i => S.pole (x i)) (B := fun i => S.pole (y i)) hQ
    (⟨hb,ha,hcoeff⟩ : Box a b (S.bounded E) Q) U hx_inj (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    hx hy (fun i hi => h₀ ⟨i,hi⟩) T l r p ht true_mark K Pcap hK hPair
  exact hmass.trans <| Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K (by omega))) _

end Erdos104.JetInterpolation
