import Submission.Erdos713.BoolAvg

/-! Correction of an almost regular action by almost-involutions to a finite Boolean group. -/
namespace Erdos713.BoolNet
open Finset
open scoped Classical
noncomputable section

private lemma top_from_majority {G : Type*} [Group G] [Fintype G] (S : Subgroup G)
    (T : Finset G) (inc : ∀ x ∈ T, x ∈ S)
    (hm : Fintype.card G < 2 * T.card) : S = ⊤ := by
  have hT := Fintype.card_le_of_injective
    (fun x : T ↦ (⟨x.val, inc x.val x.prop⟩ : S))
    (fun x y h ↦ Subtype.ext (congrArg (fun s : S ↦ (s:G)) h))
  rw [Fintype.card_coe] at hT
  have hi := S.card_mul_index
  simp only [Nat.card_eq_fintype_card] at hi
  apply Subgroup.index_eq_one.mp
  by_contra hh
  have h0 : S.index ≠ 0 := by
    intro hh
    rw [hh, Nat.mul_zero] at hi
    exact (Fintype.card_pos (α := G)).ne' hi.symm
  have hx : 2 ≤ S.index := by omega
  have hu := Nat.mul_le_mul_left (Fintype.card S) hx
  omega

lemma card_power_of_many_squares {G : Type*} [Group G] [Fintype G]
    (I : Finset G) (his : ∀ x ∈ I, x * x = 1)
    (big : 3 * Fintype.card G < 4 * I.card) : ∃ d : ℕ, Fintype.card G = 2 ^ d := by
  have central (g : G) (hg : g ∈ I) : g ∈ Subgroup.center G := by
    let J := I.image (fun x ↦ g*x)
    have hJ : J.card = I.card := card_image_of_injective _ (mul_right_injective _)
    have hm : Fintype.card G < 2*(I∩J).card := by
      have hs := card_inter_add_card_union I J
      have hb := card_le_univ (I ∪ J)
      omega
    have hc : Subgroup.centralizer ({g} : Set G) = ⊤ := by
      apply top_from_majority _ _ _ hm
      intro x hx
      obtain ⟨hxI,hxJ⟩ := mem_inter.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hxJ
      have ig := (eq_inv_of_mul_eq_one_left (his g hg)).symm
      have iy := (eq_inv_of_mul_eq_one_left (his y hy)).symm
      have ixy := (eq_inv_of_mul_eq_one_left (his _ hxI)).symm
      rw [mul_inv_rev,ig,iy] at ixy
      rw [Subgroup.mem_centralizer_iff]
      intro a ha
      have eq := Set.mem_singleton_iff.mp ha
      subst a
      rw [← mul_assoc,his g hg,one_mul,← ixy,mul_assoc,his g hg,mul_one]
    exact Subgroup.centralizer_eq_top_iff_subset.mp hc (Set.mem_singleton g)
  have htop : Subgroup.center G = ⊤ := top_from_majority _ I central (by omega)
  have comm (x y : G) : x*y=y*x := by
    have hy : y ∈ Subgroup.center G := htop ▸ Subgroup.mem_top _
    exact Subgroup.mem_center_iff.mp hy x
  let S : Subgroup G := {
    carrier := {x | x * x = 1}
    one_mem' := one_mul 1
    mul_mem' := fun {a b} ha hb ↦ by
      change (a*b)*(a*b) = 1
      change a*a=1 at ha
      change b*b=1 at hb
      calc
        _ = a*(b*a)*b := by simp [mul_assoc]
        _ = a*(a*b)*b := by rw [comm b a]
        _ = 1 := by rw [← mul_assoc, ha, one_mul, hb]
    inv_mem' := fun {x} hx ↦ by
      change x*x=1 at hx
      change x⁻¹*x⁻¹=1
      rw [← mul_inv_rev, hx, inv_one] }
  have hS : S = ⊤ := top_from_majority _ I his (by omega)
  have hP : IsPGroup 2 G := by
    intro g
    refine ⟨1, ?_⟩
    have hg : g ∈ S := hS ▸ Subgroup.mem_top _
    simpa only [pow_one, pow_two] using (show g*g=1 from hg)
  simpa only [Nat.card_eq_fintype_card] using (IsPGroup.iff_card.mp hP)


variable {X : Type*} [Fintype X] [Nonempty X]

private abbrev Pair (R : GoodRows X) := (↑R.core × ↑R.core)

private def trans (R : GoodRows X) (p : Pair R) : Equiv.Perm X :=
  R.S p.1.val * (R.S p.2.val)⁻¹

private structure Transport (R : GoodRows X) (p : Pair R) where
  dom : Finset X
  src : X → X
  tgt : X → X
  src_inj : Set.InjOn src dom
  tgt_inj : Set.InjOn tgt dom
  src_mem : ∀ x ∈ dom, src x ∈ R.core
  tgt_mem : ∀ x ∈ dom, tgt x ∈ R.core
  size : 990 * Fintype.card X ≤ 1000 * dom.card
  close : ∀ x ∈ dom, ham (trans R p * R.S (src x)) (R.S (tgt x)) ≤ 2/1000

omit [Nonempty X] in
private theorem hasTransport (R : GoodRows X) (p : Pair R) : Nonempty (Transport R p) := by
  obtain ⟨A, _, Aq, f, fi, hf⟩ := R.lift p.1 p.1.prop
  obtain ⟨B, _, Bq, g, gi, hg⟩ := R.lift p.2 p.2.prop
  refine ⟨{ dom := A ∩ B, src := g, tgt := f, src_inj := ?_, tgt_inj := ?_,
            src_mem := ?_, tgt_mem := ?_, size := ?_, close := ?_ }⟩
  · intro x hx y hy; exact gi (mem_inter.mp hx).2 (mem_inter.mp hy).2
  · intro x hx y hy; exact fi (mem_inter.mp hx).1 (mem_inter.mp hy).1
  · intro x hx; exact (hg _ (mem_inter.mp hx).2).1
  · intro x hx; exact (hf _ (mem_inter.mp hx).1).1
  · have h := card_inter_add_card_union A B
    have hh := card_le_univ (A ∪ B)
    omega
  · intro x hx
    have h1 := (hg _ (mem_inter.mp hx).2).2
    have h2 := (hf _ (mem_inter.mp hx).1).2
    have h3 := ham_triangle (trans R p * R.S (g x))
      (trans R p * (R.S p.2 * R.S x)) (R.S (f x))
    rw [ham_mul_left, ham_symm (R.S (g x))] at h3
    have he : trans R p * (R.S p.2 * R.S x) = R.S p.1 * R.S x := by
      simp [trans, mul_assoc]
    rw [he] at h3
    linarith

private noncomputable def actT (R : GoodRows X) (p : Pair R) : Transport R p :=
  (hasTransport R p).some

private theorem collision {D E : Finset X} {f g : X → X}
    (hd : 990*Fintype.card X ≤ 1000*D.card) (he : 990*Fintype.card X ≤ 1000*E.card)
    (hf : Set.InjOn f D) (hg : Set.InjOn g E) :
    ∃ x ∈ D, ∃ y ∈ E, f x = g y := by
  have h := card_inter_add_card_union (D.image f) (E.image g)
  have h' := card_le_univ (D.image f ∪ E.image g)
  rw [card_image_of_injOn hf, card_image_of_injOn hg] at h
  have hn := Fintype.card_pos (α := X)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D.image f ∩ E.image g).card by omega)
  rcases mem_inter.mp hz with ⟨hz,hz'⟩
  rcases mem_image.mp hz with ⟨x,hx,heq⟩
  rcases mem_image.mp hz' with ⟨y,hy,heq'⟩
  exact ⟨x,hx,y,hy,heq.trans heq'.symm⟩

private theorem dist_gap (R : GoodRows X) (p q : Pair R) :
    ham (trans R p) (trans R q) ≤ 4/1000 ∨ 994/1000 ≤ ham (trans R p) (trans R q) := by
  let a := actT R p
  let b := actT R q
  obtain ⟨x,hx,y,hy,e⟩ := collision a.size b.size a.src_inj b.src_inj
  have c1 := a.close x hx
  have c2 := b.close y hy
  rw [← e] at c2
  by_cases h : a.tgt x = b.tgt y
  · left
    rw [← h, ham_symm] at c2
    have c := ham_triangle (trans R p * R.S (a.src x)) (R.S (a.tgt x))
      (trans R q * R.S (a.src x))
    rw [ham_mul_right] at c
    linarith
  · right
    have c3 := R.sep _ (a.tgt_mem x hx) _ (b.tgt_mem y hy) h
    have c4 := ham_triangle (R.S (a.tgt x)) (trans R p * R.S (a.src x)) (R.S (b.tgt y))
    have c5 := ham_triangle (trans R p * R.S (a.src x)) (trans R q * R.S (a.src x)) (R.S (b.tgt y))
    rw [ham_mul_right] at c5
    rw [ham_symm (R.S (a.tgt x)) (trans R p * R.S (a.src x))] at c4
    linarith

private theorem near_mul (R : GoodRows X) (p q : Pair R) :
    ∃ s : Pair R, ham (trans R p * trans R q) (trans R s) ≤ 4/1000 := by
  let a := actT R p
  let b := actT R q
  obtain ⟨x,hx,y,hy,e⟩ := collision b.size a.size b.tgt_inj a.src_inj
  refine ⟨(⟨a.tgt y,a.tgt_mem y hy⟩,⟨b.src x,b.src_mem x hx⟩), ?_⟩
  have ca := a.close y hy
  rw [← e] at ca
  have cb := b.close x hx
  have h := ham_triangle (trans R p * (trans R q * R.S (b.src x)))
    (trans R p * R.S (b.tgt x)) (R.S (a.tgt y))
  rw [ham_mul_left] at h
  rw [← mul_assoc] at h
  dsimp only [trans, Prod.fst, Prod.snd] at *
  rw [← ham_mul_right (R.S (b.src x))]
  simp only [inv_mul_cancel_right] -- cancel the endpoint label
  linarith

private def clRel (R : GoodRows X) : Setoid (Pair R) where
  r p q := ham (trans R p) (trans R q) ≤ 4/1000
  iseqv := {
    refl := fun p ↦ by rw [ham_self]; norm_num
    symm := fun {p q} hpq ↦ by rwa [ham_symm]
    trans := fun {p q s} hpq hqs ↦ by
      apply (dist_gap R p s).resolve_right
      linarith [ham_triangle (trans R p) (trans R q) (trans R s)] }

private def Cluster (R : GoodRows X) := Quotient (clRel R)

private def cls (R : GoodRows X) (p : Pair R) : Cluster R := Quotient.mk (clRel R) p

private noncomputable def rep (R : GoodRows X) (a : Cluster R) : Pair R := Quotient.out a

private noncomputable def ev (R : GoodRows X) (a : Cluster R) : Equiv.Perm X := trans R (rep R a)

private theorem rep_close (R : GoodRows X) (p : Pair R) :
    ham (ev R (cls R p)) (trans R p) ≤ 4/1000 :=
  @Quotient.exact _ (clRel R) _ _ (Quotient.out_eq (cls R p))

private theorem eq_of_dist (R : GoodRows X) {a b : Cluster R}
    (h : ham (ev R a) (ev R b) < 994/1000) : a = b := by
  rw [← Quotient.out_eq a, ← Quotient.out_eq b]
  apply Quotient.sound (s := clRel R)
  exact (dist_gap R _ _).resolve_right h.not_ge

private noncomputable instance clMul (R : GoodRows X) : Mul (Cluster R) where
  mul a b := cls R (near_mul R (rep R a) (rep R b)).choose

private noncomputable instance clInv (R : GoodRows X) : Inv (Cluster R) where
  inv a := cls R ((rep R a).swap)

private noncomputable def corePt (R : GoodRows X) : ↑R.core := by
  have h := R.card_core
  have h' := Fintype.card_pos (α := X)
  have hh : R.core.Nonempty := card_pos.mp (by omega)
  exact ⟨hh.choose,hh.choose_spec⟩

private noncomputable instance clOne (R : GoodRows X) : One (Cluster R) where
  one := cls R (corePt R, corePt R)

private theorem ev_mul (R : GoodRows X) (a b : Cluster R) :
    ham (ev R (a*b)) (ev R a * ev R b) ≤ 8/1000 := by
  let S := (near_mul R (rep R a) (rep R b)).choose
  have h1 : ham (ev R (a*b)) (trans R S) ≤ 4/1000 := rep_close R S
  have h2 : ham (ev R a * ev R b) (trans R S) ≤ 4/1000 :=
    (near_mul R (rep R a) (rep R b)).choose_spec
  rw [ham_symm] at h2
  linarith [ham_triangle (ev R (a*b)) (trans R S) (ev R a * ev R b)]

private theorem ev_one (R : GoodRows X) : ham (ev R 1) 1 ≤ 4/1000 := by
  change ham (ev R (cls R (corePt R,corePt R))) 1 ≤ 4/1000
  simpa only [trans, mul_inv_cancel] using rep_close R (corePt R,corePt R)

private theorem ev_inv (R : GoodRows X) (a : Cluster R) :
    ham (ev R a⁻¹) (ev R a)⁻¹ ≤ 4/1000 := by
  have h := rep_close R (rep R a).swap
  change ham (ev R a⁻¹) (trans R (rep R a).swap) ≤ 4/1000 at h
  simpa only [trans,Prod.fst_swap,Prod.snd_swap,mul_inv_rev,inv_inv,ev] using h

omit [Nonempty X] in
private theorem ham_chain {a b c : Equiv.Perm X} {s t : ℝ}
    (h : ham a b ≤ s) (h' : ham b c ≤ t) : ham a c ≤ s+t := by
  linarith [ham_triangle a b c]

private noncomputable instance clGroup (R : GoodRows X) : Group (Cluster R) :=
  Group.ofLeftAxioms (fun a b c ↦ by
    apply eq_of_dist R
    have h1 := ev_mul R a b
    have h2 := ev_mul R b c
    rw [← ham_mul_right (ev R c)] at h1
    rw [← ham_mul_left (ev R a)] at h2
    have h3 := ham_chain (ev_mul R (a*b) c) h1
    have h4 := ham_chain (ev_mul R a (b*c)) h2
    rw [mul_assoc] at h3
    rw [ham_symm] at h4
    have hh := ham_chain h3 h4
    linarith) (fun a ↦ by
    apply eq_of_dist R
    have h := ev_one R
    rw [← ham_mul_right (ev R a), one_mul] at h
    have hh := ham_chain (ev_mul R 1 a) h
    linarith) (fun a ↦ by
    apply eq_of_dist R
    have h := ev_inv R a
    rw [← ham_mul_right (ev R a), inv_mul_cancel] at h
    have h' := ev_one R
    rw [ham_symm] at h'
    have hh := ham_chain (ham_chain (ev_mul R a⁻¹ a) h) h'
    linarith)

private noncomputable instance clusterFintype (R : GoodRows X) : Fintype (Cluster R) :=
  Quotient.fintype (clRel R)

private theorem cluster_ub (R : GoodRows X) :
    990*Fintype.card (Cluster R) ≤ 1000*Fintype.card X := by
  let A (q : Cluster R) := actT R (rep R q)
  let gr (q : Cluster R) := (A q).dom.image (fun x ↦ ((A q).src x,(A q).tgt x))
  have cd (q : Cluster R) : (gr q).card = (A q).dom.card := by
    apply card_image_of_injOn
    intro x hx y hy h
    exact (A q).src_inj hx hy (congrArg Prod.fst h)
  have ds : (↑(univ : Finset (Cluster R)) : Set (Cluster R)).PairwiseDisjoint gr := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    rcases mem_image.mp hza with ⟨x,hx,rfl⟩
    rcases mem_image.mp hzb with ⟨y,hy,he⟩
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    change (A b).src y = (A a).src x at he1
    change (A b).tgt y = (A a).tgt x at he2
    have h1 := (A a).close x hx
    have h2 := (A b).close y hy
    rw [he1,he2,ham_symm] at h2
    have h3 := ham_chain h1 h2
    rw [ham_mul_right] at h3
    exact hab (eq_of_dist R (by change ham (trans R (rep R a)) (trans R (rep R b)) < _; linarith))
  have hU := card_le_univ (univ.biUnion gr)
  rw [card_biUnion ds,Fintype.card_prod] at hU
  have hs := Finset.sum_le_sum (s := (univ : Finset (Cluster R)))
    (f := fun _ ↦ 990*Fintype.card X) (g := fun q ↦ 1000*(gr q).card)
    (fun q _ ↦ by rw [cd]; exact (A q).size)
  simp only [sum_const, smul_eq_mul, card_univ, ← Finset.mul_sum] at hs
  have hf : (990 * Fintype.card (Cluster R))*Fintype.card X ≤
      (1000*Fintype.card X)*Fintype.card X := by
    calc
      _ = Fintype.card (Cluster R) * (990 * Fintype.card X) := by ring
      _ ≤ 1000*(∑ q, (gr q).card) := hs
      _ ≤ 1000*(Fintype.card X * Fintype.card X) := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hf (Fintype.card_pos (α := X))

private theorem round_row (R : GoodRows X) (i : ↑R.core) :
    ∃ a : Cluster R, ham (ev R a) (R.S i) ≤ 5/1000 := by
  obtain ⟨D,hD,hd,f,_,hf⟩ := R.lift i i.prop
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by have hh := Fintype.card_pos (α := X); omega)
  let p : Pair R := (⟨f x,(hf x hx).1⟩,⟨x,hD hx⟩)
  refine ⟨cls R p,?_⟩
  have hp : ham (trans R p) (R.S i) ≤ 1/1000 := by
    rw [← ham_mul_right (R.S x), ham_symm]
    simpa [p,trans] using (hf x hx).2
  linarith [ham_chain (rep_close R p) hp]

/-- A finite set whose good rows nearly act as transported involutions has size within one
percent of an exact power of two. -/
theorem near2_of_goodRows (R : GoodRows X) : Near2 (Fintype.card X : ℝ) (1/100) := by
  choose f hf using round_row R
  have fi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    by_contra hab
    have hs := R.sep _ a.prop _ b.prop hab
    have ha := hf a
    rw [he, ham_symm] at ha
    linarith [ham_chain ha (hf b)]
  have hb := cluster_ub R
  let I := univ.image f
  have hI : I.card = R.core.card := by
    dsimp only [I]; rw [card_image_of_injective _ fi,card_univ,Fintype.card_coe]
  have hL := Fintype.card_le_of_injective f fi
  rw [Fintype.card_coe] at hL
  have hR := R.card_core
  have hm : 3*Fintype.card (Cluster R) < 4*I.card := by
    have h := Fintype.card_pos (α := X); omega
  have his : ∀ x ∈ I, x*x=1 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    apply eq_of_dist R
    have c1 := hf i
    have c2 := hf i
    rw [← ham_mul_left (ev R (f i))] at c1
    rw [← ham_mul_right (R.S i)] at c2
    have c3 := ev_one R
    rw [ham_symm] at c3
    have c4 := ham_chain (R.inv_err i i.prop) c3
    have h := ham_chain (ev_mul R (f i) (f i)) (ham_chain (ham_chain c1 c2) c4)
    linarith
  obtain ⟨d,hd⟩ := card_power_of_many_squares I his hm
  refine ⟨d,?_,?_⟩
  · have hr : 990*(2:ℝ)^d ≤ 1000*(Fintype.card X:ℝ) := by
      rw [hd] at hb; exact_mod_cast hb
    linarith
  · have h1 : 999*Fintype.card X ≤ 1000*2^d := by omega
    have hr : 999*(Fintype.card X:ℝ) ≤ 1000*(2:ℝ)^d := by exact_mod_cast h1
    linarith
end
end Erdos713.BoolNet
