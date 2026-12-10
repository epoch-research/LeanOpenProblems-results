import Submission.CarrierCatalog
import Submission.StaticCarriers
import Submission.ReflectedCarriers

/-! # A common irreducible carrier for the three roles
The extracted marks and all three endpoint rosters remain large. Scalar extension
and reflection tests may subsequently be performed over any snapshot field.
-/

noncomputable section
open MvPolynomial Finset
namespace Erdos104.CarrierBridge
open StaticCarriers
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {I B C : Type*}

abbrev Entry (k : Type*) [Field k] (D : ℕ) := {p : Plane k // Irreducible p ∧ p.totalDegree ≤ D}
private abbrev Key (k : Type*) [Field k] (D : ℕ) :=
  ↥(Set.range (fun x : Entry k D => Associates.mk x.val))
private def key {D : ℕ} (p : Entry k D) : Key k D := ⟨Associates.mk p.val,p,rfl⟩
private def rep {D : ℕ} (g : Key k D) : Entry k D := g.2.choose
private theorem rep_spec {D : ℕ} (g : Key k D) : Associates.mk (rep g).val = g.val := g.2.choose_spec
private theorem rep_assoc {D : ℕ} (g : Key k D) (p : Entry k D) (h : key p = g) :
    Associated p.val (rep g).val := Associates.mk_eq_mk_iff_associated.mp <| (congrArg Subtype.val h).trans (rep_spec g).symm

private lemma vanishes_of_dvd {p q : Plane k} (h : p ∣ q) (x : Fin 2 → k) (hp : eval x p = 0) :
    eval x q = 0 := by simpa [hp] using map_dvd (eval x) h

private theorem count_projection {U V : Type*} [DecidableEq U] [DecidableEq V]
    (S E : Finset I) (a : I → U) (b : I → V) (hSE : S ⊆ E) {κ n : ℕ}
    (hab : ∀ x y, (E.filter (fun i => a i=x ∧ b i=y)).card ≤ κ) (hb : (E.image b).card ≤ n) :
    S.card ≤ κ*((S.image a).card*n) := by
  classical
  let T := (S.image a) ×ˢ (E.image b)
  have hm (i) (hi : i ∈ S) : (a i,b i) ∈ T := mem_product.mpr ⟨mem_image_of_mem _ hi, mem_image_of_mem _ (hSE hi)⟩
  have hspace := card_le_mul_card_image_of_maps_to hm κ (fun t _ =>
    (card_le_card (show S.filter (fun i => (a i,b i)=t) ⊆ E.filter (fun i => a i=t.1 ∧ b i=t.2) by
      intro i hi
      obtain ⟨hS,he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hSE hS, congrArg Prod.fst he, congrArg Prod.snd he⟩)).trans (hab ..))
  simp only [T, card_product] at hspace
  exact hspace.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))

/-- A bounded number of candidate choices per role/mark can be fixed at the start. -/
theorem signature {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T] (E : Finset I) (g : I → T) :
    ∃ t : T, E.card ≤ Fintype.card T*(E.filter (g ·=t)).card := by
  obtain ⟨t,_,ht⟩ := Finset.univ.exists_max_image (fun t => (E.filter (g ·=t)).card) univ_nonempty
  have h := card_le_mul_card_image_of_maps_to (t := univ) (f := g) (s := E)
    (fun _ _ => mem_univ _) _ (fun y _ => ht y (mem_univ _))
  exact ⟨t,by simpa [mul_comm] using h⟩

/-- Exact finite form of the carrier extraction. No absolute irreducibility input:
the static points remaining in `W` already certify it. -/
theorem extract [DecidableEq k] [DecidableEq B] [DecidableEq C]
    (E : Finset I) (a : I → Fin 2 → k) (b : I → B) (c : I → C) {D : ℕ}
    (u : B → Entry k D) (v : C → Entry k D) {n J κ r : ℕ}
    (hJ : 0 < J) (hκ : 0 < κ) (hr : r=2*J*κ) (hbig : 4*r^2*D^2 < n)
    (ha : (E.image a).card ≤ n) (hb : (E.image b).card ≤ n) (hc : (E.image c).card ≤ n)
    (hd : n^2 ≤ J*E.card)
    (hmem : ∀ e ∈ E, eval (a e) (u (b e)).val = 0 ∧ eval (a e) (v (c e)).val = 0)
    (hab : ∀ x y, (E.filter (fun i => a i=x ∧ b i=y)).card ≤ κ)
    (hac : ∀ x y, (E.filter (fun i => a i=x ∧ c i=y)).card ≤ κ) :
    ∃ p : Entry k D, ∃ W ⊆ E, n^2 ≤ 8*J*r*W.card ∧
      D^2 < (W.image a).card ∧ D^2 < (W.image b).card ∧ D^2 < (W.image c).card ∧
      (∀ e ∈ W, eval (a e) p.val=0 ∧ Associated (u (b e)).val p.val ∧ Associated (v (c e)).val p.val) := by
  classical
  let P := E.image a
  let N (q : Key k D) := P.filter (fun z => eval z (rep q).val = 0)
  have hov (g g' : Key k D) (hne : g ≠ g') : (N g ∩ N g').card ≤ D^2 := by
    have hn : ¬Associated (rep g).val (rep g').val := fun h => hne <| Subtype.ext (by
      rw [← rep_spec g, ← rep_spec g']; exact Associates.mk_eq_mk_iff_associated.mpr h)
    have hcd := PlaneBezout.card_le_product (I := ↥(N g ∩ N g')) Subtype.val Subtype.val_injective
      (rep g).val (rep g').val (rep g).2.1.ne_zero (rep g').2.1.ne_zero
      ((rep g).2.1.isRelPrime_iff_not_dvd.mpr fun h => hn ((rep g).2.1.associated_of_dvd (rep g').2.1 h))
      (fun z => (mem_filter.mp (mem_inter.mp z.2).1).2) (fun z => (mem_filter.mp (mem_inter.mp z.2).2).2)
    simpa only [Fintype.card_coe, sq] using hcd.trans (Nat.mul_le_mul (rep g).2.2 (rep g').2.2)
  obtain ⟨g,W,hWE,hW,hh⟩ := CarrierCatalog.common E P a b c (fun t => key (u t)) (fun t => key (v t)) N
    hJ hκ hr hbig ha hb hc hd (fun _ => filter_subset ..) hov (fun e he => by
      exact ⟨mem_filter.mpr ⟨mem_image_of_mem _ he,vanishes_of_dvd (rep_assoc _ _ rfl).dvd _ (hmem _ he).1⟩,
        mem_filter.mpr ⟨mem_image_of_mem _ he,vanishes_of_dvd (rep_assoc _ _ rfl).dvd _ (hmem _ he).2⟩⟩) hab hac
  have hn := lt_of_le_of_lt (Nat.zero_le _) hbig
  have low (s : ℕ) (h : W.card ≤ κ*(s*n)) : D^2 < s := by
    by_contra! he
    have hs := Nat.mul_le_mul_left κ (Nat.mul_le_mul_right n he)
    have hsz := Nat.mul_le_mul_left (8*J*r) (h.trans hs)
    have h' : n*n ≤ n*(4*r^2*D^2) := by
      calc
        _ = n^2 := by ring
        _ ≤ _ := hW.trans hsz
        _ = _ := by rw [hr]; ring
    exact (Nat.not_le_of_gt hbig) (Nat.le_of_mul_le_mul_left h' hn)
  refine ⟨rep g,W,hWE,hW,low _ (count_projection W E a b hWE hab hb),low _ (count_projection W E b a hWE (fun x y => by simpa [and_comm] using hab y x) ha),
    low _ (count_projection W E c a hWE (fun x y => by simpa [and_comm] using hac y x) ha), fun e he => ?_⟩
  have hbu := rep_assoc _ _ (hh e he).1
  exact ⟨vanishes_of_dvd hbu.dvd _ (hmem _ (hWE he)).1,hbu,rep_assoc _ _ (hh e he).2⟩

/-- Transfer a per-row carrier identity after scalar extension, even when the
row's defining polynomial is a different representative. -/
theorem transfer {p q : Plane k} (h : Associated p q) (z : Fin 2 → L) :
    eval z (MvPolynomial.map (algebraMap k L) p) = 0 → eval z (MvPolynomial.map (algebraMap k L) q) = 0 :=
  vanishes_of_dvd (h.map (MvPolynomial.map (algebraMap k L))).dvd z

/-- The dense static roster from `extract` plus two snapshots of *one* of its
moving rosters force the common carrier to be a line. This uses no global
irreducibility or reflection assumptions over the larger field. -/
theorem graph_from_pairs [CharZero L] {D : ℕ} (p : Entry k D) (A₀ : Finset (Fin 2 → k))
    (hA : D^2 < A₀.card) (ha : ∀ z ∈ A₀, eval z p.val=0) (B₀ : Finset B)
    (hB : D^2 < B₀.card) (P : B → Plane k) (hP : ∀ b ∈ B₀, Associated (P b) p.val)
    (s t : Fin 2 → L) (hs : s 0 ≠ t 0) (ht : s 1 ≠ t 1) (x y : B → Fin 2 → L)
    (hx : Set.InjOn x ↑B₀) (hy : Set.InjOn y ↑B₀)
    (h1 : ∀ b ∈ B₀, eval (x b) (MvPolynomial.map (algebraMap k L) (P b)) = 0 ∧
      eval (s - x b) (MvPolynomial.map (algebraMap k L) (P b)) = 0)
    (h2 : ∀ b ∈ B₀, eval (y b) (MvPolynomial.map (algebraMap k L) (P b)) = 0 ∧
      eval (t - y b) (MvPolynomial.map (algebraMap k L) (P b)) = 0) :
    ∃ l : L, l ≠ 0 ∧ ∃ j : L, ∀ z, eval z (MvPolynomial.map (algebraMap k L) p.val) = 0 → z 1 = l*z 0+j := by
  let q := MvPolynomial.map (algebraMap k L) p.val
  have hdd : p.val.totalDegree^2 ≤ D^2 := Nat.pow_le_pow_left p.2.2 2
  have habs := rich_absolute (L := L) p.val p.2.1 A₀ ha (hdd.trans_lt hA)
  have hn : q.totalDegree^2 < Fintype.card B₀ := by
    simpa only [q,degree_basechange,Fintype.card_coe] using hdd.trans_lt hB
  have s1 := many_reflect q habs s (I := ↥B₀) (fun z => x z.val) (fun a b h => Subtype.ext (hx a.2 b.2 h)) hn
    (fun b => transfer (hP b b.2) _ (h1 b b.2).1) (fun b => transfer (hP b b.2) _ (h1 b b.2).2)
  have s2 := many_reflect q habs t (I := ↥B₀) (fun z => y z.val) (fun a b h => Subtype.ext (hy a.2 b.2 h)) hn
    (fun b => transfer (hP b b.2) _ (h2 b b.2).1) (fun b => transfer (hP b b.2) _ (h2 b b.2).2)
  obtain ⟨o,ho⟩ := card_pos.mp (Nat.zero_lt_of_lt hA)
  let u := (algebraMap k L) ∘ o
  have hu : eval u q=0 := by dsimp [q,u]; rw [← MvPolynomial.map_eval,ha o ho,map_zero]
  exact ⟨_,div_ne_zero (sub_ne_zero.mpr ht.symm) (sub_ne_zero.mpr hs.symm),_,actual_graph q habs u s t hu hs s1 s2⟩

open ReflectedCarriers

/-- Two roles share one affine conjugate-graph. -/
def Share (σ : L ≃+* L) (S T : Finset L) : Prop :=
  ∃ l : L, l ≠ 0 ∧ ∃ j : L, ∀ z ∈ (↑S ∪ ↑T : Set L), σ z = l*z+j

/-- Applying the three partner types to the carrier found by `graph_from_pairs`
forces an actual common support for two roles, unless one has at most 4 sites. -/
theorem partners (p : Plane L) (σ : L ≃+* L) (hσ : Function.Involutive σ) (A₀ B₀ C₀ : Finset L)
    (on : ∃ l : L, l ≠ 0 ∧ ∃ j : L, ∀ z, eval z p = 0 → z 1 = l*z 0+j)
    {h v c : L} (hc : c ≠ 0) (k₁ k₂ : Partner) (hv₁ : v ∉ B₀) (hv₂ : v ∉ C₀)
    (ha : ∀ z ∈ A₀, eval ![z,σ z] p = 0) (hb : ∀ z ∈ B₀, eval ![z,mate σ h v c k₁ z] p = 0)
    (hd : ∀ z ∈ C₀, eval ![z,mate σ h v c k₂ z] p = 0) :
    B₀.card ≤ 4 ∨ C₀.card ≤ 4 ∨ Share σ A₀ B₀ ∨ Share σ A₀ C₀ ∨ Share σ B₀ C₀ := by
  obtain ⟨l,hl,j,hp⟩ := on
  have hg (z w : L) (hz : eval ![z,w] p=0) : w = l*z+j := hp _ hz
  obtain hb4|hc4|hab|hac|⟨hb',hc'⟩ := carrier_types σ hσ B₀ C₀ hl hc k₁ k₂ hv₁ hv₂
    (fun z hz => hg _ _ (hb z hz)) (fun z hz => hg _ _ (hd z hz))
  · exact Or.inl hb4
  · exact Or.inr (Or.inl hc4)
  · exact Or.inr (Or.inr (Or.inl ⟨l,hl,j,fun x hx => hx.elim (fun h => hg _ _ (ha _ h)) (hab x)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l,hl,j,fun x hx => hx.elim (fun h => hg _ _ (ha _ h)) (hac x)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨-l,neg_ne_zero.mpr hl,h-j,fun x hx => hx.elim (hb' x) (hc' x)⟩)))

/-- Real collinearity of the actual complex snapshot of a shared affine graph. -/
theorem collinear_of_share {S T : Finset ℂ} (h : Share (starRingAut : RingAut ℂ) S T) :
    Collinear ℝ (↑S ∪ ↑T : Set ℂ) := by
  obtain ⟨l,hl,j,h⟩ := h; exact collinear_graph (j := j) _ hl h

end Erdos104.CarrierBridge
