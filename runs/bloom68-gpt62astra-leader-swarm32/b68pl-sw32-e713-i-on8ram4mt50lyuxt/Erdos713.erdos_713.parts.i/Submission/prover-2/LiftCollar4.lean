import Submission.Gadget22
import Submission.RobustLift4

/-! # Uniform robust copy of the collared-diamond pattern in nearly-full clusters -/

namespace Erdos713.DenseLift

open Erdos713.Collar SimpleGraph Function Finset
open scoped Classical

variable {P L I QV A : Type*}

private def ctrEquiv : Ctr P L I ≃ ((P ⊕ L) ⊕ (I × Bool)) where
  toFun
    | .point x => .inl (.inl x)
    | .line y => .inl (.inr y)
    | .post i h => .inr (i,h)
  invFun
    | .inl (.inl x) => .point x
    | .inl (.inr y) => .line y
    | .inr (i,h) => .post i h
  left_inv := by intro c; cases c <;> rfl
  right_inv := by rintro ((p|q)|⟨i,t⟩) <;> rfl

/-- Allocate distinct base blocks for the logical roots and the two distinct posts on each
incidence. -/
private theorem alloc_centers [Fintype QV] [Nonempty QV] [Fintype P] [Fintype L] [Fintype I]
    (X : I → P) (Y : I → L) (Q : SimpleGraph QV) [DecidableRel Q.Adj]
    (hdeg : ∀ q, Fintype.card (Ctr P L I) < Q.degree q)
    (copy : (Collar.pat X Y).Copy Q) :
    ∃ c : Ctr P L I ↪ QV, (∀ i h, Q.Adj (c (.point (X i))) (c (.post i h))) ∧
      ∀ i, Q.Adj (c (.point (X i))) (c (.line (Y i))) := by
  classical
  obtain ⟨g,hg⟩ := fresh_map (fun z : I × Bool => Q.neighborFinset (copy (.inl (X z.1))))
    (univ.map copy.toEmbedding) (by
      intro i
      simpa only [card_map,card_univ,SimpleGraph.card_neighborFinset_eq_degree,
        Fintype.card_congr (ctrEquiv (P:=P) (L:=L) (I:=I)),Fintype.card_sum] using
        hdeg (copy (.inl (X i.1))))
  let c := ctrEquiv.toEmbedding.trans <| join copy.toEmbedding g (by
    intro i j hij; exact (hg j).2 (mem_map.mpr ⟨i,mem_univ _,hij⟩))
  exact ⟨c,fun i h => (Q.mem_neighborFinset ..).mp (hg (i,h)).1,
    fun i => copy.toHom.map_rel' (show (Collar.pat X Y).Adj (.inl (X i)) (.inr (Y i)) from
      ⟨Sum.inl_ne_inr, .inl (.wire i)⟩)⟩

/-- The four page legs use the four separate cells. -/
private def inner {C : Type*} {h : ℕ} : Bool → C → (Fin h ⊕ Fin h) → Slot C × Fin h
  | true, c, .inl j => (extL c,j)
  | true, c, .inr j => (anch c,j)
  | false, c, .inl j => (cent c,j)
  | false, c, .inr j => (extR c,j)

@[simp] private theorem inner_eq {C : Type*} {h : ℕ} (a b : Bool) (c d : C) (z w : Fin h ⊕ Fin h) :
    inner a c z = inner b d w ↔ a = b ∧ c = d ∧ z = w := by
  cases a <;> cases b <;> cases z <;> cases w <;> simp [inner,cent,anch,extL,extR]

private abbrev Role (P L I : Type*) := Slot (Ctr P L I) ⊕ I

private def addr {k h : ℕ} (s : Fin k ↪ Fin h ⊕ Fin h) :
    Collar.V P L I k → (Role P L I) ⊕ (Slot (Ctr P L I) × Fin h)
  | .root c => .inl (.inl (cent c))
  | .anchor c => .inl (.inl (anch c))
  | .port e => .inl (.inr e)
  | .near c i => .inr (inner true c (s i))
  | .far c i => .inr (inner false c (s i))

private theorem addr_inj {k h : ℕ} (s : Fin k ↪ Fin h ⊕ Fin h) :
    Injective (addr (P:=P) (L:=L) (I:=I) s) := by
  intro x y
  cases x <;> cases y <;> simp [addr,cent,anch]

/-- Merge matching endpoint families living in disjoint allowed clusters. -/
private def flatten {C B Z : Type*} (D : C → Finset Z) (p : C → B ↪ Z)
    (hp : ∀ i j, p i j ∈ D i) (hD : Pairwise fun i j => Disjoint (D i) (D j)) :
    C × B ↪ Z where
  toFun z := p z.1 z.2
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases hij : i = j
    · subst j; exact Prod.ext rfl ((p i).injective h)
    · change p i x = p j y at h
      exact False.elim (Finset.disjoint_left.mp (hD hij) (hp i x) (h.symm ▸ hp j y))

/-- Main finite lifting criterion, phrased with entirely integer density and slack budgets.
`w` is a budget for a typical vertex's number of holes and for the maximum matching slack,
`p` budgets the exceptional rows. `h` matching pairs from each half can supply `k≤h+h` pages. -/
theorem lift_collar_finite [Fintype P] [Fintype L] [Fintype I] [Fintype QV] [Nonempty QV]
    [Nonempty A] (X : I → P) (Y : I → L) (G : SimpleGraph A) (Q : SimpleGraph QV)
    [DecidableRel Q.Adj] (cell : QV → Finset A)
    (hdis : Pairwise fun i j => Disjoint (cell i) (cell j)) (k h p w : ℕ) (hk : k ≤ h+h)
    (hdeg : ∀ q, 4 * Fintype.card (Ctr P L I) < Q.degree q)
    (hmiss : ∀ u v, Q.Adj u v → missing G (cell u) (cell v) < w*w)
    (hrow : ∀ u v, Q.Adj u v → missing G (cell u) (cell v) ≤ p*(w+1))
    (hsize : ∀ q, Fintype.card (Role P L I) * (p+w+1) < (cell q).card)
    (hs : ∀ q, h + w + Fintype.card (Role P L I) + w ≤ (cell q).card)
    (hcopy : Collar.pat X Y ⊑ Q) : Collar.gadget X Y k ⊑ G := by
  classical
  rcases hcopy with ⟨ca⟩
  obtain ⟨c,hcl,hcw⟩ := alloc_centers X Y Q (fun q => by have := hdeg q; omega) ca
  obtain ⟨a,hc,ha,he,hB⟩ := alloc_book_slots Q c hdeg
  let κ : Role P L I → QV := Sum.elim a (fun i => a (cent (.point (X i))))
  let T := Q.comap κ
  let D : Role P L I → Finset A := cell ∘ κ
  obtain ⟨f,hfmem,hfedge,hfrow⟩ := choose_template T G D p w (fun i => hsize (κ i))
    (fun i j hij => hrow _ _ hij)
  let used := univ.map f
  have hused : used.card = Fintype.card (Role P L I) := by simp [used]
  let R (z : Ctr P L I) := f (.inl (cent z))
  let B (z : Ctr P L I) := f (.inl (anch z))
  have hbase (i j : Slot (Ctr P L I)) (hij : Q.Adj (a i) (a j)) :
      (holes G (cell (a j)) (f (.inl i))).card ≤ w :=
    hfrow (.inl i) (.inl j) (show T.Adj (.inl i) (.inl j) from hij)
  have Hleft (z : Ctr P L I) :=
    half_book G (R z) (B z) h w w (cell (a (extL z))) (cell (a (cent z))) used
      (by rw [hused]; apply hs) (by rw [hused]; apply hs)
      (hbase _ _ (he z)) (hbase _ _ (ha z).symm) (hmiss _ _ (he z).symm)
  have Hright (z : Ctr P L I) :=
    half_book G (R z) (B z) h w w (cell (a (anch z))) (cell (a (extR z))) used
      (by rw [hused]; apply hs) (by rw [hused]; apply hs)
      (hbase _ _ (ha z)) (hbase _ _ (hB z)) (hmiss _ _ (hB z))
  choose l₁ l₂ hle using Hleft
  choose r₁ r₂ hre using Hright
  let leaves : Slot (Ctr P L I) → Fin h ↪ A
    | .inl (.inl z) => l₂ z
    | .inl (.inr (z,false)) => r₁ z
    | .inl (.inr (z,true)) => l₁ z
    | .inr z => r₂ z
  have hlmem : ∀ z i, leaves z i ∈ cell (a z) ∧ leaves z i ∉ used := by
    rintro ((z|⟨z,b⟩)|z) i
    · exact ⟨(hle z i).2.1,(hle z i).2.2.2.1⟩
    · cases b
      · exact ⟨(hre z i).1,(hre z i).2.2.1⟩
      · exact ⟨(hle z i).1,(hle z i).2.2.1⟩
    · exact ⟨(hre z i).2.1,(hre z i).2.2.2.1⟩
  let em1 := flatten _ leaves (fun z i => (hlmem z i).1) (fun _ _ hij => hdis (a.injective.ne hij))
  let em := join f em1 (by
    rintro i ⟨z,j⟩ h'
    exact (hlmem z j).2 (mem_map.mpr ⟨i,mem_univ i,h'⟩))
  let cut := (Fin.castLEEmb hk).trans finSumFinEquiv.symm.toEmbedding
  let lab := em ∘ addr cut
  refine ⟨copy_of_labels lab (em.injective.comp (addr_inj cut)) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun z => hfedge (.inl (cent z)) (.inl (anch z)) (ha z)
  · intro z i
    change G.Adj (R z) (leaves (inner true z (cut i)).1 (inner true z (cut i)).2)
    rcases h' : cut i with j|j
    · exact (hle z j).2.2.2.2.1
    · exact (hre z j).2.2.2.2.1
  · intro z i
    change G.Adj (leaves (inner true z (cut i)).1 (inner true z (cut i)).2)
      (leaves (inner false z (cut i)).1 (inner false z (cut i)).2)
    rcases h' : cut i with j|j
    · exact (hle z j).2.2.2.2.2.1
    · exact (hre z j).2.2.2.2.2.1
  · intro z i
    change G.Adj (leaves (inner false z (cut i)).1 (inner false z (cut i)).2) (B z)
    rcases h' : cut i with j|j
    · exact (hle z j).2.2.2.2.2.2
    · exact (hre z j).2.2.2.2.2.2
  · intro i z
    apply hfedge
    change Q.Adj (a (cent (.point (X i)))) (a (cent (.post i z)))
    simpa only [hc] using hcl i z
  · intro i z
    apply hfedge
    change Q.Adj (a (cent (.post i z))) (a (cent (.point (X i))))
    simpa only [hc] using (hcl i z).symm
  · intro i
    apply hfedge
    change Q.Adj (a (cent (.point (X i)))) (a (cent (.line (Y i))))
    simpa only [hc] using hcw i

/-- An integral inverse defect parameter. This depends ONLY on the fixed incidence template,
never on `b`, `n` or the host. -/
def denom (P L I : Type*) [Fintype P] [Fintype L] [Fintype I] : ℕ :=
  64 * (Fintype.card (Role P L I) + 1)

/-- The promised scale-uniform conclusion. Near-complete adjacent pairs of clusters with
at least nine tenths of the clone budget (in particular `b(1±o(1))` cells) cannot support the
unsplit logical pattern in any collared-gadget-free host. -/
theorem pat_free_nat [Fintype P] [Fintype L] [Fintype I] [Fintype QV] [Nonempty QV]
    [Nonempty A] (X : I → P) (Y : I → L) (G : SimpleGraph A) (Q : SimpleGraph QV)
    [DecidableRel Q.Adj] (cell : QV → Finset A)
    (hdis : Pairwise fun i j => Disjoint (cell i) (cell j)) (b : ℕ)
    (hbulk : denom P L I ≤ b) (hsize : ∀ q, 9*b ≤ 10*(cell q).card)
    (hm : ∀ u v, Q.Adj u v → 16 * (denom P L I)^2 * missing G (cell u) (cell v) ≤ b^2)
    (hdeg : ∀ q, 4 * Fintype.card (Ctr P L I) < Q.degree q)
    (hH : (Collar.gadget X Y (width b)).Free G) : (Collar.pat X Y).Free Q := by
  classical
  let N := Fintype.card (Role P L I)
  let M := denom P L I
  let w := b / M
  let h := 3 * (b / 4) + 4
  have hmval : M = 64*(N+1) := rfl
  have hab : M ≤ b := hbulk
  have hM : 0 < M := by omega
  have hw : 1 ≤ w := (Nat.le_div_iff_mul_le hM).2 (by simpa using hab)
  have hmw : M*w ≤ b := Nat.mul_div_le b M
  have hb' : b ≤ 2*M*w := calc
    _ ≤ M*(w+1) := (Nat.lt_mul_div_succ b hM).le
    _ ≤ M*(2*w) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hb2 : b^2 ≤ 4*M^2*w^2 := calc
    _ ≤ (2*M*w)^2 := Nat.pow_le_pow_left hb' _
    _ = _ := by ring
  have hsmall (u v : QV) (huv : Q.Adj u v) : missing G (cell u) (cell v) < w*w := by
    by_contra! hlarge
    have h1 : 16*M^2*(w*w) ≤ b^2 := le_trans (Nat.mul_le_mul_left _ hlarge) (hm _ _ huv)
    have hpos : 0 < M^2*w^2 := by positivity
    nlinarith
  have hmw' : 64*N*w + 64*w ≤ b := by nlinarith [hmw, congrArg (·*w) hmval]
  have hw64 : 64 * w ≤ b := by omega
  have hnval : 64*N + 64 ≤ b := by omega
  have hh4 : 4*h ≤ 3*b + 16 := by dsimp [h]; omega
  intro hex
  exact hH (lift_collar_finite X Y G Q cell hdis (width b) h w w
    (by dsimp [width,h]; omega) hdeg hsmall
    (fun u v ha => le_trans (hsmall u v ha).le (Nat.mul_le_mul_left _ (by omega)))
    (fun q => by
      change N*(w+w+1) < (cell q).card
      have := hsize q
      nlinarith)
    (fun q => by
      change h+w+N+w ≤ (cell q).card
      have := hsize q
      omega) hex)

/-- Number of actual adjacent ordered block pairs, in the arithmetic used for the quotient. -/
noncomputable def cross (G : SimpleGraph A) (C D : Finset A) : ℕ :=
  ∑ x ∈ C, ∑ y ∈ D, if G.Adj x y then 1 else 0

theorem missing_add_cross (G : SimpleGraph A) (C D : Finset A) :
    missing G C D + cross G C D = C.card*D.card := by
  classical
  unfold cross missing
  rw [← sum_add_distrib]
  apply sum_const_nat
  intro x _
  simp only [holes, sum_boole]
  have := card_filter_add_card_filter_not (s := D) (G.Adj x)
  simpa only [Nat.cast_id, add_comm] using this

/-- Real normalized version for use after the cluster-extraction step: any fixed error
`e≤1/(64*denom²)` suffices uniformly at all `b≥denom`. -/
theorem pat_free_of_dense [Fintype P] [Fintype L] [Fintype I] [Fintype QV] [Nonempty QV]
    [Nonempty A] (X : I → P) (Y : I → L) (G : SimpleGraph A) (Q : SimpleGraph QV)
    [DecidableRel Q.Adj] (cell : QV → Finset A) (b : ℕ) (e : ℝ)
    (hdis : Pairwise fun i j => Disjoint (cell i) (cell j)) (hb : denom P L I ≤ b)
    (he : 0 ≤ e) (he1 : e ≤ 1/10) (hetiny : e * (64*(denom P L I : ℝ)^2) ≤ 1)
    (hsize : ∀ q, (1-e)*b ≤ (cell q).card ∧ ((cell q).card : ℝ) ≤ (1+e)*b)
    (hfull : ∀ u v, Q.Adj u v → (1-e)*(cell u).card*(cell v).card ≤ cross G (cell u) (cell v))
    (hdeg : ∀ q, 4 * Fintype.card (Ctr P L I) < Q.degree q)
    (hH : (Collar.gadget X Y (width b)).Free G) : (Collar.pat X Y).Free Q := by
  classical
  have hub (q : QV) : (cell q).card ≤ (2:ℝ)*b := (hsize q).2.trans <| by gcongr; linarith
  apply pat_free_nat X Y G Q cell hdis b hb _ _ hdeg hH
  · intro q
    have h1 := (hsize q).1
    have h2 : (9:ℝ)*b ≤ 10* (cell q).card := by nlinarith [mul_nonneg (show 0 ≤ 1/10-e by linarith) (b.cast_nonneg (α:=ℝ))]
    exact_mod_cast h2
  · intro u v huv
    have hmc : (missing G (cell u) (cell v) : ℝ) + cross G (cell u) (cell v) =
          (cell u).card * (cell v).card := by exact_mod_cast missing_add_cross G (cell u) (cell v)
    have h1 : (missing G (cell u) (cell v) : ℝ) ≤ e * (cell u).card * (cell v).card := by
      linarith [hfull u v huv]
    have h2 : (missing G (cell u) (cell v) : ℝ) ≤ e*(2*b)*(2*b) := le_trans h1 (by gcongr <;> apply hub)
    have h3 : (16:ℝ)*(denom P L I)^2 * missing G (cell u) (cell v) ≤ (b:ℝ)^2 := calc
      _ ≤ 16*(denom P L I : ℝ)^2 * (e*(2*b)*(2*b)) := by gcongr
      _ = (e * (64*(denom P L I : ℝ)^2)) * (b:ℝ)^2 := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hetiny (sq_nonneg (b:ℝ))
    exact_mod_cast h3

end Erdos713.DenseLift
